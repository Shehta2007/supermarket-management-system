import tkinter as tk
from tkinter import ttk, messagebox, filedialog
import sqlite3
from datetime import datetime, timedelta
from reportlab.pdfgen import canvas
import matplotlib.pyplot as plt
import os
import platform
import subprocess
import shutil
import csv
import heapq
import hashlib
import hmac
import secrets
import sys
from collections import deque

# ================= DATA STRUCTURES REQUIRED BY PROJECT =================
class CartNode:
    def __init__(self, barcode, item):
        self.barcode = barcode
        self.item = item
        self.next = None

class LinkedListCart:
    """Customer shopping cart implemented as a Linked List with an index for fast GUI access."""
    def __init__(self):
        self.head = None
        self.index = {}

    def __contains__(self, barcode):
        return barcode in self.index

    def __getitem__(self, barcode):
        return self.index[barcode].item

    def __setitem__(self, barcode, item):
        if barcode in self.index:
            self.index[barcode].item = item
            return
        node = CartNode(barcode, item)
        if self.head is None:
            self.head = node
        else:
            current = self.head
            while current.next:
                current = current.next
            current.next = node
        self.index[barcode] = node

    def __delitem__(self, barcode):
        prev = None
        current = self.head
        while current:
            if current.barcode == barcode:
                if prev:
                    prev.next = current.next
                else:
                    self.head = current.next
                self.index.pop(barcode, None)
                return
            prev = current
            current = current.next

    def items(self):
        current = self.head
        while current:
            yield current.barcode, current.item
            current = current.next

    def clear(self):
        self.head = None
        self.index.clear()

    def __bool__(self):
        return self.head is not None

class Stack:
    """Stack used for undoing cart/billing mistakes."""
    def __init__(self):
        self.data = []

    def push(self, value):
        self.data.append(value)

    def pop(self):
        return self.data.pop() if self.data else None

    def clear(self):
        self.data.clear()

class CashierQueue:
    """Queue for customers waiting at each cashier."""
    def __init__(self, name):
        self.name = name
        self.q = deque()

    def enqueue(self, customer):
        self.q.append(customer)

    def dequeue(self):
        return self.q.popleft() if self.q else None

    def __len__(self):
        return len(self.q)

def binary_search_products(products, keyword):
    """Binary search by exact barcode or exact product name."""
    keyword = keyword.lower().strip()
    sorted_products = sorted(products, key=lambda r: (str(r[1]).lower(), str(r[0]).lower()))
    low, high = 0, len(sorted_products) - 1
    while low <= high:
        mid = (low + high) // 2
        row = sorted_products[mid]
        key = str(row[1]).lower()
        if key == keyword or str(row[0]).lower() == keyword:
            return [row]
        if key < keyword:
            low = mid + 1
        else:
            high = mid - 1
    return []

def merge_sort_by_expiry(products):
    """Sort products by expiry date using Merge Sort."""
    if len(products) <= 1:
        return products
    mid = len(products) // 2
    left = merge_sort_by_expiry(products[:mid])
    right = merge_sort_by_expiry(products[mid:])
    merged = []
    i = j = 0
    def expiry_key(row):
        return row[6] if row[6] else "9999-12-31"
    while i < len(left) and j < len(right):
        if expiry_key(left[i]) <= expiry_key(right[j]):
            merged.append(left[i]); i += 1
        else:
            merged.append(right[j]); j += 1
    merged.extend(left[i:]); merged.extend(right[j:])
    return merged

def assign_to_shortest_cashier_queue(invoice_no):
    """Min Heap chooses the cashier queue with the smallest length."""
    heap = [(len(q), name) for name, q in cashier_queues.items()]
    heapq.heapify(heap)
    _, cashier_name = heapq.heappop(heap)
    cashier_queues[cashier_name].enqueue(invoice_no)
    return cashier_name

def queue_status_text():
    return " | ".join(f"{name}: {len(q)}" for name, q in cashier_queues.items())

# ================= DATABASE =================
def get_base_dir():
    """Folder of the .exe when packaged, otherwise the folder of this script."""
    if getattr(sys, "frozen", False):
        return os.path.dirname(sys.executable)
    try:
        return os.path.dirname(os.path.abspath(__file__))
    except NameError:
        return os.getcwd()

BASE_DIR = get_base_dir()
DB_NAME = os.path.join(BASE_DIR, "supermarket_ai.db")
BACKUP_FOLDER = os.path.join(BASE_DIR, "auto_backups")
INVOICES_FOLDER = os.path.join(BASE_DIR, "invoices")
LOW_STOCK_LIMIT = 5
EXPIRY_ALERT_DAYS = 7
CASHIER_MAX_DISCOUNT_PERCENT = 10

conn = sqlite3.connect(DB_NAME)
c = conn.cursor()

# ================= TABLES =================
c.execute("""
CREATE TABLE IF NOT EXISTS products(
    name TEXT NOT NULL,
    barcode TEXT PRIMARY KEY,
    cost_price REAL DEFAULT 0,
    price REAL NOT NULL,
    stock INTEGER NOT NULL,
    supplier TEXT,
    expiry_date TEXT
)
""")

c.execute("""
CREATE TABLE IF NOT EXISTS sales(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    invoice_no TEXT,
    product TEXT,
    barcode TEXT,
    qty INTEGER,
    price REAL,
    cost_price REAL,
    total REAL,
    profit REAL,
    date TEXT
)
""")

c.execute("""
CREATE TABLE IF NOT EXISTS invoices(
    invoice_no TEXT PRIMARY KEY,
    subtotal REAL,
    discount REAL,
    final_total REAL,
    profit REAL,
    payment_method TEXT,
    cashier TEXT,
    customer_id INTEGER,
    paid_amount REAL,
    debt_amount REAL,
    date TEXT,
    file_path TEXT
)
""")

c.execute("""
CREATE TABLE IF NOT EXISTS returns(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    invoice_no TEXT,
    product TEXT,
    barcode TEXT,
    qty INTEGER,
    amount REAL,
    date TEXT
)
""")

c.execute("""
CREATE TABLE IF NOT EXISTS customers(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL,
    phone TEXT,
    debt REAL DEFAULT 0
)
""")

c.execute("""
CREATE TABLE IF NOT EXISTS suppliers(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL,
    phone TEXT,
    address TEXT
)
""")

c.execute("""
CREATE TABLE IF NOT EXISTS purchases(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    supplier_name TEXT,
    product TEXT,
    barcode TEXT,
    qty INTEGER,
    cost_price REAL,
    total REAL,
    date TEXT
)
""")

c.execute("""
CREATE TABLE IF NOT EXISTS user_logs(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    username TEXT,
    role TEXT,
    action TEXT,
    details TEXT,
    date TEXT
)
""")

conn.commit()

# ================= MIGRATION =================
def safe_add_column(table, column, column_type):
    try:
        c.execute(f"ALTER TABLE {table} ADD COLUMN {column} {column_type}")
        conn.commit()
    except sqlite3.OperationalError:
        pass

safe_add_column("products", "cost_price", "REAL DEFAULT 0")
safe_add_column("products", "expiry_date", "TEXT")
safe_add_column("products", "price", "REAL DEFAULT 0")
safe_add_column("products", "stock", "INTEGER DEFAULT 0")
safe_add_column("products", "supplier", "TEXT")
safe_add_column("sales", "invoice_no", "TEXT")
safe_add_column("sales", "price", "REAL DEFAULT 0")
safe_add_column("sales", "cost_price", "REAL DEFAULT 0")
safe_add_column("sales", "profit", "REAL DEFAULT 0")
safe_add_column("invoices", "payment_method", "TEXT")
safe_add_column("invoices", "cashier", "TEXT")
safe_add_column("invoices", "customer_id", "INTEGER")
safe_add_column("invoices", "paid_amount", "REAL DEFAULT 0")
safe_add_column("invoices", "debt_amount", "REAL DEFAULT 0")

# ================= USERS (stored in the database, passwords are hashed) =================
c.execute("""
CREATE TABLE IF NOT EXISTS app_users(
    username TEXT PRIMARY KEY,
    password_hash TEXT NOT NULL,
    role TEXT NOT NULL,
    security_question TEXT,
    security_answer_hash TEXT,
    reset_attempts INTEGER DEFAULT 0
)
""")
conn.commit()

def hash_secret(secret, salt=None):
    """Hash a password / security answer with PBKDF2 and a random salt."""
    if salt is None:
        salt = secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", secret.encode("utf-8"), bytes.fromhex(salt), 200000).hex()
    return f"{salt}${digest}"

def verify_secret(secret, stored):
    try:
        salt, digest = stored.split("$")
        test = hashlib.pbkdf2_hmac("sha256", secret.encode("utf-8"), bytes.fromhex(salt), 200000).hex()
        return hmac.compare_digest(test, digest)
    except Exception:
        return False

def normalize_answer(answer):
    """Security answers are not case / extra-space sensitive."""
    return " ".join(answer.lower().split())

# Default accounts are created only the first time the app runs.
c.execute("SELECT COUNT(*) FROM app_users")
if c.fetchone()[0] == 0:
    for _u, _p, _r in [("admin", "admin123", "Admin"), ("manager", "1111", "Manager"), ("cashier", "1234", "Cashier")]:
        c.execute("INSERT INTO app_users(username, password_hash, role) VALUES (?,?,?)", (_u, hash_secret(_p), _r))
    conn.commit()

# One-time cleanup: the old default account "ibrahim" is removed from existing databases.
# If it was the only Admin, a new Admin called "admin" (password: admin123) is created first,
# so the system is never left without an Admin.
c.execute("CREATE TABLE IF NOT EXISTS app_settings(key TEXT PRIMARY KEY, value TEXT)")
c.execute("SELECT 1 FROM app_settings WHERE key='ibrahim_removed'")
if not c.fetchone():
    c.execute("SELECT 1 FROM app_users WHERE username='ibrahim'")
    if c.fetchone():
        c.execute("SELECT COUNT(*) FROM app_users WHERE role='Admin' AND username != 'ibrahim'")
        if c.fetchone()[0] == 0:
            c.execute("INSERT OR IGNORE INTO app_users(username, password_hash, role) VALUES ('admin', ?, 'Admin')",
                      (hash_secret("admin123"),))
        c.execute("DELETE FROM app_users WHERE username='ibrahim'")
    c.execute("INSERT OR REPLACE INTO app_settings(key, value) VALUES ('ibrahim_removed', '1')")
    conn.commit()

current_user = None
current_role = None
cart = LinkedListCart()
undo_stack = Stack()
billing_error_stack = Stack()
cashier_queues = {
    "Cashier 1": CashierQueue("Cashier 1"),
    "Cashier 2": CashierQueue("Cashier 2"),
    "Cashier 3": CashierQueue("Cashier 3")
}
last_invoice_file = None

# ================= LOGGING =================
def log_action(action, details=""):
    try:
        c.execute("""
            INSERT INTO user_logs(username, role, action, details, date)
            VALUES (?,?,?,?,?)
        """, (
            current_user or "system",
            current_role or "system",
            action,
            details,
            datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        ))
        conn.commit()
    except:
        pass

# ================= BACKUP =================
def auto_backup_database():
    try:
        if not os.path.exists(BACKUP_FOLDER):
            os.makedirs(BACKUP_FOLDER)

        backup_name = f"auto_backup_{datetime.now().strftime('%Y%m%d')}.db"
        backup_path = os.path.join(BACKUP_FOLDER, backup_name)

        if not os.path.exists(backup_path):
            shutil.copy(DB_NAME, backup_path)
    except:
        pass

auto_backup_database()

# ================= PERMISSIONS =================
def is_admin():
    return current_role == "Admin"

def is_manager_or_admin():
    return current_role in ["Admin", "Manager"]

def require_admin():
    if not is_admin():
        messagebox.showerror("Permission", "Only Admin can do this")
        return False
    return True

def require_manager_or_admin():
    if not is_manager_or_admin():
        messagebox.showerror("Permission", "Only Admin or Manager can do this")
        return False
    return True

# ================= LOGIN =================
def login():
    global current_user, current_role

    username = username_entry.get().strip()
    password = password_entry.get()

    c.execute("SELECT password_hash, role, security_question FROM app_users WHERE username=?", (username,))
    row = c.fetchone()

    if row and verify_secret(password, row[0]):
        current_user = username
        current_role = row[1]
        needs_security_setup = not row[2]
        log_action("LOGIN", f"{username} logged in")
        login_window.destroy()
        open_main(needs_security_setup)
    else:
        messagebox.showerror("Error", "Wrong username or password")

# ================= ACCOUNT / PASSWORD MANAGEMENT =================
MIN_PASSWORD_LENGTH = 6
MAX_RESET_ATTEMPTS = 5
VALID_ROLES = ["Admin", "Manager", "Cashier"]
SECURITY_QUESTIONS = [
    "What is the name of your first school?",
    "What was the name of your first pet?",
    "In which city were you born?",
    "What is your mother's first name?",
    "What is your favorite food?"
]

def validate_new_password(new_password, confirm_password, parent=None):
    if len(new_password) < MIN_PASSWORD_LENGTH:
        messagebox.showerror("Error", f"Password must be at least {MIN_PASSWORD_LENGTH} characters", parent=parent)
        return False
    if new_password != confirm_password:
        messagebox.showerror("Error", "Passwords do not match", parent=parent)
        return False
    return True

def make_dialog(parent, title, size):
    win = tk.Toplevel(parent)
    win.title(title)
    win.geometry(size)
    win.configure(bg="#0f172a")
    win.transient(parent)
    win.resizable(False, False)
    try:
        win.grab_set()
    except tk.TclError:
        pass
    return win

def dialog_entry(win, text, row, show=""):
    tk.Label(win, text=text, bg="#0f172a", fg="white").grid(row=row, column=0, sticky="w", padx=12, pady=6)
    entry = tk.Entry(win, width=32, show=show)
    entry.grid(row=row, column=1, padx=8, pady=6)
    return entry

def account_settings_dialog(parent, first_time=False):
    """Lets the logged-in user change his password and set the security question."""
    c.execute("SELECT security_question FROM app_users WHERE username=?", (current_user,))
    row = c.fetchone()
    old_question = row[0] if row and row[0] else ""

    win = make_dialog(parent, "Account Settings", "480x450")

    if first_time:
        intro = "Welcome! Please change your default password\nand set a security question for password recovery."
    else:
        intro = f"Account: {current_user}  ({current_role})\nLeave a section empty to keep it as it is."

    tk.Label(win, text=intro, bg="#0f172a", fg="#38bdf8", justify="left").grid(
        row=0, column=0, columnspan=2, sticky="w", padx=12, pady=10)

    current_entry = dialog_entry(win, "Current Password *", 1, show="*")
    new_entry = dialog_entry(win, "New Password", 2, show="*")
    confirm_entry = dialog_entry(win, "Confirm New Password", 3, show="*")

    tk.Label(win, text=f"(at least {MIN_PASSWORD_LENGTH} characters)", bg="#0f172a", fg="gray").grid(
        row=4, column=1, sticky="w", padx=8)

    tk.Label(win, text="Security question (used by 'Forgot password')", bg="#0f172a", fg="#38bdf8").grid(
        row=5, column=0, columnspan=2, sticky="w", padx=12, pady=(14, 2))

    tk.Label(win, text="Question", bg="#0f172a", fg="white").grid(row=6, column=0, sticky="w", padx=12, pady=6)
    question_combo = ttk.Combobox(win, values=SECURITY_QUESTIONS, width=36)
    question_combo.grid(row=6, column=1, padx=8, pady=6)
    question_combo.set(old_question)

    answer_entry = dialog_entry(win, "Answer", 7)

    def save():
        current_pw = current_entry.get()
        new_pw = new_entry.get()
        confirm_pw = confirm_entry.get()
        question = question_combo.get().strip()
        answer = normalize_answer(answer_entry.get())

        c.execute("SELECT password_hash FROM app_users WHERE username=?", (current_user,))
        row = c.fetchone()
        if not row or not verify_secret(current_pw, row[0]):
            messagebox.showerror("Error", "Current password is wrong", parent=win)
            return

        wants_password = bool(new_pw or confirm_pw)
        wants_security = bool(answer)

        if wants_password and not validate_new_password(new_pw, confirm_pw, win):
            return
        if wants_security and not question:
            messagebox.showerror("Error", "Choose or write a security question", parent=win)
            return
        if not wants_security and question != old_question:
            messagebox.showerror("Error", "Enter the answer for the new security question", parent=win)
            return
        if not wants_password and not wants_security:
            messagebox.showinfo("Account", "Nothing to change", parent=win)
            return

        if wants_password:
            c.execute("UPDATE app_users SET password_hash=? WHERE username=?", (hash_secret(new_pw), current_user))
        if wants_security:
            c.execute(
                "UPDATE app_users SET security_question=?, security_answer_hash=?, reset_attempts=0 WHERE username=?",
                (question, hash_secret(answer), current_user)
            )
        conn.commit()
        log_action("ACCOUNT_UPDATED", "password changed" if wants_password else "security question changed")
        messagebox.showinfo("Success", "Account updated successfully", parent=win)
        win.destroy()

    tk.Button(win, text="Save", width=15, command=save).grid(row=8, column=0, columnspan=2, pady=16)
    current_entry.focus_set()

def forgot_password_dialog(parent):
    """Reset a forgotten password by answering the security question."""
    win = make_dialog(parent, "Forgot Password", "480x420")
    state = {"username": None}

    tk.Label(win, text="Reset your password using your security question.", bg="#0f172a", fg="#38bdf8").grid(
        row=0, column=0, columnspan=2, sticky="w", padx=12, pady=10)

    user_entry = dialog_entry(win, "Username", 1)

    question_label = tk.Label(win, text="", bg="#0f172a", fg="yellow", wraplength=430, justify="left")
    question_label.grid(row=3, column=0, columnspan=2, sticky="w", padx=12, pady=8)

    answer_entry = dialog_entry(win, "Answer", 4)
    new_entry = dialog_entry(win, "New Password", 5, show="*")
    confirm_entry = dialog_entry(win, "Confirm New Password", 6, show="*")

    def load_question():
        username = user_entry.get().strip()
        c.execute("SELECT security_question, reset_attempts FROM app_users WHERE username=?", (username,))
        row = c.fetchone()

        if not row:
            messagebox.showerror("Error", "User not found", parent=win)
            return

        question, attempts = row
        if not question:
            messagebox.showinfo(
                "Forgot Password",
                "No security question was set for this user.\nAsk the Admin to reset your password.",
                parent=win
            )
            return

        if (attempts or 0) >= MAX_RESET_ATTEMPTS:
            messagebox.showerror("Locked", "Too many wrong answers.\nAsk the Admin to reset your password.", parent=win)
            return

        state["username"] = username
        question_label.config(text=f"Question: {question}")
        reset_btn.config(state="normal")
        answer_entry.focus_set()

    def reset():
        username = state["username"]
        if not username or user_entry.get().strip() != username:
            messagebox.showerror("Error", "Click 'Next' first to load the security question", parent=win)
            return

        c.execute("SELECT security_answer_hash, reset_attempts FROM app_users WHERE username=?", (username,))
        row = c.fetchone()
        answer_hash, attempts = row[0], (row[1] or 0)

        if attempts >= MAX_RESET_ATTEMPTS:
            messagebox.showerror("Locked", "Too many wrong answers.\nAsk the Admin to reset your password.", parent=win)
            win.destroy()
            return

        if not answer_hash or not verify_secret(normalize_answer(answer_entry.get()), answer_hash):
            attempts += 1
            c.execute("UPDATE app_users SET reset_attempts=? WHERE username=?", (attempts, username))
            conn.commit()
            left = MAX_RESET_ATTEMPTS - attempts
            if left <= 0:
                messagebox.showerror("Locked", "Too many wrong answers.\nAsk the Admin to reset your password.", parent=win)
                win.destroy()
            else:
                messagebox.showerror("Error", f"Wrong answer. Attempts left: {left}", parent=win)
            return

        new_pw = new_entry.get()
        if not validate_new_password(new_pw, confirm_entry.get(), win):
            return

        c.execute("UPDATE app_users SET password_hash=?, reset_attempts=0 WHERE username=?",
                  (hash_secret(new_pw), username))
        conn.commit()
        log_action("FORGOT_PASSWORD_RESET", username)
        messagebox.showinfo("Success", "Password reset successfully.\nYou can login now.", parent=win)
        win.destroy()

    tk.Button(win, text="Next", width=15, command=load_question).grid(row=2, column=0, columnspan=2, pady=6)
    reset_btn = tk.Button(win, text="Reset Password", width=18, state="disabled", command=reset)
    reset_btn.grid(row=7, column=0, columnspan=2, pady=16)
    user_entry.focus_set()

# ---------- Admin: manage users ----------
def load_users():
    if not is_admin():
        return

    users_table.delete(*users_table.get_children())

    c.execute("""
        SELECT username, role,
               CASE WHEN security_question IS NULL OR security_question = '' THEN 'No' ELSE 'Yes' END
        FROM app_users
        ORDER BY username
    """)

    for row in c.fetchall():
        users_table.insert("", "end", values=row)

def add_app_user():
    if not require_admin():
        return

    username = new_user_entry.get().strip()
    password = new_user_pass_entry.get()
    role = new_user_role_combo.get().strip()

    if not username:
        messagebox.showerror("Error", "Username is required")
        return

    if role not in VALID_ROLES:
        messagebox.showerror("Error", "Choose a role")
        return

    if len(password) < MIN_PASSWORD_LENGTH:
        messagebox.showerror("Error", f"Password must be at least {MIN_PASSWORD_LENGTH} characters")
        return

    try:
        c.execute("INSERT INTO app_users(username, password_hash, role) VALUES (?,?,?)",
                  (username, hash_secret(password), role))
        conn.commit()
    except sqlite3.IntegrityError:
        messagebox.showerror("Error", "Username already exists")
        return

    log_action("ADD_USER", f"{username} ({role})")
    new_user_entry.delete(0, tk.END)
    new_user_pass_entry.delete(0, tk.END)
    load_users()
    messagebox.showinfo("Success", "User added")

def admin_reset_password():
    if not require_admin():
        return

    selected = users_table.focus()
    if not selected:
        messagebox.showerror("Error", "Select a user first")
        return

    username = users_table.item(selected, "values")[0]
    new_password = reset_pass_entry.get()

    if len(new_password) < MIN_PASSWORD_LENGTH:
        messagebox.showerror("Error", f"Password must be at least {MIN_PASSWORD_LENGTH} characters")
        return

    c.execute("UPDATE app_users SET password_hash=?, reset_attempts=0 WHERE username=?",
              (hash_secret(new_password), username))
    conn.commit()
    log_action("ADMIN_RESET_PASSWORD", username)
    reset_pass_entry.delete(0, tk.END)
    messagebox.showinfo("Success", f"Password reset for {username}")

def delete_app_user():
    if not require_admin():
        return

    selected = users_table.focus()
    if not selected:
        messagebox.showerror("Error", "Select a user first")
        return

    username, role = users_table.item(selected, "values")[:2]

    if username == current_user:
        messagebox.showerror("Error", "You cannot delete your own account")
        return

    if role == "Admin":
        c.execute("SELECT COUNT(*) FROM app_users WHERE role='Admin'")
        if c.fetchone()[0] <= 1:
            messagebox.showerror("Error", "You cannot delete the last Admin")
            return

    if not messagebox.askyesno("Confirm", f"Delete user {username}?"):
        return

    c.execute("DELETE FROM app_users WHERE username=?", (username,))
    conn.commit()
    log_action("DELETE_USER", username)
    load_users()

# ================= HELPERS =================
def clear_product_inputs():
    name_entry.delete(0, tk.END)
    barcode_entry.delete(0, tk.END)
    cost_entry.delete(0, tk.END)
    price_entry.delete(0, tk.END)
    stock_entry.delete(0, tk.END)
    supplier_entry.delete(0, tk.END)
    expiry_entry.delete(0, tk.END)

def validate_product_inputs():
    name = name_entry.get().strip()
    barcode = barcode_entry.get().strip()
    supplier = supplier_entry.get().strip()
    expiry_date = expiry_entry.get().strip()

    if not name:
        messagebox.showerror("Error", "Product name is required")
        return None

    if not barcode:
        messagebox.showerror("Error", "Barcode is required")
        return None

    try:
        cost_price = float(cost_entry.get())
        price = float(price_entry.get())
        stock = int(stock_entry.get())
    except ValueError:
        messagebox.showerror("Error", "Cost, price and stock must be valid numbers")
        return None

    if cost_price < 0 or price < 0 or stock < 0:
        messagebox.showerror("Error", "Numbers cannot be negative")
        return None

    if expiry_date:
        try:
            datetime.strptime(expiry_date, "%Y-%m-%d")
        except ValueError:
            messagebox.showerror("Error", "Expiry date must be YYYY-MM-DD")
            return None

    return name, barcode, cost_price, price, stock, supplier, expiry_date

def get_discount():
    try:
        discount = float(discount_entry.get())
    except:
        discount = 0

    if discount < 0:
        discount = 0

    return discount

def get_selected_customer_id():
    value = customer_combo.get().strip()

    if not value or value == "No Customer":
        return None

    try:
        return int(value.split(" - ")[0])
    except:
        return None

def refresh_all():
    load_products()
    load_low_stock()
    load_expiry_alerts()
    load_invoices()
    load_customers()
    load_suppliers()
    load_logs()
    load_users()
    dashboard()
    forecast()
    stock_intelligence()

# ================= PRODUCTS =================
def load_products():
    products_table.delete(*products_table.get_children())

    c.execute("""
        SELECT name, barcode, cost_price, price, stock, supplier, expiry_date
        FROM products
        ORDER BY name
    """)
    rows = c.fetchall()

    for row in rows:
        stock = row[4]
        expiry = row[6]
        tag = "ok"

        if stock <= LOW_STOCK_LIMIT:
            tag = "low"

        if expiry:
            try:
                expiry_dt = datetime.strptime(expiry, "%Y-%m-%d")
                if expiry_dt.date() <= datetime.now().date() + timedelta(days=EXPIRY_ALERT_DAYS):
                    tag = "expire"
            except:
                pass

        products_table.insert("", "end", values=row, tags=(tag,))

def add_product():
    if not require_manager_or_admin():
        return

    product = validate_product_inputs()
    if not product:
        return

    try:
        c.execute("INSERT INTO products VALUES (?,?,?,?,?,?,?)", product)
        conn.commit()
        log_action("ADD_PRODUCT", f"Added product {product[0]} barcode {product[1]}")
        clear_product_inputs()
        refresh_all()
        messagebox.showinfo("Success", "Product added successfully")
    except sqlite3.IntegrityError:
        messagebox.showerror("Error", "Barcode already exists")

def update_product():
    if not require_manager_or_admin():
        return

    product = validate_product_inputs()
    if not product:
        return

    name, barcode, cost_price, price, stock, supplier, expiry_date = product

    c.execute("SELECT barcode FROM products WHERE barcode=?", (barcode,))
    exists = c.fetchone()

    if not exists:
        messagebox.showerror("Error", "Product not found")
        return

    c.execute("""
        UPDATE products
        SET name=?, cost_price=?, price=?, stock=?, supplier=?, expiry_date=?
        WHERE barcode=?
    """, (name, cost_price, price, stock, supplier, expiry_date, barcode))

    conn.commit()
    log_action("UPDATE_PRODUCT", f"Updated product {name} barcode {barcode}")
    clear_product_inputs()
    refresh_all()
    messagebox.showinfo("Success", "Product updated successfully")

def delete_product():
    if not require_admin():
        return

    barcode = barcode_entry.get().strip()

    if not barcode:
        messagebox.showerror("Error", "Enter barcode to delete product")
        return

    c.execute("SELECT COUNT(*) FROM sales WHERE barcode=?", (barcode,))
    sold_count = c.fetchone()[0]

    if sold_count > 0:
        messagebox.showerror("Error", "Cannot delete product because it has sales history")
        return

    confirm = messagebox.askyesno("Confirm", "Are you sure you want to delete this product?")
    if not confirm:
        return

    c.execute("DELETE FROM products WHERE barcode=?", (barcode,))
    conn.commit()

    if c.rowcount == 0:
        messagebox.showerror("Error", "Product not found")
    else:
        log_action("DELETE_PRODUCT", f"Deleted barcode {barcode}")
        clear_product_inputs()
        refresh_all()
        messagebox.showinfo("Success", "Product deleted successfully")

def search_product():
    keyword = search_entry.get().strip()

    products_table.delete(*products_table.get_children())

    c.execute("""
        SELECT name, barcode, cost_price, price, stock, supplier, expiry_date
        FROM products
    """)
    all_products = c.fetchall()

    # First: required Binary Search for exact barcode/product name
    rows = binary_search_products(all_products, keyword)

    # Second: friendly partial search if exact binary search finds nothing
    if not rows:
        low_keyword = keyword.lower()
        rows = [row for row in all_products if low_keyword in str(row[0]).lower()
                or low_keyword in str(row[1]).lower()
                or low_keyword in str(row[5]).lower()
                or low_keyword in str(row[3]).lower()]
        rows = sorted(rows, key=lambda r: r[0])

    for row in rows:
        tag = "low" if row[4] <= LOW_STOCK_LIMIT else "ok"
        products_table.insert("", "end", values=row, tags=(tag,))

def sort_products_by_expiry():
    products_table.delete(*products_table.get_children())
    c.execute("""
        SELECT name, barcode, cost_price, price, stock, supplier, expiry_date
        FROM products
    """)
    rows = merge_sort_by_expiry(c.fetchall())
    for row in rows:
        tag = "low" if row[4] <= LOW_STOCK_LIMIT else "ok"
        products_table.insert("", "end", values=row, tags=(tag,))

def select_product(event):
    selected = products_table.focus()
    if not selected:
        return

    values = products_table.item(selected, "values")
    clear_product_inputs()

    name_entry.insert(0, values[0])
    barcode_entry.insert(0, values[1])
    cost_entry.insert(0, values[2])
    price_entry.insert(0, values[3])
    stock_entry.insert(0, values[4])
    supplier_entry.insert(0, values[5])
    expiry_entry.insert(0, values[6] if values[6] else "")

def load_low_stock():
    low_stock_table.delete(*low_stock_table.get_children())

    c.execute("""
        SELECT name, barcode, stock
        FROM products
        WHERE stock <= ?
        ORDER BY stock ASC
    """, (LOW_STOCK_LIMIT,))

    for row in c.fetchall():
        low_stock_table.insert("", "end", values=row)

def load_expiry_alerts():
    expiry_table.delete(*expiry_table.get_children())

    limit_date = (datetime.now() + timedelta(days=EXPIRY_ALERT_DAYS)).strftime("%Y-%m-%d")

    c.execute("""
        SELECT name, barcode, expiry_date
        FROM products
        WHERE expiry_date IS NOT NULL
          AND expiry_date != ''
          AND expiry_date <= ?
    """, (limit_date,))

    # Required Min Heap: nearest expiry products are displayed first
    min_heap = []
    for row in c.fetchall():
        heapq.heappush(min_heap, (row[2], row))

    while min_heap:
        _, row = heapq.heappop(min_heap)
        expiry_table.insert("", "end", values=row)

# ================= CART =================
def add_cart(event=None):
    barcode = scan_entry.get().strip()

    if not barcode:
        messagebox.showerror("Error", "Enter barcode")
        return

    try:
        qty = int(qty_entry.get())
    except ValueError:
        messagebox.showerror("Error", "Quantity must be an integer")
        return

    if qty <= 0:
        messagebox.showerror("Error", "Quantity must be greater than zero")
        return

    c.execute("""
        SELECT name, barcode, cost_price, price, stock, expiry_date
        FROM products
        WHERE barcode=?
    """, (barcode,))
    row = c.fetchone()

    if not row:
        messagebox.showerror("Error", "Product not found")
        return

    name, barcode, cost_price, price, stock, expiry_date = row

    if expiry_date:
        try:
            if datetime.strptime(expiry_date, "%Y-%m-%d").date() < datetime.now().date():
                messagebox.showerror("Expired", "This product is expired")
                return
        except:
            pass

    old_qty = cart[barcode]["qty"] if barcode in cart else 0
    new_qty = old_qty + qty

    if new_qty > stock:
        messagebox.showwarning("Stock", "Not enough stock")
        return

    undo_stack.push(("ADD", barcode, old_qty))

    cart[barcode] = {
        "name": name,
        "cost_price": cost_price,
        "price": price,
        "qty": new_qty
    }

    scan_entry.delete(0, tk.END)
    qty_entry.delete(0, tk.END)
    qty_entry.insert(0, "1")
    update_cart()

def update_cart(event=None):
    cart_table.delete(*cart_table.get_children())

    total = 0

    for barcode, item in cart.items():
        subtotal = item["price"] * item["qty"]
        total += subtotal

        cart_table.insert(
            "",
            "end",
            values=(barcode, item["name"], item["qty"], f"{item['price']:.2f}", f"{subtotal:.2f}")
        )

    discount = get_discount()
    final_total = total - discount

    if final_total < 0:
        final_total = 0

    total_label.config(
        text=f"TOTAL: {total:.2f} | DISCOUNT: {discount:.2f} | FINAL: {final_total:.2f}"
    )

def remove_from_cart():
    selected = cart_table.focus()

    if not selected:
        messagebox.showerror("Error", "Select item from cart")
        return

    values = cart_table.item(selected, "values")
    barcode = values[0]

    if barcode in cart:
        undo_stack.push(("REMOVE", barcode, cart[barcode].copy()))
        del cart[barcode]

    update_cart()

def reset_cart():
    cart.clear()
    undo_stack.clear()
    discount_entry.delete(0, tk.END)
    discount_entry.insert(0, "0")
    paid_entry.delete(0, tk.END)
    paid_entry.insert(0, "0")
    update_cart()

def undo_last_cart_action():
    action = undo_stack.pop()
    if not action:
        messagebox.showinfo("Undo", "No action to undo")
        return

    if action[0] == "ADD":
        _, barcode, old_qty = action
        if old_qty == 0:
            if barcode in cart:
                del cart[barcode]
        else:
            cart[barcode]["qty"] = old_qty
    elif action[0] == "REMOVE":
        _, barcode, old_item = action
        cart[barcode] = old_item

    update_cart()

# ================= CHECKOUT =================
def checkout():
    global last_invoice_file

    if not cart:
        messagebox.showerror("Error", "Cart is empty")
        return

    payment_method = payment_combo.get().strip()
    customer_id = get_selected_customer_id()

    if not payment_method:
        messagebox.showerror("Error", "Choose payment method")
        return

    discount = get_discount()
    invoice_items = list(cart.items())
    invoice_no = datetime.now().strftime("%Y%m%d%H%M%S")
    subtotal = 0
    total_profit = 0

    for barcode, item in invoice_items:
        item_total = item["price"] * item["qty"]
        item_profit = (item["price"] - item["cost_price"]) * item["qty"]
        subtotal += item_total
        total_profit += item_profit

    if current_role == "Cashier":
        max_discount = subtotal * CASHIER_MAX_DISCOUNT_PERCENT / 100
        if discount > max_discount:
            messagebox.showerror(
                "Discount Blocked",
                f"Cashier cannot discount more than {CASHIER_MAX_DISCOUNT_PERCENT}%.\nMax discount: {max_discount:.2f}"
            )
            return

    final_total = subtotal - discount
    if final_total < 0:
        final_total = 0

    try:
        paid_amount = float(paid_entry.get())
    except:
        paid_amount = final_total

    if paid_amount < 0:
        paid_amount = 0

    debt_amount = 0

    if payment_method == "Debt":
        if customer_id is None:
            messagebox.showerror("Error", "Debt payment requires customer")
            return

        debt_amount = final_total - paid_amount
        if debt_amount < 0:
            debt_amount = 0

    total_profit_after_discount = total_profit - discount

    # The customer joins a cashier queue only after all checks passed.
    assigned_cashier_queue = assign_to_shortest_cashier_queue(invoice_no)
    try:
        cashier_queue_label.config(text="Cashier Queues: " + queue_status_text())
    except:
        pass

    try:
        for barcode, item in invoice_items:
            item_total = item["price"] * item["qty"]
            item_profit = (item["price"] - item["cost_price"]) * item["qty"]

            c.execute(
                "UPDATE products SET stock = stock - ? WHERE barcode=?",
                (item["qty"], barcode)
            )

            c.execute("""
                INSERT INTO sales(invoice_no, product, barcode, qty, price, cost_price, total, profit, date)
                VALUES (?,?,?,?,?,?,?,?,?)
            """, (
                invoice_no,
                item["name"],
                barcode,
                item["qty"],
                item["price"],
                item["cost_price"],
                item_total,
                item_profit,
                datetime.now().strftime("%Y-%m-%d")
            ))

        if debt_amount > 0 and customer_id:
            c.execute("UPDATE customers SET debt = debt + ? WHERE id=?", (debt_amount, customer_id))

        invoice_file = generate_invoice(
            invoice_no,
            invoice_items,
            subtotal,
            discount,
            final_total,
            total_profit_after_discount,
            payment_method,
            paid_amount,
            debt_amount,
            customer_id
        )

        c.execute("""
            INSERT INTO invoices(
                invoice_no, subtotal, discount, final_total, profit,
                payment_method, cashier, customer_id, paid_amount, debt_amount,
                date, file_path
            )
            VALUES (?,?,?,?,?,?,?,?,?,?,?,?)
        """, (
            invoice_no,
            subtotal,
            discount,
            final_total,
            total_profit_after_discount,
            payment_method,
            current_user,
            customer_id,
            paid_amount,
            debt_amount,
            datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            invoice_file
        ))

        conn.commit()
    except Exception as e:
        conn.rollback()
        cashier_queues[assigned_cashier_queue].dequeue()
        try:
            cashier_queue_label.config(text="Cashier Queues: " + queue_status_text())
        except:
            pass
        messagebox.showerror("Error", f"Checkout failed, nothing was saved.\n{e}")
        return
    billing_error_stack.push((invoice_no, final_total, datetime.now().strftime("%Y-%m-%d %H:%M:%S")))
    log_action("CHECKOUT", f"Invoice {invoice_no} total {final_total:.2f} payment {payment_method}; queue {assigned_cashier_queue}")
    cashier_queues[assigned_cashier_queue].dequeue()

    cart.clear()
    update_cart()
    refresh_all()

    try:
        cashier_queue_label.config(text="Cashier Queues: " + queue_status_text())
    except:
        pass
    messagebox.showinfo("Success", f"Checkout completed\nInvoice: {invoice_no}\nQueue: {assigned_cashier_queue}")

# ================= INVOICE PDF =================
def generate_invoice(invoice_no, invoice_items, subtotal, discount, final_total, profit, payment_method, paid_amount, debt_amount, customer_id):
    global last_invoice_file

    os.makedirs(INVOICES_FOLDER, exist_ok=True)
    filename = os.path.join(INVOICES_FOLDER, f"invoice_{invoice_no}.pdf")
    last_invoice_file = filename

    customer_name = "No Customer"

    if customer_id:
        c.execute("SELECT name, phone FROM customers WHERE id=?", (customer_id,))
        customer = c.fetchone()
        if customer:
            customer_name = f"{customer[0]} - {customer[1]}"

    pdf = canvas.Canvas(filename)
    pdf.setTitle("Supermarket Invoice")

    y = 780

    pdf.drawString(230, 820, "SUPER MARKET")
    pdf.drawString(50, 800, f"Date: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}")
    pdf.drawString(50, 785, f"Invoice No: {invoice_no}")
    pdf.drawString(50, 770, f"Cashier: {current_user}")
    pdf.drawString(250, 770, f"Payment: {payment_method}")
    pdf.drawString(50, 755, f"Customer: {customer_name}")
    pdf.drawString(420, 785, "Tax No: 000000000")
    pdf.drawString(420, 770, f"QR: INV-{invoice_no}")

    pdf.drawString(50, 725, "Product")
    pdf.drawString(250, 725, "Qty")
    pdf.drawString(320, 725, "Price")
    pdf.drawString(420, 725, "Subtotal")

    y = 705

    for barcode, item in invoice_items:
        item_total = item["price"] * item["qty"]

        pdf.drawString(50, y, str(item["name"])[:28])
        pdf.drawString(250, y, str(item["qty"]))
        pdf.drawString(320, y, f"{item['price']:.2f}")
        pdf.drawString(420, y, f"{item_total:.2f}")

        y -= 20

        if y < 120:
            pdf.showPage()
            y = 780

    pdf.drawString(50, y - 20, "-" * 70)
    pdf.drawString(50, y - 40, f"SUBTOTAL: {subtotal:.2f}")
    pdf.drawString(50, y - 60, f"DISCOUNT: {discount:.2f}")
    pdf.drawString(50, y - 80, f"FINAL TOTAL: {final_total:.2f}")
    pdf.drawString(50, y - 100, f"PAID: {paid_amount:.2f}")
    pdf.drawString(50, y - 120, f"DEBT: {debt_amount:.2f}")

    if is_manager_or_admin():
        pdf.drawString(50, y - 140, f"PROFIT: {profit:.2f}")

    pdf.save()
    return filename

# ================= PRINT =================
def print_invoice():
    if not last_invoice_file:
        messagebox.showerror("Error", "No invoice to print")
        return

    if not os.path.exists(last_invoice_file):
        messagebox.showerror("Error", "Invoice file not found")
        return

    try:
        system = platform.system()

        if system == "Windows":
            os.startfile(last_invoice_file, "print")
        else:
            subprocess.run(["lp", last_invoice_file])

        log_action("PRINT_INVOICE", last_invoice_file)
        messagebox.showinfo("Print", "Invoice sent to printer")

    except Exception as e:
        messagebox.showerror("Print Error", str(e))

def print_selected_invoice():
    global last_invoice_file

    selected = invoices_table.focus()
    if not selected:
        messagebox.showerror("Error", "Select invoice first")
        return

    values = invoices_table.item(selected, "values")
    invoice_file = values[8]

    if not invoice_file or not os.path.exists(invoice_file):
        messagebox.showerror("Error", "Invoice PDF not found")
        return

    last_invoice_file = invoice_file
    print_invoice()

# ================= INVOICES =================
def load_invoices():
    invoices_table.delete(*invoices_table.get_children())

    c.execute("""
        SELECT invoice_no, subtotal, discount, final_total, payment_method,
               cashier, paid_amount, debt_amount, file_path, date
        FROM invoices
        ORDER BY date DESC
        LIMIT 200
    """)

    for row in c.fetchall():
        invoices_table.insert("", "end", values=row)

def show_invoice_details():
    selected = invoices_table.focus()
    if not selected:
        messagebox.showerror("Error", "Select invoice first")
        return

    values = invoices_table.item(selected, "values")
    invoice_no = values[0]

    details_window = tk.Toplevel()
    details_window.title(f"Invoice {invoice_no}")
    details_window.geometry("800x420")

    table = ttk.Treeview(
        details_window,
        columns=("Product", "Barcode", "Qty", "Price", "Total", "Profit"),
        show="headings"
    )

    for col in ("Product", "Barcode", "Qty", "Price", "Total", "Profit"):
        table.heading(col, text=col)
        table.column(col, width=120)

    table.pack(fill="both", expand=True)

    c.execute("""
        SELECT product, barcode, qty, price, total, profit
        FROM sales
        WHERE invoice_no=?
    """, (invoice_no,))

    for row in c.fetchall():
        if not is_manager_or_admin():
            row = row[:5] + ("Hidden",)
        table.insert("", "end", values=row)

# ================= RETURNS =================
def return_product():
    invoice_no = return_invoice_entry.get().strip()
    barcode = return_barcode_entry.get().strip()

    try:
        qty = int(return_qty_entry.get())
    except ValueError:
        messagebox.showerror("Error", "Return quantity must be a number")
        return

    if not invoice_no or not barcode or qty <= 0:
        messagebox.showerror("Error", "Enter valid invoice, barcode and quantity")
        return

    c.execute("""
        SELECT product, qty, price
        FROM sales
        WHERE invoice_no=? AND barcode=?
    """, (invoice_no, barcode))

    sale = c.fetchone()

    if not sale:
        messagebox.showerror("Error", "Sale item not found")
        return

    product, sold_qty, price = sale

    c.execute("""
        SELECT SUM(qty)
        FROM returns
        WHERE invoice_no=? AND barcode=?
    """, (invoice_no, barcode))

    already_returned = c.fetchone()[0] or 0

    if qty + already_returned > sold_qty:
        messagebox.showerror("Error", "Return quantity is more than sold quantity")
        return

    amount = qty * price

    c.execute("UPDATE products SET stock = stock + ? WHERE barcode=?", (qty, barcode))

    c.execute("""
        INSERT INTO returns(invoice_no, product, barcode, qty, amount, date)
        VALUES (?,?,?,?,?,?)
    """, (
        invoice_no,
        product,
        barcode,
        qty,
        amount,
        datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    ))

    c.execute("""
        UPDATE invoices
        SET final_total = final_total - ?
        WHERE invoice_no=?
    """, (amount, invoice_no))

    conn.commit()
    log_action("RETURN_PRODUCT", f"Invoice {invoice_no}, barcode {barcode}, qty {qty}")

    return_invoice_entry.delete(0, tk.END)
    return_barcode_entry.delete(0, tk.END)
    return_qty_entry.delete(0, tk.END)

    refresh_all()
    messagebox.showinfo("Success", "Return completed")

# ================= CUSTOMERS =================
def load_customers():
    customers_table.delete(*customers_table.get_children())

    c.execute("SELECT id, name, phone, debt FROM customers ORDER BY name")
    rows = c.fetchall()

    customer_values = ["No Customer"]

    for row in rows:
        customers_table.insert("", "end", values=row)
        customer_values.append(f"{row[0]} - {row[1]} - {row[2]}")

    try:
        customer_combo["values"] = customer_values
        if not customer_combo.get():
            customer_combo.set("No Customer")
    except:
        pass

def add_customer():
    name = customer_name_entry.get().strip()
    phone = customer_phone_entry.get().strip()

    if not name:
        messagebox.showerror("Error", "Customer name is required")
        return

    c.execute("INSERT INTO customers(name, phone, debt) VALUES (?,?,0)", (name, phone))
    conn.commit()
    log_action("ADD_CUSTOMER", name)

    customer_name_entry.delete(0, tk.END)
    customer_phone_entry.delete(0, tk.END)
    load_customers()

def pay_customer_debt():
    selected = customers_table.focus()
    if not selected:
        messagebox.showerror("Error", "Select customer")
        return

    values = customers_table.item(selected, "values")
    customer_id = values[0]

    try:
        amount = float(customer_pay_entry.get())
    except:
        messagebox.showerror("Error", "Enter valid amount")
        return

    if amount <= 0:
        messagebox.showerror("Error", "Amount must be positive")
        return

    c.execute("UPDATE customers SET debt = debt - ? WHERE id=?", (amount, customer_id))
    c.execute("UPDATE customers SET debt = 0 WHERE debt < 0")
    conn.commit()
    log_action("CUSTOMER_DEBT_PAYMENT", f"Customer {customer_id}, amount {amount}")

    customer_pay_entry.delete(0, tk.END)
    load_customers()
    dashboard()

# ================= SUPPLIERS & PURCHASES =================
def load_suppliers():
    suppliers_table.delete(*suppliers_table.get_children())

    c.execute("SELECT id, name, phone, address FROM suppliers ORDER BY name")
    rows = c.fetchall()

    supplier_values = []

    for row in rows:
        suppliers_table.insert("", "end", values=row)
        supplier_values.append(row[1])

    try:
        purchase_supplier_combo["values"] = supplier_values
    except:
        pass

def add_supplier():
    if not require_manager_or_admin():
        return

    name = supplier_name_entry.get().strip()
    phone = supplier_phone_entry.get().strip()
    address = supplier_address_entry.get().strip()

    if not name:
        messagebox.showerror("Error", "Supplier name is required")
        return

    c.execute("INSERT INTO suppliers(name, phone, address) VALUES (?,?,?)", (name, phone, address))
    conn.commit()
    log_action("ADD_SUPPLIER", name)

    supplier_name_entry.delete(0, tk.END)
    supplier_phone_entry.delete(0, tk.END)
    supplier_address_entry.delete(0, tk.END)
    load_suppliers()

def add_purchase():
    if not require_manager_or_admin():
        return

    supplier_name = purchase_supplier_combo.get().strip()
    barcode = purchase_barcode_entry.get().strip()

    try:
        qty = int(purchase_qty_entry.get())
        cost_price = float(purchase_cost_entry.get())
    except:
        messagebox.showerror("Error", "Qty and cost must be valid")
        return

    if not supplier_name or not barcode or qty <= 0 or cost_price < 0:
        messagebox.showerror("Error", "Enter valid purchase data")
        return

    c.execute("SELECT name FROM products WHERE barcode=?", (barcode,))
    product = c.fetchone()

    if not product:
        messagebox.showerror("Error", "Product not found")
        return

    product_name = product[0]
    total = qty * cost_price

    c.execute("UPDATE products SET stock = stock + ?, cost_price=? WHERE barcode=?", (qty, cost_price, barcode))

    c.execute("""
        INSERT INTO purchases(supplier_name, product, barcode, qty, cost_price, total, date)
        VALUES (?,?,?,?,?,?,?)
    """, (
        supplier_name,
        product_name,
        barcode,
        qty,
        cost_price,
        total,
        datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    ))

    conn.commit()
    log_action("ADD_PURCHASE", f"{product_name}, qty {qty}, supplier {supplier_name}")

    purchase_barcode_entry.delete(0, tk.END)
    purchase_qty_entry.delete(0, tk.END)
    purchase_cost_entry.delete(0, tk.END)

    refresh_all()
    messagebox.showinfo("Success", "Purchase added and stock updated")

# ================= DASHBOARD =================
def get_date_range():
    start = report_start_entry.get().strip()
    end = report_end_entry.get().strip()

    if not start:
        start = datetime.now().strftime("%Y-%m-%d")

    if not end:
        end = datetime.now().strftime("%Y-%m-%d")

    try:
        datetime.strptime(start, "%Y-%m-%d")
        datetime.strptime(end, "%Y-%m-%d")
    except:
        messagebox.showerror("Error", "Dates must be YYYY-MM-DD")
        return None, None

    return start, end

def dashboard():
    today_date = datetime.now().strftime("%Y-%m-%d")

    c.execute("SELECT SUM(final_total) FROM invoices WHERE date LIKE ?", (f"{today_date}%",))
    today_sales = c.fetchone()[0] or 0

    c.execute("SELECT SUM(final_total) FROM invoices")
    total_sales = c.fetchone()[0] or 0

    c.execute("SELECT SUM(profit) FROM invoices WHERE date LIKE ?", (f"{today_date}%",))
    today_profit = c.fetchone()[0] or 0

    c.execute("SELECT SUM(profit) FROM invoices")
    total_profit = c.fetchone()[0] or 0

    c.execute("SELECT SUM(debt) FROM customers")
    total_debts = c.fetchone()[0] or 0

    if is_manager_or_admin():
        dash_label.config(
            text=f"Today Sales: {today_sales:.2f} | Total Sales: {total_sales:.2f}\n"
                 f"Today Profit: {today_profit:.2f} | Total Profit: {total_profit:.2f}\n"
                 f"Customer Debts: {total_debts:.2f}"
        )
    else:
        dash_label.config(
            text=f"Today Sales: {today_sales:.2f} | Total Sales: {total_sales:.2f}"
        )

def forecast():
    c.execute("""
        SELECT substr(date, 1, 10), SUM(final_total)
        FROM invoices
        GROUP BY substr(date, 1, 10)
        ORDER BY substr(date, 1, 10)
    """)

    data = c.fetchall()

    if len(data) < 2:
        forecast_label.config(text="Sales Estimate: Not enough data")
        return

    values = [row[1] for row in data]
    avg = sum(values[-3:]) / min(3, len(values))

    forecast_label.config(
        text=f"Sales Estimate\nTomorrow: {avg:.2f}\nWeek: {avg * 7:.2f}\nMonth: {avg * 30:.2f}"
    )

def stock_intelligence():
    c.execute("""
        SELECT product, SUM(qty)
        FROM sales
        GROUP BY product
    """)

    # Required Max Heap: highest selling products appear first
    max_heap = []
    for product, qty in c.fetchall():
        heapq.heappush(max_heap, (-qty, product))

    top = []
    for _ in range(min(5, len(max_heap))):
        qty_neg, product = heapq.heappop(max_heap)
        top.append((product, -qty_neg))

    if not top:
        intel_label.config(text="Top Selling: No sales yet")
        return

    msg = "Top Selling Using Max Heap:\n" + "\n".join([f"{product} ({qty})" for product, qty in top])
    intel_label.config(text=msg)

# ================= CHARTS =================
def show_sales_chart():
    start, end = get_date_range()
    if not start:
        return

    c.execute("""
        SELECT substr(date, 1, 10), SUM(final_total)
        FROM invoices
        WHERE substr(date, 1, 10) BETWEEN ? AND ?
        GROUP BY substr(date, 1, 10)
        ORDER BY substr(date, 1, 10)
    """, (start, end))

    data = c.fetchall()

    if not data:
        messagebox.showinfo("Chart", "No sales data")
        return

    dates = [row[0] for row in data]
    values = [row[1] for row in data]

    plt.figure(figsize=(8, 5))
    plt.plot(dates, values, marker="o")
    plt.title(f"Sales Chart from {start} to {end}")
    plt.xlabel("Date")
    plt.ylabel("Sales")
    plt.xticks(rotation=45)
    plt.tight_layout()
    plt.show()

def show_profit_chart():
    if not require_manager_or_admin():
        return

    start, end = get_date_range()
    if not start:
        return

    c.execute("""
        SELECT substr(date, 1, 10), SUM(profit)
        FROM invoices
        WHERE substr(date, 1, 10) BETWEEN ? AND ?
        GROUP BY substr(date, 1, 10)
        ORDER BY substr(date, 1, 10)
    """, (start, end))

    data = c.fetchall()

    if not data:
        messagebox.showinfo("Chart", "No profit data")
        return

    dates = [row[0] for row in data]
    values = [row[1] for row in data]

    plt.figure(figsize=(8, 5))
    plt.plot(dates, values, marker="o")
    plt.title(f"Profit Chart from {start} to {end}")
    plt.xlabel("Date")
    plt.ylabel("Profit")
    plt.xticks(rotation=45)
    plt.tight_layout()
    plt.show()

def show_product_sales_report():
    start, end = get_date_range()
    if not start:
        return

    c.execute("""
        SELECT product, SUM(total)
        FROM sales
        WHERE date BETWEEN ? AND ?
        GROUP BY product
        ORDER BY SUM(total) DESC
    """, (start, end))

    data = c.fetchall()

    if not data:
        messagebox.showinfo("Chart", "No product sales data")
        return

    products = [row[0] for row in data]
    values = [row[1] for row in data]

    plt.figure(figsize=(10, 6))
    plt.bar(products, values)
    plt.title(f"Product Sales from {start} to {end}")
    plt.xlabel("Products")
    plt.ylabel("Sales")
    plt.xticks(rotation=45)
    plt.tight_layout()
    plt.show()

def show_monthly_yearly_report():
    if not require_manager_or_admin():
        return

    c.execute("""
        SELECT substr(date, 1, 7), SUM(final_total), SUM(profit)
        FROM invoices
        GROUP BY substr(date, 1, 7)
        ORDER BY substr(date, 1, 7)
    """)

    data = c.fetchall()

    if not data:
        messagebox.showinfo("Report", "No data")
        return

    months = [row[0] for row in data]
    sales = [row[1] for row in data]
    profits = [row[2] for row in data]

    plt.figure(figsize=(10, 6))
    plt.plot(months, sales, marker="o", label="Sales")
    plt.plot(months, profits, marker="o", label="Profit")
    plt.title("Monthly Sales and Profit")
    plt.xlabel("Month")
    plt.ylabel("Amount")
    plt.xticks(rotation=45)
    plt.legend()
    plt.tight_layout()
    plt.show()

# ================= EXPORT & BACKUP =================
def export_excel():
    if not require_manager_or_admin():
        return

    folder = filedialog.askdirectory()
    if not folder:
        return

    files = {
        "products.csv": "SELECT * FROM products",
        "sales.csv": "SELECT * FROM sales",
        "invoices.csv": "SELECT * FROM invoices",
        "returns.csv": "SELECT * FROM returns",
        "customers.csv": "SELECT * FROM customers",
        "suppliers.csv": "SELECT * FROM suppliers",
        "purchases.csv": "SELECT * FROM purchases",
        "user_logs.csv": "SELECT * FROM user_logs"
    }

    for filename, query in files.items():
        path = os.path.join(folder, filename)
        c.execute(query)
        rows = c.fetchall()
        headers = [description[0] for description in c.description]

        with open(path, "w", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(headers)
            writer.writerows(rows)

    log_action("EXPORT_CSV", folder)
    messagebox.showinfo("Export", "Data exported successfully as CSV files")

def backup_database():
    if not require_manager_or_admin():
        return

    folder = filedialog.askdirectory()
    if not folder:
        return

    backup_name = f"backup_supermarket_{datetime.now().strftime('%Y%m%d_%H%M%S')}.db"
    backup_path = os.path.join(folder, backup_name)

    shutil.copy(DB_NAME, backup_path)
    log_action("BACKUP_DB", backup_path)

    messagebox.showinfo("Backup", f"Backup created:\n{backup_path}")

# ================= LOGS =================
def load_logs():
    try:
        logs_table.delete(*logs_table.get_children())
    except:
        return

    if not is_admin():
        return

    c.execute("""
        SELECT username, role, action, details, date
        FROM user_logs
        ORDER BY date DESC
        LIMIT 300
    """)

    for row in c.fetchall():
        logs_table.insert("", "end", values=row)

# ================= UI =================
def open_main(needs_security_setup=False):
    global products_table, low_stock_table, expiry_table, invoices_table, logs_table
    global name_entry, barcode_entry, cost_entry, price_entry, stock_entry, supplier_entry, expiry_entry
    global search_entry, scan_entry, qty_entry, discount_entry, paid_entry
    global cart_table, total_label, dash_label, forecast_label, intel_label, cashier_queue_label
    global return_invoice_entry, return_barcode_entry, return_qty_entry
    global customer_combo, payment_combo
    global customers_table, customer_name_entry, customer_phone_entry, customer_pay_entry
    global suppliers_table, supplier_name_entry, supplier_phone_entry, supplier_address_entry
    global purchase_supplier_combo, purchase_barcode_entry, purchase_qty_entry, purchase_cost_entry
    global report_start_entry, report_end_entry
    global users_table, new_user_entry, new_user_pass_entry, new_user_role_combo, reset_pass_entry

    root = tk.Tk()
    root.title("SUPER MARKET")
    root.geometry("1550x880")
    root.configure(bg="#0f172a")

    style = ttk.Style()
    style.theme_use("clam")

    title = tk.Label(
        root,
        text="SUPER MARKET",
        bg="#0f172a",
        fg="white",
        font=("Arial", 20, "bold")
    )
    title.pack(pady=(8, 0))

    tk.Label(
        root,
        text=f"User: {current_user} | Role: {current_role}",
        bg="#0f172a",
        fg="gray",
        font=("Arial", 10)
    ).pack(pady=(0, 6))

    tk.Button(
        root,
        text="Account / Change Password",
        command=lambda: account_settings_dialog(root)
    ).pack(pady=(0, 4))

    notebook = ttk.Notebook(root)
    notebook.pack(fill="both", expand=True, padx=10, pady=10)

    main_tab = tk.Frame(notebook, bg="#0f172a")
    invoices_tab = tk.Frame(notebook, bg="#0f172a")
    customers_tab = tk.Frame(notebook, bg="#0f172a")
    suppliers_tab = tk.Frame(notebook, bg="#0f172a")
    reports_tab = tk.Frame(notebook, bg="#0f172a")
    alerts_tab = tk.Frame(notebook, bg="#0f172a")
    logs_tab = tk.Frame(notebook, bg="#0f172a")
    users_tab = tk.Frame(notebook, bg="#0f172a")

    notebook.add(main_tab, text="Sales")
    notebook.add(invoices_tab, text="Invoices / Returns")
    notebook.add(customers_tab, text="Customers / Debts")
    notebook.add(suppliers_tab, text="Suppliers / Purchases")
    notebook.add(reports_tab, text="Reports")
    notebook.add(alerts_tab, text="Alerts")

    if is_admin():
        notebook.add(users_tab, text="Users")
        notebook.add(logs_tab, text="User Logs")

    # ================= SALES TAB =================
    main_frame = tk.Frame(main_tab, bg="#0f172a")
    main_frame.pack(fill="both", expand=True, padx=10, pady=10)

    left_frame = tk.Frame(main_frame, bg="#0f172a")
    left_frame.pack(side="left", fill="both", expand=True, padx=10)

    right_frame = tk.Frame(main_frame, bg="#0f172a")
    right_frame.pack(side="right", fill="both", expand=True, padx=10)

    products_table = ttk.Treeview(
        left_frame,
        columns=("Name", "Barcode", "Cost", "Price", "Stock", "Supplier", "Expiry"),
        show="headings",
        height=15
    )

    for col in ("Name", "Barcode", "Cost", "Price", "Stock", "Supplier", "Expiry"):
        products_table.heading(col, text=col)
        products_table.column(col, width=100)

    products_table.tag_configure("low", background="#ff9999")
    products_table.tag_configure("expire", background="#ffd966")
    products_table.tag_configure("ok", background="white")
    products_table.pack(fill="both", expand=True)
    products_table.bind("<<TreeviewSelect>>", select_product)

    search_frame = tk.Frame(left_frame, bg="#0f172a")
    search_frame.pack(fill="x", pady=8)

    tk.Label(search_frame, text="Search", bg="#0f172a", fg="white").pack(side="left")
    search_entry = tk.Entry(search_frame, width=30)
    search_entry.pack(side="left", padx=5)

    tk.Button(search_frame, text="Search", command=search_product).pack(side="left", padx=5)
    tk.Button(search_frame, text="Show All", command=load_products).pack(side="left", padx=5)
    tk.Button(search_frame, text="Sort by Expiry", command=sort_products_by_expiry).pack(side="left", padx=5)

    product_frame = tk.LabelFrame(left_frame, text="Product Management", bg="#0f172a", fg="white", padx=10, pady=10)
    product_frame.pack(fill="x", pady=8)

    labels = ["Product Name", "Barcode", "Cost Price", "Selling Price", "Stock", "Supplier", "Expiry YYYY-MM-DD"]
    entries = []

    for i, label in enumerate(labels):
        tk.Label(product_frame, text=label, bg="#0f172a", fg="white").grid(row=i, column=0, sticky="w")
        ent = tk.Entry(product_frame, width=30)
        ent.grid(row=i, column=1, padx=5, pady=2)
        entries.append(ent)

    name_entry, barcode_entry, cost_entry, price_entry, stock_entry, supplier_entry, expiry_entry = entries

    buttons_frame = tk.Frame(product_frame, bg="#0f172a")
    buttons_frame.grid(row=7, column=0, columnspan=2, pady=8)

    add_btn = tk.Button(buttons_frame, text="Add", width=10, command=add_product)
    update_btn = tk.Button(buttons_frame, text="Update", width=10, command=update_product)
    delete_btn = tk.Button(buttons_frame, text="Delete", width=10, command=delete_product)

    add_btn.pack(side="left", padx=3)
    update_btn.pack(side="left", padx=3)
    delete_btn.pack(side="left", padx=3)
    tk.Button(buttons_frame, text="Clear", width=10, command=clear_product_inputs).pack(side="left", padx=3)

    if current_role == "Cashier":
        add_btn.config(state="disabled")
        update_btn.config(state="disabled")
        delete_btn.config(state="disabled")
    elif current_role == "Manager":
        delete_btn.config(state="disabled")

    cart_frame = tk.LabelFrame(right_frame, text="Cart", bg="#0f172a", fg="white", padx=10, pady=10)
    cart_frame.pack(fill="x")

    tk.Label(cart_frame, text="Barcode", bg="#0f172a", fg="white").grid(row=0, column=0, sticky="w")
    scan_entry = tk.Entry(cart_frame, width=30)
    scan_entry.grid(row=0, column=1, padx=5, pady=3)
    scan_entry.bind("<Return>", add_cart)

    tk.Label(cart_frame, text="Quantity", bg="#0f172a", fg="white").grid(row=1, column=0, sticky="w")
    qty_entry = tk.Entry(cart_frame, width=30)
    qty_entry.grid(row=1, column=1, padx=5, pady=3)
    qty_entry.insert(0, "1")

    tk.Label(cart_frame, text="Discount", bg="#0f172a", fg="white").grid(row=2, column=0, sticky="w")
    discount_entry = tk.Entry(cart_frame, width=30)
    discount_entry.grid(row=2, column=1, padx=5, pady=3)
    discount_entry.insert(0, "0")
    discount_entry.bind("<KeyRelease>", update_cart)

    tk.Label(cart_frame, text="Payment", bg="#0f172a", fg="white").grid(row=3, column=0, sticky="w")
    payment_combo = ttk.Combobox(cart_frame, values=["Cash", "Visa", "Vodafone Cash", "Debt"], width=27, state="readonly")
    payment_combo.grid(row=3, column=1, padx=5, pady=3)
    payment_combo.set("Cash")

    tk.Label(cart_frame, text="Paid Amount", bg="#0f172a", fg="white").grid(row=4, column=0, sticky="w")
    paid_entry = tk.Entry(cart_frame, width=30)
    paid_entry.grid(row=4, column=1, padx=5, pady=3)
    paid_entry.insert(0, "0")

    tk.Label(cart_frame, text="Customer", bg="#0f172a", fg="white").grid(row=5, column=0, sticky="w")
    customer_combo = ttk.Combobox(cart_frame, width=27, state="readonly")
    customer_combo.grid(row=5, column=1, padx=5, pady=3)
    customer_combo.set("No Customer")

    tk.Button(cart_frame, text="Add To Cart", command=add_cart).grid(row=6, column=0, pady=8)
    tk.Button(cart_frame, text="Remove Item", command=remove_from_cart).grid(row=6, column=1, pady=8)
    tk.Button(cart_frame, text="Undo Last", command=undo_last_cart_action).grid(row=7, column=0, pady=8)

    cart_table = ttk.Treeview(
        right_frame,
        columns=("Barcode", "Product", "Qty", "Price", "Subtotal"),
        show="headings",
        height=9
    )

    for col in ("Barcode", "Product", "Qty", "Price", "Subtotal"):
        cart_table.heading(col, text=col)
        cart_table.column(col, width=100)

    cart_table.pack(fill="both", expand=True, pady=8)

    total_label = tk.Label(
        right_frame,
        text="TOTAL: 0.00 | DISCOUNT: 0.00 | FINAL: 0.00",
        bg="#0f172a",
        fg="white",
        font=("Arial", 14, "bold")
    )
    total_label.pack(pady=5)

    cashier_queue_label = tk.Label(
        right_frame,
        text="Cashier Queues: " + queue_status_text(),
        bg="#0f172a",
        fg="orange",
        font=("Arial", 11, "bold")
    )
    cashier_queue_label.pack(pady=3)

    cart_buttons = tk.Frame(right_frame, bg="#0f172a")
    cart_buttons.pack(pady=5)

    tk.Button(cart_buttons, text="Checkout", width=15, command=checkout).pack(side="left", padx=5)
    tk.Button(cart_buttons, text="Print Invoice", width=15, command=print_invoice).pack(side="left", padx=5)
    tk.Button(cart_buttons, text="Reset Cart", width=15, command=reset_cart).pack(side="left", padx=5)

    # ================= INVOICES TAB =================
    invoices_table = ttk.Treeview(
        invoices_tab,
        columns=("Invoice", "Subtotal", "Discount", "Final", "Payment", "Cashier", "Paid", "Debt", "File", "Date"),
        show="headings",
        height=17
    )

    for col in ("Invoice", "Subtotal", "Discount", "Final", "Payment", "Cashier", "Paid", "Debt", "File", "Date"):
        invoices_table.heading(col, text=col)
        invoices_table.column(col, width=130)

    invoices_table.pack(fill="both", expand=True, padx=10, pady=10)

    invoice_buttons = tk.Frame(invoices_tab, bg="#0f172a")
    invoice_buttons.pack(pady=5)

    tk.Button(invoice_buttons, text="Refresh", width=18, command=load_invoices).pack(side="left", padx=5)
    tk.Button(invoice_buttons, text="Invoice Details", width=18, command=show_invoice_details).pack(side="left", padx=5)
    tk.Button(invoice_buttons, text="Print Selected", width=18, command=print_selected_invoice).pack(side="left", padx=5)

    returns_frame = tk.LabelFrame(invoices_tab, text="Return Product", bg="#0f172a", fg="white", padx=10, pady=10)
    returns_frame.pack(fill="x", padx=10, pady=10)

    tk.Label(returns_frame, text="Invoice No", bg="#0f172a", fg="white").grid(row=0, column=0)
    return_invoice_entry = tk.Entry(returns_frame, width=25)
    return_invoice_entry.grid(row=0, column=1, padx=5)

    tk.Label(returns_frame, text="Barcode", bg="#0f172a", fg="white").grid(row=0, column=2)
    return_barcode_entry = tk.Entry(returns_frame, width=25)
    return_barcode_entry.grid(row=0, column=3, padx=5)

    tk.Label(returns_frame, text="Qty", bg="#0f172a", fg="white").grid(row=0, column=4)
    return_qty_entry = tk.Entry(returns_frame, width=10)
    return_qty_entry.grid(row=0, column=5, padx=5)

    tk.Button(returns_frame, text="Return", width=15, command=return_product).grid(row=0, column=6, padx=10)

    # ================= CUSTOMERS TAB =================
    customers_table = ttk.Treeview(customers_tab, columns=("ID", "Name", "Phone", "Debt"), show="headings", height=16)

    for col in ("ID", "Name", "Phone", "Debt"):
        customers_table.heading(col, text=col)
        customers_table.column(col, width=160)

    customers_table.pack(fill="both", expand=True, padx=10, pady=10)

    customer_frame = tk.LabelFrame(customers_tab, text="Customer", bg="#0f172a", fg="white", padx=10, pady=10)
    customer_frame.pack(fill="x", padx=10, pady=10)

    tk.Label(customer_frame, text="Name", bg="#0f172a", fg="white").grid(row=0, column=0)
    customer_name_entry = tk.Entry(customer_frame, width=25)
    customer_name_entry.grid(row=0, column=1, padx=5)

    tk.Label(customer_frame, text="Phone", bg="#0f172a", fg="white").grid(row=0, column=2)
    customer_phone_entry = tk.Entry(customer_frame, width=25)
    customer_phone_entry.grid(row=0, column=3, padx=5)

    tk.Button(customer_frame, text="Add Customer", width=15, command=add_customer).grid(row=0, column=4, padx=5)

    tk.Label(customer_frame, text="Pay Debt", bg="#0f172a", fg="white").grid(row=1, column=0, pady=8)
    customer_pay_entry = tk.Entry(customer_frame, width=25)
    customer_pay_entry.grid(row=1, column=1, padx=5)

    tk.Button(customer_frame, text="Pay", width=15, command=pay_customer_debt).grid(row=1, column=2, padx=5)

    # ================= SUPPLIERS TAB =================
    suppliers_table = ttk.Treeview(suppliers_tab, columns=("ID", "Name", "Phone", "Address"), show="headings", height=10)

    for col in ("ID", "Name", "Phone", "Address"):
        suppliers_table.heading(col, text=col)
        suppliers_table.column(col, width=180)

    suppliers_table.pack(fill="both", expand=True, padx=10, pady=10)

    supplier_frame = tk.LabelFrame(suppliers_tab, text="Supplier", bg="#0f172a", fg="white", padx=10, pady=10)
    supplier_frame.pack(fill="x", padx=10, pady=8)

    tk.Label(supplier_frame, text="Name", bg="#0f172a", fg="white").grid(row=0, column=0)
    supplier_name_entry = tk.Entry(supplier_frame, width=25)
    supplier_name_entry.grid(row=0, column=1, padx=5)

    tk.Label(supplier_frame, text="Phone", bg="#0f172a", fg="white").grid(row=0, column=2)
    supplier_phone_entry = tk.Entry(supplier_frame, width=25)
    supplier_phone_entry.grid(row=0, column=3, padx=5)

    tk.Label(supplier_frame, text="Address", bg="#0f172a", fg="white").grid(row=0, column=4)
    supplier_address_entry = tk.Entry(supplier_frame, width=30)
    supplier_address_entry.grid(row=0, column=5, padx=5)

    tk.Button(supplier_frame, text="Add Supplier", width=15, command=add_supplier).grid(row=0, column=6, padx=5)

    purchase_frame = tk.LabelFrame(suppliers_tab, text="Purchase Invoice", bg="#0f172a", fg="white", padx=10, pady=10)
    purchase_frame.pack(fill="x", padx=10, pady=8)

    tk.Label(purchase_frame, text="Supplier", bg="#0f172a", fg="white").grid(row=0, column=0)
    purchase_supplier_combo = ttk.Combobox(purchase_frame, width=25)
    purchase_supplier_combo.grid(row=0, column=1, padx=5)

    tk.Label(purchase_frame, text="Product Barcode", bg="#0f172a", fg="white").grid(row=0, column=2)
    purchase_barcode_entry = tk.Entry(purchase_frame, width=25)
    purchase_barcode_entry.grid(row=0, column=3, padx=5)

    tk.Label(purchase_frame, text="Qty", bg="#0f172a", fg="white").grid(row=0, column=4)
    purchase_qty_entry = tk.Entry(purchase_frame, width=10)
    purchase_qty_entry.grid(row=0, column=5, padx=5)

    tk.Label(purchase_frame, text="Cost", bg="#0f172a", fg="white").grid(row=0, column=6)
    purchase_cost_entry = tk.Entry(purchase_frame, width=10)
    purchase_cost_entry.grid(row=0, column=7, padx=5)

    tk.Button(purchase_frame, text="Add Purchase", width=15, command=add_purchase).grid(row=0, column=8, padx=5)

    # ================= REPORTS TAB =================
    dashboard_frame = tk.LabelFrame(reports_tab, text="Dashboard", bg="#0f172a", fg="white", padx=10, pady=10)
    dashboard_frame.pack(fill="x", padx=10, pady=10)

    dash_label = tk.Label(dashboard_frame, bg="#0f172a", fg="cyan", font=("Arial", 13, "bold"))
    dash_label.pack()

    forecast_label = tk.Label(dashboard_frame, bg="#0f172a", fg="yellow", font=("Arial", 12))
    forecast_label.pack(pady=5)

    intel_label = tk.Label(dashboard_frame, bg="#0f172a", fg="lightgreen", font=("Arial", 12))
    intel_label.pack(pady=5)

    date_frame = tk.Frame(reports_tab, bg="#0f172a")
    date_frame.pack(pady=8)

    tk.Label(date_frame, text="From YYYY-MM-DD", bg="#0f172a", fg="white").pack(side="left")
    report_start_entry = tk.Entry(date_frame, width=15)
    report_start_entry.pack(side="left", padx=5)
    report_start_entry.insert(0, datetime.now().strftime("%Y-%m-01"))

    tk.Label(date_frame, text="To YYYY-MM-DD", bg="#0f172a", fg="white").pack(side="left")
    report_end_entry = tk.Entry(date_frame, width=15)
    report_end_entry.pack(side="left", padx=5)
    report_end_entry.insert(0, datetime.now().strftime("%Y-%m-%d"))

    report_buttons = tk.Frame(reports_tab, bg="#0f172a")
    report_buttons.pack(pady=10)

    tk.Button(report_buttons, text="Sales Chart", width=18, command=show_sales_chart).pack(side="left", padx=5)
    tk.Button(report_buttons, text="Products Report", width=18, command=show_product_sales_report).pack(side="left", padx=5)
    tk.Button(report_buttons, text="Profit Chart", width=18, command=show_profit_chart).pack(side="left", padx=5)
    tk.Button(report_buttons, text="Monthly Report", width=18, command=show_monthly_yearly_report).pack(side="left", padx=5)
    tk.Button(report_buttons, text="Export CSV", width=18, command=export_excel).pack(side="left", padx=5)
    tk.Button(report_buttons, text="Backup DB", width=18, command=backup_database).pack(side="left", padx=5)

    # ================= ALERTS TAB =================
    low_stock_frame = tk.LabelFrame(alerts_tab, text="Low Stock", bg="#0f172a", fg="white", padx=10, pady=10)
    low_stock_frame.pack(fill="both", expand=True, padx=10, pady=10)

    low_stock_table = ttk.Treeview(low_stock_frame, columns=("Name", "Barcode", "Stock"), show="headings", height=8)
    for col in ("Name", "Barcode", "Stock"):
        low_stock_table.heading(col, text=col)
        low_stock_table.column(col, width=180)
    low_stock_table.pack(fill="both", expand=True)

    expiry_frame = tk.LabelFrame(alerts_tab, text="Expiry Alerts", bg="#0f172a", fg="white", padx=10, pady=10)
    expiry_frame.pack(fill="both", expand=True, padx=10, pady=10)

    expiry_table = ttk.Treeview(expiry_frame, columns=("Name", "Barcode", "Expiry"), show="headings", height=8)
    for col in ("Name", "Barcode", "Expiry"):
        expiry_table.heading(col, text=col)
        expiry_table.column(col, width=180)
    expiry_table.pack(fill="both", expand=True)

    # ================= LOGS TAB =================
    if is_admin():
        logs_table = ttk.Treeview(
            logs_tab,
            columns=("Username", "Role", "Action", "Details", "Date"),
            show="headings",
            height=20
        )

        for col in ("Username", "Role", "Action", "Details", "Date"):
            logs_table.heading(col, text=col)
            logs_table.column(col, width=180)

        logs_table.pack(fill="both", expand=True, padx=10, pady=10)

    # ================= USERS TAB (Admin only) =================
    if is_admin():
        users_table = ttk.Treeview(
            users_tab,
            columns=("Username", "Role", "Security Question Set"),
            show="headings",
            height=10
        )

        for col in ("Username", "Role", "Security Question Set"):
            users_table.heading(col, text=col)
            users_table.column(col, width=220)

        users_table.pack(fill="both", expand=True, padx=10, pady=10)

        add_user_frame = tk.LabelFrame(users_tab, text="Add User", bg="#0f172a", fg="white", padx=10, pady=10)
        add_user_frame.pack(fill="x", padx=10, pady=8)

        tk.Label(add_user_frame, text="Username", bg="#0f172a", fg="white").grid(row=0, column=0)
        new_user_entry = tk.Entry(add_user_frame, width=20)
        new_user_entry.grid(row=0, column=1, padx=5)

        tk.Label(add_user_frame, text="Password", bg="#0f172a", fg="white").grid(row=0, column=2)
        new_user_pass_entry = tk.Entry(add_user_frame, width=20, show="*")
        new_user_pass_entry.grid(row=0, column=3, padx=5)

        tk.Label(add_user_frame, text="Role", bg="#0f172a", fg="white").grid(row=0, column=4)
        new_user_role_combo = ttk.Combobox(add_user_frame, values=VALID_ROLES, width=12, state="readonly")
        new_user_role_combo.grid(row=0, column=5, padx=5)
        new_user_role_combo.set("Cashier")

        tk.Button(add_user_frame, text="Add User", width=15, command=add_app_user).grid(row=0, column=6, padx=5)

        manage_frame = tk.LabelFrame(users_tab, text="Manage Selected User", bg="#0f172a", fg="white", padx=10, pady=10)
        manage_frame.pack(fill="x", padx=10, pady=8)

        tk.Label(manage_frame, text="New Password", bg="#0f172a", fg="white").grid(row=0, column=0)
        reset_pass_entry = tk.Entry(manage_frame, width=25, show="*")
        reset_pass_entry.grid(row=0, column=1, padx=5)

        tk.Button(manage_frame, text="Reset Password", width=18, command=admin_reset_password).grid(row=0, column=2, padx=5)
        tk.Button(manage_frame, text="Delete User", width=18, command=delete_app_user).grid(row=0, column=3, padx=5)

    refresh_all()

    if needs_security_setup:
        root.after(600, lambda: account_settings_dialog(root, first_time=True))

    root.mainloop()

# ================= LOGIN UI =================
login_window = tk.Tk()
login_window.title("LOGIN")
login_window.geometry("360x310")
login_window.configure(bg="#0f172a")

tk.Label(
    login_window,
    text="Login",
    bg="#0f172a",
    fg="white",
    font=("Arial", 18, "bold")
).pack(pady=10)

tk.Label(login_window, text="Username", bg="#0f172a", fg="white").pack()
username_entry = tk.Entry(login_window, width=30)
username_entry.pack(pady=5)

tk.Label(login_window, text="Password", bg="#0f172a", fg="white").pack()
password_entry = tk.Entry(login_window, show="*", width=30)
password_entry.pack(pady=5)

tk.Button(login_window, text="Login", width=15, command=login).pack(pady=12)

tk.Button(
    login_window,
    text="Forgot password?",
    relief="flat",
    bg="#0f172a",
    fg="#38bdf8",
    activebackground="#0f172a",
    activeforeground="white",
    cursor="hand2",
    command=lambda: forgot_password_dialog(login_window)
).pack()

username_entry.bind("<Return>", lambda e: login())
password_entry.bind("<Return>", lambda e: login())

login_window.mainloop()
