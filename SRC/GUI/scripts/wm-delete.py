"""Ask a window to close with the ICCCM WM_DELETE_WINDOW message (Xvfb has no window manager).
Used by x11-hello.sh. Usage: python3 -I wm-delete.py WINDOW_ID"""
import ctypes as c
import sys


class Message(c.Structure):
    _fields_ = [("type", c.c_int), ("serial", c.c_ulong), ("synthetic", c.c_int),
                ("display", c.c_void_p), ("window", c.c_ulong), ("atom", c.c_ulong),
                ("format", c.c_int), ("data", c.c_long * 5)]


class Event(c.Union):
    _fields_ = [("message", Message), ("pad", c.c_long * 24)]


wid = int(sys.argv[1])
lib = c.CDLL("libX11.so.6")
lib.XOpenDisplay.argtypes = [c.c_char_p]
lib.XOpenDisplay.restype = c.c_void_p
lib.XInternAtom.argtypes = [c.c_void_p, c.c_char_p, c.c_int]
lib.XInternAtom.restype = c.c_ulong
lib.XSendEvent.argtypes = [c.c_void_p, c.c_ulong, c.c_int, c.c_long, c.POINTER(Event)]
lib.XCloseDisplay.argtypes = [c.c_void_p]
d = lib.XOpenDisplay(None)
if not d:
    sys.exit("wm_delete: cannot open the display")
msg = Event()
msg.message.type = 33
msg.message.display = d
msg.message.window = wid
msg.message.format = 32
msg.message.atom = lib.XInternAtom(d, b"WM_PROTOCOLS", 1)
msg.message.data[0] = lib.XInternAtom(d, b"WM_DELETE_WINDOW", 1)
if not msg.message.atom or not msg.message.data[0]:
    sys.exit("wm_delete: the WM atoms are missing")
if not lib.XSendEvent(d, wid, 0, 0, c.byref(msg)):
    sys.exit("wm_delete: XSendEvent failed")
lib.XCloseDisplay(d)
print(f"wm_delete: sent WM_DELETE_WINDOW to window {wid}")
