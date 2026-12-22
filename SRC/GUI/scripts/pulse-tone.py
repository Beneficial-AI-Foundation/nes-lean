"""The part of pulse-tone.sh that runs beside the private sound server: play the tone, read what the
server puts into its pipe, and look for the tone in it. The tone is worked out here once more, from
the description of `toneSample` in GUI/Hello.lean."""
import fcntl
import os
import struct
import subprocess
import sys
import threading
import time

RATE = 44100


def tone(n):
    p = 440 * n % RATE
    t = p if p < RATE // 4 else RATE // 2 - p if p < 3 * RATE // 4 else p - RATE
    return 8820 * t // (RATE // 4)


expected = b"".join(struct.pack("<h", tone(n)) for n in range(RATE))
heard = bytearray()
done = threading.Event()
listening = threading.Event()


def listen():
    """Read at the pace of a sound device: the server renders as fast as its pipe is read. The pipe is
    made small, or it would hold seconds of silence before the tone."""
    pipe = os.open(os.environ["LGTK_PULSE_FIFO"], os.O_RDONLY | os.O_NONBLOCK)
    while True:
        try:
            fcntl.fcntl(pipe, fcntl.F_SETPIPE_SZ, 8192)  # refused while more than that is in it
            break
        except OSError:
            os.read(pipe, 1 << 20)
    listening.set()
    begun = time.monotonic()
    taken = 0
    while not done.is_set():
        due = int((time.monotonic() - begun) * RATE) * 2 - taken
        if due > 0:
            taken += due
            try:
                heard.extend(os.read(pipe, due))
            except BlockingIOError:
                pass
        time.sleep(0.005)
    os.close(pipe)


reader = threading.Thread(target=listen, daemon=True)
reader.start()
if not listening.wait(10):
    sys.exit("pulse-tone: FAIL: the server's pipe cannot be read")
try:
    result = subprocess.run([sys.argv[1], "--tone"], capture_output=True, text=True, timeout=30)
    time.sleep(0.5)  # what is still in the pipe
finally:
    done.set()
    reader.join()
print(result.stdout, result.stderr, sep="", end="")
if result.returncode != 0 or "sound device ready" not in result.stdout:
    sys.exit(f"pulse-tone: FAIL: exit code {result.returncode}")
sound = bytes(heard).strip(b"\0")
# The tone starts with one silent sample, and a sample's high or low byte can be 0 at either end.
if expected not in bytes(heard):
    same = next((i for i, (a, b) in enumerate(zip(sound, expected.strip(b"\0"))) if a != b), len(sound))
    sys.exit(f"pulse-tone: FAIL: {len(sound)} bytes of sound, the first {same} as expected")
if len(sound) > len(expected):
    sys.exit(f"pulse-tone: FAIL: {len(sound) - len(expected)} bytes of sound more than the tone")
print(f"pulse-tone: PASS: the server received the {len(expected)} bytes of the tone in one piece")
