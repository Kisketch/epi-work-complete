"""Byte comparison of the statement and a phrase scan of the proof. Opens only the two permitted files."""
import sys, pathlib
root = pathlib.Path(__file__).resolve().parents[2]
st = (root/"proofs/R9-V1-statement.md").read_bytes()
pf = (root/"proofs/R9-V1.md").read_bytes()
b, e = b"<!-- BEGIN-VERBATIM-STATEMENT -->\n", b"<!-- END-VERBATIM-STATEMENT -->"
okm = pf.count(b) == 1 and pf.count(e) == 1
body = pf.split(b)[1].split(e)[0]
print("markers unique:", okm, "| statement bytes:", len(st), "| embedded bytes:", len(body), "| CR bytes:", st.count(b"\r"), pf.count(b"\r"))
exact = body == st
same = body.rstrip(b"\n") == st.rstrip(b"\n")
print("identical including final newlines:", exact, "| identical ignoring final newlines:", same)
t = st.replace("包括等于 0 的情形".encode(), b"", 1)
nc = t != st and body.rstrip(b"\n") != t.rstrip(b"\n")
print("NC altered statement detected:", nc)
proof = pf.decode().split(e.decode())[1].splitlines()
off = len(pf.decode().split(e.decode())[0].splitlines()) + 1  # first split line is the marker line itself
for w in ["显然", "易见", "易知", "不难", "类似", "同理", "容易", "更接近证明", "突破", "§S.1", "θ_n", r"\theta_n", "逆命题", "充分大", "众所周知"]:
    hits = [off+i for i, l in enumerate(proof) if w in l]
    print(f"phrase {w!r}: lines {hits}")
good = okm and same and nc
print("AUDIT_TEXT COMPLETE" if good else "AUDIT_TEXT COMPLETE WITH FAILURES")
sys.exit(not good)
