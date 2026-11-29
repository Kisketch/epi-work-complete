"""R9-V1 prover 文本核对：
1. proofs/R9-V1.md 两个标记之间的内容与 proofs/R9-V1-statement.md 逐字节一致
   （只允许陈述文件末尾缺少换行时补一个换行）。
2. 扫描标记之外的正文有没有禁用语；列出 [GAP-k] 标记。
负对照：改动一个字符的副本必须被判为不一致；插入禁用语的文本必须被检出。
"""
import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BEGIN = b"<!-- BEGIN-VERBATIM-STATEMENT -->\n"
END = b"<!-- END-VERBATIM-STATEMENT -->"
BANNED = ["显然", "易证", "同理", "不难看出", "类似可得",
          "clearly", "obviously", "similarly", "it is easy to see"]

stmt = (ROOT / "proofs/R9-V1-statement.md").read_bytes()
proof = (ROOT / "proofs/R9-V1.md").read_bytes()
expected = stmt if stmt.endswith(b"\n") else stmt + b"\n"
assert proof.count(BEGIN) == 1 and proof.count(END) == 1
head, rest = proof.split(BEGIN)
copied, tail = rest.split(END)
body = (head + tail).decode("utf-8")


def same(x): return x == expected
def banned(t): return [w for w in BANNED if w in t.lower()]


print("statement sha256:", hashlib.sha256(stmt).hexdigest(), "bytes:", len(stmt))
print("statement ends with newline:", stmt.endswith(b"\n"))
print("copied block sha256:", hashlib.sha256(copied).hexdigest(), "bytes:", len(copied))
gaps = re.findall(r"\[GAP-\d+\]", body)
tests = [
    ("copy equals statement byte for byte", same(copied), True),
    ("banned words found in proof text", bool(banned(body)), False),
    ("draft-in-progress marker present", "草稿进行中" in body, False),
    ("NEG-CONTROL altered copy (first '2' -> '3') accepted as equal",
     same(copied.replace(b"2", b"3", 1)), False),
    ("NEG-CONTROL altered sign (first beta_0 -> -beta_0) accepted as equal",
     same(copied.replace(b"\\beta_0", b"-\\beta_0", 1)), False),
    ("NEG-CONTROL inserted banned word detected", bool(banned(body + "显然")), True),
]
ok = True
for name, got, want in tests:
    good = got == want
    ok &= good
    print(f"[{'ok' if good else 'FAIL'}] {name}: {got} (expected {want})")
print("banned words found:", banned(body))
print("[GAP-k] markers in proof text:", gaps)
print("PROVER_STATEMENT_CHECK_DONE", "ALL_AS_EXPECTED" if ok else "WITH_FAILURES")
sys.exit(0 if ok else 1)
