# audit3 / a1_checks.py : hashes, diff hunks, LaTeX log counts, audit-record checks. Read-only on the repository.
# usage: python3 -I artifacts/R6-S2/audit3/a1_checks.py <build dir>   (run from the repository root)
import sys, re, hashlib, subprocess, difflib, os, glob
B = sys.argv[1]
sha = lambda b: hashlib.sha256(b).hexdigest()
P = "artifacts/R6-S2/paper_draft.tex"
cur = open(P, "rb").read()
old = subprocess.run(["git", "cat-file", "-p", "3a2228b:" + P], capture_output=True, check=True).stdout
print("sha256 current:", sha(cur)); print("sha256 3a2228b:", sha(old))
assert sha(cur) == "1f890d31ee3a0ce3fe419513e773fbd35898adf0794d312e42f2c76e60c4832c"
assert sha(old).startswith("661e5330")
a = old.decode().splitlines(); b = cur.decode().splitlines()
ops = [o for o in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes() if o[0] != "equal"]
print("lines old/new:", len(a), len(b), " difflib non-equal blocks:", len(ops))
comment_only = [o for o in ops if all(x.lstrip().startswith("%") for x in a[o[1]:o[2]] + b[o[3]:o[4]])]
print("comment-only blocks:", len(comment_only), " printed blocks:", len(ops) - len(comment_only))
# printed changes inside Sections 2-7 (from \label{sec:defs} up to \label{sec:thmC})
s = next(i for i, l in enumerate(a) if r"\label{sec:defs}" in l); e = next(i for i, l in enumerate(a) if r"\label{sec:thmC}" in l)
inside = [o for o in ops if s <= o[1] < e]
print("blocks in Sections 2-7:", [(o[1] + 1, "comment" if o in comment_only else "PRINTED") for o in inside])
# environments with statements: compare text of theorem-like environments, comments stripped
def envs(L):
    t = "\n".join(re.sub(r"(?<!\\)%.*", "", x) for x in L)
    return [re.sub(r"\s+", " ", m.group(0)) for m in re.finditer(
        r"\\begin\{(introthm|theorem|proposition|lemma|corollary|definition)\}.*?\\end\{\1\}", t, re.S)]
ea, eb = envs(a), envs(b)
print("statement environments old/new:", len(ea), len(eb), " identical (comments stripped):", ea == eb)
# which repaired old lines contain which items (audit2/06: 463-765, 799-1131, 1974-2048)
R = [(463, 765), (799, 1131), (1974, 2048)]
for lab in ["rem:theta-conv", "rem:lean-route", "ex:calib", "prop:W-empty", "rem:W-empty", "ex:e"]:
    n = next(i + 1 for i, l in enumerate(a) if r"\label{%s}" % lab in l)
    print("old line of", lab, n, "inside audit2/06 ranges:", any(x <= n <= y for x, y in R))
# the two editorial additions of NEW-5 in the old version
for pat in ["this involves", "sum is empty"]:
    hits = [i + 1 for i, l in enumerate(a) if pat in l and not l.lstrip().startswith("%")]
    print("old lines with %r:" % pat, hits, [any(x <= n <= y for x, y in R) for n in hits])
print("audit2/06 says:", [l for l in open("artifacts/R6-S2/audit2/06_notes_readme_and_old.md").read().splitlines()
                          if "re-derived ok" in l or "read line by line" in l or "rem:lean-route not checked" in l])
# final verdict string in either audit directory?
pat = re.compile(r"MINOR_FIX|MAJOR_GAP|PASSED_L2|REFUTED")
for g in ["artifacts/R6-S2/audit_*", "artifacts/R6-S2/audit2/*"]:
    found = []
    for f in sorted(glob.glob(g)):
        if os.path.isfile(f):
            for i, l in enumerate(open(f, errors="replace"), 1):
                if pat.search(l): found.append((os.path.basename(f), i, l.strip()[:150]))
    print("verdict-like strings in", g, ":", found)
for name, p in [("current", B + "/paper_draft.log"), ("old 661e5330", B + "/old_build/old_paper.log")]:
    t = open(p, errors="replace").read(); flat = t.replace("\n", "")
    print(name, "| errors:", len(re.findall(r"^!", t, re.M)), "| LaTeX warnings:", len(re.findall("LaTeX Warning", t)),
          "| undefined:", len(re.findall("undefined", t)), "| multiply:", len(re.findall("multiply", t)),
          "| Overfull:", len(re.findall("Overfull", t)), "| Underfull:", len(re.findall("Underfull", t)),
          "(hbox %d, vbox %d)" % (len(re.findall(r"Underfull \\hbox", t)), len(re.findall(r"Underfull \\vbox", t))),
          "| pages:", re.findall(r"Output written on .*?\((\d+)\s*pages", flat))
    print("   underfull at:", re.findall(r"Underfull \\[hv]box \(badness \d+\) (?:in paragraph at lines (\d+--\d+)|(has occurred[^\n]*))", t))
print("COMPLETED a1_checks")
