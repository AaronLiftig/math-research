"""Checks behind the claim register, CLAIMS.md.

    python scripts/check.py [--pages DIR] [--chess DIR] [--symmetric DIR]

--pages is the site's maths folder; --chess and --symmetric are checkouts of ChessUpperBound and
SymmetricGroups, which hold the proofs for the counting paper and the permutation notes.

1. No sorry, admit, axiom or native_decide in the sources.
2. Every theorem in the sources depends only on Lean's three standard axioms.
3. Every claim in claims/*.json has all its fields, an allowed status and existing Lean names
   and files, and anything marked formally verified names a theorem. Names proved in another
   repository are looked up in its checkout, if given. Their axioms are not checked here.
4. With --pages: every numbered item on the three pages is in the register.
If all pass, CLAIMS.md is written from the register.
"""
import argparse, html, json, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
bad = []
parser = argparse.ArgumentParser()
for option in ("--pages", "--chess", "--symmetric"):
    parser.add_argument(option, type=Path)
args = parser.parse_args()

sources = sorted((ROOT / "MathResearch").glob("*.lean"))
theorems, defs = [], []


def read_code(f):
    """The Lean source without comments."""
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", f.read_text(encoding="utf8"), flags=re.S))


def names(code):
    return (re.findall(r"^(?:@\[[^\]]*\] )?(?:private )?(?:theorem|lemma) (\S+)", code, flags=re.M),
            re.findall(r"^(?:noncomputable )?def (\S+)", code, flags=re.M))


for f in sources:
    code = read_code(f)
    for word in ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by"):
        if re.search(rf"\b{word}\b", code):
            bad.append(f"{f.name}: contains {word}")
    found = names(code)
    theorems += found[0]
    defs += found[1]

lean = "import MathResearch\n" + "".join(f"#print axioms MathResearch.{t}\n" for t in theorems)
run = subprocess.run(["lake", "env", "lean", "--stdin"], input=lean, cwd=ROOT, text=True,
                     encoding="utf8", capture_output=True)
if run.returncode:
    bad.append("axiom report failed: " + (run.stdout + run.stderr)[:500])
seen = {}
for name, axioms in re.findall(r"'MathResearch\.(\S+)' depends on axioms: \[([^\]]*)\]", run.stdout):
    seen[name] = {a.strip() for a in axioms.split(",")}
for name in re.findall(r"'MathResearch\.(\S+)' does not depend on any axioms", run.stdout):
    seen[name] = set()
for t in theorems:
    if t not in seen:
        bad.append(f"{t}: no axiom report")
    elif seen[t] - ALLOWED:
        bad.append(f"{t}: uses {sorted(seen[t] - ALLOWED)}")

KEYS = ["id", "publication", "location", "statement", "status", "dependencies", "lean",
        "evidence", "corrections", "explanation"]
STATUSES = {"Formally verified", "Formally disproven", "Mathematically proven",
            "Computationally verified", "Conditionally proven", "Known result", "Open conjecture",
            "False", "Incomplete", "Definition"}
FILES = {"notes": "research-notes", "counting": "constrained-hierarchical-selection",
         "permutations": "symmetric-groups"}
# Where the proofs of a part live, if not here.
HOMES = {"counting": ("ChessUpperBound", args.chess), "permutations": ("SymmetricGroups", args.symmetric)}
claims, proved, known, unchecked = [], {}, {}, []
for name, page in FILES.items():
    path = ROOT / "claims" / f"{name}.json"
    if not path.exists():
        bad.append(f"claims/{name}.json is missing")
        continue
    part = json.loads(path.read_text(encoding="utf8"))
    claims += part
    local = set(theorems), set(theorems) | set(defs)
    repo, checkout = HOMES.get(name, (None, None))
    if checkout:
        files = [f for f in sorted((checkout / "lean" / repo).glob("*.lean"))]
        if not files:
            bad.append(f"{repo}: no Lean files in {checkout / 'lean' / repo}")
        for f in files:
            found = names(read_code(f))
            local = local[0] | set(found[0]), local[1] | set(found[0]) | set(found[1])
    elif repo:
        unchecked.append(repo)
    for c in part:
        proved[c.get("id")], known[c.get("id")] = (None, None) if repo and not checkout else local
    if args.pages:
        text = (args.pages / f"{page}.html").read_text(encoding="utf8")
        text = html.unescape(re.sub(r"<[^>]+>", "", text))
        kinds = r"(?:Theorem|Proposition|Conjecture|Statement|Example|Questions?|Problem|Definition)"
        places = " ".join(c["location"] + " " + c["statement"] for c in part)
        for label in sorted(set(re.findall(rf"\b{kinds} (\d(?:\.\d+)?)(?![\d.]*\d)", text))):
            if not re.search(rf"(?<![\d.]){re.escape(label)}(?!\d|\.\d)", places):
                bad.append(f"{page}: numbered item {label} is not in the register")
ids = [c.get("id") for c in claims]
bad += [f"duplicate id {i}" for i in sorted({i for i in ids if ids.count(i) > 1})]
for c in claims:
    where = c.get("id", "?")
    if sorted(c) != sorted(KEYS):
        bad.append(f"{where}: wrong keys {sorted(set(c) ^ set(KEYS))}")
        continue
    if not c["status"] or set(c["status"]) - STATUSES:
        bad.append(f"{where}: bad status {c['status']}")
    if not c["explanation"]:
        bad.append(f"{where}: no explanation")
    for n in c["lean"]:
        if known[where] is not None and n not in known[where]:
            bad.append(f"{where}: no Lean declaration {n}")
    if {"Formally verified", "Formally disproven"} & set(c["status"]) and not (
            set(c["lean"]) & proved[where] if proved[where] is not None else c["lean"]):
        bad.append(f"{where}: verified but names no theorem")
    for f in re.findall(r"(?:computations|results)/[\w.-]+\w", str(c["evidence"])):
        if not (ROOT / f).exists():
            bad.append(f"{where}: missing file {f}")

if not bad:
    cell = lambda x: (", ".join(x) if isinstance(x, list) else x).replace("|", "\\|").replace("\n", " ")
    out = ["# Claim register", "", "Generated by `scripts/check.py` from `claims/*.json`.", "",
           "Lean names under Research notes are in `MathResearch/`. Those under Counting paper are in the",
           "ChessUpperBound repository, except `two_pow_le_contents`, which is here. Those under Permutations are",
           "in the SymmetricGroups repository.", ""]
    for pub in dict.fromkeys(c["publication"] for c in claims):
        out += [f"## {pub}", "", "| " + " | ".join(k.capitalize() for k in KEYS if k != "publication") + " |",
                "|" + "---|" * (len(KEYS) - 1)]
        out += ["| " + " | ".join(cell(c[k]) for k in KEYS if k != "publication") + " |"
                for c in claims if c["publication"] == pub] + [""]
    (ROOT / "CLAIMS.md").write_text("\n".join(out), encoding="utf8", newline="\n")

print(f"{len(sources)} files, {len(theorems)} theorems, {len(seen)} axiom reports, {len(claims)} claims")
for b in bad:
    print("FAIL", b)
for repo in unchecked:
    print(f"NOT CHECKED: names proved in {repo}, because no checkout was given")
print("FAILED" if bad else "OK")
sys.exit(bool(bad))
