#!/usr/bin/env python3
"""
generate_toc.py — generate TABLEOFCONTENTS.md from the live directory tree.

Usage:
    python3 scripts/generate_toc.py

Writes TABLEOFCONTENTS.md at the repo root.

Sections produced
-----------------
1. Directory tree
2. READMEs — one fenced block per README.md, foundations-first
3. Declaration inventory — every theorem/lemma/def/structure per file,
   with kind · name · signature · docstring summary
4. Sorry & axiom report — only files with open items
5. Cross-module reference map — which files use which names from other files
"""

from __future__ import annotations
import os
import re
from collections import defaultdict
from dataclasses import dataclass, field

# ---------------------------------------------------------------------------
# Paths
# ---------------------------------------------------------------------------

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUTPUT_FILE = os.path.join(REPO_ROOT, "TABLEOFCONTENTS.md")

# Directories to never descend into
PRUNE_DIRS: set[str] = {".git", ".lake", ".github", "__pycache__", "Deprecated"}

# ---------------------------------------------------------------------------
# Lean 4 declaration regex
# ---------------------------------------------------------------------------
#
# Matches lines like (all at column 0):
#   theorem foo ...
#   lemma foo ...
#   def foo ...
#   noncomputable def foo ...
#   noncomputable abbrev foo ...
#   structure Foo ...
#   class Foo ...
#   instance instFoo ...      (named instance)
#   axiom foo ...
#   private theorem foo ...
#   protected def foo ...
#   @[simp] theorem foo ...
#
# We intentionally do NOT include `variable` — those are not declarations.
# We do NOT match anonymous `instance : ...` (no name), they're silently skipped.

# Optional leading modifiers on the same line as the keyword.
# Handles: private, protected, unsafe, @[attr], @[attr1, attr2], etc.
# Note: multi-line @[...] attributes are rare and gracefully skipped.
_MOD   = r"(?:private|protected|unsafe|@\[[^\]\n]*\])"
_MODS  = rf"(?:{_MOD}\s+)*"

# The keyword.  "noncomputable def/abbrev" are two-word keywords captured
# as a single group so we can tell them apart from bare "def/abbrev".
_KIND  = (
    r"(theorem|lemma"
    r"|(?:noncomputable\s+)?def"
    r"|(?:noncomputable\s+)?abbrev"
    r"|structure|class|instance|axiom)"
)

# A Lean 4 identifier: starts with a letter or underscore (ASCII or Greek /
# math Unicode), followed by alphanumerics, underscores, primes, and dots
# (for qualified names like XiPullback.AntiHerglotzSign) and subscripts.
#
# Unicode ranges included:
#   α–ω  U+03B1–U+03C9   (lowercase Greek)
#   Α–Ω  U+0391–U+03A9   (uppercase Greek)
#   ₀–₉  U+2080–U+2089   (subscript digits, used in completedRiemannZeta₀)
#   𝒜 etc are left out — rare in public names and complicate the RE.
_ALPHA = r"[a-zA-Z_α-ωΑ-Ω]"
_ALNUM = r"[a-zA-Z0-9_'\.α-ωΑ-Ω₀-₉]"
_NAME  = rf"({_ALPHA}{_ALNUM}*)"

DECL_RE = re.compile(
    rf"^{_MODS}{_KIND}\s+{_NAME}",
    re.MULTILINE,
)

IMPORT_RE = re.compile(r"^import\s+(\S+)", re.MULTILINE)
SORRY_RE  = re.compile(r"\bsorry\b")
ADMIT_RE  = re.compile(r"\badmit\b")


# ---------------------------------------------------------------------------
# Body-start finder
# ---------------------------------------------------------------------------

def find_body_start(text: str) -> int:
    """
    Scan `text` (the content after the declaration name) for the outermost
    ':=' or ' where' that begins the proof/definition body.

    Tracks paren/bracket/brace depth to skip nested ':=' inside type
    annotations such as `(h : ∃ x, f x := ...)`.

    Returns the index of the ':' of ':=', or the index of the space before
    'where', or -1 if neither is found (stub / pure type alias).
    """
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c in "([{":
            depth += 1
            i += 1
            continue
        if c in ")]}":
            if depth > 0:
                depth -= 1
            i += 1
            continue
        # Skip line and block comments so we don't match ':=' inside them.
        if c == '-' and i + 1 < n and text[i + 1] == '-':
            # line comment — skip to end of line
            while i < n and text[i] != '\n':
                i += 1
            continue
        if c == '/' and i + 1 < n and text[i + 1] == '-':
            # block comment — skip to matching '-/'
            i += 2
            while i + 1 < n and not (text[i] == '-' and text[i + 1] == '/'):
                i += 1
            i += 2
            continue
        # Skip string literals (crude but Lean strings don't appear in sigs)
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                if text[i] == '\\':
                    i += 1
                i += 1
            i += 1
            continue
        if depth == 0:
            # ':=' — the body starts here
            if text[i : i + 2] == ":=":
                return i
            # ' where' followed by whitespace, ':', or end — structure body
            # Handles both 'Foo where' and 'Foo : Bar where'
            if (text[i : i + 6] == " where"
                    and (i + 6 >= n or text[i + 6] in " \t\n:")):
                return i
            # 'where' at the very start of a line (indented 'where' blocks)
            if (i == 0 or text[i - 1] == '\n') and text[i : i + 5] == "where":
                return i
        i += 1
    return -1


# ---------------------------------------------------------------------------
# Docstring extractor
# ---------------------------------------------------------------------------

def extract_docstring(content: str, decl_start: int) -> str:
    """
    Walk backwards from `decl_start` and grab the /-- ... -/ doc comment
    that immediately precedes the declaration (ignoring blank lines between).
    Returns the first sentence, capped at 120 chars.
    """
    prefix = content[:decl_start].rstrip()
    if not prefix.endswith("-/"):
        return ""
    end = len(prefix)
    start = prefix.rfind("/-")
    if start == -1:
        return ""
    doc = prefix[start:end]
    # strip /-- and -/ delimiters and any leading ** bold markers
    doc = re.sub(r"^/-[-!]?\s*", "", doc)
    doc = re.sub(r"\s*-/$", "", doc)
    doc = re.sub(r"^\*\*", "", doc.strip())
    # collapse whitespace
    doc = " ".join(doc.split())
    # take up to first sentence end (.!?) or 120 chars
    # Deliberately exclude — (em dash) — it's punctuation within a sentence,
    # not a terminator.
    m = re.search(r"[.!?]", doc)
    if m and m.start() < 120:
        doc = doc[: m.start() + 1]
    elif len(doc) > 120:
        doc = doc[:117].rstrip() + "…"
    return doc


# ---------------------------------------------------------------------------
# Data model
# ---------------------------------------------------------------------------

@dataclass
class Decl:
    kind:      str    # "theorem", "lemma", "def", "def*", "structure", etc.
    name:      str
    signature: str    # param list + return type, whitespace-collapsed
    doc:       str    # first sentence of /-- ... -/ comment, or ""
    has_sorry: bool
    has_admit: bool
    line_no:   int


@dataclass
class LeanFile:
    path:     str         # absolute
    rel:      str         # relative to REPO_ROOT, using OS sep
    imports:  list[str]
    decls:    list[Decl]
    is_stub:  bool
    raw:      str


# ---------------------------------------------------------------------------
# Comment stripper (used before running DECL_RE)
# ---------------------------------------------------------------------------

def blank_comments(raw: str) -> str:
    """
    Return a copy of `raw` with all comment text replaced by spaces, while
    preserving every newline so that character positions and line numbers
    remain 1-to-1 with the original.

    Handles:
      /- … -/   block comments (Lean 4 allows nesting)
      -- …      line comments
    """
    buf = list(raw)
    i = 0
    n = len(raw)
    while i < n:
        # Block comment (including doc comments /-- … -/)
        if raw[i] == '/' and i + 1 < n and raw[i + 1] == '-':
            depth = 1
            buf[i] = buf[i + 1] = ' '
            j = i + 2
            while j < n and depth > 0:
                if raw[j] == '/' and j + 1 < n and raw[j + 1] == '-':
                    depth += 1
                    buf[j] = buf[j + 1] = ' '
                    j += 2
                elif raw[j] == '-' and j + 1 < n and raw[j + 1] == '/':
                    depth -= 1
                    buf[j] = buf[j + 1] = ' '
                    j += 2
                else:
                    if raw[j] != '\n':   # preserve newlines for position alignment
                        buf[j] = ' '
                    j += 1
            i = j
            continue
        # Line comment
        if raw[i] == '-' and i + 1 < n and raw[i + 1] == '-':
            while i < n and raw[i] != '\n':
                buf[i] = ' '
                i += 1
            continue
        i += 1
    return ''.join(buf)


# ---------------------------------------------------------------------------
# Lean file parser
# ---------------------------------------------------------------------------

def parse_lean_file(path: str) -> LeanFile:
    rel = os.path.relpath(path, REPO_ROOT)
    try:
        raw = open(path, encoding="utf-8").read()
    except Exception:
        return LeanFile(path, rel, [], [], True, "")

    imports = IMPORT_RE.findall(raw)

    # Blank out all comments ONCE.  Because blank_comments() preserves every
    # newline, character positions in `blanked` map 1-to-1 to `raw`, so we
    # can use match positions from `blanked` to slice into `raw` directly.
    blanked = blank_comments(raw)

    # Stub detection: nothing substantive outside comments, or explicit marker.
    is_stub = blanked.strip() == "" or (
        "Migration stub" in raw and blanked.strip() == ""
    )

    # Run DECL_RE on the blanked source so keywords inside /- … -/ doc
    # comments (e.g. "theorem applied …" mid-sentence) are never matched.
    matches = list(DECL_RE.finditer(blanked))
    decls: list[Decl] = []

    for idx, m in enumerate(matches):
        kind_raw = m.group(1).strip()   # e.g. "noncomputable def", "theorem"
        name     = m.group(2)

        # Normalise kind
        if kind_raw.startswith("noncomputable"):
            kind = kind_raw.replace("noncomputable", "").strip() + "*"
            # e.g. "def*", "abbrev*"
        else:
            kind = kind_raw

        decl_start = m.start()
        line_no    = raw[:decl_start].count("\n") + 1
        after_name = m.end()

        # Slice from end-of-name to start of next top-level declaration.
        next_start = matches[idx + 1].start() if idx + 1 < len(matches) else len(raw)
        snippet    = raw[after_name : next_start]

        body_off = find_body_start(snippet)
        if body_off == -1:
            sig_raw = snippet
            body    = ""
        else:
            sig_raw = snippet[:body_off]
            body    = snippet[body_off:]

        # Collapse whitespace in signature and cap length
        sig = " ".join(sig_raw.split())
        if len(sig) > 220:
            sig = sig[:217] + "…"

        has_sorry = bool(SORRY_RE.search(body))
        has_admit = bool(ADMIT_RE.search(body))
        doc       = extract_docstring(raw, decl_start)

        decls.append(Decl(
            kind=kind, name=name, signature=sig, doc=doc,
            has_sorry=has_sorry, has_admit=has_admit, line_no=line_no,
        ))

    return LeanFile(path, rel, imports, decls, is_stub, raw)


# ---------------------------------------------------------------------------
# Cross-module reference map
# ---------------------------------------------------------------------------

MIN_REF_NAME_LEN = 8   # ignore very short names to cut false positives

def build_cross_refs(
    files: list[LeanFile],
) -> dict[str, dict[str, list[str]]]:
    """
    For each file A, which project-file declarations does A's source text mention?

    Returns { a_rel: { b_rel: [name, …] } }  (A uses names defined in B)
    """
    # Map declaration name → the file that defines it
    name_to_file: dict[str, str] = {}
    for lf in files:
        for d in lf.decls:
            if len(d.name) >= MIN_REF_NAME_LEN and d.name not in name_to_file:
                name_to_file[d.name] = lf.rel

    refs: dict[str, dict[str, list[str]]] = defaultdict(lambda: defaultdict(list))

    for lf in files:
        own_names = {d.name for d in lf.decls}
        for name, src_rel in name_to_file.items():
            if src_rel == lf.rel:
                continue
            if name in own_names:
                continue
            # Word-boundary search.  re.escape handles dots in qualified names.
            pattern = r"(?<![a-zA-Z0-9_'])" + re.escape(name) + r"(?![a-zA-Z0-9_'])"
            if re.search(pattern, lf.raw):
                refs[lf.rel][src_rel].append(name)

    return refs


# ---------------------------------------------------------------------------
# Directory tree
# ---------------------------------------------------------------------------

def should_prune(name: str, abs_path: str) -> bool:
    if name in PRUNE_DIRS:
        return True
    rel = os.path.relpath(abs_path, REPO_ROOT)
    return rel.split(os.sep)[0] == ".lake"


def build_tree(root: str) -> list[str]:
    lines = [os.path.basename(root) + "/"]

    def _walk(dir_path: str, prefix: str) -> None:
        try:
            entries = sorted(os.listdir(dir_path))
        except PermissionError:
            return
        dirs  = [e for e in entries
                 if os.path.isdir(os.path.join(dir_path, e))
                 and not should_prune(e, os.path.join(dir_path, e))]
        files = [e for e in entries if os.path.isfile(os.path.join(dir_path, e))]
        items = dirs + files
        for i, name in enumerate(items):
            last   = i == len(items) - 1
            conn   = "└── " if last else "├── "
            child  = os.path.join(dir_path, name)
            suffix = "/" if os.path.isdir(child) else ""
            lines.append(f"{prefix}{conn}{name}{suffix}")
            if os.path.isdir(child):
                ext = "    " if last else "│   "
                _walk(child, prefix + ext)

    _walk(root, "")
    return lines


# ---------------------------------------------------------------------------
# README collector
# ---------------------------------------------------------------------------

def collect_readmes(root: str) -> list[tuple[str, str, str]]:
    """
    Returns [(rel_dir, content, display_path), …] sorted foundations-first.
    """
    results = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(
            d for d in dirnames
            if not should_prune(d, os.path.join(dirpath, d))
        )
        if "README.md" in filenames:
            readme_path = os.path.join(dirpath, "README.md")
            rel_dir = os.path.relpath(dirpath, root)
            if rel_dir == ".":
                rel_dir = "(root)"
            try:
                content = open(readme_path, encoding="utf-8").read()
            except Exception as e:
                content = f"[error: {e}]"
            display = readme_path.replace(REPO_ROOT + os.sep, "").replace(os.sep, "/")
            results.append((rel_dir, content, display))

    def _key(item: tuple) -> tuple:
        rel = item[0]
        if rel == "(root)":
            return (0, "")
        return (rel.count(os.sep) + 1, rel)

    results.sort(key=_key)
    return results


# ---------------------------------------------------------------------------
# Iteration helpers
# ---------------------------------------------------------------------------

def iter_lean_files(root: str):
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(
            d for d in dirnames
            if not should_prune(d, os.path.join(dirpath, d))
        )
        for fname in sorted(filenames):
            if fname.endswith(".lean"):
                yield os.path.join(dirpath, fname)


# ---------------------------------------------------------------------------
# Markdown renderers
# ---------------------------------------------------------------------------

KIND_ICON = {
    "theorem":   "🔷",
    "lemma":     "🔹",
    "def":       "🔸",
    "def*":      "🔸",
    "abbrev":    "🔸",
    "abbrev*":   "🔸",
    "structure": "🏗",
    "class":     "🏗",
    "instance":  "⚙",
    "axiom":     "⚠️",
}


def _md_cell(s: str) -> str:
    """Escape pipe characters so they don't break Markdown table cells."""
    return s.replace("|", "\\|")


def render_file_section(lf: LeanFile) -> list[str]:
    out: list[str] = []
    rel = lf.rel.replace(os.sep, "/")
    out.append(f"### `{rel}`")
    out.append("")

    if lf.is_stub or not lf.decls:
        out.append("*Migration stub — no declarations yet.*")
        if lf.imports:
            out.append("")
            out.append("**Imports:** " + ", ".join(f"`{i}`" for i in lf.imports))
        out.append("")
        return out

    # ── summary line ────────────────────────────────────────────────────────
    n_sorry = sum(1 for d in lf.decls if d.has_sorry or d.has_admit)
    n_axiom = sum(1 for d in lf.decls if d.kind == "axiom")
    flags   = []
    if n_sorry:
        flags.append(f"⚠ {n_sorry} sorry/admit")
    if n_axiom:
        flags.append(f"⚠ {n_axiom} axiom")
    status = " | ".join(flags) if flags else "✓ clean"
    out.append(f"**{len(lf.decls)} declarations** — {status}")
    out.append("")

    # ── imports ─────────────────────────────────────────────────────────────
    if lf.imports:
        out.append("**Imports:**")
        for imp in lf.imports:
            out.append(f"- `{imp}`")
        out.append("")

    # ── declaration table ───────────────────────────────────────────────────
    out.append("| | Kind | Name | Signature |")
    out.append("|---|------|------|-----------|")
    for d in lf.decls:
        icon      = KIND_ICON.get(d.kind, "•")
        flags_str = (" ⚠sorry" if d.has_sorry else "") + (" ⚠admit" if d.has_admit else "")
        nc_mark   = " `*`" if d.kind.endswith("*") else ""
        base_kind = d.kind.rstrip("*")
        sig = _md_cell(d.signature)
        if len(sig) > 130:
            sig = sig[:127] + "…"
        out.append(
            f"| {icon} | `{base_kind}`{nc_mark} | `{d.name}`{flags_str} | `{sig}` |"
        )
        # If there's a docstring, emit it as a sub-row (italic, no border)
        if d.doc:
            out.append(f"| | | | *{_md_cell(d.doc)}* |")
    out.append("")
    return out


def render_sorry_report(files: list[LeanFile]) -> list[str]:
    out: list[str] = []
    dirty  = [lf for lf in files if any(d.has_sorry or d.has_admit for d in lf.decls)]
    axioms = [lf for lf in files if any(d.kind == "axiom" for d in lf.decls)]

    if not dirty and not axioms:
        out.append("All checked files are **clean** — no `sorry`, `admit`, or `axiom`.")
        out.append("")
        return out

    if dirty:
        out.append("### Files with `sorry` / `admit`")
        out.append("")
        for lf in dirty:
            names = [d.name for d in lf.decls if d.has_sorry or d.has_admit]
            out.append(f"- `{lf.rel.replace(os.sep,'/')}`: "
                       + ", ".join(f"`{n}`" for n in names))
        out.append("")

    if axioms:
        out.append("### Files declaring `axiom`")
        out.append("")
        for lf in axioms:
            names = [d.name for d in lf.decls if d.kind == "axiom"]
            out.append(f"- `{lf.rel.replace(os.sep,'/')}`: "
                       + ", ".join(f"`{n}`" for n in names))
        out.append("")

    return out


def render_cross_refs(
    files: list[LeanFile],
    refs:  dict[str, dict[str, list[str]]],
) -> list[str]:
    out: list[str] = []
    out.append("```")
    any_printed = False
    for lf in files:
        if lf.is_stub and not lf.decls:
            continue
        a_rel  = lf.rel.replace(os.sep, "/")
        uses   = refs.get(lf.rel, {})
        if not uses:
            continue
        any_printed = True
        out.append(a_rel)
        for b_rel, names in sorted(uses.items()):
            b_short   = b_rel.replace(os.sep, "/")
            unique    = sorted(set(names))
            name_list = ", ".join(unique[:8])
            if len(unique) > 8:
                name_list += f", … +{len(unique) - 8} more"
            out.append(f"  → {b_short}  [{name_list}]")
        out.append("")
    if not any_printed:
        out.append("(no cross-module references detected — files are stubs)")
        out.append("")
    out.append("```")
    return out


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    print(f"Repo root: {REPO_ROOT}")

    lean_paths = list(iter_lean_files(REPO_ROOT))
    lean_files = [parse_lean_file(p) for p in lean_paths]
    total_decls = sum(len(lf.decls) for lf in lean_files)
    print(f"  {len(lean_files)} Lean files  |  {total_decls} declarations")

    cross_refs = build_cross_refs(lean_files)
    tree_lines = build_tree(REPO_ROOT)
    readmes    = collect_readmes(REPO_ROOT)

    out: list[str] = []

    # ── header ──────────────────────────────────────────────────────────────
    out += [
        "# TABLEOFCONTENTS.md",
        "",
        "Auto-generated by `scripts/generate_toc.py`. Re-run to refresh.",
        "",
        "---",
        "",
    ]

    # ── 1. tree ─────────────────────────────────────────────────────────────
    out += ["## Directory Tree", "", "```"]
    out += tree_lines
    out += ["```", "", "---", ""]

    # ── 2. READMEs ──────────────────────────────────────────────────────────
    out += [
        "## READMEs",
        "",
        "One block per directory that contains a `README.md`, foundations-first.",
        "",
    ]
    for _, content, display in readmes:
        out += [
            f"### `{display}`",
            "",
            "```markdown",
            content.rstrip(),
            "```",
            "",
        ]
    out += ["---", ""]

    # ── 3. declarations ──────────────────────────────────────────────────────
    out += [
        "## Declaration Inventory",
        "",
        "Every theorem, lemma, def, structure, and axiom in the project "
        "(excluding `Deprecated/`), organised by file.",
        "",
        "**Legend:** "
        "🔷 theorem · 🔹 lemma · 🔸 def/abbrev · 🏗 structure/class · "
        "⚙ instance · ⚠️ axiom · `*` noncomputable",
        "",
    ]
    for lf in lean_files:
        out += render_file_section(lf)
    out += ["---", ""]

    # ── 4. sorry report ─────────────────────────────────────────────────────
    out += ["## Sorry / Axiom Report", ""]
    out += render_sorry_report(lean_files)
    out += ["---", ""]

    # ── 5. cross-module refs ─────────────────────────────────────────────────
    out += [
        "## Cross-Module Reference Map",
        "",
        "Which files reference declaration names defined in other project files.",
        "Arrow: **user → provider**. Names shorter than "
        f"{MIN_REF_NAME_LEN} characters are excluded to reduce noise.",
        "",
    ]
    out += render_cross_refs(lean_files, cross_refs)
    out.append("")

    result = "\n".join(out) + "\n"
    open(OUTPUT_FILE, "w", encoding="utf-8").write(result)
    print(f"Written: {OUTPUT_FILE}")


if __name__ == "__main__":
    main()
