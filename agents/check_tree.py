#!/usr/bin/env python3
"""Check that the READMEs under agents/ agree with each other.

Run from anywhere:  python3 agents/check_tree.py
Exit status 0 if everything agrees, 1 otherwise. See "How to use this directory" in agents/README.md.

Checked:
  1. every directory has README.md and README-ja.md (directories starting with "." and __pycache__ are skipped);
  2. every Markdown file starts with the navigation line;
  3. README.md and README-ja.md of a directory carry the same status mark;
  4. the "Tree" section of a README lists exactly its child directories, links to the README of the same
     language, and shows the mark of each child;
  5. the whole tree in agents/README.md lists exactly all directories with their marks;
  6. a lemma marked as proved has no child with another mark;
  7. the table of the "Plan" section of agents/README.md lists exactly the open leaves (the directories marked
     open (🚨) that have no child directory), each once, with a mark of how far it was tried, and both languages
     show the same mark. A lemma marked false (❌) is not an open leaf.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
NAV = "[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)"
MARKS = "✅🟡🚨❌"
FILES = {"en": "README.md", "ja": "README-ja.md"}
STATUS = re.compile(r"^(?:Status|状態): ([%s])" % MARKS, re.M)
TREE_HEAD = re.compile(r"^## (?:Tree|ツリー)\s*$", re.M)
ENTRY = re.compile(r"^\s*- ([%s]) \[([^\]]+)\]\(([^)]+)\)" % MARKS, re.M)
TRIED = "🧭❔⛔"
PLAN_HEAD = re.compile(r"^## (?:Plan|計画)\s*$", re.M)
PLAN_ROW = re.compile(r"^\|[^|\n]*\| \[([^\]]+)\]\(([^)]+)\) \| ([%s]) \|" % TRIED, re.M)

problems = []


def bad(msg):
    problems.append(msg)


def lemma_dirs():
    out = []
    for cur, dirs, _ in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d != "__pycache__")
        out.append(os.path.relpath(cur, ROOT).replace(os.sep, "/"))
    return out  # "." is the root


def read(rel, lang):
    path = os.path.join(ROOT, rel, FILES[lang])
    if not os.path.isfile(path):
        bad("%s: missing %s" % (rel, FILES[lang]))
        return None
    with open(path, encoding="utf-8") as f:
        return f.read()


def tree_entries(text):
    m = TREE_HEAD.search(text)
    if not m:
        return None
    rest = text[m.end():]
    nxt = re.search(r"^## ", rest, re.M)
    return ENTRY.findall(rest[:nxt.start()] if nxt else rest)


dirs = lemma_dirs()
mark = {}
texts = {}
for d in dirs:
    for lang in FILES:
        t = read(d, lang)
        texts[d, lang] = t
        if t is None:
            continue
        if t.split("\n", 1)[0] != NAV:
            bad("%s/%s: the first line is not the navigation line" % (d, FILES[lang]))
        m = STATUS.search(t)
        if not m:
            bad("%s/%s: no status line" % (d, FILES[lang]))
        elif lang == "en":
            mark[d] = m.group(1)
        elif mark.get(d) != m.group(1):
            bad("%s: the status marks of README.md and README-ja.md differ" % d)

for cur, _, files in os.walk(ROOT):
    if "__pycache__" in cur:
        continue
    for fn in files:
        if fn.endswith(".md"):
            with open(os.path.join(cur, fn), encoding="utf-8") as f:
                if f.readline().rstrip("\n").split(" | ")[0] != "[← Back](../README.md)":
                    bad("%s: no Back link on the first line" % os.path.relpath(os.path.join(cur, fn), ROOT))

for d in dirs:
    kids = sorted(k for k in dirs if k != "." and os.path.dirname(k) == ("" if d == "." else d))
    if mark.get(d) == "✅":
        for k in kids:
            if mark.get(k) != "✅":
                bad("%s is marked proved but its child %s is not" % (d, k))
    for lang in FILES:
        t = texts.get((d, lang))
        if t is None:
            continue
        ents = tree_entries(t)
        if ents is None:
            bad("%s/%s: no tree section" % (d, FILES[lang]))
            continue
        want = sorted(dirs[1:]) if d == "." else kids
        seen = []
        for mk, name, link in ents:
            target = os.path.dirname(link) if d == "." else (d + "/" + os.path.dirname(link))
            seen.append(target)
            if os.path.basename(link) != FILES[lang]:
                bad("%s/%s: the link to %s is not to %s" % (d, FILES[lang], name, FILES[lang]))
            if target not in mark:
                bad("%s/%s: the tree lists %s, which is not a directory" % (d, FILES[lang], link))
            elif mark[target] != mk:
                bad("%s/%s: the tree shows %s for %s, its status is %s" % (d, FILES[lang], mk, target, mark[target]))
            if name != os.path.basename(target):
                bad("%s/%s: the link text %s is not the directory name" % (d, FILES[lang], name))
        for w in want:
            if w not in seen:
                bad("%s/%s: the tree does not list %s" % (d, FILES[lang], w))
        if len(seen) != len(set(seen)):
            bad("%s/%s: the tree lists a directory twice" % (d, FILES[lang]))

open_leaves = sorted(d for d in dirs if d != "." and mark.get(d) == "🚨"
                     and not any(os.path.dirname(k) == d for k in dirs))
tried = {}
for lang in FILES:
    t = texts.get((".", lang))
    if t is None:
        continue
    m = PLAN_HEAD.search(t)
    if not m:
        bad("./%s: no plan section" % FILES[lang])
        continue
    rest = t[m.end():]
    nxt = re.search(r"^## ", rest, re.M)
    seen = []
    for name, link, tm in PLAN_ROW.findall(rest[:nxt.start()] if nxt else rest):
        target = os.path.dirname(link)
        seen.append(target)
        if os.path.basename(link) != FILES[lang]:
            bad("./%s: the plan's link to %s is not to %s" % (FILES[lang], name, FILES[lang]))
        if name != os.path.basename(target):
            bad("./%s: the plan's link text %s is not the directory name" % (FILES[lang], name))
        if target not in open_leaves:
            bad("./%s: the plan lists %s, which is not an open leaf" % (FILES[lang], target))
        if lang == "en":
            tried[target] = tm
        elif tried.get(target) != tm:
            bad("%s: the plan marks of README.md and README-ja.md differ" % target)
    for w in open_leaves:
        if w not in seen:
            bad("./%s: the plan does not list the open leaf %s" % (FILES[lang], w))
    if len(seen) != len(set(seen)):
        bad("./%s: the plan lists a lemma twice" % FILES[lang])

if problems:
    print("\n".join(problems))
    print("%d problem(s)" % len(problems))
    sys.exit(1)
counts = {m: sum(1 for d in dirs if d != "." and mark.get(d) == m) for m in MARKS}
print("ok: %d lemma directories (%s)" % (len(dirs) - 1, ", ".join("%s %d" % (m, counts[m]) for m in MARKS)))
print("ok: %d open leaves in the plan (%s)" % (
    len(open_leaves), ", ".join("%s %d" % (m, sum(1 for v in tried.values() if v == m)) for m in TRIED)))
