"""Fill the measured numbers of probe_ab.py into the two READMEs of bump-abs (replaces the last bullet)."""
import json
lines = [l for l in open('log_ab_cap3000.txt') if l.startswith('SET')]
d = json.loads(lines[-1].split(' ', 2)[2]); ns = len(lines)
f = lambda n: format(n, ',')
tot = d.get('ab.cases', 0)
lost = sum(v for k, v in d.items() if 'x leaf bump child of i, earlier bump terms unchanged' in k)
lostchg = sum(v for k, v in d.items() if 'x leaf bump child of i, earlier bump terms changed' in k)
rest = tot - lost
weak = sum(v for k, v in d.items() if ' weak ' in k); strong = sum(v for k, v in d.items() if ' strong ' in k)
weak_rest = sum(v for k, v in d.items() if ' weak ' in k and 'unchanged' not in k)
strong_rest = sum(v for k, v in d.items() if ' strong ' in k and 'unchanged' not in k)
noS = sum(v for k, v in d.items() if k.startswith('ab guards=-'))
below = sum(v for k, v in d.items() if 'x below a bump child' in k); childb = sum(v for k, v in d.items() if 'x child of a bump child' in k)
other = rest - lostchg - below - childb
en = ("- Numbers (%d sets; instances with `i < x`: %s). `x` is a bump child of `i` and the earlier bump terms do not change in %s (the proved case; all strong). Outside this case there are %s instances: strong %s, weak route %s; `x` lies below a bump child of `i` in %s, is a child of a bump child in %s, is a bump child with a changed earlier bump term in %s, other positions %s. The guard `StrongG` fails in %s instances.\n"
      % (ns, f(tot), f(lost), f(rest), f(strong_rest), f(weak_rest), f(below), f(childb), f(lostchg), f(other), f(noS)))
ja = ("- 数（%d 集合。`i < x` の事例は %s 件）。`x` が `i` の bump の子で、それより前の bump の項が変わらないのは %s 件（証明済みの場合。すべて強い場合）。この場合の外の事例は %s 件: 強い場合 %s、弱い道 %s。`x` が `i` の bump の子より下にあるのは %s 件、bump の子の子なのは %s 件、bump の子で前の bump の項が変わるのは %s 件、そのほかの位置は %s 件。ガード `StrongG` が成り立たない事例は %s 件。\n"
      % (ns, f(tot), f(lost), f(rest), f(strong_rest), f(weak_rest), f(below), f(childb), f(lostchg), f(other), f(noS)))
for p, line, key in [('bump-abs/README.md', en, '- Numbers ('), ('bump-abs/README-ja.md', ja, '- 数（')]:
    s = open(p).read().rstrip('\n').split('\n')
    idx = [n for n, l in enumerate(s) if l.startswith(key) or l.startswith('- NUMBERS')]
    assert len(idx) == 1, (p, idx)
    s[idx[0]] = line.rstrip('\n')
    open(p, 'w').write('\n'.join(s) + '\n')
print(en); print(ja)
