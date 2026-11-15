"""Fill the measured numbers of probe_ws.py into the two READMEs of bump-weak-src (replaces the last bullet)."""
import json, re
lines = [l for l in open('log_ws_cap3000.txt') if l.startswith('SET')]
d = json.loads(lines[-1].split(' ', 2)[2]); ns = len(lines)
g = lambda k: d.get(k, 0)
f = lambda n: format(n, ',')
shape_x1 = sum(v for k, v in d.items() if k.startswith('shape k=x-1:1')); shape_deep = sum(v for k, v in d.items() if k.startswith('shape k=x-1:0'))
shape_bad = sum(v for k, v in d.items() if k.startswith('shape') and k.endswith('ok:0'))
shape_cnt = sum(v for k, v in d.items() if k.startswith('shape') and 'counted child of k:1' in k)
fails = sum(v for k, v in d.items() if 'FAIL' in k) + sum(v for k, v in d.items() if k.startswith('exc'))
en = ("- Numbers (%d sets, %s matrices; %d failures). Shape: %s instances of the original form, all at `k = x − 1`%s; so the deep shape has %s instances, and %s of the instances have a weak source with a counted child. "
      "Instances of `WeakCS2` at a bump-type column: %s (`CS` holds in %s, only `WCS2` in %s; for `WeakCSBump` see the numbers for `ε_0`). `WeakCSUpg`: %s instances. Instances of `WeakCS2` that are no longer needed: %s at `i = x − 1` with row 2 zero, %s at an upgrade source with `CS`; other instances of `WeakCS2`: %s.\n"
      % (ns, f(g('n')), fails, f(shape_x1 + shape_deep), '' if shape_deep == 0 else ' except %s' % f(shape_deep), f(shape_deep), f(shape_cnt),
         f(g('wcb CS') + g('wcb WCS2')), f(g('wcb CS')), f(g('wcb WCS2')), f(g('wcu WCS2')),
         f(g('WeakCS2 at x-1 with row 2 zero (not needed): CS') + g('WeakCS2 at x-1 with row 2 zero (not needed): WCS2')),
         f(g('WeakCS2 at an upgrade source with CS (not needed)')), f(sum(v for k, v in d.items() if k.startswith('WeakCS2 other')))))
ja = ("- 数（%d 集合、%s 行列。例外 %d）。形: 元の形の事例は %s 件で、すべて `k = x − 1`%s。だから深い形の事例は %s 件。弱い源が数える子を持つ事例は %s 件。"
      "bump 型の列での `WeakCS2` の事例: %s 件（`CS` が成り立つのは %s 件、`WCS2` だけなのは %s 件。`WeakCSBump` については `ε_0` についての数を見る）。`WeakCSUpg`: %s 件。要らなくなった `WeakCS2` の事例: 行 2 が 0 の `i = x − 1` が %s 件、`CS` が成り立つ上げの元が %s 件。そのほかの `WeakCS2` の事例: %s 件。\n"
      % (ns, f(g('n')), fails, f(shape_x1 + shape_deep), '' if shape_deep == 0 else '（%s 件を除く）' % f(shape_deep), f(shape_deep), f(shape_cnt),
         f(g('wcb CS') + g('wcb WCS2')), f(g('wcb CS')), f(g('wcb WCS2')), f(g('wcu WCS2')),
         f(g('WeakCS2 at x-1 with row 2 zero (not needed): CS') + g('WeakCS2 at x-1 with row 2 zero (not needed): WCS2')),
         f(g('WeakCS2 at an upgrade source with CS (not needed)')), f(sum(v for k, v in d.items() if k.startswith('WeakCS2 other')))))
for p, line, key in [('bump-weak-src/README.md', en, '- Numbers ('), ('bump-weak-src/README-ja.md', ja, '- 数（')]:
    s = open(p).read().rstrip('\n').split('\n')
    idx = [n for n, l in enumerate(s) if l.startswith(key) or l.startswith('- NUMBERS')]
    assert len(idx) == 1, (p, idx)
    s[idx[0]] = line.rstrip('\n')
    open(p, 'w').write('\n'.join(s) + '\n')
print(en); print(ja)
