"""Fill the numbers of probe_small.py (classes with respect to epsilon_0) into the READMEs of upg-abs, bump-weak-src, bump-abs."""
import json
lines = [l for l in open('log_small_cap1000.txt') if l.startswith('SET')]
d = json.loads(lines[-1].split(' ', 2)[2]); ns = len(lines)
g = lambda k: d.get(k, 0); f = lambda n: format(n, ',')
fails = sum(v for k, v in d.items() if 'FAIL' in k or 'NOT CS' in k or k.startswith('exc'))
ua_tot = sum(v for k, v in d.items() if k.startswith('ua '))
ua = dict(w=g('ua W<E0'), v=g('ua W>=E0 V<E0 (then CS(V+1))'), vac=g('ua W>=E0 vacuous'), st=g('ua W>=E0 strong'), cs=g('ua W>=E0 weak CS'), wc=g('ua W>=E0 weak WCS2'))
rest = ua['vac'] + ua['st'] + ua['cs'] + ua['wc']
wcb_lo = g('wcb v1<E0 CS'); wcb_cs = g('wcb v1>=E0 CS'); wcb_w = g('wcb v1>=E0 WCS2')
ab_lo = g('abR W<E0 strong') + g('abR W<E0 weak'); ab_s = g('abR W>=E0 strong'); ab_w = g('abR W>=E0 weak')
out = {
 'upg-abs/README.md': ('- Numbers for `ε_0` (',
   "- Numbers for `ε_0` (%d sets; %s instances of the original form; %d failures). `W < ε_0` (proved, strong): %s. `W` not below `ε_0` and `V < ε_0` (proved, `CS (V + 1)`): %s. The other %s instances: no summand of `V` below `W` %s, all such summands `◁ W` %s, weak with `CS (V + 1)` %s, weak with `WCS2` only %s (for the prefix case and the residual `UpgAbsE` see the classes above)."
   % (ns, f(ua_tot), fails, f(ua['w']), f(ua['v']), f(rest), f(ua['vac']), f(ua['st']), f(ua['cs']), f(ua['wc']))),
 'upg-abs/README-ja.md': ('- `ε_0` についての数（',
   "- `ε_0` についての数（%d 集合。元の形の事例 %s 件。例外 %d）。`W < ε_0`（証明済み、強い場合）: %s 件。`W` が `ε_0` 未満でなく `V < ε_0`（証明済み、`CS (V + 1)`）: %s 件。そのほかの %s 件: `V` に `W` より小さい加数がない %s 件、そのような加数がすべて `◁ W` %s 件、弱い場合で `CS (V + 1)` が成り立つ %s 件、弱い場合で `WCS2` だけ %s 件（接頭辞の場合と残り `UpgAbsE` については上の分類を見る）。"
   % (ns, f(ua_tot), fails, f(ua['w']), f(ua['v']), f(rest), f(ua['vac']), f(ua['st']), f(ua['cs']), f(ua['wc']))),
 'bump-weak-src/README.md': ('- Numbers for `ε_0` (',
   "- Numbers for `ε_0` (`probe_small.py`; %d sets; log `log_small_cap1000.txt`). Of the instances at a bump-type column, `v′(i) < ε_0` in %s (proved, `CS`). `WeakCSBump` has the other %s instances: `CS` holds in %s, only `WCS2` in %s."
   % (ns, f(wcb_lo), f(wcb_cs + wcb_w), f(wcb_cs), f(wcb_w))),
 'bump-weak-src/README-ja.md': ('- `ε_0` についての数（',
   "- `ε_0` についての数（`probe_small.py`。%d 集合。ログ `log_small_cap1000.txt`）。bump 型の列での事例のうち、`v′(i) < ε_0` は %s 件（証明済み、`CS`）。`WeakCSBump` の事例はそのほかの %s 件: `CS` が成り立つのは %s 件、`WCS2` だけなのは %s 件。"
   % (ns, f(wcb_lo), f(wcb_cs + wcb_w), f(wcb_cs), f(wcb_w))),
 'bump-abs/README.md': ('- Numbers for `ε_0` (',
   "- Numbers for `ε_0` (`probe_small.py`; %d sets; log `log_small_cap1000.txt`). Outside the lost leaf bump child, `W < ε_0` in %s instances (proved). The residual `BumpAbsR` has %s instances: strong %s, weak route %s."
   % (ns, f(ab_lo), f(ab_s + ab_w), f(ab_s), f(ab_w))),
 'bump-abs/README-ja.md': ('- `ε_0` についての数（',
   "- `ε_0` についての数（`probe_small.py`。%d 集合。ログ `log_small_cap1000.txt`）。葉の bump の子が消える場合の外で、`W < ε_0` の事例は %s 件（証明済み）。残り `BumpAbsR` の事例は %s 件: 強い場合 %s、弱い道 %s。"
   % (ns, f(ab_lo), f(ab_s + ab_w), f(ab_s), f(ab_w))),
}
for p, (key, line) in out.items():
    s = open(p).read().rstrip('\n').split('\n')
    idx = [n for n, l in enumerate(s) if l.startswith(key) or l.startswith('- NUMBERS')]
    if not idx: s.append(line)
    else:
        assert len(idx) == 1, (p, idx); s[idx[0]] = line
    open(p, 'w').write('\n'.join(s) + '\n')
    print(line)
