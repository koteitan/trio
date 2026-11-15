"""Aggregate lastcol.json (probe_lastcol.py): instances and failures of the fields on N = S ++ [x], by class."""
import json, collections, sys
r = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'lastcol.json'))
tot = collections.Counter(); ex = {}
for k, v in r.items():
    tot.update(v['cnt'])
    for a, b in v['ex'].items():
        if a not in ex or b[0] < ex[a][0]: ex[a] = b
print(len(r), 'sets; seeds', sum(v['seeds'] for v in r.values()), '; extensions', tot['ext'], '; standard', tot['ext standard'])
for tag in ('nonstd CARRY_OK', 'nonstd GOOD3 carry_bad', 'nonstd good3_bad'):
    print(tag, tot[tag])
    for f in ('adsx', 'aus', 'tplosx', 'tp1S', 'leafS', 'leaf', 'tp1D'):
        print('   %-7s cases %7d  fail %5d' % (f, tot['%s %s.cases' % (tag, f)], tot['%s %s.fail' % (tag, f)]))
for a, b in sorted(ex.items()):
    if any(a.endswith(' %s.fail' % f) for f in ('adsx', 'aus', 'tplosx', 'tp1S', 'leafS')): print('EX', a, b)
