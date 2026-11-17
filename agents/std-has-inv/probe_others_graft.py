"""Plan step 3: existing probes of the residuals, run on the grafted family (2026-11-17).
Calls MODULE.measure(M) (or MODULE.one(M), MODULE.probe(M)) for every matrix M of FAMILY.pkl (every STRIDE-th one) and sums the counters. The modules are
the probes of tmp/claude and tools (as in qn-dom-f/graft_other.py and graft_other2.py); their docstrings define the
counters. Many of them count an older form of a residual, so a nonzero counter has to be read against the present
statement (agents/README.md, the table of open leaves). A module that raises is counted, not stopped.
usage: [EXTRA_PATHS=dir:dir] nice -n 15 python3 probe_others_graft.py FAMILY.pkl STRIDE NPROC MODULE..."""
import sys, os, pickle, collections, importlib
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-below'] + \
        [q for q in os.environ.get('EXTRA_PATHS', '').split(':') if q]:
    sys.path.insert(0, p)
from multiprocessing import Pool
MODS = sys.argv[4:]
mods = {}
for name in MODS:
    try: mods[name] = importlib.import_module(name)
    except Exception as e: print('import failed:', name, type(e).__name__, str(e)[:100])
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        M = [list(c) for c in M]
        for name, mod in mods.items():
            try:
                fn = getattr(mod, 'measure', None) or getattr(mod, 'one', None) or getattr(mod, 'probe')
                try: res = fn([tuple(c) for c in M])
                except TypeError: res = fn([list(c) for c in M])
                c = res[0] if isinstance(res, tuple) else res
            except Exception as ex_:
                tot['%s: exception %s' % (name, type(ex_).__name__)] += 1; continue
            for k, v in c.items():
                key = '%s: %s' % (name, k); tot[key] += v
                if 'fail' in k.lower() and v and key not in exs: exs[key] = (len(M), ms(M))
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))[::int(sys.argv[2])]
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[3])) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 20] for i in range(0, len(data), 20)]):
            tot.update(c)
            for k, v in e.items():
                if k not in best or v < best[k]: best[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, v)
