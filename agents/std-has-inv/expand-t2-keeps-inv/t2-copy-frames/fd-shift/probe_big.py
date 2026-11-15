"""All probes of fd-shift, vra-seed-c, vra-copy-esc on capped samples of the sets above 100 MB (one load per set).
Run under the shared lock:  CAP=1500 NP=2 flock /home/koteitan/proofs/trio/tmp/bigset.flock nice -n 15 python3 probe_big.py SET.pkl ...
Probes: probe_fd (fields of FDIn), fd-inputs/probe_low (cases of FDInLow2), ../vra-seed-c/probe_seedc,
../vra-seed-c/c1-last-dom/probe_c1, ../vra-copy-esc/esc-with-vra/probe_esc4."""
import sys, json, collections, os, random
from multiprocessing import Pool
here = os.path.dirname(os.path.abspath(__file__))
for d in ['.', 'fd-inputs', '../vra-seed-c', '../vra-seed-c/c1-last-dom', '../vra-copy-esc/esc-with-vra']:
    sys.path.insert(0, os.path.join(here, d))
import probe_fd, probe_low, probe_seedc, probe_c1, probe_esc4
from pv2 import load
MODS = [('fd', probe_fd), ('low', probe_low), ('seedc', probe_seedc), ('c1', probe_c1), ('esc4', probe_esc4)]
def measure(m):
    out = collections.Counter(); bad = []
    for name, mod in MODS:
        c, e = mod.measure(m)
        for k, v in c.items(): out[name + ': ' + k] += v
        for k, v in e.items():
            if 'fail' in k.lower() or 'other' in k.lower(): bad.append((name + ': ' + k, v))
    return out, bad
if __name__ == '__main__':
    CAP = int(os.environ.get('CAP', '1500'))
    sets = [f for f in json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
            if f.split('/')[-1] in sys.argv[1:]]
    with Pool(int(os.environ.get('NP', '2'))) as pool:
        for f in sets:
            data = [m for m in load(f) if len(m) > 1 and m[-1][2] != 0]
            random.seed(11)
            if len(data) > CAP: data = random.sample(list(data), CAP)
            tot = collections.Counter(); bads = []
            for c, b in pool.imap_unordered(measure, data, chunksize=25):
                tot.update(c); bads += b
            print(f.split('/')[-1], len(data), json.dumps(dict(sorted(tot.items()))), flush=True)
            for k, v in bads[:5]: print('BAD', k, json.dumps(v, default=str)[:600], flush=True)
            del data
