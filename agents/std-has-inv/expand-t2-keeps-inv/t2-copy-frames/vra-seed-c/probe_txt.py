"""Run a probe of this subtree on a text file of matrices (one matrix per line, as agents/.../qn-dom-f/graft3_matrices.txt).
Usage: nice -n 15 python3 probe_txt.py PROBE_DIR PROBE_MODULE FILE [NP]"""
import sys, os, re, json, collections
from multiprocessing import Pool
sys.path.insert(0, os.path.abspath(sys.argv[1]))
mod = __import__(sys.argv[2])
def parse(line): return [tuple(int(v) for v in c.split(',')) for c in re.findall(r'\((\d+,\d+,\d+)\)', line)]
if __name__ == '__main__':
    data = [parse(l) for l in open(sys.argv[3]) if l.strip()]
    tot = collections.Counter(); exs = {}
    with Pool(int(sys.argv[4]) if len(sys.argv) > 4 else 1) as pool:
        for c, e in pool.imap_unordered(mod.measure, data, chunksize=20):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or len(v['matrix']) < len(exs[k]['matrix']): exs[k] = v
    print(len(data), 'matrices')
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, json.dumps(v, default=str))
