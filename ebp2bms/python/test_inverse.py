"""Run with python3 -m unittest ebp2bms.test_inverse."""

import unittest

from tools import trio
from tools.ytosk_eval import Ev, tstr

from . import SRO, decode, encode, format_matrix, from_term, parse_matrix, parse_term, to_term
from .notation import is_ot


def small_terms(max_size):
    """All countable OT terms, by the number of psi occurrences, including indices."""
    levels = [[()]]
    yield ()
    for n in range(1, max_size + 1):
        level = []
        for i in range(n):
            for j in range(n - i):
                for a in levels[i]:
                    for b in levels[j]:
                        for c in levels[n - i - j - 1]:
                            t = (a, b, c)
                            if is_ot(t):
                                level.append(t)
                                if not a:
                                    yield t
        levels.append(level)


class InverseTest(unittest.TestCase):
    def test_examples(self):
        for s, expected in [
            ("0", "[]"),
            ("1", "(0)"),
            ("w+2", "(0)(1)(0)(0)"),
            ("w^w", "(0)(1)(2)"),
            ("e0", "(0,0)(1,1)"),
            ("G0", "(0,0)(1,1)(2,1)(3,1)"),
            ("psi(W_2)", "(0,0)(1,1)(2,2)"),
            ("psi(W_w)", "(0,0,0)(1,1,1)"),
            ("psi(W_w^2)", "(0,0,0)(1,1,1)(2,1,0)(1,1,1)"),
            ("psi(W_W_2)", "(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,2,0)"),
            ("psi(W_(w+2)^2+W_(w+1))", "(0,0,0)(1,1,1)(2,1,0)(3,2,0)(4,3,0)(5,3,0)(3,2,0)"),
        ]:
            with self.subTest(s):
                m = parse_matrix(expected)
                self.assertEqual(encode(s), m)
                self.assertEqual(encode(decode(m)), m)
                self.assertEqual(parse_matrix(format_matrix(m)), m)

    def test_powers_and_notation(self):
        for a, b in [
            ("1+w", "w"), ("2^w", "w"), ("2^(w+1)", "w2"),
            ("(w+1)^(w+1)", "w^(w+1)+w^w"), ("e0*w", "psi(W+1)"),
            ("e0^2", "psi(W+e0)"), ("e(z0+1)", "psi(W^2+W)"),
            ("psi(0,psi(1,0))", "psi(W)"), ("p_{w+1}(0)", "W_(w+1)"),
            ("psi(W_W_W)", "psi(Omega_(Omega_W))"),
        ]:
            with self.subTest(a):
                self.assertEqual(parse_term(a), parse_term(b))
        self.assertEqual(encode("W_2", alpha=True), encode("psi(W_W_2)"))
        self.assertEqual(parse_term("psi_W_(w+1)(W)", sheet=True), parse_term("psi_w(W)"))
        self.assertNotEqual(parse_term("psi_W_(w+1)(W)"), parse_term("psi_w(W)"))

    def test_endpoint_and_witness(self):
        self.assertEqual(encode("psi(I)"), SRO)
        self.assertEqual(decode(SRO), "psi(I)")
        for s in ["0", "1", "w2", "psi(W_w^2)", "psi(W_(W_w*W+W_3))",
                  "psi(" + "W_" * 12 + "W)", "psi(I)"]:
            path = []
            m = encode(s, path=path)
            witness = SRO
            for n, length in path:
                witness = tuple(trio.expand(witness, n)[:length])
            self.assertEqual(witness, m)
            self.assertEqual(encode(decode(m)), m)

    def test_reject(self):
        for s in ["", "W", "psi(1,0)", "w+", "psi(W", "w^^2", "p(1)junk", "psi(W_psi(W_W))"]:
            with self.subTest(s), self.assertRaises(ValueError):
                encode(s)
        for s in ["(0)(0)(1)", "(1)", "(0)(2)", "(0)(1,1,1)(2,2,1)", "(0)(1,1,1,1)", "!(0)"]:
            with self.subTest(s), self.assertRaises(ValueError):
                decode(parse_matrix(s))
        with self.assertRaises(OverflowError):
            encode("w", max_columns=1)
        self.assertEqual(encode("w", max_columns=2), parse_matrix("(0)(1)"))

    def test_all_small_terms(self):
        previous = None
        terms = sorted(small_terms(9))
        self.assertEqual(len(terms), 15891)
        for t in terms:
            m = from_term(t, max_columns=128)
            self.assertEqual(Ev(m).value(), t)
            self.assertEqual(parse_term(tstr(t)), t)
            if previous is not None:
                self.assertLess(previous, m)
            previous = m

    def test_from_expansions(self):
        seen = {SRO}
        work = [SRO]
        while work:
            source = work.pop()
            for n in range(1, 4):
                expanded = trio.expand(source, n)
                for k in range(min(len(expanded), 7) + 1):
                    m = tuple(expanded[:k])
                    if m in seen:
                        continue
                    seen.add(m)
                    work.append(m)
                    self.assertEqual(from_term(to_term(m), max_columns=k), m)
        self.assertEqual(len(seen - {SRO}), 14080)


if __name__ == "__main__":
    unittest.main()
