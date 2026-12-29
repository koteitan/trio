"""Run with python3 -m unittest tools.test_probe_eps_range from the repository root.

Only the tests call the independent prefix-search inverse. The construction
does not use the table's matrix column or search from SRO.
"""

import os
import unittest

from ebp2bms.python import encode, parse_term, to_term
from ebp2bms.python.notation import is_ot
from tools.probe_eps_range import Many, M_Omega, M_Omega_fin, mat, nat, rows


def pure_terms(size):
    """All standard psi_0(Omega_alpha) with 0 < size(alpha) <= size."""
    levels = [[()]]
    for n in range(1, size + 1):
        level = []
        for i in range(n):
            for j in range(n - i):
                for a in levels[i]:
                    for b in levels[j]:
                        for c in levels[n - i - j - 1]:
                            alpha = a, b, c
                            if is_ot(alpha):
                                level.append(alpha)
                                term = ((), (alpha, (), ()), ())
                                if is_ot(term):
                                    yield term
        levels.append(level)


def sheet_text(term):
    """Spell nonzero indices unambiguously in the sheet convention."""
    if not term:
        return "0"
    a, b, c = term
    if not a and not b:
        s = "1"
    elif not b:
        s = f"W_({sheet_text(a)})"
    elif not a:
        s = f"psi({sheet_text(b)})"
    else:
        s = f"psi_W_({sheet_text(a)}+1)({sheet_text(b)})"
    return s + "+" + sheet_text(c) if c else s


def arithmetic_cases():
    levels = ("1", "2", "3", "4", "w", "w+1", "w+2", "w*2", "w*2+1", "w^2",
              "w^2+1", "w^w", "psi(W)", "psi(W_2)", "psi(W_2)+1", "W", "W_2",
              "W_3", "W+1", "W+w", "W+2", "W_w", "W_(w+1)", "W_(w^2)", "W_W",
              "W_W_2", "W_W_W", "psi_1(W_2)", "psi_2(W_3)")
    smaller = ("1", "2", "3", "w", "w+1", "w^2", "psi(W)", "W", "W+1", "W_2", "W_W")
    for v in levels:
        base = f"W_({v})"
        for tail in ("", "+1", "+w", "*2", "*w", "^2", "^w", "*w+1", "+1+1"):
            yield base + tail
        for u in smaller:
            if parse_term(u) <= parse_term(v):
                arg = f"W_({u})"
                for tail in ("+{0}", "*{0}", "+{0}+1", "*{0}*w", "*{0}+{0}", "*{0}+1"):
                    yield base + tail.format(arg)
        for tail in ("", "+1", "+w", "*2", "*w", "^2", "^w", "*w+1"):
            collapse = f"psi_0({base}){tail}"
            yield collapse
            yield f"W_({collapse})"


def compound_cases():
    levels = ("1", "2", "3", "w", "w+1", "w^2", "w^w", "psi(W)", "W",
              "W_2", "W+1", "W_w", "W_(w+1)", "W_W", "W_W_2")
    for v in levels:
        base = f"W_({v})"
        for tail in ("+W_w+w", "^3", "^2+w", "^3+W", "^W", "*(W+1)", "*W+W*w+1",
                     "+W_2*W+W+1", "*W^W+W*W", "*W*W_2*W+1", "^W_w+W_2",
                     "^W+W_2", "^w+w"):
            yield base + tail
        for tail in ("+1", "*2", "^2", "+W", "+W_2+1"):
            yield f"W_({base}{tail})"
        for u in ("W", "W_2", "W_3", "W_w", "1", "w", "w+1"):
            for op in "+*^":
                yield f"psi_0({base}{op}{u})"


def collapse_pairs():
    """Two cardinals with shared or diverging subscript prefixes."""
    for v in ("0", "1", "2", "w", "w^2", "W"):
        for t in ("2", "3", "w", "w+1", "w^2", "w^w", "W", "W_2"):
            for u in ("1", "2", "3", "w", "w+1", "W"):
                if parse_term(v) < parse_term(t) and parse_term(t) >= parse_term(u):
                    yield f"psi_W_({v}+1)(W_({t})+W_({u}))"
            yield f"psi_W_({v}+1)(W_({t})*2)"


def nested_pairs():
    """A following unit can affect anchors under a nested collapse."""
    for v in ("0", "1", "w", "W"):
        for t in ("W", "W+1", "W+w", "W_2", "W_2+1", "W_3", "W_w", "W_(w+1)", "W_W"):
            for u in ("1", "2", "3", "w", "w+1", "w^2", "W", "W+1", "W_2", "W_w"):
                if parse_term(v) < parse_term(u) <= parse_term(t):
                    for tail in ("", "+1"):
                        yield f"W_(psi_W_({v}+1)(W_({t})+W_({u})){tail})"


def nested_sums(triples):
    """Repeated and distinct branches, with or without countable factors."""
    indices = ("1", "2", "3", "w", "w+1", "w^2", "W", "W_2", "W_w")
    for v in ("0", "1", "w", "W"):
        for t in indices + ("W+1", "W_W"):
            for u in indices:
                if not parse_term(v) < parse_term(u) <= parse_term(t):
                    continue
                if triples:
                    sums = [f"W_({t})+W_({u})+W_({w})" for w in indices
                            if parse_term(v) < parse_term(w) <= parse_term(u)]
                else:
                    factors = (("*w", ""), ("*w", "*w"), ("*w", "*2"), ("", "*w"))
                    sums = [f"W_({t}){left}+W_({u}){right}" for left, right in factors]
                for arg in sums:
                    for tail in ("", "+1"):
                        yield f"W_(psi_W_({v}+1)({arg}){tail})"


class ConstructionTest(unittest.TestCase):
    def test_sheet_expressions(self):
        terms = {}
        nonstandard = []
        other_values = []
        count = 0
        for row, alpha, _, matrix in rows():
            with self.subTest(row=row, alpha=alpha):
                got = tuple(Many(alpha))
                reference = encode(alpha, alpha=True, sheet=True)
                self.assertEqual(got, reference)
                term = ((), (parse_term(alpha, sheet=True), (), ()), ())
                self.assertEqual(to_term(got), term)
                self.assertEqual(terms.setdefault(term, got), got)
                if got != tuple(mat(matrix)):
                    try:
                        value = to_term(mat(matrix))
                    except ValueError:
                        nonstandard.append(row)
                    else:
                        self.assertNotEqual(value, term)
                        other_values.append(row)
                count += 1
        self.assertEqual(count, 812)
        self.assertEqual(len(terms), 811)
        self.assertEqual(len(set(terms.values())), len(terms))
        self.assertEqual(len(nonstandard), 27)
        self.assertEqual(other_values, "3480 3552 3706 3709 3923 4303 4369 4496".split())

    def test_small_pure_terms(self):
        # The outer psi_0 and Omega contribute two occurrences.
        limit = int(os.environ.get("TRIO_PSI_LIMIT", "10"))
        totals = {10: 13747, 11: 59966}
        self.assertIn(limit, totals, "TRIO_PSI_LIMIT must be 10 or 11")
        count = 0
        for term in pure_terms(limit - 2):
            count += 1
            alpha = sheet_text(term[1][0])
            with self.subTest(alpha=alpha):
                # to_term rejects nonstandard matrices before evaluation.
                self.assertEqual(to_term(Many(alpha)), term)
        self.assertEqual(count, totals[limit])

    def test_insert_only_at_unit_boundaries(self):
        for n in range(7):
            self.assertEqual(M_Omega(nat(n)), M_Omega_fin(n))
        for n in range(1, 6):
            v = f"psi_0(W_{n})"
            for tail in ("", "+1", "+2", "+w", "*2"):
                alpha = f"W_({v}{tail})"
                with self.subTest(alpha=alpha):
                    self.assertEqual(tuple(Many(alpha)), encode(alpha, alpha=True, sheet=True))
        self.assertEqual(Many("W_psi_0(W_2)"),
                         mat("(0)(1,1,1)(2,1,1)(3,1)(1,1,1)(2,1,1)(3)(4,1)(5,2)"))
        self.assertNotEqual(Many("W_psi_0(W_2)"), Many("W_psi_0(W)"))

    def test_leaf_addresses(self):
        a = Many("W_W_2+W_2")
        b = Many("W_W_2+W_3")
        self.assertEqual(a[:-1], b[:-1])
        self.assertEqual(a[-1], (9, 2, 0))
        self.assertEqual(b[-1], (9, 3, 0))
        self.assertEqual(Many("W_(w^3*W)"), Many("W_W"))
        self.assertEqual(Many("W_W_W*2")[-6:],
                         mat("(4,3,1)(5,3,1)(6,2)(2,2,1)(3,2,1)(4,1)"))

    def check_cases(self, cases, valid, invalid):
        accepted = rejected = 0
        for alpha in cases:
            with self.subTest(alpha=alpha):
                # A standard alpha need not give a standard psi_0(Omega_alpha).
                value = parse_term(alpha, sheet=True)
                if not is_ot(((), (value, (), ()), ())):
                    rejected += 1
                    continue
                expected = encode(alpha, alpha=True, sheet=True)
                self.assertEqual(tuple(Many(alpha)), expected)
                accepted += 1
        self.assertEqual((accepted, rejected), (valid, invalid))

    def test_arithmetic(self):
        self.check_cases(arithmetic_cases(), 1843, 136)

    def test_compounds(self):
        self.check_cases(compound_cases(), 438, 147)

    def test_collapse_pairs(self):
        self.check_cases(collapse_pairs(), 183, 21)

    def check_round_trips(self, cases, valid, invalid):
        accepted = rejected = 0
        for alpha in cases:
            with self.subTest(alpha=alpha):
                term = ((), (parse_term(alpha, sheet=True), (), ()), ())
                if not is_ot(term):
                    rejected += 1
                    continue
                self.assertEqual(to_term(Many(alpha)), term)
                accepted += 1
        self.assertEqual((accepted, rejected), (valid, invalid))

    def test_nested_pairs(self):
        self.check_round_trips(nested_pairs(), 404, 20)

    def test_nested_products(self):
        self.check_round_trips(nested_sums(triples=False), 1040, 72)

    def test_nested_triples(self):
        self.check_round_trips(nested_sums(triples=True), 866, 90)

    def test_ordinal_arithmetic(self):
        for a in ("W_0", "W_0+1", "psi_W_0(W)", "psi_0(W_0)", "w^W_0",
                  "2^w", "2^(w+1)", "2^(w^2+1)", "(w+1)^(w+1)", "w^W",
                  "psi_0(W+1)", "psi_0(W_2+w)", "psi_0(W_2+W_2)"):
            with self.subTest(alpha=a):
                self.assertEqual(tuple(Many(a)), encode(a, alpha=True, sheet=True))

    def test_nested_cardinal(self):
        # Rule 9. Exercise marker lengths, replay counts, both forms of
        # an inner collapse, and absolute references above finite lifts.
        for u in ('w', 'w^2', 'w^2+w', 'W', 'W+1', 'W_2'):
            for a in ('w', 'w^2'):
                levels = [f'W_({a})']
                if u.startswith('W') or (u.startswith('w^2') and a == 'w'):
                    for n in (1, 2):
                        arg = f'W_({a}+{n})'
                        levels += [arg, f'psi_({a})({arg})', f'psi_W_({a}+1)({arg})']
                for level in levels:
                    term = f'psi_W_({u}+1)(W_({level}))'
                    if u == 'w' and a == 'w^2':
                        continue  # outside the marker range
                    with self.subTest(alpha=term):
                        self.assertEqual(tuple(Many(term)), encode(term, alpha=True, sheet=True))

    def test_psi_index_forms(self):
        # Ordinary psi_v and the sheet's psi_{Omega_{v+1}} have the
        # same meaning, including arguments below Omega_{v+1}.
        for v in ('0', '1', '2', 'w', 'w^2'):
            for arg in ('0', '1', 'w', 'W', f'W_({v}+1)'):
                plain = f'psi_({v})({arg})'
                card = f'psi_W_({v}+1)({arg})'
                with self.subTest(alpha=card):
                    expected = encode(card, alpha=True, sheet=True)
                    self.assertEqual(tuple(Many(card)), expected)
                    self.assertEqual(tuple(Many(plain)), expected)

    def test_finite_nested_level(self):
        for v, k in (('w', 0), ('w^2', 0), ('W', 1), ('W_2', 2)):
            for j in (k, k + 1):
                for t in (f'W_{j+1}', f'psi_{j}(W_{j+2})', f'psi_W_{j+1}(W_{j+2})'):
                    term = f'psi_W_({v}+1)(W_({t}))'
                    with self.subTest(alpha=term):
                        self.assertEqual(tuple(Many(term)), encode(term, alpha=True, sheet=True))
