#!/usr/bin/env python3
"""Tests of scripts/check-jd.py: the projection of jd_eval's records onto JDDomain (JD-F10, JD-F14)."""
import importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_jd", os.path.join(HERE, "check-jd.py"))
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)


def run(w, r):
    return C.lift({"w": w, "r": r, "assoc": []})


class Projection(unittest.TestCase):
    def test_lift(self):
        """The record is shifted to 0; the next start is the consumption end."""
        self.assertEqual(run([[5, 15], [15, 25]], [[5, 9], [11, 25]]), ([(0, 10), (10, 20)], [(0, 4, 6), (6, 20, 20)]))

    def test_exact(self):
        """JD-F14: a gap refutes Exact; the last message at the end of what was written settles it (m <= c <= wend)."""
        w = [[0, 10], [10, 20]]
        self.assertIs(C.exact_of(*run(w, [[0, 10], [10, 20]])), True)       # last message reaches the end
        self.assertIs(C.exact_of(*run(w, [[0, 10], [12, 20]])), False)      # a gap
        self.assertIs(C.exact_of(*run(w, [[0, 10], [10, 15]])), None)       # consumption end of the last not recorded
        self.assertIs(C.exact_of(*run(w, [])), True)                        # nothing read
        self.assertIs(C.exact_of(*run(w, [[0, 4]])), None)

    def test_legal_and_targets(self):
        w = [[0, 10], [10, 20]]
        x = run(w, [[0, 4], [4, 10], [10, 20]])
        self.assertTrue(C.legal(*x))
        self.assertEqual((C.qcross(*x), C.qend(*x)), (True, True))
        x = run(w, [[0, 10], [12, 20]])
        self.assertEqual((C.qcross(*x), C.qend(*x)), (True, False))

    def test_no_writes(self):
        """JDC-F04: the record that writes nothing lifts to Ex [] [], legal, neither target (JDDomain.no_writes, none_read)."""
        x = run([], [])
        self.assertEqual(x, ([], []))
        self.assertTrue(C.legal(*x))
        self.assertEqual((C.qcross(*x), C.qend(*x), C.exact_of(*x)), (False, False, True))
        self.assertFalse(C.legal([], [(0, 4, 4)]))

    def test_rehearsal(self):
        """The counts the review computed independently: 177 settled (all hold), 61 unsettled."""
        n, exact, bad = C.projection(C.load(C.D + "rehearsal/suite.json"))
        self.assertEqual((n, bad), (238, []))
        self.assertEqual((exact[True], exact[False], exact[None]), (177, 0, 61))


if __name__ == "__main__":
    unittest.main()
