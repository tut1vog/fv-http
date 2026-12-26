"""Negative tests for the distinction between attribution and closure."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest

REVIEW = runpy.run_path(str(Path(__file__).with_name("hf-review.py")))
KEY = "9112:section-3-4#1"
LINKS = {KEY: ("MUST", ["HFTest.name"])}
ROW = [KEY, "client", "condition", "rule", "checked", "HFTest.name", "evidence"]


class Review(unittest.TestCase):
    def read(self, *rows):
        with TemporaryDirectory() as directory:
            p = Path(directory) / "9112-test.tsv"
            p.write_text(REVIEW["COLUMNS"] + "\n" + "".join("\t".join(r) + "\n" for r in rows))
            return REVIEW["read_reviews"](p.parent, LINKS)

    def check(self, rows, strict=True):
        with redirect_stdout(StringIO()):
            return REVIEW["check"](LINKS, rows, ["9112"], strict=strict)

    def test_unlinked(self):
        with self.assertRaisesRegex(ValueError, "not linked"):
            self.read(ROW[:5] + ["HFTest.unrelated", "other"])

    def test_keyword_as_context(self):
        with self.assertRaisesRegex(ValueError, "context"):
            self.read(ROW[:4] + ["context"] + ROW[5:])

    def test_duplicate(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.read(ROW, ROW)

    def test_partial(self):
        rows = self.read(ROW, [KEY, "server", "condition", "rule", "partial"] + ROW[5:])
        self.assertFalse(self.check(rows, strict=False))
        self.assertTrue(self.check(rows))

    def test_no_gaps_keeps_partial_distinct(self):
        with redirect_stdout(StringIO()):
            for status in ("partial", "gap"):
                rows = self.read(ROW[:4] + [status] + ROW[5:])
                errors = REVIEW["check"](LINKS, rows, ["9112"], no_gaps=True)
                self.assertEqual(bool(errors), status == "gap")
                self.assertTrue(self.check(rows))

    def test_missing(self):
        self.assertTrue(self.check({}, strict=False))
        self.assertFalse(self.check(self.read(ROW)))


if __name__ == "__main__":
    unittest.main()
