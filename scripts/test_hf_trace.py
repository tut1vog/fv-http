"""Offline regression checks for the HF source inventory."""
import hashlib
import runpy
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


TRACE = runpy.run_path(str(Path(__file__).with_name("hf-trace.py")))


class Trace(unittest.TestCase):
    def test_ordinal_not_sentence(self):
        text = b"""<rfc><section pn="section-1">
        <t pn="section-1-1">The key words <bcp14>MUST</bcp14></t>
        <li pn="section-1-2">A <bcp14>MUST NOT</bcp14> x and
        <bcp14>SHOULD</bcp14> y.</li></section></rfc>"""
        self.assertEqual(list(TRACE["xml_items"](text)), [
            ("section-1", "section"), ("section-1-1#1", "term"),
            ("section-1-2#1", "MUST NOT"), ("section-1-2#2", "SHOULD")])

    def test_unmarked_keywords(self):
        xml = TRACE["xml_items"]
        paragraph = b'<t pn="section-5.2.1.5-1">"MUST NOT\n  store" <bcp14>MUST</bcp14></t>'
        self.assertEqual(list(xml(paragraph, "9111")), [("section-5.2.1.5-1#1", "MUST")])
        for sample in (paragraph.replace(b"</t>", b" MAY</t>"),
                       b"<t><em>recipient</em> SHOULD NOT proceed</t>",
                       b"<t>SHALL NOT</t>"):
            with self.assertRaisesRegex(ValueError, "unmarked keyword"):
                list(xml(sample, "9111"))
        with self.assertRaisesRegex(ValueError, "unmarked keyword"):
            list(xml(paragraph, "9110"))

    def test_form_feed_is_not_a_line(self):
        text = b"2.1.  Foo\n\x0c\n   MUST NOT and MAY.\nAppendix A.  Bar"
        self.assertEqual(list(TRACE["text_items"](text)), [
            ("section-2.1", "section"), ("2.1-L3#1", "MUST NOT"),
            ("2.1-L3#2", "MAY"), ("section-A", "section")])

    def test_rocq_project(self):
        checks = TRACE["rocq_file"]({"HFWebTarget.syntax", "HFWebTarget.pathless",
                                     "HFCacheStorage.storage"})
        self.assertEqual(checks.splitlines(), [
            "From FvHttp Require HFCacheStorage HFWebTarget.",
            "Check HFCacheStorage.storage.", "Check HFWebTarget.pathless.",
            "Check HFWebTarget.syntax."])

    def test_source_and_link_failures(self):
        validate = TRACE["validate"]
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            index = base / "inventory.tsv"
            links = base / "links.tsv"
            key = "9111:section-1-1#1"
            header = "source\tkind\tdeclarations\n"
            row = key + "\tMUST\tHFCacheStorage.storage\n"
            index.write_text("source\tfamily\tkind\n" + key + "\tCache\tMUST\n")
            digest = hashlib.sha256(index.read_bytes()).hexdigest()
            (base / "sources.sha256").write_text(digest + "  inventory.tsv\n")
            with patch.dict(validate.__globals__, BASE=base):
                links.write_text(header)
                validate(require=["erratum", "section"])
                with self.assertRaisesRegex(ValueError, "required mappings missing"):
                    validate(require=["keyword"])
                self.assertTrue(TRACE["editorial"]("9111:section-appendix.c"))
                self.assertFalse(TRACE["editorial"]("9111:section-appendix.a"))
                self.assertFalse(TRACE["editorial"]("9111:section-1.1-1#1"))
                for bad in (row + row, row.replace("MUST", "MAY"),
                            row.replace("storage", "unknown_declaration")):
                    links.write_text(header + bad)
                    with self.assertRaises(ValueError):
                        validate()
                links.write_text(header + row)
                extra = base / "other-links.tsv"
                extra.write_text(header + row)
                with self.assertRaisesRegex(ValueError, key):
                    validate()
                extra.write_text("bad header")
                with self.assertRaisesRegex(ValueError, "bad header"):
                    validate()
                index.write_text("")
                with self.assertRaisesRegex(ValueError, "inventory differs"):
                    validate()


if __name__ == "__main__":
    unittest.main()
