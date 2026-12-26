"""Tests for grammar comparison. No RFC download is needed."""
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest
import xml.etree.ElementTree as ET

ABNF = runpy.run_path(str(Path(__file__).with_name("hf-abnf.py")))
Parser = ABNF["Parser"]


def compare(body, appendix):
    root = ET.Element("rfc")
    for pn, kind, text in (
        ("section-5.1-2", "abnf9110", body),
        ("section-appendix.a-2", "abnf", appendix),
    ):
        ET.SubElement(root, "sourcecode", pn=pn, type=kind).text = text
    return ABNF["compare"](root)


class Consistency(unittest.TestCase):
    def test_grouped_optional(self):
        _, counts = compare('OWS = *SP\nX = #( "a" [ ";" ] )',
                            'ows = *SP\nx = [ ( "A" [ ";" ] ) *( OWS "," OWS ( "a"\n [ ";" ] ) ) ]')
        self.assertEqual(counts["#"], 1)

    def test_required_member(self):
        body = 'OWS = *SP\nX = 1#DIGIT'
        appendix = 'OWS = *SP\nX = DIGIT *( OWS "," OWS DIGIT )'
        compare(body, appendix)
        with self.assertRaisesRegex(ValueError, "x differs"):
            compare(body.replace("1#", "#"), appendix)

    def test_terminal_spelling(self):
        compare('X = %s"W/" ";" ; comment\n / "http" "://"',
                'X = %x57.2F %x3B / "HTTP://"')
        compare('X = 1DIGIT 0*3("0")', 'X = DIGIT *3"0"')
        with self.assertRaisesRegex(ValueError, "differs"):
            compare('X = %s"W/"', 'X = "W/"')

    def test_group_scope(self):
        with self.assertRaisesRegex(ValueError, "differs"):
            compare('X = *( "a" "b" )', 'X = *"a" "b"')

    def test_imports(self):
        with self.assertRaisesRegex(ValueError, "differs"):
            compare('X = <a, see [URI], Section 1>', 'X = <a, see [URI], Section 2>')

    def test_inventory(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            compare("X = SP\nx = DIGIT", "X = DIGIT")
        with self.assertRaisesRegex(ValueError, "set differs"):
            compare("X = SP", "X = SP\nY = X")
        with self.assertRaisesRegex(ValueError, "unknown dependencies"):
            compare("X = Z", "X = Z")

    def test_reject_unhandled(self):
        for text in ("( SP ]", "SP ?", "SP /", "2*1SP", "SP )", ""):
            with self.subTest(text=text), self.assertRaises(ValueError):
                Parser(text).parse()
        with self.assertRaisesRegex(ValueError, "unexpanded"):
            Parser("#SP", appendix=True).parse()

    def test_pin(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "rfc9110.xml"
            path.write_text("<rfc/>")
            with self.assertRaisesRegex(ValueError, "sources.sha256"):
                ABNF["audit"](path)


if __name__ == "__main__":
    unittest.main()
