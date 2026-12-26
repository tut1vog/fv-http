"""Re-encode each occurrence across compression formats, without HTTP rewriting."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
import unittest


def load(codec, role):
    path = Path(__file__).parent / codec / (role + '.py')
    spec = spec_from_file_location(codec + '_' + role, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return getattr(module, role.capitalize())


class Hpack:
    def __init__(self):
        self.encoder = load('hpack', 'encoder')()
        self.decoder = load('hpack', 'decoder')()

    def transfer(self, fields, index):
        for size in ((0, 34, 4096) if index % 7 == 0 else (128, 256)):
            self.encoder.settings(size)
            self.decoder.settings(size)
        block = self.encoder.encode(fields)
        for b in block:
            if self.decoder.feed(bytes([b]), False) is not None:
                raise AssertionError('premature delivery')
        return self.decoder.feed(b'', True)


class Qpack:
    def __init__(self):
        self.encoder = load('qpack', 'encoder')(256, 1)
        self.decoder = load('qpack', 'decoder')(256, 1)

    def transfer(self, fields, index):
        sid = 4 * index
        wire, block = self.encoder.encode(sid, fields)
        calls = [lambda: self.decoder.receive(wire),
                 lambda: self.decoder.section(sid, block)]
        if index % 2:
            calls.reverse()
        output = []
        for call in calls:
            report, deliveries = call()
            output.extend(deliveries)
            for b in report:
                self.encoder.feedback(bytes([b]))
        (received, result), = output
        if received != sid:
            raise AssertionError('different carrier')
        return result


class Relay(unittest.TestCase):
    def test_occurrences(self):
        for source, destination in product((Hpack, Qpack), repeat=2):
            incoming, outgoing = source(), destination()
            for i in range(128):
                value = bytes([i]) * (1 + i % 64)
                pairs = [(b'x', value), (b':method', b'GET'), (b'y', value)]
                fields = [(n, v, bool(i & bit)) for bit in (1, 2, 4)
                          for n, v in pairs]
                with self.subTest(source=source, destination=destination, index=i):
                    decoded = incoming.transfer(fields, i)
                    forwarded = outgoing.transfer(decoded, i)
                    for before, after in ((fields, decoded), (decoded, forwarded)):
                        self.assertEqual(len(before), len(after))
                        for old, new in zip(before, after):
                            self.assertEqual(old[:2], new[:2])
                            if old[2]:
                                self.assertTrue(new[2])
