"""Repeat independent vectors on the integrated classes in a fresh process."""
import unittest

import test_authority_review
import test_channels
import test_flow_review
import test_independent
import test_queue_review
from test_service_review import ServiceClient, ServiceProxy, ServiceServer


def main():
    modules = (test_channels, test_independent, test_authority_review,
               test_flow_review, test_queue_review)
    suite = unittest.TestSuite()
    for module in modules:
        for name, role in [('Client', ServiceClient), ('Server', ServiceServer),
                           ('Proxy', ServiceProxy)]:
            if hasattr(module, name):
                setattr(module, name, role)
        suite.addTests(unittest.defaultTestLoader.loadTestsFromModule(module))
    result = unittest.TextTestRunner().run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == '__main__':
    raise SystemExit(main())
