"""Run the CLI unittest suites after linking. Missing coverage must fail the build."""

import unittest


if __name__ == "__main__":
    result = unittest.main(module=None, exit=False).result
    raise SystemExit(0 if result.testsRun and result.wasSuccessful() and not result.skipped else 1)
