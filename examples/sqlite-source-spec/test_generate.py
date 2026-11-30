#!/usr/bin/env python3
"""Exercise rejection paths at the Clang projection boundary."""

import argparse
import json
from unittest import TestCase, main

from generate import HERE, Rejected, ast, extract, generate, render


class Rejections(TestCase):
    def project(self, source):
        return extract(ast(
            clang, HERE, ("--target=x86_64-unknown-linux-gnu", "-std=gnu17", "-nostdinc", "-x", "c"),
            "-", "probe", data=source.encode()
        ), "probe")

    def test_effects(self):
        for reason, source in [
            ("unsupported scalar type", "int probe(volatile int x) { return x; }"),
            ("read of a non-formal", "int g; int probe(void) { return g; }"),
            ("unsupported expression", "int f(void); int probe(void) { return f(); }"),
            ("unsupported scalar type", "int probe(int *p) { *p = 1; return 0; }"),
            ("unsupported statement", "int probe(int x) { x = 1; return x; }"),
        ]:
            with self.subTest(source=source), self.assertRaisesRegex(Rejected, reason):
                self.project(source)

    def test_unsupported_operator(self):
        with self.assertRaisesRegex(Rejected, "unsupported binary operator"):
            self.project("int probe(int x) { return x * 2; }")

    def test_bad_shift(self):
        # The candidate AST is well typed. Its closed subexpression cannot be folded.
        _, names, types, tree = self.project("int probe(void) { return (1LL << 63) == 0; }")
        with self.assertRaisesRegex(Rejected, "undefined signed shift"):
            render("probe", names, types, tree, (0, 0))

    def test_unknown_preprocessor_profile(self):
        pin = json.loads((HERE / "source.json").read_text())
        pin["flags"].append("-DSQLITE_DQS=0")
        with self.assertRaisesRegex(Rejected, "preprocessor provenance mismatch"):
            generate(clang, pin)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang-19")
    args, unittest_args = parser.parse_known_args()
    clang = args.clang
    main(argv=[__file__, *unittest_args])
