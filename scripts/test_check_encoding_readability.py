"""Unit tests for scripts/check_encoding_readability.py, on synthetic Lean modules."""

from __future__ import annotations

import contextlib
import io
import json
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_encoding_readability as c  # noqa: E402

HEADER = "module\n-- upstream: candidate\n\npublic import CslibFrontier.Init\n\npublic section\n\n"
TERM = "encProd encNat (encList encBool)"


def theorem(name: str, term: str = TERM, prefix: str = "") -> str:
    return (f"{prefix}theorem {name} (f : ℕ × List Bool → Bool) :\n"
            f"    ComputableInPolyTime f ({term}) encBool := by\n  sorry\n\n")


def violations(source: str) -> dict[str, list[str]]:
    """The violations of a module, as `term -> declaration names`."""
    return {v.term: [name for name, _ in v.declarations]
            for v in c.module_violations(c.public_declarations(HEADER + source))}


class RuleTests(unittest.TestCase):
    def test_three_declarations_are_a_violation_and_two_are_not(self) -> None:
        self.assertEqual(violations(theorem("a") + theorem("b")), {})
        self.assertEqual(violations(theorem("a") + theorem("b") + theorem("c")),
                         {TERM: ["a", "b", "c"]})

    def test_uses_in_one_declaration_count_once(self) -> None:
        twice = (f"theorem a (f : ℕ × List Bool → Bool) :\n    ComputableInPolyTime f ({TERM})\n"
                 f"      encBool ∧ ComputableInPolyTime f ({TERM}) encBool := sorry\n\n")
        self.assertEqual(violations(twice + theorem("b")), {})

    def test_single_combinator_applications_are_not_compound(self) -> None:
        flat = "encProd encNat encNat"
        self.assertEqual(violations("".join(theorem(n, flat) for n in "abcde")), {})
        # The inner combinator must be an argument of the outer one, not of another function.
        indirect = "encProd encNat (encCSP (encOption encBool) encNat)"
        self.assertEqual(violations("".join(theorem(n, indirect) for n in "abc")), {})

    def test_whitespace_and_comments_do_not_matter(self) -> None:
        spaced = "encProd  encNat\n      ( encList /- bits -/ encBool )"
        self.assertEqual(violations(theorem("a") + theorem("b", spaced) + theorem("c")),
                         {TERM: ["a", "b", "c"]})

    def test_local_variables_are_compared_up_to_renaming(self) -> None:
        source = "".join(
            f"theorem {n} ({e} : σ ↪ List Bool) (f : σ × Option Bool → σ) :\n"
            f"    ComputableInPolyTime f (encProd {e} (encOption encBool)) {e} := sorry\n\n"
            for n, e in (("a", "encS"), ("b", "encT"), ("c", "e")))
        self.assertEqual(violations(source), {"encProd ?1 (encOption encBool)": ["a", "b", "c"]})
        # Without binders the names are constants, which differ.
        self.assertEqual(violations(source.replace("(encS : σ ↪ List Bool) ", "")), {})

    def test_names_bound_inside_the_type_are_local(self) -> None:
        forall = "".join(
            f"theorem {n} : ∀ ({e} : ℕ ↪ List Bool),\n"
            f"    encProd {e} (encOption encBool) = encProd {e} (encOption encBool) := by\n"
            "  intro; rfl\n\n" for n, e in (("a", "ea"), ("b", "eb"), ("c", "ec")))
        lam = "".join(
            f"theorem {n} : P (fun ({e} : ℕ ↪ List Bool) => encProd {e} (encOption encBool)) :=\n"
            "  sorry\n\n" for n, e in (("a", "ea"), ("b", "eb"), ("c", "ec")))
        arrow = "".join(
            f"theorem {n} : ({e} : ℕ ↪ List Bool) → P (encProd {e} (encOption encBool)) :=\n"
            "  sorry\n\n" for n, e in (("a", "ea"), ("b", "eb"), ("c", "ec")))
        for source in (forall, lam, arrow):
            with self.subTest(source=source.split(":=")[0]):
                self.assertEqual(violations(source),
                                 {"encProd ?1 (encOption encBool)": ["a", "b", "c"]})

    def test_values_and_binder_types_see_the_outer_scope(self) -> None:
        # In `let e := e; e` the value is the outer `e`; in `fun (e : T e) => e`, so is the type.
        let = "".join(
            f"theorem {n} ({o} : ℕ ↪ List Bool) :\n"
            f"    encProd {o} (encList (let {i} := {o}; {i})) =\n"
            f"      encProd {o} (encList (let {i} := {o}; {i})) := rfl\n\n"
            for n, o, i in (("a", "e", "e"), ("b", "x", "y"), ("c", "z", "w")))
        lam = "".join(
            f"theorem {n} ({o} : ℕ ↪ List Bool) :\n"
            f"    P (encProd {o} (encList (g fun ({i} : T {o}) => {i}))) := sorry\n\n"
            for n, o, i in (("a", "e", "e"), ("b", "x", "y"), ("c", "z", "w")))
        # A `let` on its own line binds from the next line at its column; a value continued on
        # more indented lines does not see the name (here a constant `k`).
        body = "".join(
            f"theorem {n} :\n    let {k} := 0\n    P (encProd {k} (encOption encBool)) := sorry\n\n"
            for n, k in (("a", "k"), ("b", "m"), ("c", "j")))
        value = "".join(
            f"theorem {n} :\n    let {k} :=\n      f (encProd k (encOption encBool))\n"
            "    True := sorry\n\n" for n, k in (("a", "k"), ("b", "m"), ("c", "j")))
        for source, term in ((let, "encProd ?1 (encList (let ?2 := ?1; ?2))"),
                             (lam, "encProd ?1 (encList (g fun (?2 : T ?1) => ?2))"),
                             (body, "encProd ?1 (encOption encBool)"),
                             (value, "encProd k (encOption encBool)")):
            with self.subTest(term=term):
                self.assertEqual(violations(source), {term: ["a", "b", "c"]})

    def test_binder_scopes_end_with_their_brackets(self) -> None:
        # Outside `(∀ e, …)`, `e` is a constant again.
        scoped = (lambda n: f"theorem {n} : (∀ e : ℕ ↪ List Bool, True) ∧\n"
                  "    P (encProd e (encOption encBool)) := sorry\n\n")
        bound = ("theorem c : ∀ e : ℕ ↪ List Bool, P (encProd e (encOption encBool)) :=\n"
                 "  sorry\n\n")
        self.assertEqual(violations(scoped("a") + scoped("b") + bound), {})
        self.assertEqual(violations(scoped("a") + scoped("b") + scoped("c")),
                         {"encProd e (encOption encBool)": ["a", "b", "c"]})

    def test_inner_binders_shadow_outer_ones(self) -> None:
        def decl(n: str, outer: str, inner: str, use: str) -> str:
            return (f"theorem {n} ({outer} : ℕ ↪ List Bool) :\n"
                    f"    P (encProd {outer} (encList (g fun {inner} => {use}))) := sorry\n\n")
        # `fun e => e` binds a new `e`, so a, b and d spell the same term; c uses the outer one.
        source = (decl("a", "e", "e", "e") + decl("b", "x", "y", "y")
                  + decl("c", "e", "y", "e") + decl("d", "e", "z", "z"))
        self.assertEqual(violations(source),
                         {"encProd ?1 (encList (g fun ?2 => ?2))": ["a", "b", "d"]})

    def test_bound_names_that_are_not_encodings(self) -> None:
        term = lambda k: f"encProd (encFinite (Fin {k})) (encList encBool)"  # noqa: E731
        source = "".join(f"theorem {n} : ∀ {k} : ℕ, P ({term(k)}) := sorry\n\n"
                         for n, k in (("a", "k"), ("b", "m"), ("c", "j")))
        self.assertEqual(violations(source),
                         {"encProd (encFinite (Fin ?1)) (encList encBool)": ["a", "b", "c"]})
        # The same name, used freely (a constant `k`), is a different term.
        free = f"theorem d : P ({term('k')}) := sorry\n\n"
        self.assertEqual(violations(source.split("theorem c")[0] + free), {})

    def test_section_variables_are_local(self) -> None:
        source = ("variable {σ : Type} (encS : σ ↪ List Bool)\n\n"
                  + "".join(theorem(n, "encProd encS (encOption encBool)") for n in "abc"))
        self.assertEqual(violations(source), {"encProd ?1 (encOption encBool)": ["a", "b", "c"]})

    def test_restated_input_encodings_count(self) -> None:
        bound = (lambda n: f"theorem {n} (encS : σ ↪ List Bool) :\n"
                 "    ComputableInSpace M.next encS encS\n"
                 "      fun p => (encProd encS (encOption encBool) p).length := sorry\n\n")
        self.assertEqual(violations(bound("a") + bound("b") + bound("c")),
                         {"encProd ?1 (encOption encBool)": ["a", "b", "c"]})

    def test_private_and_non_public_declarations_do_not_count(self) -> None:
        source = theorem("a") + theorem("b") + theorem("c", prefix="private ")
        self.assertEqual(violations(source), {})
        # Outside a `public section`, only declarations marked `public` count.
        outside = ("end\n\n" + theorem("c") + theorem("d", prefix="public ")
                   + theorem("e", prefix="@[simp] public "))
        self.assertEqual(violations(theorem("a") + theorem("b") + outside),
                         {TERM: ["a", "b", "d", "e"]})
        # `public meta section` enters a public scope via `proof_lengths.command_starts`.
        meta_sec = ("module\n-- upstream: candidate\n\npublic meta section\n\n"
                    + theorem("a") + theorem("b") + theorem("c") + "end\n")
        self.assertEqual([d.name for d in c.public_declarations(meta_sec)], ["a", "b", "c"])

    def test_internal_namespaces_do_not_count(self) -> None:
        internal = "namespace Foo.Internal\n\n" + theorem("c") + "end Foo.Internal\n\n"
        self.assertEqual(violations(theorem("a") + theorem("b") + internal), {})
        self.assertEqual(violations(theorem("a") + theorem("b") + theorem("Internal.c")), {})
        # `end Foo.Internal` closes both scopes.
        self.assertEqual(violations(theorem("a") + theorem("b") + internal + theorem("d")),
                         {TERM: ["a", "b", "d"]})

    def test_bodies_and_proofs_do_not_count(self) -> None:
        source = (f"/-- Named. -/\nabbrev encNamed : ℕ × List Bool ↪ List Bool := {TERM}\n\n"
                  f"def encOther : ℕ × List Bool ↪ List Bool :=\n  {TERM}\n\n"
                  f"theorem t : encNamed = {TERM} := by\n  show {TERM} = {TERM}\n  rfl\n\n"
                  + theorem("a"))
        self.assertEqual(violations(source), {})

    def test_structure_fields_count(self) -> None:
        source = (f"structure S (enc : σ ↪ List Bool) : Prop where\n"
                  f"  /-- First. -/\n"
                  f"  first : ComputableInPolyTime g ({TERM}) encBool\n"
                  f"  second (n : ℕ) :\n    ComputableInPolyTime g ({TERM}) encBool\n\n"
                  + theorem("a"))
        self.assertEqual(violations(source), {TERM: ["S.first", "S.second", "a"]})

    def test_an_outer_term_is_reported_instead_of_its_parts(self) -> None:
        outer = f"encProd encUnary ({TERM})"
        self.assertEqual(violations("".join(theorem(n, outer) for n in "abc")),
                         {outer: ["a", "b", "c"]})
        # The inner term is reported too when it is repeated on its own.
        both = "".join(theorem(n, outer) for n in "abc") + "".join(theorem(n) for n in "xyz")
        self.assertEqual(violations(both), {outer: ["a", "b", "c"], TERM: ["x", "y", "z"]})

    def test_dependent_pairs_are_combinators(self) -> None:
        def sigma(name: str, term: str) -> str:
            return (f"theorem {name} (f : (Σ n, Fin n) → Bool) :\n"
                    f"    ComputableInPolyTime f ({term}) encBool := sorry\n\n")
        # A combinator as the index encoding, or `encSigma` inside one, makes it compound. The
        # family's bound name is reported as `?1`.
        index = "encSigma (encList encBool) (fun n => encFinEnum (Fin n))"
        self.assertEqual(violations("".join(sigma(n, index) for n in "abc")),
                         {index.replace(" n", " ?1"): ["a", "b", "c"]})
        inner = "encList (encSigma encUnary (fun n => encFinEnum (Fin n)))"
        self.assertEqual(violations("".join(sigma(n, inner) for n in "abc")),
                         {inner.replace(" n", " ?1"): ["a", "b", "c"]})
        flat = "encSigma encUnary (fun n => encFinEnum (Fin n))"
        self.assertEqual(violations("".join(sigma(n, flat) for n in "abcde")), {})

    def test_combinators_are_defined(self) -> None:
        self.assertEqual(
            c.COMBINATORS,
            {name: len(explicit) for name, (_, explicit, _) in c.COMBINATOR_SPECS.items()},
        )
        root = pathlib.Path(c.ROOT, "CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings")
        files = {p: p.read_text(encoding="utf-8") for p in sorted(root.rglob("*.lean"))}
        source = "\n".join(files.values())
        exported = set(" ".join(re.findall(r"^export Cslib\.Encoding \(([^)]*)\)", source,
                                           re.M)).split())
        renamed = dict(re.findall(r"addAlias · `Turing\.MultiTapeTM\.(\w+)\s+`[\w.]*?(\w+)\)",
                                  source))
        cslib_basic = pathlib.Path(c.ROOT, ".lake/packages/cslib/Cslib/Computability/Encoding/Basic.lean")
        cslib_source = cslib_basic.read_text(encoding="utf-8") if cslib_basic.is_file() else None

        def check_definition(name: str, text: str) -> None:
            implicit_arity, explicit_params, implicit_names = c.COMBINATOR_SPECS[name]
            definition = re.search(rf"\b(?:def|abbrev) {name}\b((?:\s*(?:\{{[^}}]*\}}|\([^)]*\)|\[[^\]]*\]))*)",
                                   text)
            self.assertIsNotNone(definition)
            header = definition[1]
            found_explicit = tuple(re.findall(r"\(([^\W\d][\w'!?]*)\s*:", header))
            self.assertEqual(found_explicit, explicit_params)
            # Check implicit parameter names and counts from the `def` header + preceding `variable`s.
            header_implicits = re.findall(r"\{([^}]*)\}", header)
            before_vars = re.findall(r"^variable\b([^\n]*)", text[:definition.start()], re.M)
            var_implicits: dict[str, str] = {}
            var_instances = 0
            for vline in before_vars:
                for grp in re.findall(r"\{([^}]*)\}", vline):
                    lhs, _, rhs = grp.partition(":")
                    for p in lhs.split():
                        var_implicits[p] = rhs
                var_instances += len(re.findall(r"\[[^\]]*\]", vline))
            for grp in header_implicits:
                lhs, _, rhs = grp.partition(":")
                for p in lhs.split():
                    var_implicits.setdefault(p, rhs)
            # Implicit variables mentioned in the signature (directly or via another bound variable's type).
            sig_line_end = text.find(":=", definition.start())
            if sig_line_end < 0:
                sig_line_end = text.find("where", definition.start())
            sig_text = text[definition.start():sig_line_end]
            used_implicits = {
                p for p in var_implicits if re.search(rf"(?<![\w']){re.escape(p)}(?![\w'])", sig_text)
            }
            changed = True
            while changed:
                changed = False
                for p in list(used_implicits):
                    for q in var_implicits:
                        if q not in used_implicits and re.search(
                                rf"(?<![\w']){re.escape(q)}(?![\w'])", var_implicits[p]):
                            used_implicits.add(q)
                            changed = True
            self.assertEqual(used_implicits, set(implicit_names))
            self.assertEqual(len(used_implicits) + var_instances, implicit_arity)

        for name, arity in c.COMBINATORS.items():
            with self.subTest(name=name):
                if name in renamed:  # a second name of a combinator
                    self.assertEqual(c.COMBINATOR_SPECS[renamed[name]], c.COMBINATOR_SPECS[name])
                    continue
                if name in exported:  # defined in cslib, where Lean checks that it exists
                    if cslib_source is not None:
                        check_definition(name, cslib_source)
                    continue
                defining = [txt for txt in files.values() if re.search(rf"\b(?:def|abbrev) {name}\b", txt)]
                self.assertEqual(len(defining), 1)
                check_definition(name, defining[0])

    def test_named_implicit_and_explicit_at_combinators(self) -> None:
        # Named implicit arguments `(Index := ...)` / `(α := ...)` (leading, middle, or trailing)
        # must not consume positional combinator arguments; named explicit arguments `(enc := ...)`
        # / `(enc₂ := ...)` count against explicit arity; and `@enc…` heads stop at exact full arity.
        for term in (
            "encPi (Index := Fin k) (encOption encBool)",
            "encPi (encOption encBool) (Index := Fin 3)",
            "encPi (Index := Fin 3) (encOption encBool) (Value := Option Bool)",
            "encProd (α := Nat) encNat (encOption encBool)",
            "encProd encNat (β := Option Bool) (encOption encBool)",
            "encProd (α := Nat) (β := Option Bool) encNat (encOption encBool)",
            "encProd (enc₂ := encOption encBool) encNat",
            "encProd (α := Nat) (enc₁ := encNat) (enc₂ := encOption encBool) (β := Option Bool)",
            "encDelimited (enc := encOption encBool)",
            "encProd encNat (@encOption Bool encBool)",
            "encProd encNat (@Turing.MultiTapeTM.encOption _ encBool)",
            "encList (encPi (Index := Fin 3) encBool)",
            "@encOption (Option Bool) (encOption encBool)",
            "@encProd Nat (Option Bool) encNat (@encOption Bool encBool)",
            "@encPi (Fin 3) (Option Bool) _ (encOption encBool)",
        ):
            with self.subTest(term=term):
                self.assertEqual(violations("".join(theorem(n, term) for n in "abc")),
                                 {term: ["a", "b", "c"]})

        # `@encDelimited` and named-explicit `encDelimited (enc := encId)` must stop before a
        # trailing value argument `(encOption encBool none)` (no false positive!).
        for expr in (
            "@encDelimited (List Bool) encId (encOption encBool none) = []",
            "encDelimited (enc := encId) (encOption encBool none) = []",
        ):
            with self.subTest(non_compound_value=expr):
                src = "".join(f"theorem {n} : {expr} := sorry\n\n" for n in "abc")
                self.assertEqual(violations(src), {})

        # `@encProd` applied to 3 different encoded values must stop at full arity 4 and flag all 3!
        applied_at = "".join(
            f"theorem {n} : @encProd Nat (Option Bool) encNat (encOption encBool) {val} = [] := sorry\n\n"
            for n, val in (("a", "(0, none)"), ("b", "(1, some true)"), ("c", "(2, none)"))
        )
        self.assertEqual(
            violations(applied_at),
            {"@encProd Nat (Option Bool) encNat (encOption encBool)": ["a", "b", "c"]},
        )

        # Named-explicit `encProd (enc₂ := encOption encBool) encNat` applied to 3 different values
        # must also stop before the value and flag all 3.
        applied_named = "".join(
            f"theorem {n} : encProd (enc₂ := encOption encBool) encNat {val} = [] := sorry\n\n"
            for n, val in (("a", "(0, none)"), ("b", "(1, some true)"), ("c", "(2, none)"))
        )
        self.assertEqual(
            violations(applied_named),
            {"encProd (enc₂ := encOption encBool) encNat": ["a", "b", "c"]},
        )

        # Non-compound `encPi (Index := Fin 3) encBool` must parse its full span without flagging.
        sig = " : P (encPi (Index := Fin 3) encBool)"
        terms = [(sig[s:e], count, comp) for s, e, count, comp in c.encoding_terms(sig)]
        self.assertEqual(terms, [("encPi (Index := Fin 3) encBool", 1, False)])
        self.assertEqual(violations("".join(theorem(n, "encPi (Index := Fin 3) encBool") for n in "abc")),
                         {})
        # Indirect `@encCSP` wrapping a combinator remains non-compound.
        self.assertEqual(
            violations("".join(theorem(n, "encProd encNat (@encCSP _ (encOption encBool))") for n in "abc")),
            {},
        )

    def test_untyped_binders_and_defaults_in_binder_names(self) -> None:
        self.assertEqual(c.binder_names("variable {e}", True), {"e"})
        self.assertEqual(c.binder_names("{a b} (c) ⦃d⦄ {{f}} : True", True),
                         {"a", "b", "c", "d", "f"})
        # Default values `(x := v)` bind `x` without swallowing `v`.
        self.assertEqual(c.binder_names("(e := encBool) (a b := 0) : True", True), {"e", "a", "b"})
        # Both 0-ary `[MyClass]` and parameterized `[DecidableEq α]` instance binders without `:`
        # are anonymous typeclass instances, not variable binders; named `[inst : MyClass]` binds `inst`.
        self.assertEqual(
            c.binder_names("[MyClass] [DecidableEq α] [Fintype ι] @[expose] : True", True),
            set(),
        )
        self.assertEqual(c.binder_names("[inst : MyClass] : True", True), {"inst"})
        # `extends` ends the structure parameter list.
        self.assertEqual(
            c.binder_names("(α : Type) extends Bar (encProd encNat encBool)", True),
            {"α"},
        )
        # Untyped `variable {e}` normalizes `e` to `?1` in signatures.
        src = ("variable {e}\n\n"
               + "".join(theorem(n, "encProd e (encOption encBool)") for n in "abc"))
        self.assertEqual(violations(src), {"encProd ?1 (encOption encBool)": ["a", "b", "c"]})
        # Untyped declaration binder `{e}` also normalizes to `?1`.
        decl_src = "".join(
            f"theorem {n} {{e}} : P (encProd e (encOption encBool)) := sorry\n\n" for n in "abc"
        )
        self.assertEqual(violations(decl_src), {"encProd ?1 (encOption encBool)": ["a", "b", "c"]})
        # 0-ary typeclass `[MyClass]` does NOT normalize `MyClass` as a local variable.
        class_src = "".join(
            f"theorem {n} [MyClass] : P (encProd MyClass (encOption encBool)) := sorry\n\n"
            for n in "abc"
        )
        self.assertEqual(violations(class_src),
                         {"encProd MyClass (encOption encBool)": ["a", "b", "c"]})
        # Custom `enc_structure` following `variable` must not leak its parameters into `scope.variables`.
        enc_struct_src = (
            "variable {E : Type}\n\n"
            "enc_structure encPort (encE : E ↪ List Bool) : Port E where\n"
            "  edge : encE, dir : encBool\n\n"
            + "".join(theorem(n, "encProd encPort (encOption encBool)") for n in "abc")
        )
        self.assertEqual(violations(enc_struct_src),
                         {"encProd encPort (encOption encBool)": ["a", "b", "c"]})

    def test_real_witness_encpi_named_implicit_parses_full_term(self) -> None:
        path = pathlib.Path(c.ROOT, "CslibFrontier/Computability/PCP/Encoded/Witness.lean")
        if not path.is_file():
            self.skipTest(f"{path} not present")
        decls = c.public_declarations(path.read_text(encoding="utf-8"))
        by_name = {d.name: d for d in decls}
        self.assertIn("isPolyTime_ofCompactCNFLabels", by_name)
        sig = by_name["isPolyTime_ofCompactCNFLabels"].signature
        frags = [sig[s:e].strip() for s, e, _, _ in c.encoding_terms(sig)]
        self.assertIn("encPi (Index := Fin 3) encBool", frags)
        self.assertIn("encList (encPi (Index := Fin 3) encBool)", frags)

    def test_multiline_and_universe_prefixes_recover_declarations(self) -> None:
        src = (
            "omit [DecidableEq α]\n  [Fintype α] in\n" + theorem("a")
            + "universe u in\n/-- doc -/\n" + theorem("b")
            + "attribute [local simp] foo\n  bar in\n" + theorem("c")
            + "local open Classical in\n" + theorem("d")
            + "scoped open Nat in\n" + theorem("e")
            + "include h1\n  h2 in\n" + theorem("f")
            + "set_option maxHeartbeats\n  400000 in\n" + theorem("g")
        )
        self.assertEqual(violations(src), {TERM: ["a", "b", "c", "d", "e", "f", "g"]})
        # Depth > 0 `in` inside `variable` and a column-0 non-`in` command after `variable`
        # must NOT be mistaken for a `… in` prefix.
        standalone = (
            "variable (e : ℕ ↪ List Bool) (h : let x := 0 in x = 0)\n\n"
            "enc_structure encPort (encE : ℕ ↪ List Bool) : Port where\n"
            "  edge : let y := 0 in y\n\n"
            + "".join(theorem(n, "encProd e (encOption encBool)") for n in "abc")
        )
        self.assertEqual(violations(standalone), {"encProd ?1 (encOption encBool)": ["a", "b", "c"]})


class RatchetTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.baseline = self.root / "baseline.json"
        self.module = self.root / "CslibFrontier/Area/A.lean"
        self.module.parent.mkdir(parents=True)
        self.write("abc")
        # Not checked: an `Internal` module, the tests and sources outside `CslibFrontier/`.
        for rel in ("CslibFrontier/Area/Internal/B.lean", "CslibFrontierTests/C.lean",
                    "guide/D.lean"):
            path = self.root / rel
            path.parent.mkdir(parents=True)
            path.write_text(HEADER + "".join(theorem(n) for n in "abc"))

    def write(self, names: str) -> None:
        self.module.write_text(HEADER + "".join(theorem(n) for n in names))

    def run_main(self, baseline: dict | None, *flags: str) -> tuple[int, str, str]:
        """Run the check in the whole tree (`--all`) unless `flags` choose another scope."""
        if baseline is not None:
            self.baseline.write_text(json.dumps(baseline))
        scope = [] if {"--base", "--report", "--list"} & set(flags) else ["--all"]
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = c.main(["--root", str(self.root), "--baseline", str(self.baseline), *scope,
                           *flags])
        return code, out.getvalue(), err.getvalue()

    def test_at_the_baseline_passes(self) -> None:
        code, out, _ = self.run_main({"CslibFrontier/Area/A.lean": {TERM: 3}})
        self.assertEqual(code, 0)
        self.assertIn("1 repeated compound encoding(s) in 1 module(s); every module matches", out)

    def test_a_new_violation_fails_with_its_declarations(self) -> None:
        code, _, err = self.run_main({})
        self.assertEqual(code, 1)
        self.assertIn(f"CslibFrontier/Area/A.lean: `{TERM}` in 3 public signatures:", err)
        self.assertIn("CslibFrontier/Area/A.lean:8: a", err)
        self.assertIn("documented reducible `abbrev`", err)
        self.assertEqual(self.run_main(None)[0], 1)  # a missing baseline allows nothing

    def test_growth_fails(self) -> None:
        self.write("abcd")
        code, _, err = self.run_main({"CslibFrontier/Area/A.lean": {TERM: 3}})
        self.assertEqual(code, 1)
        self.assertIn("in 4 public signatures, baseline 3", err)

    def test_shrinking_and_vanished_entries_are_stale(self) -> None:
        for names, count in (("abc", 3), ("ab", 0)):
            with self.subTest(names=names):
                self.write(names)
                code, _, err = self.run_main({"CslibFrontier/Area/A.lean": {TERM: 4}})
                self.assertEqual(code, 1)
                self.assertIn("the baseline is stale", err)
                self.assertIn(f"`{TERM}` in {count} public signature(s), baseline 4", err)

    def test_update_lowers_the_baseline(self) -> None:
        self.write("ab")
        code, out, _ = self.run_main({"CslibFrontier/Area/A.lean": {TERM: 3}}, "--update-baseline")
        self.assertEqual(code, 0)
        self.assertIn("0 repeated compound encoding(s)", out)
        self.assertEqual(json.loads(self.baseline.read_text()), {})
        self.assertEqual(self.run_main(None)[0], 0)

    def test_update_refuses_growth_unless_allowed(self) -> None:
        code, _, err = self.run_main({}, "--update-baseline")
        self.assertEqual(code, 1)
        self.assertIn("--allow-increase", err)
        self.assertEqual(json.loads(self.baseline.read_text()), {})
        code, _, _ = self.run_main(None, "--update-baseline", "--allow-increase")
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(self.baseline.read_text()),
                         {"CslibFrontier/Area/A.lean": {TERM: 3}})

    def test_malformed_baseline_is_refused(self) -> None:
        for bad in ([], {"CslibFrontier/Area/A.lean": 3}, {"CslibFrontier/Area/A.lean": {TERM: 2}}):
            with self.subTest(bad=bad), self.assertRaises(SystemExit):
                self.run_main(bad)

    def test_summary(self) -> None:
        code, out, _ = self.run_main(None, "--summary")
        self.assertEqual(code, 0)
        self.assertIn("1 repeated compound encoding(s) in 1 module(s), spelled out in 3", out)
        self.assertIn("Area\t1\t1", out)
        self.assertIn("1\t3\tCslibFrontier/Area/A.lean", out)

    def test_negative_summary_rejected(self) -> None:
        with self.assertRaises(ValueError):
            c.summary({"CslibFrontier/Area/A.lean": {TERM: 3}}, -1)
        with self.assertRaises(SystemExit) as raised:
            self.run_main(None, "--summary", "-1")
        self.assertEqual(raised.exception.code, 2)

    def test_list_ignores_the_baseline_and_always_succeeds(self) -> None:
        for baseline in ({"CslibFrontier/Area/A.lean": {TERM: 3}}, {}, None):
            with self.subTest(baseline=baseline):
                code, out, err = self.run_main(baseline, "--list")
                self.assertEqual((code, err), (0, ""))
                self.assertIn(f"CslibFrontier/Area/A.lean: `{TERM}` in 3 public signatures:", out)
                self.assertIn("CslibFrontier/Area/A.lean:8: a", out)
                self.assertNotIn("baseline 3", out)
                self.assertIn("1 repeated compound encoding(s) in 1 of 1 checked module(s), and "
                              "0 local notation(s)", out)
                self.assertNotIn("Internal", out)
        self.assertEqual(self.run_main({}, "--all")[0], 1)  # the same tree fails enforcement

    def test_list_restricts_to_a_path_prefix(self) -> None:
        other = self.root / "CslibFrontier/Areas/B.lean"
        other.parent.mkdir(parents=True)
        other.write_text(HEADER + "".join(theorem(n) for n in "xyz"))
        for prefix, shown, status in (
                ("CslibFrontier/Area", "A.lean", "1 repeated compound encoding(s) in 1 of 1 checked "
                                              "module(s) under CslibFrontier/Area,"),
                ("./CslibFrontier/Areas/", "B.lean", "in 1 of 1 checked module(s) under"),
                ("CslibFrontier/Area/A.lean", "A.lean", "in 1 of 1 checked module(s) under"),
                ("CslibFrontier/Are", None, "0 repeated compound encoding(s) in 0 of 0 checked"),
                ("", "A.lean", "2 repeated compound encoding(s) in 2 of 2 checked module(s), and")):
            with self.subTest(prefix=prefix):
                code, out, _ = self.run_main(None, "--list", prefix)
                self.assertEqual(code, 0)
                self.assertIn(status, out)
                for name in ("A.lean", "B.lean"):
                    (self.assertIn if name == shown or not prefix else self.assertNotIn)(
                        f"{name}: `{TERM}`", out)

    def test_list_reports_local_notations_for_compound_encodings(self) -> None:
        self.module.write_text(
            HEADER + f'/-- A doc. -/\nlocal notation "encX" =>\n  {TERM}\n\n'
            'local notation "encY" => encProd encNat encBool\n'
            'notation "encZ" => encProd encNat (encList encBool)\n'
            'namespace Internal\nlocal notation "encW" => encList (encList encBool)\nend Internal\n'
            'local notation "encV" e => encProd e (encOption encBool)\n'
            "theorem a : True := trivial\n")
        code, out, _ = self.run_main(None, "--list")
        self.assertEqual(code, 0)
        self.assertIn(f'CslibFrontier/Area/A.lean:9: local notation "encX" => {TERM}\n', out)
        self.assertIn('CslibFrontier/Area/A.lean:17: local notation "encV" e => '
                      "encProd e (encOption encBool)\n", out)
        for name in ("encY", "encZ", "encW"):
            self.assertNotIn(name, out)
        self.assertIn("0 repeated compound encoding(s) in 0 of 1 checked module(s), and 2 local "
                      "notation(s)", out)
        code, _, err = self.run_main({}, "--all")
        self.assertEqual(code, 1)
        self.assertIn('AGENTS.md, "Encodings in statements", rule 3', err)
        self.assertIn(f'CslibFrontier/Area/A.lean:9: local notation "encX" => {TERM}', err)
        self.assertIn('CslibFrontier/Area/A.lean:17: local notation "encV" e => '
                      "encProd e (encOption encBool)", err)
        for name in ("encY", "encZ", "encW"):
            self.assertNotIn(name, err)
        # `--update-baseline` (even with `--allow-increase`) refuses compound-encoding local
        # notations and never records them in the baseline.
        for extra in ((), ("--allow-increase",)):
            with self.subTest(extra=extra):
                code, _, err = self.run_main({}, "--update-baseline", *extra)
                self.assertEqual(code, 1)
                self.assertIn('AGENTS.md, "Encodings in statements", rule 3', err)
                self.assertEqual(json.loads(self.baseline.read_text()), {})

    def test_list_combines_with_no_other_mode(self) -> None:
        for flags in (("--all",), ("--report",), ("--base", "origin/main"), ("--update-baseline",),
                      ("--update-baseline", "--allow-increase"), ("--summary",)):
            with self.subTest(flags=flags), self.assertRaises(SystemExit) as raised:
                self.run_main({}, "--list", *flags)
            self.assertEqual(raised.exception.code, 2)



class ScopeTests(unittest.TestCase):
    """A pull request enforces the baseline only in the modules it changes; merge groups and
    pushes only report."""

    OTHER = "encProd encUnary (encList encBool)"

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.baseline = self.root / "baseline.json"
        self.write("CslibFrontier/Area/A.lean", "abc")
        # `main` holds one more use in B than the baseline records: drift from a merge.
        self.write("CslibFrontier/Other/B.lean", "abcd")
        self.entries = {"CslibFrontier/Area/A.lean": {TERM: 3}, "CslibFrontier/Other/B.lean": {TERM: 3}}
        self.baseline.write_text(json.dumps(self.entries))
        for args in (("init", "-q"), ("config", "user.name", "Fixture"),
                     ("config", "user.email", "fixture@example.invalid"), ("add", "."),
                     ("commit", "-qm", "base"), ("update-ref", "refs/remotes/origin/main", "HEAD")):
            subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)

    def write(self, rel: str, names: str, term: str = TERM) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(HEADER + "".join(theorem(n, term) for n in names))

    def run_main(self, *flags: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = c.main(["--root", str(self.root), "--baseline", str(self.baseline), *flags])
        return code, out.getvalue(), err.getvalue()

    def test_a_new_violation_in_a_changed_module_fails(self) -> None:
        module = self.root / "CslibFrontier/Area/A.lean"
        module.write_text(module.read_text() + "".join(theorem(n, self.OTHER) for n in "xyz"))
        code, _, err = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn(f"CslibFrontier/Area/A.lean: `{self.OTHER}` in 3 public signatures:", err)
        self.assertNotIn("B.lean", err)

    def test_an_unchanged_module_above_the_baseline_is_only_reported(self) -> None:
        self.write("CslibFrontier/Area/C.lean", "a")  # a change that adds no violation
        code, out, err = self.run_main()
        self.assertEqual((code, err), (0, ""))
        self.assertIn("Not enforced: 1 difference(s) from the baseline", out)
        self.assertEqual(self.run_main("--all")[0], 1)

    def test_a_stale_entry_in_a_changed_module_fails(self) -> None:
        self.write("CslibFrontier/Area/A.lean", "ab")
        code, _, err = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn("the baseline is stale", err)
        self.assertIn(f"CslibFrontier/Area/A.lean: `{TERM}` in 0 public signature(s), baseline 3",
                      err)
        # Deleting a module touches it too.
        (self.root / "CslibFrontier/Area/A.lean").unlink()
        self.assertEqual(self.run_main()[0], 1)

    def test_a_stale_entry_in_an_unchanged_module_is_only_reported(self) -> None:
        self.entries["CslibFrontier/Other/B.lean"] = {TERM: 5}
        self.baseline.write_text(json.dumps(self.entries))
        self.write("CslibFrontier/Area/C.lean", "a")
        code, out, _ = self.run_main()
        self.assertEqual(code, 0)
        self.assertIn("Not enforced: 1 difference(s)", out)

    def test_report_mode_always_succeeds(self) -> None:
        self.write("CslibFrontier/Area/A.lean", "ab")
        self.write("CslibFrontier/Area/C.lean", "xyz", self.OTHER)
        code, out, err = self.run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn(f"CslibFrontier/Area/C.lean: `{self.OTHER}` in 3 public signatures:", out)
        self.assertIn("Stale baseline entries:", out)
        self.assertIn("report only, nothing is enforced", out)

    def test_update_rewrites_only_the_changed_modules(self) -> None:
        self.write("CslibFrontier/Area/A.lean", "ab")
        code, out, _ = self.run_main("--update-baseline")
        self.assertEqual(code, 0)
        self.assertIn("for 1 changed module(s)", out)
        self.assertEqual(json.loads(self.baseline.read_text()),
                         {"CslibFrontier/Other/B.lean": {TERM: 3}})
        self.assertEqual(self.run_main()[0], 0)

    def test_compound_local_notations_enforced_in_scope_and_reported_in_report_mode(self) -> None:
        # A compound-encoding `local notation` in a changed module fails `--base`, while `--report`
        # prints it and still exits 0.
        module = self.root / "CslibFrontier/Area/A.lean"
        module.write_text(module.read_text() + f'\nlocal notation "encX" => {self.OTHER}\n')
        code, _, err = self.run_main()
        self.assertEqual(code, 1)
        self.assertIn('AGENTS.md, "Encodings in statements", rule 3', err)
        self.assertIn(f'CslibFrontier/Area/A.lean:21: local notation "encX" => {self.OTHER}', err)
        code, out, err = self.run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn(f'CslibFrontier/Area/A.lean:21: local notation "encX" => {self.OTHER}', out)
        self.assertIn("1 local notation(s) that abbreviate a compound encoding; report only", out)

    def test_unchanged_module_local_notation_is_only_reported_under_base(self) -> None:
        other = self.root / "CslibFrontier/Other/B.lean"
        other.write_text(HEADER + f'local notation "encX" => {self.OTHER}\n')
        del self.entries["CslibFrontier/Other/B.lean"]
        self.baseline.write_text(json.dumps(self.entries))
        subprocess.run(["git", "add", "."], cwd=self.root, check=True, capture_output=True)
        subprocess.run(["git", "commit", "-qm", "base-with-notation"], cwd=self.root, check=True,
                       capture_output=True)
        subprocess.run(["git", "update-ref", "refs/remotes/origin/main", "HEAD"], cwd=self.root,
                       check=True, capture_output=True)
        self.write("CslibFrontier/Area/C.lean", "a")
        code, out, err = self.run_main()
        self.assertEqual((code, err), (0, ""))
        self.assertIn("Not enforced: 1 compound-encoding local notation(s)", out)
        self.assertEqual(self.run_main("--all")[0], 1)
        # `--update-baseline` on the changed module succeeds and does not record the notation.
        code, _, _ = self.run_main("--update-baseline")
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(self.baseline.read_text()),
                         {"CslibFrontier/Area/A.lean": {TERM: 3}})


if __name__ == "__main__":
    unittest.main()
