/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.Periodicity
import CslibFrontier.Foundations.Combinatorics.Words.Primitive

/-!
# Collected results: primitive roots and the Periodicity Theorem for two words
-/

register_result "words-primitive-root-uniqueness" where
  title := "Every nonempty word is a power of a unique primitive word (its primitive root)"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 2.1",
      locator := "Section 2.2, p. 335" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.primitiveRoot_eq_iff,
    Cslib.Combinatorics.Words.wordPow_eq_wordPow_iff_of_isPrimitive
  ]
  corollaries := [
    Cslib.Combinatorics.Words.exists_isPrimitive_pow
  ]
  review := .recorded
  scope := "Words.IsPrimitive: nonempty and fixed by no nontrivial rotation, equivalently \
    nonempty and not zⁿ with n ≠ 1 (isPrimitive_iff_forall_wordPow, condition (2) on p. 335). \
    Uniqueness: zⁿ = z'ᵐ with z, z' primitive and n ≠ 0 gives z = z' and n = m. The primitive \
    root ρ(w) is defined by choice for w ≠ ε (and is ε for w = ε); primitiveRoot_eq_iff says \
    that for w ≠ ε, ρ(w) = z iff z is primitive and w is a power of z, which is the existence \
    and uniqueness of the representation w = ρ(w)ⁿ. The exponent n ≥ 1 of the source is \
    forced by w ≠ ε. Existence alone (exists_isPrimitive_pow) is also registered in \
    n-codes-hierarchy; it is listed here as a corollary for navigation."

register_result "words-periodicity-theorem" where
  title := "Periodicity Theorem: u, v are powers of one word iff u^ω and v^ω share a prefix of \
    length |u| + |v| − gcd(|u|, |v|); then ρ(u) = ρ(v)"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Theorem 6.1 (Periodicity Theorem) and Corollary 6.2",
      locator := "Section 6.2, Theorem 6.1 p. 378, Corollary 6.2 p. 379" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.exists_common_root_iff_take_wordPow_eq,
    Cslib.Combinatorics.Words.primitiveRoot_eq_of_take_wordPow_eq
  ]
  review := .recorded
  scope := "The prefix of length L of u^ω is written as the prefix of length L of u^|v| \
    (wordPow u v.length), which is the prefix of u^ω of length |u||v|; for u, v ≠ ε, \
    L = |u| + |v| − gcd(|u|, |v|) ≤ |u||v|, so the take-equality says exactly that u^ω and \
    v^ω have a common prefix of length L. Theorem 6.1 is stated for all words; the source \
    assumes u, v ∈ Σ⁺, and both sides also hold when u or v is empty. 'Powers of a same word' \
    is u = tᵐ, v = tⁿ for some word t. Corollary 6.2 keeps the source hypothesis u, v ≠ ε \
    (it fails for u = ε ≠ v) and uses the primitive root Words.primitiveRoot of Theorem 2.1. \
    The proof goes through Mathlib's List.HasPeriod.gcd (Fine–Wilf) rather than the \
    position-chasing procedure printed for Theorem 6.1."

register_result "words-square-with-long-period-ends-with-cube" where
  title := "A square v² with a period q, |v| ≤ 3q, ends with a cube x³ with |x| = |v| − q"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997,
      theorem := "Lemma 6.1 (in the proof of Theorem 6.3)",
      locator := "Section 6.4, p. 386" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.exists_eq_append_cube_of_hasPeriod
  ]
  review := .recorded
  scope := "If v² has a period q (Mathlib List.HasPeriod) with |v| ≤ 3q, then v² = u x³ with \
    |x| = |v| − q (truncated subtraction). The source assumes (2/3)|v| < q < |v|; the Lean \
    statement weakens the lower bound to |v|/3 ≤ q and drops the upper bound (for q ≥ |v| \
    it holds with x = ε). The proof follows the printed one: by Fine–Wilf \
    (List.HasPeriod.gcd) v² has period |v| − q, and its suffix of length 3(|v| − q) is a cube."
