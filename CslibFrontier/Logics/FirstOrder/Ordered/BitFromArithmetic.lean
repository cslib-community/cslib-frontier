/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.DefinitionalExpansion
public import CslibFrontier.Logics.FirstOrder.Ordered.Addition
public import CslibFrontier.Logics.FirstOrder.Ordered.Basic
public import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
public import Mathlib.Data.Nat.Log

import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Definability of `BIT` from Finite Arithmetic and `FO(≤, +, ×) = FO(≤, BIT)`

On every finite ordered domain `Fin n` equipped with the purely relational finite-arithmetic
vocabulary `arithLanguage` (`≤`, ternary non-modular addition `x + y = z`, and ternary non-modular
multiplication `x * y = z`, with no primitive constants), this module constructs fixed
parameter-free first-order formulas (independent of `n`) defining:

* powers of two (`isPowTwoFormula`: `∃ k, x.val = 2 ^ k`),
* binary exponentiation (`powTwoFormula`: `y.val = 2 ^ k.val`),
* the zero-indexed bit predicate (`bitFormula`: `x.val.testBit k.val = true`),
* the ceiling base-`2` logarithm candidate predicate (`ceilLogTwoFormula`: `h.val = Nat.clog 2 n`),
* fixed integer ceiling-root candidate predicates (`ceilRootFormula m`:
  `1 ≤ t.val ∧ (t.val - 1) ^ m < n ∧ n ≤ t.val ^ m`).

Combining `bitFormula` and unique arithmetic definitions of `0`, `1`, and `max` with the existing
`FO(≤, BIT)` definitions of addition (`Ordered.addition`) and multiplication
(`Ordered.multiplication`), the module packages truth-preserving formula translations in both
directions between `arithExpansion L = L.sum arithLanguage` and `Ordered.language L` for every
vocabulary `L` on every finite domain `Fin n` with `2 ≤ n` (`arithToOrdered` and `orderedToArith`).

## Model conventions and candidate-predicate restrictions

* **Non-modular finite arithmetic (`arithLanguage`).** Addition `add x y z` means
  `x.val + y.val = z.val` in `ℕ`, and multiplication `mul x y z` means `x.val * y.val = z.val` in
  `ℕ`; out-of-range sums and products have no witness in `Fin n`. The language `arithLanguage` is
  purely relational (it includes weak order `≤` explicitly and has no primitive constants).
* **Ordered `BIT` vocabulary (`Ordered.language L`).** On `Fin n` with `2 ≤ n` (`[Fact (2 ≤ n)]`,
  matching Immerman's Proviso 1.15), `Ordered.numericLanguage` supplies weak order `≤`, zero-indexed
  `BIT`, and the nullary constants `0`, `1`, and `max`. The single-predicate definability theorems
  (`realize_isPowTwoFormula`, `realize_powTwoFormula`, `realize_bitFormula`,
  `realize_ceilLogTwoFormula`, `realize_ceilRootFormula`) hold for all `n : ℕ`; the bidirectional
  translations `realize_arithToOrdered` and `realize_orderedToArith` assume `2 ≤ n` so that `0`,
  `1`, and `max` are interpreted in `Ordered.numericStructure`.
* **Candidate restriction on logarithm and root formulas.** `ceilLogTwoFormula` and
  `ceilRootFormula m` are unary predicates on candidates in `Fin n`. For `ceilLogTwoFormula`,
  `Nat.clog 2 n < n` for every `1 ≤ n`, so a unique witness exists in `Fin n` whenever `1 ≤ n`
  (and none exists in the empty domain `Fin 0`). For `ceilRootFormula m`, a witness exists in
  `Fin n` only when the ceiling root lies strictly below `n`: in particular, no candidate in
  `Fin n` satisfies `ceilRootFormula 0`, `ceilRootFormula 1`, or `ceilRootFormula 2` on `Fin 2`
  (where `⌈√2⌉ = 2 ∉ Fin 2`).

## Main definitions

* `Cslib.Logic.FO.Ordered.ArithRel`, `Cslib.Logic.FO.Ordered.arithLanguage`,
  `Cslib.Logic.FO.Ordered.arithExpansion`, `Cslib.Logic.FO.Ordered.arithStructure`: the purely
  relational finite-arithmetic vocabulary `FO(≤, +, ×)` and its canonical `Fin n` structure.
* `Cslib.Logic.FO.Ordered.isPowTwoFormula`: formula defining `∃ k, x.val = 2 ^ k`.
* `Cslib.Logic.FO.Ordered.powTwoFormula`: formula defining `y.val = 2 ^ k.val`.
* `Cslib.Logic.FO.Ordered.bitFormula`: formula defining `x.val.testBit k.val = true`.
* `Cslib.Logic.FO.Ordered.ceilLogTwoFormula`: formula defining `h.val = Nat.clog 2 n` on
  candidates `h : Fin n`.
* `Cslib.Logic.FO.Ordered.ceilRootFormula`: formula defining
  `1 ≤ t.val ∧ (t.val - 1) ^ m < n ∧ n ≤ t.val ^ m` on candidates `t : Fin n`.
* `Cslib.Logic.FO.Ordered.arithToOrdered`: translation from `arithExpansion L` (`FO(≤, +, ×)`)
  into `Ordered.language L` (`FO(≤, BIT, 0, 1, max)`).
* `Cslib.Logic.FO.Ordered.orderedToArith`: translation from `Ordered.language L`
  (`FO(≤, BIT, 0, 1, max)`) into `arithExpansion L` (`FO(≤, +, ×)`).

## Main results

* `Cslib.Logic.FO.Ordered.realize_isPowTwoFormula`: exact semantics of `isPowTwoFormula`.
* `Cslib.Logic.FO.Ordered.realize_powTwoFormula`: exact semantics of `powTwoFormula`.
* `Cslib.Logic.FO.Ordered.realize_bitFormula`: `BIT` is definable in `FO(≤, +, ×)` on every `Fin n`.
* `Cslib.Logic.FO.Ordered.realize_ceilLogTwoFormula`: exact semantics of `ceilLogTwoFormula`.
* `Cslib.Logic.FO.Ordered.realize_ceilRootFormula`: exact semantics of `ceilRootFormula`.
* `Cslib.Logic.FO.Ordered.realize_arithToOrdered`,
  `Cslib.Logic.FO.Ordered.realize_arithToOrdered_formula`: truth preservation for
  `FO(≤, +, ×) → FO(≤, BIT)` via `Ordered.realize_addition` and `Ordered.realize_multiplication`.
* `Cslib.Logic.FO.Ordered.realize_orderedToArith`: truth preservation for
  `FO(≤, BIT) → FO(≤, +, ×)` via `realize_bitFormula`.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999], Theorem 1.17 (Section 1.2.1, printed p. 17
  / PDF p. 29 of `ch0_1_2.pdf`): `FO(≤, BIT) = FO(≤, PLUS, TIMES)` on ordered finite structures
  (`n ≥ 2`, Provisos 1.14–1.15). Part (1) (`PLUS`, `TIMES` from `≤` and `BIT`) is formalized in
  `Ordered.Addition` and `Ordered.Multiplication` and composed here in `arithToOrdered`; Part (2)
  (`BIT` from `≤`, `+`, `×`) is formalized here in `realize_bitFormula` and composed in
  `orderedToArith`.
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Theorem 6.12 (p. 96) and
  Corollary 6.15 (p. 98): Libkin states `BIT` definability and `FO(<, BIT) = FO(+, ×)` without
  primitive `≤` (which is definable from `+` via `∃ z, x + z = y` on `Fin n`) and without
  primitive constants `0`, `1`, `max`; here `arithLanguage` includes weak order `≤` explicitly
  while `Ordered.language L` includes `≤`, `BIT`, `0`, `1`, and `max`.
* **Original constructions.** The elementary base-`B = 2 ^ d` geometric-series witness proof of
  `realize_powTwoFormula`, as well as the candidate predicates `isPowTwoFormula`,
  `ceilLogTwoFormula`, and `ceilRootFormula`, are self-contained original constructions in this
  module rather than transcriptions of a single textbook proof.
-/

public section

namespace Cslib.Logic.FO.Ordered

open FirstOrder Language Structure

/-- Relation symbols of finite ordered arithmetic: weak order `le` (`x ≤ y`), non-modular addition
graph `add` (`x + y = z`), and non-modular multiplication graph `mul` (`x * y = z`). -/
inductive ArithRel : ℕ → Type
  /-- Binary weak-order relation `x ≤ y`. -/
  | le : ArithRel 2
  /-- Ternary non-modular addition graph `x + y = z`. -/
  | add : ArithRel 3
  /-- Ternary non-modular multiplication graph `x * y = z`. -/
  | mul : ArithRel 3
  deriving DecidableEq

/-- The purely relational first-order language `FO(≤, +, ×)` on finite domains `Fin n`. -/
abbrev arithLanguage : Language where
  Functions _ := Empty
  Relations := ArithRel

/-- `arithLanguage` has no function symbols. -/
instance : arithLanguage.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Expand an input vocabulary `L` by the finite-arithmetic relations `≤`, `+`, and `×`. -/
abbrev arithExpansion (L : Language) : Language := L.sum arithLanguage

/-- Canonical interpretation of `arithLanguage` on `Fin n` with natural `≤`, `+`, and `*`.
Addition and multiplication are non-modular: out-of-range sums and products have no witness in
`Fin n`. -/
@[instance_reducible]
instance arithStructure (n : ℕ) : arithLanguage.Structure (Fin n) where
  funMap f := f.elim
  RelMap
    | .le, v => (v 0).val ≤ (v 1).val
    | .add, v => (v 0).val + (v 1).val = (v 2).val
    | .mul, v => (v 0).val * (v 1).val = (v 2).val

/-! ### Elementary number-theoretic characterization of `y = 2 ^ k` on `{0, …, n - 1}` -/

private lemma dvd_two_pow_even {k d : ℕ} (hd : 1 < d) (hdx : d ∣ 2 ^ k) : 2 ∣ d := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdx
  cases i with
  | zero => omega
  | succ i => exact ⟨2 ^ i, by ring⟩

private lemma isPowTwo_iff_forall_dvd_even (x : ℕ) :
    (∃ k : ℕ, x = 2 ^ k) ↔ 1 ≤ x ∧ ∀ d : ℕ, 1 < d → d ∣ x → 2 ∣ d := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Nat.one_le_two_pow, fun _ hd hdx ↦ dvd_two_pow_even hd hdx⟩
  · induction x using Nat.strong_induction_on with
    | ind x ih =>
      rintro ⟨hx1, hdiv⟩
      by_cases hx_eq : x = 1
      · exact ⟨0, by simp [hx_eq]⟩
      · obtain ⟨y, rfl⟩ := hdiv x (by omega) (dvd_refl x)
        obtain ⟨k, rfl⟩ := ih y (by omega)
          ⟨by omega, fun d hd hdy ↦ hdiv d hd (dvd_mul_of_dvd_right hdy 2)⟩
        exact ⟨k + 1, by ring⟩

private lemma two_pow_sub_one_dvd_iff {m a : ℕ} (hm : 1 ≤ m) :
    2 ^ m - 1 ∣ 2 ^ a - 1 ↔ m ∣ a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases hlt : a < m
    · constructor
      · intro hdvd
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · exact dvd_zero m
        · have h2a : 2 ≤ 2 ^ a := Nat.le_self_pow ha.ne' 2
          have hle := Nat.le_of_dvd (by omega) hdvd
          have hpow : 2 ^ a < 2 ^ m := Nat.pow_lt_pow_right (by decide) hlt
          omega
      · intro hdvd
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · exact dvd_zero _
        · exact absurd (Nat.le_of_dvd ha hdvd) (not_le_of_gt hlt)
    · push Not at hlt
      have hid : 2 ^ a - 1 = 2 ^ (a - m) * (2 ^ m - 1) + (2 ^ (a - m) - 1) := by
        have h1 : 2 ^ a = 2 ^ (a - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hlt]
        have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have ham1 : 1 ≤ 2 ^ (a - m) := Nat.one_le_two_pow
        have h2 : 2 ^ (a - m) * (2 ^ m - 1) = 2 ^ a - 2 ^ (a - m) := by
          rw [h1, Nat.mul_sub_left_distrib, mul_one]
        have h3 : 2 ^ (a - m) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hid, Nat.dvd_add_right (dvd_mul_left _ _), ih (a - m) (by omega)]
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨q + 1, by rw [mul_add, mul_one]; omega⟩, fun ⟨q, hq⟩ ↦ ?_⟩
      rcases q with _ | q
      · simp at hq; omega
      · exact ⟨q, by rw [hq, mul_add, mul_one, Nat.add_sub_cancel]⟩

private lemma geom_two_pow_mod (B s : ℕ) (hB : 2 ≤ B) :
    ((B ^ s - 1) / (B - 1)) % (B - 1) = s % (B - 1) := by
  have hgeom : ∀ k : ℕ, B ^ k - 1 = (B - 1) * ∑ i ∈ Finset.range k, B ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
      have hBk : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
      have hBkB : B ^ k ≤ B ^ k * B := Nat.le_mul_of_pos_right _ (by omega)
      have hstep : (B - 1) * B ^ k = B ^ k * B - B ^ k := by
        rw [mul_comm, Nat.mul_sub_left_distrib, mul_one]
      omega
  rw [hgeom s, Nat.mul_div_cancel_left _ (by omega : 0 < B - 1)]
  have hBmod : B % (B - 1) = 1 % (B - 1) := by
    set m := B - 1
    rw [show B = 1 + m * 1 by omega, Nat.add_mul_mod_self_left]
  have hpow_mod : ∀ i : ℕ, B ^ i % (B - 1) = 1 % (B - 1) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod, ih, hBmod, ← Nat.mul_mod, one_mul]
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow_mod k, ← Nat.add_mod]

private lemma self_lt_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) : m < 2 ^ m - 1 := by
  have hlt : m + 1 < 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  omega

private def IsMinBaseWitness (n B P T : ℕ) : Prop :=
  1 < P ∧ P < n ∧ P * B < n ∧ (∃ a, P = 2 ^ a) ∧
    (B - 1) * T + 1 = P ∧ (2 * B - 1) ∣ (P * B - 1) ∧
    ∀ Q : ℕ, 1 < Q → Q < P → (∃ a, Q = 2 ^ a) →
      ¬((B - 1) ∣ (Q - 1) ∧ (2 * B - 1) ∣ (Q * B - 1))

private lemma isMinBaseWitness_eq {n m P T : ℕ} (hm : 2 ≤ m)
    (hw : IsMinBaseWitness n (2 ^ m) P T) :
    P = 2 ^ (m * m) ∧ T = ((2 ^ m) ^ m - 1) / (2 ^ m - 1) ∧ 2 ^ (m * (m + 1)) < n := by
  obtain ⟨hP1, _, hPBn, ⟨a, rfl⟩, hPT, hPB_dvd, hmin⟩ := hw
  have hm1 : 1 ≤ m := by omega
  obtain ⟨s, rfl⟩ := (two_pow_sub_one_dvd_iff hm1).mp ⟨T, by rw [← hPT, Nat.add_sub_cancel]⟩
  have hs1 : 1 ≤ s := by
    rcases s with _ | s
    · simp at hP1
    · omega
  have hPB_eq : 2 ^ (m * s) * 2 ^ m = 2 ^ (m * (s + 1)) := by rw [← pow_add]; ring_nf
  have h2B_eq : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
  rw [hPB_eq, h2B_eq, two_pow_sub_one_dvd_iff (by omega)] at hPB_dvd
  have hcop : Nat.Coprime (m + 1) m := by simp
  have hge : m + 1 ≤ s + 1 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hPB_dvd)
  have hsm : s = m := by
    by_contra hne
    have hQ1 : 1 < 2 ^ (m * m) := Nat.one_lt_pow (by positivity) (by decide)
    have hQlt : 2 ^ (m * m) < 2 ^ (m * s) :=
      Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left (by omega) hm1)
    refine hmin (2 ^ (m * m)) hQ1 hQlt ⟨m * m, rfl⟩
      ⟨(two_pow_sub_one_dvd_iff hm1).mpr ⟨m, rfl⟩, ?_⟩
    rw [show 2 ^ (m * m) * 2 ^ m = 2 ^ ((m + 1) * m) by rw [← pow_add]; ring_nf, h2B_eq]
    exact (two_pow_sub_one_dvd_iff (by omega)).mpr ⟨m, rfl⟩
  subst hsm
  refine ⟨rfl, ?_, by rwa [← hPB_eq]⟩
  rw [← pow_mul, ← hPT, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by have : 2 ≤ 2 ^ s := Nat.le_self_pow (by omega) 2; omega)]

private lemma exists_isMinBaseWitness {n d : ℕ} (hd : 2 ≤ d) (hbound : 2 ^ (d * (d + 1)) < n) :
    ∃ T : ℕ, T < n ∧ IsMinBaseWitness n (2 ^ d) (2 ^ (d * d)) T ∧
      d = T % (2 ^ d - 1) := by
  obtain ⟨T, hT⟩ := (two_pow_sub_one_dvd_iff (by omega : 1 ≤ d)).mpr ⟨d, rfl⟩
  have hB4 : 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd
  have hPB_eq : 2 ^ (d * d) * 2 ^ d = 2 ^ (d * (d + 1)) := by rw [← pow_add]; ring_nf
  have hPn : 2 ^ (d * d) < n :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith : d * d < d * (d + 1))).trans hbound
  have hP1 : 1 < 2 ^ (d * d) := Nat.one_lt_pow (by nlinarith) (by decide)
  have hTn : T < n := by
    have : T ≤ (2 ^ d - 1) * T := Nat.le_mul_of_pos_left T (by omega)
    omega
  refine ⟨T, hTn, ⟨hP1, hPn, hPB_eq.trans_lt hbound, ⟨d * d, rfl⟩, by omega, ?_, ?_⟩, ?_⟩
  · rw [hPB_eq, show 2 * 2 ^ d = 2 ^ (d + 1) by ring, two_pow_sub_one_dvd_iff (by omega)]
    exact ⟨d, by ring⟩
  · rintro Q hQ1 hQP ⟨a, rfl⟩ ⟨hd1, hd2⟩
    obtain ⟨s, rfl⟩ := (two_pow_sub_one_dvd_iff (by omega)).mp hd1
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hQ1
    rw [show 2 ^ (d * s) * 2 ^ d = 2 ^ (d * (s + 1)) by rw [← pow_add]; ring_nf,
      show 2 * 2 ^ d = 2 ^ (d + 1) by ring, two_pow_sub_one_dvd_iff (by omega)] at hd2
    have hcop : Nat.Coprime (d + 1) d := by simp
    have hle : d + 1 ≤ s + 1 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hd2)
    have hge : 2 ^ (d * d) ≤ 2 ^ (d * s) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d (by omega))
    omega
  · have hT_eq : T = ((2 ^ d) ^ d - 1) / (2 ^ d - 1) := by
      rw [← pow_mul, hT, Nat.mul_div_cancel_left _ (by omega)]
    rw [hT_eq, geom_two_pow_mod (2 ^ d) d (by omega), Nat.mod_eq_of_lt (self_lt_two_pow_sub_one hd)]

private def IsSmallBasePair (n d B : ℕ) : Prop :=
  4 ≤ B ∧ B < n ∧ (∃ m, B = 2 ^ m) ∧
    ∃ P T : ℕ, T < n ∧ IsMinBaseWitness n B P T ∧ d = T % (B - 1)

private lemma isSmallBasePair_iff {n d B : ℕ} :
    IsSmallBasePair n d B ↔ 2 ≤ d ∧ B = 2 ^ d ∧ 2 ^ (d * (d + 1)) < n := by
  constructor
  · rintro ⟨hB4, _, ⟨m, rfl⟩, P, T, _, hw, hd⟩
    have hm2 : 2 ≤ m := by rcases m with _ | _ | m <;> simp at hB4 ⊢
    obtain ⟨_, hT_eq, hbound⟩ := isMinBaseWitness_eq hm2 hw
    have hdm : d = m := by
      rw [hd, hT_eq, geom_two_pow_mod (2 ^ m) m (by omega),
        Nat.mod_eq_of_lt (self_lt_two_pow_sub_one hm2)]
    exact ⟨hdm ▸ hm2, by rw [hdm], hdm ▸ hbound⟩
  · rintro ⟨hd, rfl, hbound⟩
    obtain ⟨T, hTn, hw, hmod⟩ := exists_isMinBaseWitness hd hbound
    exact ⟨Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd,
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith : d < d * (d + 1))).trans hbound,
      ⟨d, rfl⟩, 2 ^ (d * d), T, hTn, hw, hmod⟩

private lemma digitPowTwo_iff {n d r yr : ℕ} (hd : 2 ≤ d) (hbound : 2 ^ (d * (d + 1)) < n)
    (hr : r < d) :
    (yr < 2 ^ d ∧ (∃ t, yr = 2 ^ t) ∧
      ∃ P2 T2 : ℕ, P2 < n ∧ T2 < 2 ^ (d * d) ∧ P2 * yr < n ∧ (∃ a, P2 = 2 ^ a) ∧
        (2 ^ d - 1) * T2 + 1 = P2 ∧ (2 * 2 ^ d - 1) ∣ (P2 * yr - 1) ∧
        r = T2 % (2 ^ d - 1)) ↔
    yr = 2 ^ r := by
  have hB4 : 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd
  have hd_lt : d < 2 ^ d - 1 := self_lt_two_pow_sub_one hd
  constructor
  · rintro ⟨hyr_lt, ⟨t, rfl⟩, P2, T2, _, hT2_lt, _, ⟨a, rfl⟩, hP2T, hP1_dvd, hr_mod⟩
    have ht_lt : t < d := by
      by_contra hge
      exact not_le_of_gt hyr_lt (Nat.pow_le_pow_right (by decide) (le_of_not_gt hge))
    obtain ⟨s, rfl⟩ := (two_pow_sub_one_dvd_iff (by omega : 1 ≤ d)).mp
      ⟨T2, by rw [← hP2T, Nat.add_sub_cancel]⟩
    have hs_le : s ≤ d := by
      by_contra hgt
      have hge : 2 ^ d * 2 ^ (d * d) ≤ 2 ^ (d * s) := by
        rw [← pow_add, show d + d * d = d * (d + 1) by ring]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.mul_le_mul_left d (by omega))
      have h1 : 1 ≤ 2 ^ (d * d) := Nat.one_le_two_pow
      have hB1 : 1 ≤ 2 ^ d := by omega
      have hmul : (2 ^ d - 1) * T2 + 1 < 2 ^ d * 2 ^ (d * d) := by
        have hle1 : (2 ^ d - 1) * T2 ≤ (2 ^ d - 1) * (2 ^ (d * d) - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hlt2 : (2 ^ d - 1) * (2 ^ (d * d) - 1) + 1 < 2 ^ d * 2 ^ (d * d) := by
          zify [hB1, h1]; nlinarith
        omega
      omega
    have hT2_eq : T2 = ((2 ^ d) ^ s - 1) / (2 ^ d - 1) := by
      rw [← pow_mul, show 2 ^ (d * s) - 1 = (2 ^ d - 1) * T2 by omega,
        Nat.mul_div_cancel_left _ (by omega)]
    have hsr : s = r := by
      rw [hr_mod, hT2_eq, geom_two_pow_mod (2 ^ d) s (by omega),
        Nat.mod_eq_of_lt (by omega : s < 2 ^ d - 1)]
    subst hsr
    rw [← pow_add, show 2 * 2 ^ d = 2 ^ (d + 1) by ring,
      two_pow_sub_one_dvd_iff (by omega)] at hP1_dvd
    obtain ⟨s', hs'⟩ := hP1_dvd
    have hs'_eq : s' = s := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hs1 : 1 ≤ s := by omega
        have hle1 : (d + 1) * s' ≤ (d + 1) * (s - 1) := Nat.mul_le_mul_left _ (by omega)
        zify [hs1] at hle1 hs' hr ht_lt
        nlinarith
      · have hle1 : (d + 1) * (s + 1) ≤ (d + 1) * s' := Nat.mul_le_mul_left _ hgt
        nlinarith
    subst hs'_eq
    congr 1
    linarith
  · rintro rfl
    obtain ⟨T2, hT2⟩ := (two_pow_sub_one_dvd_iff (by omega : 1 ≤ d)).mpr ⟨r, rfl⟩
    have hP1_eq : 2 ^ (d * r) * 2 ^ r = 2 ^ ((d + 1) * r) := by rw [← pow_add]; ring_nf
    have hP1_lt : 2 ^ ((d + 1) * r) < n :=
      (Nat.pow_lt_pow_right (by decide) (by nlinarith : (d + 1) * r < d * (d + 1))).trans hbound
    have hP2_lt : 2 ^ (d * r) < n :=
      (Nat.pow_le_pow_right (by decide) (by nlinarith : d * r ≤ (d + 1) * r)).trans_lt hP1_lt
    have hT2_lt : T2 < 2 ^ (d * d) := by
      have h1 : T2 ≤ (2 ^ d - 1) * T2 := Nat.le_mul_of_pos_left T2 (by omega)
      have h2 : 2 ^ (d * r) ≤ 2 ^ (d * d) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d hr.le)
      have h3 : 1 ≤ 2 ^ (d * r) := Nat.one_le_two_pow
      omega
    have hT2_eq : T2 = ((2 ^ d) ^ r - 1) / (2 ^ d - 1) := by
      rw [← pow_mul, hT2, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨Nat.pow_lt_pow_right (by decide) hr, ⟨r, rfl⟩, 2 ^ (d * r), T2, hP2_lt, hT2_lt,
      hP1_eq.trans_lt hP1_lt, ⟨d * r, rfl⟩,
      by have : 1 ≤ 2 ^ (d * r) := Nat.one_le_two_pow; omega, ?_, ?_⟩
    · rw [hP1_eq, show 2 * 2 ^ d = 2 ^ (d + 1) by ring, two_pow_sub_one_dvd_iff (by omega)]
      exact ⟨r, rfl⟩
    · rw [hT2_eq, geom_two_pow_mod (2 ^ d) r (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma quad_lt_base_mul (d : ℕ) (hd : 3 ≤ d) :
    (d + 1) * (d + 2) < d * (2 ^ d - 1) := by
  have hpow : d + 5 ≤ 2 ^ d := by
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  zify [h1] at hpow ⊢
  nlinarith

private lemma powTwo_fin_iff {n : ℕ} (k y : Fin n) :
    y.val = 2 ^ k.val ↔
      (k.val < 12 ∧ y.val = 2 ^ k.val) ∨
      (12 ≤ k.val ∧ ∃ w : Fin 11 → Fin n,
        -- w: 0=d, 1=B, 2=Pd, 3=Td, 4=q, 5=r, 6=Pq, 7=Tq, 8=yr, 9=P2, 10=T2
        3 ≤ (w 0).val ∧ 4 ≤ (w 1).val ∧ (∃ m, (w 1).val = 2 ^ m) ∧
        IsMinBaseWitness n (w 1).val (w 2).val (w 3).val ∧
        (w 0).val = (w 3).val % ((w 1).val - 1) ∧
        (∀ d' B' : Fin n, d'.val = (w 0).val + 1 → ¬IsSmallBasePair n d'.val B'.val) ∧
        k.val = (w 4).val * (w 0).val + (w 5).val ∧
        (w 5).val < (w 0).val ∧ (w 4).val < (w 1).val - 1 ∧
        (∃ a, (w 6).val = 2 ^ a) ∧ ((w 1).val - 1) * (w 7).val + 1 = (w 6).val ∧
        (w 4).val = (w 7).val % ((w 1).val - 1) ∧
        (w 8).val < (w 1).val ∧ (∃ t, (w 8).val = 2 ^ t) ∧
        (w 10).val < (w 2).val ∧ (w 9).val * (w 8).val < n ∧ (∃ a, (w 9).val = 2 ^ a) ∧
        ((w 1).val - 1) * (w 10).val + 1 = (w 9).val ∧
        (2 * (w 1).val - 1) ∣ ((w 9).val * (w 8).val - 1) ∧
        (w 5).val = (w 10).val % ((w 1).val - 1) ∧
        y.val = (w 6).val * (w 8).val) := by
  symm
  constructor
  · rintro (⟨_, h⟩ | ⟨_, w, hd3, hB4, ⟨m, hm⟩, hmin, hd_mod, hmax, hk_eq, hrd, _,
        ⟨aq, hPq⟩, hPqT, hq_mod, hyrB, hyrP, hT2Pd, hP2yr, hP2P, hP2T, hP2dvd, hr_mod, hy_eq⟩)
    · exact h
    · have hm2 : 2 ≤ m := by rw [hm] at hB4; rcases m with _ | _ | m <;> simp at hB4 ⊢
      have hmin' : IsMinBaseWitness n (2 ^ m) (w 2).val (w 3).val := hm ▸ hmin
      obtain ⟨hPd_eq, hTd_eq, hbound⟩ := isMinBaseWitness_eq hm2 hmin'
      have hd_eq : (w 0).val = m := by
        rw [hd_mod, hm, hTd_eq, geom_two_pow_mod (2 ^ m) m (by omega),
          Nat.mod_eq_of_lt (self_lt_two_pow_sub_one hm2)]
      have hn_le : n ≤ 2 ^ ((m + 1) * (m + 2)) := by
        by_contra hgt
        push Not at hgt
        have hd'n : m + 1 < n :=
          lt_trans (lt_of_lt_of_le (by nlinarith : m + 1 < (m + 1) * (m + 2))
            Nat.lt_two_pow_self.le) hgt
        have hB'n : 2 ^ (m + 1) < n :=
          (Nat.pow_lt_pow_right (by decide : 1 < 2)
            (by nlinarith : m + 1 < (m + 1) * (m + 2))).trans hgt
        exact hmax ⟨m + 1, hd'n⟩ ⟨2 ^ (m + 1), hB'n⟩ (by change m + 1 = (w 0).val + 1; rw [hd_eq])
          ((isSmallBasePair_iff (n := n) (d := m + 1) (B := 2 ^ (m + 1))).mpr ⟨by omega, rfl, hgt⟩)
      rw [hm] at hPqT hq_mod hyrB hP2T hP2dvd hr_mod
      rw [hd_eq] at hd3 hk_eq hrd
      rw [hPd_eq] at hT2Pd
      obtain ⟨sq, rfl⟩ := (two_pow_sub_one_dvd_iff (by omega : 1 ≤ m)).mp
        ⟨(w 7).val, by rw [← hPq]; omega⟩
      have hmsq : m * sq < (m + 1) * (m + 2) := by
        by_contra hge
        have : 2 ^ ((m + 1) * (m + 2)) ≤ 2 ^ (m * sq) :=
          Nat.pow_le_pow_right (by decide) (le_of_not_gt hge)
        have := (w 6).isLt
        omega
      have hsq_lt : sq < 2 ^ m - 1 :=
        Nat.lt_of_mul_lt_mul_left (hmsq.trans (quad_lt_base_mul m hd3))
      have hTq_eq : (w 7).val = ((2 ^ m) ^ sq - 1) / (2 ^ m - 1) := by
        rw [← pow_mul, show 2 ^ (m * sq) - 1 = (2 ^ m - 1) * (w 7).val by omega,
          Nat.mul_div_cancel_left _ (by omega)]
      have hq_eq : (w 4).val = sq := by
        rw [hq_mod, hTq_eq, geom_two_pow_mod (2 ^ m) sq (by omega), Nat.mod_eq_of_lt hsq_lt]
      have hyr_eq : (w 8).val = 2 ^ (w 5).val :=
        (digitPowTwo_iff hm2 hbound hrd).mp
          ⟨hyrB, hyrP, (w 9).val, (w 10).val, (w 9).isLt, hT2Pd, hP2yr, hP2P, hP2T, hP2dvd, hr_mod⟩
      rw [hy_eq, hPq, hyr_eq, ← hq_eq, ← pow_add, hk_eq, mul_comm]
  · intro hy_eq
    by_cases hk12 : k.val < 12
    · exact .inl ⟨hk12, hy_eq⟩
    · right
      push Not at hk12
      have h2k_lt : 2 ^ k.val < n := hy_eq ▸ y.isLt
      have h3_ok : 2 ^ (3 * (3 + 1)) < n :=
        (Nat.pow_le_pow_right (by decide) hk12).trans_lt h2k_lt
      have hex_fail : ∃ m : ℕ, 3 ≤ m ∧ n ≤ 2 ^ (m * (m + 1)) :=
        ⟨n + 3, by omega, (lt_of_le_of_lt (by nlinarith : n ≤ (n + 3) * (n + 4))
          Nat.lt_two_pow_self).le⟩
      classical
      let m0 := Nat.find hex_fail
      have hm0_spec : 3 ≤ m0 ∧ n ≤ 2 ^ (m0 * (m0 + 1)) := Nat.find_spec hex_fail
      obtain ⟨hm0_ge, hm0_fail⟩ := hm0_spec
      have hm0_gt : 3 < m0 := by
        by_contra hle
        have hm3 : m0 = 3 := by omega
        rw [hm3] at hm0_fail
        omega
      set d := m0 - 1
      have hd3 : 3 ≤ d := by omega
      have hd_ok : 2 ^ (d * (d + 1)) < n := by
        by_contra hge
        exact Nat.find_min hex_fail (by omega : d < m0) ⟨hd3, le_of_not_gt hge⟩
      have hd_max : n ≤ 2 ^ ((d + 1) * (d + 2)) := by
        have hdm : d + 1 = m0 := by omega
        have hdm2 : d + 2 = m0 + 1 := by omega
        rwa [hdm, hdm2]
      obtain ⟨Td, hTdn, hmin, hd_mod⟩ := exists_isMinBaseWitness (by omega : 2 ≤ d) hd_ok
      set B := 2 ^ d
      have hB4 : 4 ≤ B := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ d)
      have hBn : B < n :=
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith : d < d * (d + 1))).trans hd_ok
      have hdn : d < n := Nat.lt_two_pow_self.trans hBn
      set q := k.val / d
      set r := k.val % d
      have hk_eq : k.val = q * d + r := by rw [mul_comm]; exact (Nat.div_add_mod k.val d).symm
      have hrd : r < d := Nat.mod_lt _ (by omega)
      have hq_lt : q < B - 1 := by
        have hk_lt : k.val < (d + 1) * (d + 2) := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_of_not_gt hge)
          omega
        exact Nat.lt_of_mul_lt_mul_left
          ((by linarith : d * q ≤ k.val).trans_lt (hk_lt.trans (quad_lt_base_mul d hd3)))
      set Pq := 2 ^ (d * q)
      obtain ⟨Tq, hTq⟩ := (two_pow_sub_one_dvd_iff (by omega : 1 ≤ d)).mpr ⟨q, rfl⟩
      have hPqn : Pq < n :=
        (Nat.pow_le_pow_right (by decide) (by linarith : d * q ≤ k.val)).trans_lt h2k_lt
      have hPqT : (B - 1) * Tq + 1 = Pq := by
        have h1 : 1 ≤ Pq := Nat.one_le_two_pow
        have hTq' : Pq - 1 = (B - 1) * Tq := hTq
        omega
      have hTqn : Tq < n :=
        (lt_of_le_of_lt (Nat.le_mul_of_pos_left Tq (by omega : 0 < B - 1))
          (by omega : (B - 1) * Tq < Pq)).trans hPqn
      have hq_mod : q = Tq % (B - 1) := by
        have hTq_eq : Tq = (B ^ q - 1) / (B - 1) := by
          change Tq = ((2 ^ d) ^ q - 1) / (2 ^ d - 1)
          rw [← pow_mul, hTq, Nat.mul_div_cancel_left _ (by omega)]
        rw [hTq_eq, geom_two_pow_mod B q (by omega), Nat.mod_eq_of_lt hq_lt]
      obtain ⟨hyrB, hyrP, P2, T2, hP2n, hT2Pd, hP2yr, hP2P, hP2T, hP2dvd, hr_mod⟩ :=
        (digitPowTwo_iff (by omega : 2 ≤ d) hd_ok hrd).mpr rfl
      refine ⟨hk12, ![⟨d, hdn⟩, ⟨B, hBn⟩, ⟨2 ^ (d * d), hmin.2.1⟩, ⟨Td, hTdn⟩,
        ⟨q, (Nat.div_le_self _ _).trans_lt k.isLt⟩, ⟨r, hrd.trans hdn⟩,
        ⟨Pq, hPqn⟩, ⟨Tq, hTqn⟩, ⟨2 ^ r, hyrB.trans hBn⟩, ⟨P2, hP2n⟩,
        ⟨T2, hT2Pd.trans hmin.2.1⟩],
        hd3, hB4, ⟨d, rfl⟩, hmin, hd_mod, ?_, hk_eq, hrd, hq_lt, ⟨d * q, rfl⟩,
        hPqT, hq_mod, hyrB, hyrP, hT2Pd, hP2yr, hP2P, hP2T, hP2dvd, hr_mod,
        by dsimp; rw [hy_eq, hk_eq, mul_comm q d, pow_add]⟩
      intro d' B' hd' hpair
      obtain ⟨_, _, hok'⟩ := isSmallBasePair_iff.mp hpair
      have hd'eq : d'.val = d + 1 := hd'
      rw [hd'eq, show d + 1 + 1 = d + 2 from rfl] at hok'
      omega

/-! ### Uniform first-order formula builders over `arithLanguage` -/

/-- A first-order formula `φ` over `arithLanguage` uniformly represents the family of predicates
`P` across all finite domains `Fin n`. -/
private structure Represents {α : Type} (φ : arithLanguage.Formula α)
    (P : ∀ n : ℕ, (α → Fin n) → Prop) : Prop where
  iff : ∀ (n : ℕ) (v : α → Fin n), φ.Realize v ↔ P n v

private lemma Represents.not {α : Type} {φ : arithLanguage.Formula α}
    {P : ∀ n : ℕ, (α → Fin n) → Prop} (hφ : Represents φ P) :
    Represents (∼φ) (fun n v ↦ ¬P n v) :=
  ⟨fun n v ↦ not_congr (hφ.iff n v)⟩

private lemma Represents.and {α : Type} {φ ψ : arithLanguage.Formula α}
    {P Q : ∀ n : ℕ, (α → Fin n) → Prop} (hφ : Represents φ P) (hψ : Represents ψ Q) :
    Represents (φ ⊓ ψ) (fun n v ↦ P n v ∧ Q n v) :=
  ⟨fun n v ↦ Formula.realize_inf.trans (and_congr (hφ.iff n v) (hψ.iff n v))⟩

private lemma Represents.or {α : Type} {φ ψ : arithLanguage.Formula α}
    {P Q : ∀ n : ℕ, (α → Fin n) → Prop} (hφ : Represents φ P) (hψ : Represents ψ Q) :
    Represents (φ ⊔ ψ) (fun n v ↦ P n v ∨ Q n v) :=
  ⟨fun n v ↦ Formula.realize_sup.trans (or_congr (hφ.iff n v) (hψ.iff n v))⟩

private lemma Represents.imp {α : Type} {φ ψ : arithLanguage.Formula α}
    {P Q : ∀ n : ℕ, (α → Fin n) → Prop} (hφ : Represents φ P) (hψ : Represents ψ Q) :
    Represents (φ ⟹ ψ) (fun n v ↦ P n v → Q n v) :=
  ⟨fun n v ↦ imp_congr (hφ.iff n v) (hψ.iff n v)⟩

private lemma Represents.relabel {α β : Type} {φ : arithLanguage.Formula α}
    {P : ∀ n : ℕ, (α → Fin n) → Prop} (f : α → β) (hφ : Represents φ P) :
    Represents (φ.relabel f) (fun n v ↦ P n (v ∘ f)) :=
  ⟨fun n v ↦ (Formula.realize_relabel (φ := φ) (g := f) (v := v)).trans (hφ.iff n (v ∘ f))⟩

private def exOne {α : Type} (φ : arithLanguage.Formula (α ⊕ Unit)) :
    arithLanguage.Formula α :=
  BoundedFormula.ex (BoundedFormula.relabel (Sum.map id fun _ ↦ (0 : Fin 1)) φ)

private def allOne {α : Type} (φ : arithLanguage.Formula (α ⊕ Unit)) :
    arithLanguage.Formula α :=
  BoundedFormula.all (BoundedFormula.relabel (Sum.map id fun _ ↦ (0 : Fin 1)) φ)

private lemma realize_relabel_unit {α : Type} {n : ℕ} (φ : arithLanguage.Formula (α ⊕ Unit))
    (v : α → Fin n) (a : Fin n) :
    (BoundedFormula.relabel (Sum.map id fun _ ↦ (0 : Fin 1)) φ).Realize v
      (Fin.snoc (default : Fin 0 → Fin n) a) ↔ φ.Realize (Sum.elim v fun _ ↦ a) := by
  rw [BoundedFormula.realize_relabel]
  have hfn : Sum.elim v (Fin.snoc (default : Fin 0 → Fin n) a ∘ Fin.castAdd 0) ∘
      Sum.map id (fun _ : Unit ↦ (0 : Fin 1)) = Sum.elim v (fun _ ↦ a) := by
    funext s; cases s with | inl _ => rfl | inr _ => simp [Fin.snoc]
  rw [hfn]
  exact (congrArg (BoundedFormula.Realize φ (Sum.elim v fun _ ↦ a))
    (Subsingleton.elim _ default)).to_iff

private lemma Represents.exOne {α : Type} {φ : arithLanguage.Formula (α ⊕ Unit)}
    {P : ∀ n : ℕ, (α ⊕ Unit → Fin n) → Prop} (hφ : Represents φ P) :
    Represents (exOne φ) (fun n v ↦ ∃ a : Fin n, P n (Sum.elim v fun _ ↦ a)) :=
  ⟨fun n v ↦ by
    rw [Ordered.exOne, Formula.Realize, BoundedFormula.realize_ex]
    exact exists_congr fun a ↦ (realize_relabel_unit φ v a).trans (hφ.iff n _)⟩

private lemma Represents.allOne {α : Type} {φ : arithLanguage.Formula (α ⊕ Unit)}
    {P : ∀ n : ℕ, (α ⊕ Unit → Fin n) → Prop} (hφ : Represents φ P) :
    Represents (allOne φ) (fun n v ↦ ∀ a : Fin n, P n (Sum.elim v fun _ ↦ a)) :=
  ⟨fun n v ↦ by
    rw [Ordered.allOne, Formula.Realize, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ (realize_relabel_unit φ v a).trans (hφ.iff n _)⟩

private def exFin : ∀ (m : ℕ) {α : Type},
    arithLanguage.Formula (α ⊕ Fin m) → arithLanguage.Formula α
  | 0, _, φ => φ.relabel (Sum.elim id Fin.elim0)
  | m + 1, _, φ =>
    exFin m (exOne (φ.relabel fun
      | .inl a => .inl (.inl a)
      | .inr i => Fin.lastCases (.inr ()) (fun j ↦ .inl (.inr j)) i))

private lemma Represents.exFin : ∀ (m : ℕ) {α : Type} {φ : arithLanguage.Formula (α ⊕ Fin m)}
    {P : ∀ n : ℕ, (α ⊕ Fin m → Fin n) → Prop}, Represents φ P →
    Represents (exFin m φ) (fun n v ↦ ∃ w : Fin m → Fin n, P n (Sum.elim v w))
  | 0, _, _, _, hφ => ⟨fun n v ↦ by
    rw [Ordered.exFin, (hφ.relabel (Sum.elim id Fin.elim0)).iff n v]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 1; funext s; cases s with | inl _ => rfl | inr i => exact i.elim0
    · rintro ⟨_, h⟩
      convert h using 1; funext s; cases s with | inl _ => rfl | inr i => exact i.elim0⟩
  | m + 1, _, _, _, hφ => ⟨fun n v ↦ by
    rw [Ordered.exFin, ((hφ.relabel _).exOne.exFin m).iff n v]
    constructor
    · rintro ⟨w, a, h⟩
      refine ⟨Fin.snoc w a, ?_⟩
      convert h using 1
      funext s; cases s with
      | inl _ => rfl
      | inr i => refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    · rintro ⟨w, h⟩
      refine ⟨Fin.init w, w (Fin.last m), ?_⟩
      convert h using 1
      funext s; cases s with
      | inl _ => rfl
      | inr i => refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]⟩

private def eqF {α : Type} (x y : α) : arithLanguage.Formula α :=
  Term.bdEqual (.var (.inl x)) (.var (.inl y))

private def leF {α : Type} (x y : α) : arithLanguage.Formula α :=
  Relations.boundedFormula ArithRel.le ![.var (.inl x), .var (.inl y)]

private def ltF {α : Type} (x y : α) : arithLanguage.Formula α :=
  leF x y ⊓ ∼(eqF x y)

private def addF {α : Type} (x y z : α) : arithLanguage.Formula α :=
  Relations.boundedFormula ArithRel.add ![.var (.inl x), .var (.inl y), .var (.inl z)]

private def mulF {α : Type} (x y z : α) : arithLanguage.Formula α :=
  Relations.boundedFormula ArithRel.mul ![.var (.inl x), .var (.inl y), .var (.inl z)]

private lemma rep_eqF {α : Type} (x y : α) :
    Represents (eqF x y) (fun _ v ↦ (v x).val = (v y).val) :=
  ⟨fun _ _ ↦ by simp [eqF, Formula.Realize, Fin.ext_iff]⟩

private lemma rep_leF {α : Type} (x y : α) :
    Represents (leF x y) (fun _ v ↦ (v x).val ≤ (v y).val) := ⟨fun _ _ ↦ Iff.rfl⟩

private lemma rep_ltF {α : Type} (x y : α) :
    Represents (ltF x y) (fun _ v ↦ (v x).val < (v y).val) :=
  ⟨fun n v ↦ by rw [ltF, ((rep_leF x y).and (rep_eqF x y).not).iff n v]; omega⟩

private lemma rep_addF {α : Type} (x y z : α) :
    Represents (addF x y z) (fun _ v ↦ (v x).val + (v y).val = (v z).val) :=
  ⟨fun _ _ ↦ Iff.rfl⟩

private lemma rep_mulF {α : Type} (x y z : α) :
    Represents (mulF x y z) (fun _ v ↦ (v x).val * (v y).val = (v z).val) :=
  ⟨fun _ _ ↦ Iff.rfl⟩

private def constF : ℕ → {α : Type} → α → arithLanguage.Formula α
  | 0, _, x => addF x x x
  | 1, _, x => mulF x x x ⊓ ∼(addF x x x)
  | c + 2, _, x =>
    exFin 2 (constF (c + 1) (.inr 0) ⊓ constF 1 (.inr 1) ⊓ addF (.inr 0) (.inr 1) (.inl x))

private lemma rep_constF : ∀ (c : ℕ) {α : Type} (x : α),
    Represents (constF c x) (fun _ v ↦ (v x).val = c)
  | 0, _, x => ⟨fun n v ↦ by rw [constF, (rep_addF x x x).iff n v]; omega⟩
  | 1, _, x => ⟨fun n v ↦ by
    rw [constF, ((rep_mulF x x x).and (rep_addF x x x).not).iff n v]
    exact ⟨fun ⟨hm, ha⟩ ↦ by nlinarith [show 0 < (v x).val by omega],
      fun h ↦ by rw [h]; decide⟩⟩
  | c + 2, _, x => ⟨fun n v ↦ by
    rw [constF, (((rep_constF (c + 1) (Sum.inr 0)).and (rep_constF 1 (Sum.inr 1))).and
      (rep_addF (Sum.inr 0) (Sum.inr 1) (Sum.inl x)) |>.exFin 2).iff n v]
    constructor
    · rintro ⟨w, ⟨h0, h1⟩, ha⟩
      dsimp at h0 h1 ha; omega
    · intro hx
      have hn : c + 2 < n := hx ▸ (v x).isLt
      exact ⟨![⟨c + 1, by omega⟩, ⟨1, by omega⟩], ⟨rfl, rfl⟩, by dsimp; omega⟩⟩

private def geF (c : ℕ) {α : Type} (x : α) : arithLanguage.Formula α :=
  exOne (constF c (.inr ()) ⊓ leF (.inr ()) (.inl x))

private lemma rep_geF (c : ℕ) {α : Type} (x : α) :
    Represents (geF c x) (fun _ v ↦ c ≤ (v x).val) :=
  ⟨fun n v ↦ by
    rw [geF, (((rep_constF c (Sum.inr ())).and (rep_leF (Sum.inr ()) (Sum.inl x))).exOne).iff n v]
    exact ⟨fun ⟨a, h1, h2⟩ ↦ by dsimp at h1 h2; omega,
      fun h ↦ ⟨⟨c, h.trans_lt (v x).isLt⟩, rfl, h⟩⟩⟩

private def dvdF {α : Type} (d x : α) : arithLanguage.Formula α :=
  exOne (mulF (.inl d) (.inr ()) (.inl x))

private lemma rep_dvdF {α : Type} (d x : α) :
    Represents (dvdF d x) (fun _ v ↦ (v d).val ∣ (v x).val) :=
  ⟨fun n v ↦ by
    rw [dvdF, (rep_mulF (Sum.inl d) (Sum.inr ()) (Sum.inl x)).exOne.iff n v]
    constructor
    · rintro ⟨q, hq⟩; exact ⟨q.val, hq.symm⟩
    · rintro ⟨q, hq⟩
      by_cases hd0 : (v d).val = 0
      · exact ⟨⟨0, Nat.zero_lt_of_lt (v x).isLt⟩, by dsimp; rw [hq, hd0, zero_mul]⟩
      · have hqn : q < n := (Nat.le_mul_of_pos_left q (by omega)).trans_lt (hq ▸ (v x).isLt)
        exact ⟨⟨q, hqn⟩, hq.symm⟩⟩

private def pow2VarF {α : Type} (x : α) : arithLanguage.Formula α :=
  geF 1 x ⊓ allOne ((geF 2 (.inr ()) ⊓ dvdF (.inr ()) (.inl x)) ⟹
    exOne (constF 2 (.inr ()) ⊓ dvdF (.inr ()) (.inl (.inr ()))))

private lemma rep_pow2VarF {α : Type} (x : α) :
    Represents (pow2VarF x) (fun _ v ↦ ∃ k : ℕ, (v x).val = 2 ^ k) :=
  ⟨fun n v ↦ by
    rw [pow2VarF, isPowTwo_iff_forall_dvd_even, ((rep_geF 1 x).and
      (((rep_geF 2 (Sum.inr ())).and (rep_dvdF (Sum.inr ()) (Sum.inl x))).imp
        (((rep_constF 2 (Sum.inr ())).and
          (rep_dvdF (Sum.inr ()) (Sum.inl (Sum.inr ())))).exOne)).allOne).iff n v]
    refine and_congr_right fun hx1 ↦ ⟨fun h d hd hdx ↦ ?_, fun h d ⟨hd, hdx⟩ ↦ ?_⟩
    · have hdn : d < n := (Nat.le_of_dvd hx1 hdx).trans_lt (v x).isLt
      obtain ⟨two, ht, hdv⟩ := h ⟨d, hdn⟩ ⟨hd, hdx⟩
      dsimp at ht hdv; rwa [ht] at hdv
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at hd hdx
      have h2d := h d.val hd hdx
      exact ⟨⟨2, (by omega : 2 ≤ d.val).trans_lt d.isLt⟩, rfl, h2d⟩⟩

/-- First-order formula over `arithLanguage` defining `{ x : Fin n | ∃ k, x.val = 2 ^ k }`. -/
def isPowTwoFormula : arithLanguage.Formula (Fin 1) :=
  pow2VarF 0

/-- Exact semantics of `isPowTwoFormula` on every finite domain `Fin n`. -/
theorem realize_isPowTwoFormula {n : ℕ} (x : Fin n) :
    isPowTwoFormula.Realize ![x] ↔ ∃ k : ℕ, x.val = 2 ^ k :=
  (rep_pow2VarF (0 : Fin 1)).iff n ![x]

private def geomF {α : Type} (b t p : α) : arithLanguage.Formula α :=
  exFin 3 (constF 1 (.inr 2) ⊓ addF (.inr 0) (.inr 2) (.inl b) ⊓
    mulF (.inr 0) (.inl t) (.inr 1) ⊓ addF (.inr 1) (.inr 2) (.inl p))

private lemma rep_geomF {α : Type} (b t p : α) :
    Represents (geomF b t p)
      (fun _ v ↦ 1 ≤ (v b).val ∧ ((v b).val - 1) * (v t).val + 1 = (v p).val) :=
  ⟨fun n v ↦ by
    rw [geomF, ((((rep_constF 1 (Sum.inr 2)).and
      (rep_addF (Sum.inr 0) (Sum.inr 2) (Sum.inl b))).and
      (rep_mulF (Sum.inr 0) (Sum.inl t) (Sum.inr 1))).and
      (rep_addF (Sum.inr 1) (Sum.inr 2) (Sum.inl p)) |>.exFin 3).iff n v]
    constructor
    · rintro ⟨w, ⟨⟨h1, hb⟩, hm⟩, ha⟩
      dsimp at h1 hb hm ha
      refine ⟨by omega, ?_⟩
      rw [show (v b).val - 1 = (w 0).val by omega, hm]; omega
    · rintro ⟨hb1, heq⟩
      have hpn := (v p).isLt
      have hbn := (v b).isLt
      exact ⟨![⟨(v b).val - 1, by omega⟩, ⟨((v b).val - 1) * (v t).val, by omega⟩, ⟨1, by omega⟩],
        ⟨⟨rfl, by dsimp; omega⟩, rfl⟩, by dsimp; omega⟩⟩

private def subOneDvdF {α : Type} (b q : α) : arithLanguage.Formula α :=
  exOne (geomF (.inl b) (.inr ()) (.inl q))

private lemma rep_subOneDvdF {α : Type} (b q : α) :
    Represents (subOneDvdF b q)
      (fun _ v ↦ 1 ≤ (v b).val ∧ 1 ≤ (v q).val ∧ ((v b).val - 1) ∣ ((v q).val - 1)) :=
  ⟨fun n v ↦ by
    rw [subOneDvdF, (rep_geomF (Sum.inl b) (Sum.inr ()) (Sum.inl q)).exOne.iff n v]
    constructor
    · rintro ⟨t, hb1, heq⟩
      dsimp at hb1 heq
      exact ⟨hb1, by omega, t.val, by omega⟩
    · rintro ⟨hb1, hq1, t, ht⟩
      by_cases hb2 : (v b).val = 1
      · refine ⟨⟨0, Nat.zero_lt_of_lt (v q).isLt⟩, hb1, ?_⟩
        dsimp only [Sum.elim_inl, Sum.elim_inr]
        rw [hb2] at ht ⊢
        omega
      · have htn : t < n :=
          (Nat.le_mul_of_pos_left t (by omega : 0 < (v b).val - 1)).trans_lt
            (by have := (v q).isLt; omega)
        exact ⟨⟨t, htn⟩, hb1, by dsimp; omega⟩⟩

private def twoBaseDvdMulF {α : Type} (b x y : α) : arithLanguage.Formula α :=
  exFin 2 (addF (.inl b) (.inl b) (.inr 0) ⊓ mulF (.inl x) (.inl y) (.inr 1) ⊓
    subOneDvdF (.inr 0) (.inr 1))

private lemma rep_twoBaseDvdMulF {α : Type} (b x y : α) :
    Represents (twoBaseDvdMulF b x y) (fun n v ↦
      2 * (v b).val < n ∧ (v x).val * (v y).val < n ∧ 1 ≤ (v b).val ∧
        1 ≤ (v x).val * (v y).val ∧ (2 * (v b).val - 1) ∣ ((v x).val * (v y).val - 1)) :=
  ⟨fun n v ↦ by
    rw [twoBaseDvdMulF, (((rep_addF (Sum.inl b) (Sum.inl b) (Sum.inr 0)).and
      (rep_mulF (Sum.inl x) (Sum.inl y) (Sum.inr 1))).and
      (rep_subOneDvdF (Sum.inr 0) (Sum.inr 1)) |>.exFin 2).iff n v]
    constructor
    · rintro ⟨w, ⟨h2b, hxy⟩, h1, h2, hd⟩
      dsimp at h2b hxy h1 h2 hd
      have h2b' : 2 * (v b).val = (w 0).val := by omega
      exact ⟨h2b' ▸ (w 0).isLt, hxy ▸ (w 1).isLt, by omega, by omega, by rwa [h2b', hxy]⟩
    · rintro ⟨h2bn, hxyn, hb1, hxy1, hd⟩
      exact ⟨![⟨2 * (v b).val, h2bn⟩, ⟨(v x).val * (v y).val, hxyn⟩],
        ⟨by dsimp; omega, rfl⟩, by dsimp; omega, hxy1, hd⟩⟩

private def modSubOneF {α : Type} (r t b : α) : arithLanguage.Formula α :=
  exFin 4 (constF 1 (.inr 3) ⊓ addF (.inr 0) (.inr 3) (.inl b) ⊓ ltF (.inl r) (.inr 0) ⊓
    mulF (.inr 0) (.inr 1) (.inr 2) ⊓ addF (.inr 2) (.inl r) (.inl t))

private lemma rep_modSubOneF {α : Type} (r t b : α) :
    Represents (modSubOneF r t b)
      (fun _ v ↦ 2 ≤ (v b).val ∧ (v r).val = (v t).val % ((v b).val - 1)) :=
  ⟨fun n v ↦ by
    rw [modSubOneF, (((((rep_constF 1 (Sum.inr 3)).and
      (rep_addF (Sum.inr 0) (Sum.inr 3) (Sum.inl b))).and
      (rep_ltF (Sum.inl r) (Sum.inr 0))).and
      (rep_mulF (Sum.inr 0) (Sum.inr 1) (Sum.inr 2))).and
      (rep_addF (Sum.inr 2) (Sum.inl r) (Sum.inl t)) |>.exFin 4).iff n v]
    constructor
    · rintro ⟨w, ⟨⟨⟨h1, hb⟩, hlt⟩, hm⟩, ha⟩
      dsimp at h1 hb hlt hm ha
      have hbm : (w 0).val = (v b).val - 1 := by omega
      have ht_eq : (v t).val = (v r).val + ((v b).val - 1) * (w 1).val := by
        rw [← ha, ← hm, hbm]; ring
      exact ⟨by omega, by rw [ht_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]⟩
    · rintro ⟨hb2, hr⟩
      set m := (v b).val - 1
      set q := (v t).val / m
      have hdiv : m * q + (v r).val = (v t).val := by rw [hr]; exact Nat.div_add_mod _ _
      have hbn := (v b).isLt
      have htn := (v t).isLt
      exact ⟨![⟨m, by omega⟩, ⟨q, (Nat.div_le_self _ _).trans_lt htn⟩,
        ⟨m * q, by omega⟩, ⟨1, by omega⟩],
        ⟨⟨⟨rfl, by dsimp; omega⟩, by dsimp; rw [hr]; exact Nat.mod_lt _ (by omega)⟩, rfl⟩, hdiv⟩⟩

private def ltSubOneF {α : Type} (q b : α) : arithLanguage.Formula α :=
  exFin 2 (constF 1 (.inr 1) ⊓ addF (.inr 0) (.inr 1) (.inl b) ⊓ ltF (.inl q) (.inr 0))

private lemma rep_ltSubOneF {α : Type} (q b : α) :
    Represents (ltSubOneF q b) (fun _ v ↦ 1 ≤ (v b).val ∧ (v q).val < (v b).val - 1) :=
  ⟨fun n v ↦ by
    rw [ltSubOneF, (((rep_constF 1 (Sum.inr 1)).and
      (rep_addF (Sum.inr 0) (Sum.inr 1) (Sum.inl b))).and
      (rep_ltF (Sum.inl q) (Sum.inr 0)) |>.exFin 2).iff n v]
    constructor
    · rintro ⟨w, ⟨h1, hb⟩, hlt⟩; dsimp at h1 hb hlt; omega
    · rintro ⟨hb1, hlt⟩
      have hbn := (v b).isLt
      exact ⟨![⟨(v b).val - 1, by omega⟩, ⟨1, by omega⟩], ⟨rfl, by dsimp; omega⟩, hlt⟩⟩

private def divModF {α : Type} (k q d r : α) : arithLanguage.Formula α :=
  exOne (mulF (.inl q) (.inl d) (.inr ()) ⊓ addF (.inr ()) (.inl r) (.inl k))

private lemma rep_divModF {α : Type} (k q d r : α) :
    Represents (divModF k q d r) (fun _ v ↦ (v k).val = (v q).val * (v d).val + (v r).val) :=
  ⟨fun n v ↦ by
    rw [divModF, ((rep_mulF (Sum.inl q) (Sum.inl d) (Sum.inr ())).and
      (rep_addF (Sum.inr ()) (Sum.inl r) (Sum.inl k))).exOne.iff n v]
    exact ⟨fun ⟨a, hm, ha⟩ ↦ by dsimp at hm ha; omega,
      fun h ↦ ⟨⟨(v q).val * (v d).val, by have := (v k).isLt; omega⟩, rfl, h.symm⟩⟩⟩

private def minWitnessF {α : Type} (b p t : α) : arithLanguage.Formula α :=
  geF 2 p ⊓ pow2VarF p ⊓ geomF b t p ⊓ twoBaseDvdMulF b p b ⊓
    allOne ((geF 2 (.inr ()) ⊓ ltF (.inr ()) (.inl p) ⊓ pow2VarF (.inr ())) ⟹
      ∼(subOneDvdF (.inl b) (.inr ()) ⊓ twoBaseDvdMulF (.inl b) (.inr ()) (.inl b)))

private lemma rep_minWitnessF {α : Type} (b p t : α) :
    Represents (minWitnessF b p t)
      (fun n v ↦ 1 ≤ (v b).val ∧ IsMinBaseWitness n (v b).val (v p).val (v t).val) :=
  ⟨fun n v ↦ by
    rw [minWitnessF, (((((rep_geF 2 p).and (rep_pow2VarF p)).and (rep_geomF b t p)).and
      (rep_twoBaseDvdMulF b p b)).and
      ((((rep_geF 2 (Sum.inr ())).and (rep_ltF (Sum.inr ()) (Sum.inl p))).and
        (rep_pow2VarF (Sum.inr ()))).imp
        ((rep_subOneDvdF (Sum.inl b) (Sum.inr ())).and
          (rep_twoBaseDvdMulF (Sum.inl b) (Sum.inr ()) (Sum.inl b))).not).allOne).iff n v]
    constructor
    · rintro ⟨⟨⟨⟨hp2, hpow⟩, hb1, hg⟩, h2bn, hpbn, _, _, hd⟩, hall⟩
      refine ⟨hb1, by omega, (v p).isLt, hpbn, hpow, hg, hd,
        fun Q hQ1 hQlt hQpow ⟨hd1, hd2⟩ ↦ ?_⟩
      have hQbn : Q * (v b).val < n := (Nat.mul_lt_mul_of_pos_right hQlt hb1).trans hpbn
      exact hall ⟨Q, hQlt.trans (v p).isLt⟩ ⟨⟨hQ1, hQlt⟩, hQpow⟩
        ⟨⟨hb1, by dsimp; omega, hd1⟩, h2bn, hQbn, hb1, by dsimp; nlinarith, hd2⟩
    · rintro ⟨hb1, hp1, _, hpbn, hpow, hg, hd, hmin⟩
      have h2bn : 2 * (v b).val < n := (Nat.mul_le_mul_right _ hp1).trans_lt hpbn
      refine ⟨⟨⟨⟨hp1, hpow⟩, hb1, hg⟩, h2bn, hpbn, hb1, by nlinarith, hd⟩, ?_⟩
      rintro q ⟨⟨hq2, hqlt⟩, hqpow⟩ ⟨⟨_, _, hd1⟩, _, _, _, _, hd2⟩
      exact hmin q.val hq2 hqlt hqpow ⟨hd1, hd2⟩⟩

private def smallBaseF {α : Type} (d b : α) : arithLanguage.Formula α :=
  geF 4 b ⊓ pow2VarF b ⊓ exFin 2 (minWitnessF (.inl b) (.inr 0) (.inr 1) ⊓
    modSubOneF (.inl d) (.inr 1) (.inl b))

private lemma rep_smallBaseF {α : Type} (d b : α) :
    Represents (smallBaseF d b) (fun n v ↦ IsSmallBasePair n (v d).val (v b).val) :=
  ⟨fun n v ↦ by
    rw [smallBaseF, (((rep_geF 4 b).and (rep_pow2VarF b)).and
      (((rep_minWitnessF (Sum.inl b) (Sum.inr 0) (Sum.inr 1)).and
        (rep_modSubOneF (Sum.inl d) (Sum.inr 1) (Sum.inl b))).exFin 2)).iff n v]
    constructor
    · rintro ⟨⟨hb4, hbpow⟩, w, ⟨_, hmw⟩, _, hmod⟩
      exact ⟨hb4, (v b).isLt, hbpow, (w 0).val, (w 1).val, (w 1).isLt, hmw, hmod⟩
    · rintro ⟨hb4, _, hbpow, P, T, hTn, hmw, hmod⟩
      exact ⟨⟨hb4, hbpow⟩, ![⟨P, hmw.2.1⟩, ⟨T, hTn⟩],
        ⟨⟨by dsimp; omega, hmw⟩, by dsimp; omega, hmod⟩⟩⟩

private def maxSmallBaseF {α : Type} (d : α) : arithLanguage.Formula α :=
  allOne (allOne (allOne
    ((constF 1 (.inr ()) ⊓ addF (.inl (.inl (.inl d))) (.inr ()) (.inl (.inl (.inr ())))) ⟹
      ∼(smallBaseF (.inl (.inl (.inr ()))) (.inl (.inr ()))))))

private lemma rep_maxSmallBaseF {α : Type} (d : α) :
    Represents (maxSmallBaseF d) (fun n v ↦
      ∀ d' B' : Fin n, d'.val = (v d).val + 1 → ¬IsSmallBasePair n d'.val B'.val) :=
  ⟨fun n v ↦ by
    rw [maxSmallBaseF, (((((rep_constF 1 (Sum.inr ())).and
      (rep_addF (Sum.inl (Sum.inl (Sum.inl d))) (Sum.inr ())
        (Sum.inl (Sum.inl (Sum.inr ()))))).imp
      (rep_smallBaseF (Sum.inl (Sum.inl (Sum.inr ())))
        (Sum.inl (Sum.inr ()))).not).allOne).allOne).allOne.iff n v]
    constructor
    · intro h d' B' hd' hpair
      exact h d' B' ⟨1, by have := d'.isLt; omega⟩ ⟨rfl, by dsimp; omega⟩ hpair
    · rintro h d' B' one ⟨h1, ha⟩
      dsimp at h1 ha
      exact h d' B' (by omega)⟩

private def smallPowF : ℕ → {α : Type} → α → α → arithLanguage.Formula α
  | 0, _, _, _ => ⊥
  | m + 1, _, k, y => smallPowF m k y ⊔ (constF m k ⊓ constF (2 ^ m) y)

private lemma rep_smallPowF : ∀ (m : ℕ) {α : Type} (k y : α),
    Represents (smallPowF m k y) (fun _ v ↦ (v k).val < m ∧ (v y).val = 2 ^ (v k).val)
  | 0, _, _, _ => ⟨fun _ _ ↦ by simp [smallPowF, Formula.Realize]⟩
  | m + 1, _, k, y => ⟨fun n v ↦ by
    rw [smallPowF, ((rep_smallPowF m k y).or
      ((rep_constF m k).and (rep_constF (2 ^ m) y))).iff n v]
    constructor
    · rintro (⟨hlt, heq⟩ | ⟨hk, hy⟩)
      · exact ⟨by omega, heq⟩
      · exact ⟨by omega, by rw [hk, hy]⟩
    · rintro ⟨hlt, heq⟩
      by_cases hkm : (v k).val = m
      · exact .inr ⟨hkm, hkm ▸ heq⟩
      · exact .inl ⟨by omega, heq⟩⟩

/-- First-order formula over `arithLanguage` (`FO(≤, +, ×)`) uniformly defining `y.val = 2 ^ k.val`
at free variables `0` (`k`) and `1` (`y`) on every finite domain `Fin n`. -/
def powTwoFormula : arithLanguage.Formula (Fin 2) :=
  let kV : Fin 2 ⊕ Fin 11 := .inl 0
  let yV : Fin 2 ⊕ Fin 11 := .inl 1
  let dV : Fin 2 ⊕ Fin 11 := .inr 0
  let bV : Fin 2 ⊕ Fin 11 := .inr 1
  let pdV : Fin 2 ⊕ Fin 11 := .inr 2
  let tdV : Fin 2 ⊕ Fin 11 := .inr 3
  let qV : Fin 2 ⊕ Fin 11 := .inr 4
  let rV : Fin 2 ⊕ Fin 11 := .inr 5
  let pqV : Fin 2 ⊕ Fin 11 := .inr 6
  let tqV : Fin 2 ⊕ Fin 11 := .inr 7
  let yrV : Fin 2 ⊕ Fin 11 := .inr 8
  let p2V : Fin 2 ⊕ Fin 11 := .inr 9
  let t2V : Fin 2 ⊕ Fin 11 := .inr 10
  smallPowF 12 0 1 ⊔
    (geF 12 0 ⊓
      exFin 11
        (geF 3 dV ⊓ geF 4 bV ⊓ pow2VarF bV ⊓
         minWitnessF bV pdV tdV ⊓ modSubOneF dV tdV bV ⊓
         maxSmallBaseF dV ⊓
         divModF kV qV dV rV ⊓ ltF rV dV ⊓ ltSubOneF qV bV ⊓
         pow2VarF pqV ⊓ geomF bV tqV pqV ⊓ modSubOneF qV tqV bV ⊓
         ltF yrV bV ⊓ pow2VarF yrV ⊓ ltF t2V pdV ⊓
         pow2VarF p2V ⊓ geomF bV t2V p2V ⊓ twoBaseDvdMulF bV p2V yrV ⊓
         modSubOneF rV t2V bV ⊓ mulF pqV yrV yV))

/-- **First-order definability of binary exponentiation in `FO(≤, +, ×)`.** On every finite domain
`Fin n` and for all `k y : Fin n`, `powTwoFormula.Realize ![k, y] ↔ y.val = 2 ^ k.val`. -/
theorem realize_powTwoFormula {n : ℕ} (k y : Fin n) :
    powTwoFormula.Realize ![k, y] ↔ y.val = 2 ^ k.val := by
  let kV : Fin 2 ⊕ Fin 11 := .inl 0
  let yV : Fin 2 ⊕ Fin 11 := .inl 1
  let dV : Fin 2 ⊕ Fin 11 := .inr 0
  let bV : Fin 2 ⊕ Fin 11 := .inr 1
  let pdV : Fin 2 ⊕ Fin 11 := .inr 2
  let tdV : Fin 2 ⊕ Fin 11 := .inr 3
  let qV : Fin 2 ⊕ Fin 11 := .inr 4
  let rV : Fin 2 ⊕ Fin 11 := .inr 5
  let pqV : Fin 2 ⊕ Fin 11 := .inr 6
  let tqV : Fin 2 ⊕ Fin 11 := .inr 7
  let yrV : Fin 2 ⊕ Fin 11 := .inr 8
  let p2V : Fin 2 ⊕ Fin 11 := .inr 9
  let t2V : Fin 2 ⊕ Fin 11 := .inr 10
  have hbody :=
    rep_geF 3 dV |>.and (rep_geF 4 bV) |>.and (rep_pow2VarF bV)
      |>.and (rep_minWitnessF bV pdV tdV)
      |>.and (rep_modSubOneF dV tdV bV)
      |>.and (rep_maxSmallBaseF dV)
      |>.and (rep_divModF kV qV dV rV)
      |>.and (rep_ltF rV dV)
      |>.and (rep_ltSubOneF qV bV)
      |>.and (rep_pow2VarF pqV)
      |>.and (rep_geomF bV tqV pqV)
      |>.and (rep_modSubOneF qV tqV bV)
      |>.and (rep_ltF yrV bV)
      |>.and (rep_pow2VarF yrV)
      |>.and (rep_ltF t2V pdV)
      |>.and (rep_pow2VarF p2V)
      |>.and (rep_geomF bV t2V p2V)
      |>.and (rep_twoBaseDvdMulF bV p2V yrV)
      |>.and (rep_modSubOneF rV t2V bV)
      |>.and (rep_mulF pqV yrV yV)
  have hfull := (rep_smallPowF 12 (0 : Fin 2) 1).or ((rep_geF 12 0).and (hbody.exFin 11))
  rw [powTwoFormula, hfull.iff n ![k, y], powTwo_fin_iff k y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun w ↦ ?_))
  dsimp [kV, yV, dV, bV, pdV, tdV, qV, rV, pqV, tqV, yrV, p2V, t2V]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd3, hb4⟩, hbP⟩, _, hmw⟩, _, hdM⟩, hmax⟩, hkD⟩, hrd⟩, _, hqb⟩,
      hpqP⟩, _, hpqG⟩, _, hqM⟩, hyrB⟩, hyrP⟩, ht2pd⟩, hp2P⟩, _, hp2G⟩, _, hp2yr, _, _, hp2D⟩,
      _, hrM⟩, hyM⟩
    exact ⟨hd3, hb4, hbP, hmw, hdM, hmax, hkD, hrd, hqb, hpqP, hpqG, hqM, hyrB, hyrP,
      ht2pd, hp2yr, hp2P, hp2G, hp2D, hrM, hyM.symm⟩
  · rintro ⟨hd3, hb4, hbP, hmw, hdM, hmax, hkD, hrd, hqb, hpqP, hpqG, hqM, hyrB, hyrP,
      ht2pd, hp2yr, hp2P, hp2G, hp2D, hrM, hyM⟩
    have h2bn : 2 * (w 1).val < n := (Nat.mul_le_mul_right _ hmw.1).trans_lt hmw.2.2.1
    have hp2_1 : 1 ≤ (w 9).val := by obtain ⟨a, ha⟩ := hp2P; rw [ha]; exact Nat.one_le_two_pow
    have hyr_1 : 1 ≤ (w 8).val := by obtain ⟨a, ha⟩ := hyrP; rw [ha]; exact Nat.one_le_two_pow
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd3, hb4⟩, hbP⟩, by omega, hmw⟩, by omega, hdM⟩, hmax⟩, hkD⟩,
      hrd⟩, by omega, hqb⟩, hpqP⟩, by omega, hpqG⟩, by omega, hqM⟩, hyrB⟩, hyrP⟩, ht2pd⟩,
      hp2P⟩, by omega, hp2G⟩, h2bn, hp2yr, by omega, by nlinarith, hp2D⟩, by omega, hrM⟩,
      hyM.symm⟩

private def pow2AtF {α : Type} (k y : α) : arithLanguage.Formula α :=
  powTwoFormula.relabel ![k, y]

private lemma rep_pow2AtF {α : Type} (k y : α) :
    Represents (pow2AtF k y) (fun _ v ↦ (v y).val = 2 ^ (v k).val) := by
  have hrep : Represents powTwoFormula (fun _ u ↦ (u 1).val = 2 ^ (u 0).val) :=
    ⟨fun m u ↦ by
      have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
      rw [hu]; exact realize_powTwoFormula (u 0) (u 1)⟩
  exact hrep.relabel ![k, y]

/-- First-order formula over `arithLanguage` (`FO(≤, +, ×)`) uniformly defining `BIT(x, k)`
(`x.val.testBit k.val = true`) at free variables `0` (`x`) and `1` (`k`) on every `Fin n`. -/
def bitFormula : arithLanguage.Formula (Fin 2) :=
  exFin 6
    (pow2AtF (.inl 1) (.inr 0) ⊓
     divModF (.inl 0) (.inr 1) (.inr 0) (.inr 2) ⊓
     ltF (.inr 2) (.inr 0) ⊓
     constF 1 (.inr 5) ⊓
     addF (.inr 3) (.inr 3) (.inr 4) ⊓
     addF (.inr 4) (.inr 5) (.inr 1))

/-- **First-order definability of `BIT` in finite ordered arithmetic `FO(≤, +, ×)`**
([Immerman, Theorem 1.17(2)][Immerman1999]; [Libkin, Theorem 6.12][Libkin2004]). On every finite
domain `Fin n` and for all `x k : Fin n`,
`bitFormula.Realize ![x, k] ↔ x.val.testBit k.val = true`. -/
theorem realize_bitFormula {n : ℕ} (x k : Fin n) :
    bitFormula.Realize ![x, k] ↔ x.val.testBit k.val = true := by
  have hrep :=
    ((((((rep_pow2AtF (α := Fin 2 ⊕ Fin 6) (.inl 1) (.inr 0)).and
      (rep_divModF (.inl 0) (.inr 1) (.inr 0) (.inr 2))).and
      (rep_ltF (.inr 2) (.inr 0))).and (rep_constF 1 (.inr 5))).and
      (rep_addF (.inr 3) (.inr 3) (.inr 4))).and
      (rep_addF (.inr 4) (.inr 5) (.inr 1))).exFin 6
  have hiff := hrep.iff n ![x, k]
  rw [bitFormula, hiff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨w, ⟨⟨⟨⟨hy, hdiv⟩, hrlt⟩, h1⟩, hhh⟩, hq⟩
    dsimp at hy hdiv hrlt h1 hhh hq
    have hxq : x.val / 2 ^ k.val = (w 1).val := by
      rw [← hy, hdiv, mul_comm, Nat.mul_add_div (by rw [hy]; exact Nat.two_pow_pos _),
        Nat.div_eq_zero_iff.mpr (.inr hrlt), add_zero]
    rw [hxq]; omega
  · intro hodd
    have hy_le : 2 ^ k.val ≤ x.val := by
      by_contra hgt
      have : x.val / 2 ^ k.val = 0 := Nat.div_eq_zero_iff.mpr (.inr (lt_of_not_ge hgt))
      omega
    have hyn : 2 ^ k.val < n := hy_le.trans_lt x.isLt
    set q := x.val / 2 ^ k.val
    set r := x.val % 2 ^ k.val
    have hqn : q < n := (Nat.div_le_self _ _).trans_lt x.isLt
    have hrlt : r < 2 ^ k.val := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hq_split : 2 * (q / 2) + 1 = q := by omega
    refine ⟨![⟨2 ^ k.val, hyn⟩, ⟨q, hqn⟩, ⟨r, hrlt.trans hyn⟩,
      ⟨q / 2, (Nat.div_le_self _ _).trans_lt hqn⟩,
      ⟨2 * (q / 2), (by omega : 2 * (q / 2) ≤ q).trans_lt hqn⟩,
      ⟨1, (by omega : 1 ≤ q).trans_lt hqn⟩],
      ⟨⟨⟨⟨rfl, by dsimp; rw [mul_comm]; exact (Nat.div_add_mod _ _).symm⟩, hrlt⟩, rfl⟩,
        by dsimp; exact (two_mul (q / 2)).symm⟩, by dsimp; exact hq_split⟩

/-! ### Ceiling logarithm and fixed-root candidate predicates on `Fin n` -/

/-- First-order formula over `arithLanguage` testing whether a candidate `h : Fin n` satisfies
`h.val = Nat.clog 2 n`. Since `Nat.clog 2 n < n` for every `1 ≤ n`, a unique witness exists in
`Fin n` whenever `1 ≤ n` (and none exists in `Fin 0`). -/
def ceilLogTwoFormula : arithLanguage.Formula (Fin 1) :=
  (constF 0 0 ⊓ ∼(exOne (constF 1 (.inr ())))) ⊔
    exFin 3 (constF 1 (.inr 2) ⊓ addF (.inr 0) (.inr 2) (.inl 0) ⊓
      pow2AtF (.inr 0) (.inr 1) ⊓ ∼(exOne (pow2AtF (.inl (.inl 0)) (.inr ()))))

/-- Exact semantics of `ceilLogTwoFormula` on candidates `h : Fin n`:
`ceilLogTwoFormula.Realize ![h] ↔ h.val = Nat.clog 2 n`. -/
theorem realize_ceilLogTwoFormula {n : ℕ} (h : Fin n) :
    ceilLogTwoFormula.Realize ![h] ↔ h.val = Nat.clog 2 n := by
  have hrep :=
    ((rep_constF 0 (0 : Fin 1)).and
      ((rep_constF (α := Fin 1 ⊕ Unit) 1 (.inr ())).exOne).not).or
      (((((rep_constF (α := Fin 1 ⊕ Fin 3) 1 (.inr 2)).and
        (rep_addF (.inr 0) (.inr 2) (.inl 0))).and
        (rep_pow2AtF (.inr 0) (.inr 1))).and
        ((rep_pow2AtF (α := (Fin 1 ⊕ Fin 3) ⊕ Unit) (.inl (.inl 0)) (.inr ())).exOne).not).exFin 3)
  have hiff := hrep.iff n ![h]
  rw [ceilLogTwoFormula, hiff]
  by_cases hn1 : n = 1
  · subst hn1
    constructor
    · intro _
      have hc0 : Nat.clog 2 1 = 0 := by decide
      have := h.isLt
      omega
    · intro _
      exact .inl ⟨by have := h.isLt; dsimp; omega,
        fun ⟨a, ha⟩ ↦ by have := a.isLt; dsimp at ha; omega⟩
  · have hn2 : 2 ≤ n := by have := h.isLt; omega
    have hc1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    have hclo : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have hchi : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    constructor
    · rintro (⟨_, hno1⟩ | ⟨w, ⟨⟨h1, ha⟩, hpow⟩, hno⟩)
      · exact absurd ⟨⟨1, hn2⟩, rfl⟩ hno1
      · dsimp at h1 ha hpow hno
        have hlo : 2 ^ (h.val - 1) < n := by
          rw [show h.val - 1 = (w 0).val by omega, ← hpow]; exact (w 1).isLt
        have hhi : n ≤ 2 ^ h.val := by
          by_contra hgt
          exact hno ⟨⟨2 ^ h.val, lt_of_not_ge hgt⟩, rfl⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : h.val ≤ Nat.clog 2 n - 1)
          omega
        · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.clog 2 n ≤ h.val - 1)
          omega
    · intro hh
      right
      rw [← hh] at hc1 hclo hchi
      exact ⟨![⟨h.val - 1, (by omega : h.val - 1 < h.val).trans h.isLt⟩, ⟨2 ^ (h.val - 1), hclo⟩,
        ⟨1, hn2⟩], ⟨⟨rfl, by dsimp; omega⟩, rfl⟩,
        fun ⟨yh, hyh⟩ ↦ by dsimp at hyh; have := yh.isLt; omega⟩

private def fixedPowF : ℕ → {α : Type} → α → α → arithLanguage.Formula α
  | 0, _, _, y => constF 1 y
  | 1, _, x, y => eqF x y
  | m + 2, _, x, y =>
    exOne (fixedPowF (m + 1) (.inl x) (.inr ()) ⊓ mulF (.inr ()) (.inl x) (.inl y))

private lemma rep_fixedPowF : ∀ (m : ℕ) {α : Type} (x y : α),
    Represents (fixedPowF m x y) (fun _ v ↦ (v y).val = (v x).val ^ m)
  | 0, _, _, y => ⟨fun n v ↦ by simpa [fixedPowF] using (rep_constF 1 y).iff n v⟩
  | 1, _, x, y => ⟨fun n v ↦ by rw [fixedPowF, (rep_eqF x y).iff n v, pow_one, eq_comm]⟩
  | m + 2, _, x, y => ⟨fun n v ↦ by
    rw [fixedPowF, (((rep_fixedPowF (m + 1) (Sum.inl x) (Sum.inr ())).and
      (rep_mulF (Sum.inr ()) (Sum.inl x) (Sum.inl y))).exOne).iff n v]
    constructor
    · rintro ⟨p, hp, hm⟩
      dsimp at hp hm
      rw [← hm, hp, ← pow_succ (v x).val (m + 1)]
    · intro hy
      by_cases hx0 : (v x).val = 0
      · exact ⟨⟨0, Nat.zero_lt_of_lt (v y).isLt⟩,
          by dsimp; simp [hx0], by dsimp; rw [hy, hx0]; simp⟩
      · have hsucc_lt : (v x).val ^ (m + 1) * (v x).val < n := by
          rw [← pow_succ (v x).val (m + 1), ← hy]
          exact (v y).isLt
        have hpn : (v x).val ^ (m + 1) < n :=
          (Nat.le_mul_of_pos_right _ (by omega)).trans_lt hsucc_lt
        exact ⟨⟨(v x).val ^ (m + 1), hpn⟩, rfl,
          by dsimp; rw [hy, pow_succ (v x).val (m + 1)]⟩⟩

/-- For each fixed `m : ℕ`, first-order formula over `arithLanguage` testing whether a candidate
`t : Fin n` satisfies `1 ≤ t.val ∧ (t.val - 1) ^ m < n ∧ n ≤ t.val ^ m` (i.e., `t.val = ⌈n^(1/m)⌉`
when `m ≥ 1`). Because `t` ranges over `Fin n`, no candidate satisfies the formula when the
ceiling root is at least `n` (for example `m = 0`, `m = 1`, or `m = 2` on `Fin 2`, where
`⌈√2⌉ = 2 ∉ Fin 2`). -/
def ceilRootFormula (m : ℕ) : arithLanguage.Formula (Fin 1) :=
  exFin 3 (constF 1 (.inr 2) ⊓ addF (.inr 0) (.inr 2) (.inl 0) ⊓
    fixedPowF m (.inr 0) (.inr 1) ⊓ ∼(exOne (fixedPowF m (.inl (.inl 0)) (.inr ()))))

/-- Exact semantics of `ceilRootFormula m` on candidates `t : Fin n`. -/
theorem realize_ceilRootFormula (m : ℕ) {n : ℕ} (t : Fin n) :
    (ceilRootFormula m).Realize ![t] ↔
      1 ≤ t.val ∧ (t.val - 1) ^ m < n ∧ n ≤ t.val ^ m := by
  have hrep :=
    ((((rep_constF (α := Fin 1 ⊕ Fin 3) 1 (.inr 2)).and
      (rep_addF (.inr 0) (.inr 2) (.inl 0))).and
      (rep_fixedPowF m (.inr 0) (.inr 1))).and
      ((rep_fixedPowF (α := (Fin 1 ⊕ Fin 3) ⊕ Unit) m (.inl (.inl 0))
        (.inr ())).exOne).not).exFin 3
  have hiff := hrep.iff n ![t]
  rw [ceilRootFormula, hiff]
  constructor
  · rintro ⟨w, ⟨⟨h1, ha⟩, hp⟩, hno⟩
    dsimp at h1 ha hp hno
    refine ⟨by omega, by rw [show t.val - 1 = (w 0).val by omega, ← hp]; exact (w 1).isLt, ?_⟩
    by_contra hlt
    exact hno ⟨⟨t.val ^ m, lt_of_not_ge hlt⟩, rfl⟩
  · rintro ⟨ht1, hlo, hhi⟩
    have htn := t.isLt
    exact ⟨![⟨t.val - 1, by omega⟩, ⟨(t.val - 1) ^ m, hlo⟩, ⟨1, by omega⟩],
      ⟨⟨rfl, by dsimp; omega⟩, rfl⟩, fun ⟨pt, hpt⟩ ↦ by dsimp at hpt; have := pt.isLt; omega⟩

/-! ### Bidirectional formula equivalence `FO(≤, +, ×) = FO(≤, BIT)` -/

private def arithToOrderedFunctions (L : Language) :
    ∀ {m : ℕ}, (arithExpansion L).Functions m → (language L).Term (Fin m)
  | _, .inl f => ((LHom.sumInl : L →ᴸ language L).onFunction f).term
  | _, .inr f => Empty.elim f

private noncomputable def arithToOrderedRelations (L : Language) :
    ∀ {m : ℕ}, (arithExpansion L).Relations m → (language L).Formula (Fin m)
  | _, .inl R => ((LHom.sumInl : L →ᴸ language L).onRelation R).formula fun i => .var i
  | _, .inr .le => le L (.var 0) (.var 1)
  | _, .inr .add => addition L
  | _, .inr .mul => multiplication L

/-- Translate a bounded formula of `arithExpansion L` (`FO(≤, +, ×)` over `L`) into
`Ordered.language L` (`FO(≤, BIT, 0, 1, max)` over `L`), unfolding `≤`, `+`, and `×` via
`Ordered.le`, `Ordered.addition`, and `Ordered.multiplication`. -/
noncomputable def arithToOrdered (L : Language) {α : Type*} {k : ℕ} :
    (arithExpansion L).BoundedFormula α k → (language L).BoundedFormula α k :=
  unfoldSymbols (arithToOrderedFunctions L) (arithToOrderedRelations L)

/-- **Truth preservation for `FO(≤, +, ×) → FO(≤, BIT)`**
([Immerman, Theorem 1.17(1)][Immerman1999]; [Libkin, Corollary 6.15][Libkin2004]). On every finite
domain `Fin n` with `2 ≤ n` and every `L`-structure on `Fin n`, `arithToOrdered` preserves
satisfaction of bounded formulas. -/
theorem realize_arithToOrdered {L : Language} {α : Type*} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {k : ℕ} (φ : (arithExpansion L).BoundedFormula α k)
    (v : α → Fin n) (xs : Fin k → Fin n) :
    (arithToOrdered L φ).Realize v xs ↔ φ.Realize v xs := by
  refine realize_unfoldSymbols (fun f x => ?_) (fun R x => ?_) φ v xs
  · rcases f with f | f
    · rfl
    · exact Empty.elim f
  · rcases R with R | R
    · exact Formula.realize_rel
    · cases R
      · exact realize_le _ _ x
      · exact realize_addition x
      · exact realize_multiplication x

/-- Formula specialization of `realize_arithToOrdered` on `Fin n` (`2 ≤ n`). -/
@[simp, fo_realize]
theorem realize_arithToOrdered_formula {L : Language} {α : Type*} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (φ : (arithExpansion L).Formula α) (v : α → Fin n) :
    Formula.Realize (arithToOrdered L φ) v ↔ φ.Realize v :=
  realize_arithToOrdered φ v default

private abbrev numericRelLanguage : Language where
  Functions _ := Empty
  Relations := NumericRelation

private noncomputable def splitNumericConstantsHom (L : Language) :
    language L →ᴸ (L.sum numericRelLanguage)[[NumericFunction 0]] where
  onFunction {_} f := match f with
    | .inl f => .inl (.inl f)
    | .inr .zero => .inr .zero
    | .inr .one => .inr .one
    | .inr .max => .inr .max
  onRelation {_} R := .inl R

private noncomputable def numericRelToArithFunctions (L : Language) :
    ∀ {m : ℕ}, (L.sum numericRelLanguage).Functions m → (arithExpansion L).Term (Fin m)
  | _, .inl f => ((LHom.sumInl : L →ᴸ arithExpansion L).onFunction f).term
  | _, .inr f => Empty.elim f

private noncomputable def numericRelToArithRelations (L : Language) :
    ∀ {m : ℕ}, (L.sum numericRelLanguage).Relations m → (arithExpansion L).Formula (Fin m)
  | _, .inl R => ((LHom.sumInl : L →ᴸ arithExpansion L).onRelation R).formula fun i => .var i
  | _, .inr .le => (LHom.sumInr : arithLanguage →ᴸ arithExpansion L).onFormula (leF 0 1)
  | _, .inr .bit => (LHom.sumInr : arithLanguage →ᴸ arithExpansion L).onFormula bitFormula

private def maxF {α : Type} (x : α) : arithLanguage.Formula α :=
  allOne (leF (.inr ()) (.inl x))

private lemma rep_maxF {α : Type} (x : α) :
    Represents (maxF x) (fun n v ↦ (v x).val = n - 1) :=
  ⟨fun n v ↦ by
    rw [maxF, (rep_leF (Sum.inr ()) (Sum.inl x)).allOne.iff n v]
    constructor
    · intro h
      have hlt := (v x).isLt
      have hle := h ⟨n - 1, by omega⟩
      dsimp at hle
      omega
    · intro hx a
      have := a.isLt
      dsimp
      omega⟩

private def numericConstFormula : NumericFunction 0 → arithLanguage.Formula (Fin 1)
  | .zero => constF 0 0
  | .one => constF 1 0
  | .max => maxF 0

private lemma realize_numericConstFormula {n : ℕ}
    (c : NumericFunction 0) (x : Fin n) :
    (numericConstFormula c).Realize ![x] ↔ x.val = c.index n := by
  cases c with
  | zero => exact (rep_constF 0 (0 : Fin 1)).iff n ![x]
  | one => exact (rep_constF 1 (0 : Fin 1)).iff n ![x]
  | max => exact (rep_maxF (0 : Fin 1)).iff n ![x]

/-- Translate a formula of `Ordered.language L` (`FO(≤, BIT, 0, 1, max)` over `L`) into
`arithExpansion L` (`FO(≤, +, ×)` over `L`), replacing `BIT` by `bitFormula` and eliminating the
numeric constants `0`, `1`, and `max` via existential quantification over their unique arithmetic
definitions. -/
noncomputable def orderedToArith (L : Language) {α : Type*} (φ : (language L).Formula α) :
    (arithExpansion L).Formula α :=
  let ψ : (L.sum numericRelLanguage).Formula (NumericFunction 0 ⊕ α) :=
    BoundedFormula.constantsVarsEquiv ((splitNumericConstantsHom L).onFormula φ)
  let ψ' : (arithExpansion L).Formula (α ⊕ NumericFunction 0) :=
    Formula.relabel Sum.swap
      (unfoldSymbols (numericRelToArithFunctions L) (numericRelToArithRelations L) ψ)
  let constDefs : (arithExpansion L).Formula (α ⊕ NumericFunction 0) :=
    Formula.iInf fun c : NumericFunction 0 =>
      ((LHom.sumInr : arithLanguage →ᴸ arithExpansion L).onFormula
        (numericConstFormula c)).relabel (fun _ => Sum.inr c)
  Formula.iExs (NumericFunction 0) (constDefs ⊓ ψ')

/-- **Truth preservation for `FO(≤, BIT) → FO(≤, +, ×)`**
([Immerman, Theorem 1.17(2)][Immerman1999]; [Libkin, Theorem 6.12 and Corollary 6.15][Libkin2004]).
On every finite domain `Fin n` with `2 ≤ n` and every `L`-structure on `Fin n`, `orderedToArith`
preserves satisfaction of formulas. Together with `realize_arithToOrdered_formula`, this
establishes the bidirectional equivalence `FO(≤, +, ×) = FO(≤, BIT)`. -/
@[simp, fo_realize]
theorem realize_orderedToArith {L : Language} {α : Type*} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (φ : (language L).Formula α) (v : α → Fin n) :
    (orderedToArith L φ).Realize v ↔ φ.Realize v := by
  let : numericRelLanguage.Structure (Fin n) :=
    { funMap := fun f => f.elim
      RelMap := fun r x => (numericStructure (n := n) Fact.out).RelMap r x }
  let cVal : NumericFunction 0 → Fin n := fun c => ⟨c.index n, c.index_lt Fact.out⟩
  let : (constantsOn (NumericFunction 0)).Structure (Fin n) := constantsOn.structure cVal
  have hexp : (splitNumericConstantsHom L).IsExpansionOn (Fin n) :=
    { map_onFunction := fun f x => by
        rcases f with f | c
        · rfl
        · cases c <;> rfl
      map_onRelation := fun R x => by
        rcases R with R | r <;> rfl }
  have hunfold : ∀ u : NumericFunction 0 ⊕ α → Fin n,
      Formula.Realize
        (unfoldSymbols (numericRelToArithFunctions L) (numericRelToArithRelations L)
          (BoundedFormula.constantsVarsEquiv ((splitNumericConstantsHom L).onFormula φ))) u ↔
      Formula.Realize
        (BoundedFormula.constantsVarsEquiv ((splitNumericConstantsHom L).onFormula φ)) u := by
    intro u
    refine realize_unfoldSymbols_formula (fun f x => ?_) (fun R x => ?_) _ u
    · rcases f with f | f
      · rfl
      · exact Empty.elim f
    · rcases R with R | r
      · exact Formula.realize_rel
      · cases r with
        | le =>
          rw [numericRelToArithRelations, LHom.realize_onFormula]
          exact Iff.rfl
        | bit =>
          rw [numericRelToArithRelations, LHom.realize_onFormula]
          have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
          rw [hx]
          exact realize_bitFormula (x 0) (x 1)
  have hsem :
      Formula.Realize
        (unfoldSymbols (numericRelToArithFunctions L) (numericRelToArithRelations L)
          (BoundedFormula.constantsVarsEquiv
            ((splitNumericConstantsHom L).onFormula φ))) (Sum.elim cVal v) ↔
      φ.Realize v :=
    (hunfold _).trans <|
      BoundedFormula.realize_constantsVarsEquiv.trans (LHom.realize_onFormula _ _)
  have hconst : ∀ (cs : NumericFunction 0 → Fin n),
      (∀ c : NumericFunction 0,
        (numericConstFormula c).Realize (fun _ : Fin 1 => cs c)) ↔ cs = cVal := by
    intro cs
    constructor
    · intro h
      funext c
      apply Fin.ext
      have hc := h c
      have hfun : (fun _ : Fin 1 => cs c) = ![cs c] := by funext i; fin_cases i; rfl
      rw [hfun, realize_numericConstFormula] at hc
      exact hc
    · rintro rfl c
      have hfun : (fun _ : Fin 1 => cVal c) = ![cVal c] := by funext i; fin_cases i; rfl
      rw [hfun, realize_numericConstFormula]
  fo_simp [orderedToArith]
  constructor
  · rintro ⟨cs, hcs, hψ⟩
    obtain rfl : cs = cVal := (hconst cs).mp hcs
    apply hsem.mp
    convert hψ using 1
    funext s
    cases s <;> rfl
  · intro hφ
    refine ⟨cVal, (hconst cVal).mpr rfl, ?_⟩
    convert hsem.mpr hφ using 1
    funext s
    cases s <;> rfl

end Cslib.Logic.FO.Ordered
