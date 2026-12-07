/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.ConstDepth
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Restriction
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subclass natural-proofs barriers and the `AC⁰` escape

Razborov and Rudich's keyed-family distinguisher step [RazborovRudich1997] depends on the
adversary class `P/poly` only through constructivity of the combinatorial property `C` on truth
tables (`IsNatural PPoly C`), not on the target circuit class `Λ` against which `C` is useful:
whenever an exponentially secure keyed family `F` (`Cslib.Crypto.PRG.IsExponentiallySecure`) has
every slice selection `Language.ofSlices (fun n => F n (k n))` inside `Λ`, no `P/poly`-natural
property can be useful against `Λ` (`Cslib.Circuits.Boolean.not_isUseful_of_isNatural`).
Specializing `Λ` to `ConstDepth I` (`not_isUseful_constDepth_of_isNatural`) yields the
constant-depth specialization of the Razborov–Rudich distinguisher step [RazborovRudich1997].

By contrast, lower bounds against **`AC⁰`** (`ConstDepth Unbounded.interpretation`) *are* natural
proofs—and therefore unconditionally rule out `IsExponentiallySecure` keyed families in `AC⁰`
[RazborovRudich1997; AroraBarak07]:

1. **The no-constant-restriction property (`noConstantRestriction k`):**
   `f ∈ noConstantRestriction k n` holds when no partial assignment leaving at least `k n`
   coordinates free makes `f` constant.
2. **Constructivity in `P/poly` (`truthTableLanguage_noConstantRestriction_mem_PPoly`):**
   There are `3 ^ n ≤ (2 ^ n) ^ 2` partial assignments on `n` bits and `2` target constants, and
   checking constancy of a `2 ^ n`-bit truth table on each subcube takes `O(2 ^ n)` De Morgan
   gates, giving truth-table circuits of size `O((2 ^ n) ^ 3) = poly(2 ^ n)` for *every* threshold
   `k : ℕ → ℕ`.
3. **Largeness (`isLarge_noConstantRestriction`):**
   Whenever `2 * n + 3 ≤ 2 ^ k n` eventually (for instance `k n = Nat.log 2 n + 3` or
   `k n = ⌈(n : ℝ) ^ ε⌉₊`), `prob_exists_constant_restriction_le` bounds the failure probability
   below `1 / 4`, so at least three quarters of all Boolean functions satisfy the property and
   `noConstantRestriction k` is `P/poly`-natural (`isNatural_PPoly_noConstantRestriction`).
4. **Usefulness against all of `AC⁰` and impossibility of `IsExponentiallySecure` in `AC⁰`
   (`isUseful_AC0_noConstantRestriction`, `not_isExponentiallySecure_of_AC0`):**
   From Håstad's multi-stage switching lemma
   (`Unbounded.two_pow_mul_card_filter_exists_not_shallow_le`), any depth-`d` unbounded-fan-in
   circuit of size `< 2 ^ t` collapses under some restriction with `⌊n / (16 t + 1) ^ d⌋` free bits
   to a decision tree of depth `< t`; fixing the `< t` queried coordinates along a single
   root-to-leaf path yields a constant restriction with at least `k` free bits
   (`Unbounded.exists_constant_restriction_of_computes`). Choosing `k n = Nat.log 2 n + 3` makes
   `noConstantRestriction` simultaneously `P/poly`-natural and useful against the *entire* class
   `AC0`, proving unconditionally that no keyed family computed by fixed-depth polynomial-size
   `AC⁰` circuits satisfies `IsExponentiallySecure` (that is, resists `2 ^ (c n)`-gate
   full-truth-table De Morgan circuit distinguishers with advantage `≤ 2 ^ (-c n)`; compare
   [LinialMansourNisan1993], which proves the stronger breakdown against 2-query PPT distinguishers
   via low average sensitivity and quasipolynomial learning via Fourier concentration).

## Main definitions

* `Cslib.Circuits.Boolean.noConstantRestriction`: Boolean functions admitting no constant
  restriction with at least `k n` free coordinates.

## Main results

* `Cslib.Circuits.Boolean.not_isUseful_constDepth_of_isNatural`: the keyed-family distinguisher
  step specialized to `ConstDepth I` (from `Cslib.Circuits.Boolean.not_isUseful_of_isNatural`).
* `Cslib.Circuits.Boolean.truthTableLanguage_noConstantRestriction_mem_PPoly`,
  `Cslib.Circuits.Boolean.isLarge_noConstantRestriction`,
  `Cslib.Circuits.Boolean.isNatural_PPoly_noConstantRestriction`: `P/poly`-constructivity,
  largeness, and `P/poly`-naturality of `noConstantRestriction`.
* `Cslib.Circuits.Boolean.Unbounded.exists_constant_restriction_of_computes`: finite-`n` Håstad
  constant-restriction collapse for small unbounded-fan-in circuits.
* `Cslib.Circuits.Boolean.isUseful_AC0_noConstantRestriction`,
  `Cslib.Circuits.Boolean.isNatural_and_isUseful_AC0_noConstantRestriction_log`:
  `noConstantRestriction` is useful against `AC0` whenever `k` grows polylogarithmically, and at
  `k n = Nat.log 2 n + 3` is simultaneously `P/poly`-natural and useful against all of `AC0`.
* `Cslib.Circuits.Boolean.not_isExponentiallySecure_of_AC0`: no keyed family computed by
  fixed-depth polynomial-size `AC⁰` circuits is `IsExponentiallySecure`.

## References

* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak07]
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset Filter MCSP NaturalProof
open Crypto.PRG (IsExponentiallySecure)

/-! ### Constant-depth specialization of the Razborov–Rudich barrier -/

section SubclassBarrier

variable {Key : ℕ → Type*} [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]

/-- The keyed-family step in the constant-depth natural-proofs barrier [RazborovRudich1997]: if an
exponentially secure keyed family `F` is computed over basis `I` within fixed depth `d` and
polynomially bounded size `s`, then no `P/poly`-natural property is useful against
`ConstDepth I`. -/
theorem not_isUseful_constDepth_of_isNatural {σ : Signature} {I : Interpretation σ Bool}
    {F : ∀ n, Key n → BooleanFunction n} {d : ℕ} {s : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hF : ∀ n key, ∃ C : Circuit σ n 1,
      C.Computes I (single (F n key)) ∧ C.depth ≤ d ∧ C.size ≤ s n)
    (hsecure : IsExponentiallySecure F)
    {C : ∀ n, Set (BooleanFunction n)}
    (hC : IsNatural PPoly C) : ¬ IsUseful (ConstDepth I) C :=
  not_isUseful_of_isNatural
    (fun k => ConstDepth.mem_iff.2 ⟨d, s, hs, fun n => by
      rw [Language.slice_ofSlices]
      exact hF n (k n)⟩)
    hsecure hC

end SubclassBarrier

/-! ### The `AC⁰` no-constant-restriction property: constructivity and largeness -/

/-- The Håstad no-constant-restriction property [AroraBarak07]: Boolean functions on `n` bits that
do not become constant under any partial assignment leaving at least `k n` coordinates free. -/
@[expose] def noConstantRestriction (k : ℕ → ℕ) (n : ℕ) : Set (BooleanFunction n) :=
  {f | ¬ ∃ ρ : PartialAssignment (Fin n), k n ≤ ρ.free.card ∧
    ∃ b : Bool, ∀ x, ρ.Agrees x → f x = b}

/-- **`noConstantRestriction k` is `P/poly`-constructive** for every threshold function
`k : ℕ → ℕ`: at input length `N = 2 ^ n`, testing all `≤ 2 · 3 ^ n ≤ 2 N ^ 2` pairs `(ρ, b)` with
`k n ≤ ρ.free.card` across the `≤ 2 ^ n = N` inputs agreeing with `ρ` synthesizes
`truthTableTest (noConstantRestriction k n)` in at most `2 N ^ 2 (2 N + 2) + 2` De Morgan gates. -/
theorem truthTableLanguage_noConstantRestriction_mem_PPoly (k : ℕ → ℕ) :
    truthTableLanguage (noConstantRestriction k) ∈ PPoly := by
  classical
  let cost : ℕ → ℕ := fun N => 2 * N ^ 2 * (N * 2 + 2) + 2
  have hcost : PolynomiallyBounded cost := by
    dsimp only [cost]
    fun_prop
  refine truthTableLanguage_mem_PPoly_of_synthesis (noConstantRestriction k) hcost fun n => ?_
  let J : Finset (PartialAssignment (Fin n) × Bool) :=
    Finset.univ.filter fun p => k n ≤ p.1.free.card
  let S (ρ : PartialAssignment (Fin n)) : Finset (BitString n) :=
    Finset.univ.filter (ρ.Agrees ·)
  have hS_ex (p : PartialAssignment (Fin n) × Bool) :
      ∃ g : BooleanFunction (2 ^ n),
        (∀ T, g T = true ↔ ∀ x ∈ S p.1, decide (T (BitString.equivFin n x) = p.2) = true) ∧
          Synthesis interpretation (inputs (2 ^ n)) {g} (2 ^ n * 2 + 1) := by
    have hcardS : (S p.1).card ≤ 2 ^ n := by
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (BitString n)) (p.1.Agrees ·)
    exact Synthesis.exists_forall_mem (S p.1)
      (fun x (T : BitString (2 ^ n)) => decide (T (BitString.equivFin n x) = p.2))
      hcardS fun x _ =>
        Synthesis.literal (s := inputs (2 ^ n)) ⟨BitString.equivFin n x, rfl⟩ p.2
  choose gS hgS_iff hgS_syn using hS_ex
  have hJ_card : J.card ≤ 2 * (2 ^ n) ^ 2 := by
    have hle : J.card ≤ Fintype.card (PartialAssignment (Fin n) × Bool) := by
      simpa only [Finset.card_univ] using
        Finset.card_filter_le (Finset.univ : Finset (PartialAssignment (Fin n) × Bool))
          (fun p => k n ≤ p.1.free.card)
    have htot : Fintype.card (PartialAssignment (Fin n) × Bool) = 3 ^ n * 2 := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
        Fintype.card_fin]
    have h34 : 3 ^ n ≤ (2 ^ n) ^ 2 := by
      calc 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
        _ = (2 ^ 2) ^ n := rfl
        _ = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
        _ = (2 ^ n) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    omega
  obtain ⟨gBad, hgBad_iff, hgBad_syn⟩ :=
    Synthesis.exists_exists_mem J gS hJ_card fun p _ => hgS_syn p
  refine Synthesis.congr_iff hgBad_syn.not fun T => ?_
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hgBad_iff, truthTableTest_eq_true_iff]
  simp only [hgS_iff, J, S, noConstantRestriction, Set.mem_ofPred_eq, Prod.exists,
    Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, truthTable_symm_apply]
  constructor
  · intro h ⟨ρ, hρ, b, hb⟩
    exact h ⟨ρ, b, hρ, hb⟩
  · intro h ⟨ρ, b, hρ, hb⟩
    exact h ⟨ρ, hρ, b, hb⟩

/-- **Largeness of `noConstantRestriction k`**: whenever `2 * n + 3 ≤ 2 ^ k n` holds eventually,
at least three quarters (in particular at least half) of all `n`-bit Boolean functions belong to
`noConstantRestriction k n`, so `IsLarge (noConstantRestriction k)` holds. -/
theorem isLarge_noConstantRestriction {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 2 * n + 3 ≤ 2 ^ k n) :
    IsLarge (noConstantRestriction k) := by
  classical
  refine ⟨1, (hk.and (eventually_ge_atTop 1)).mono fun n ⟨hnk, hn1⟩ => ?_⟩
  let bad : Set (BooleanFunction n) :=
    {f | ∃ ρ : PartialAssignment (Fin n), k n ≤ ρ.free.card ∧
      ∃ b : Bool, ∀ x, ρ.Agrees x → f x = b}
  have hcompl : badᶜ = noConstantRestriction k n := by
    ext f
    simp only [bad, noConstantRestriction, Set.mem_compl_iff, Set.mem_ofPred_eq]
  have hprob_bad :
      ((Cslib.Probability.PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure bad).toReal ≤
        1 / 4 := by
    refine (prob_exists_constant_restriction_le n (k n)).trans ?_
    have h34 : (3 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := by
      calc (3 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = ((2 : ℝ) ^ 2) ^ n := by norm_num
        _ = (2 : ℝ) ^ (2 * n) := (pow_mul (2 : ℝ) 2 n).symm
    have hpow : (2 : ℝ) ^ (2 * n + 3) ≤ (2 : ℝ) ^ (2 ^ k n) :=
      pow_le_pow_right₀ one_le_two hnk
    calc (3 : ℝ) ^ n * (2 / (2 : ℝ) ^ (2 ^ k n))
        ≤ (2 : ℝ) ^ (2 * n) * (2 / (2 : ℝ) ^ (2 * n + 3)) := by
          gcongr
      _ = 1 / 4 := by
          rw [pow_add (2 : ℝ) (2 * n) 3]
          field_simp
          ring
  have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.uniformOfFintype (BooleanFunction n)) bad
  let good : Set (BooleanFunction n) := noConstantRestriction k n
  rw [hcompl, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal good] at hsum
  have hgood_prob :
      (1 / 2 : ℝ) ≤
        ((Finset.univ.filter (· ∈ noConstantRestriction k n)).card : ℝ) /
          (Fintype.card (BooleanFunction n) : ℝ) := by
    linarith
  have hncard :
      (Finset.univ.filter (· ∈ noConstantRestriction k n)).card =
        (noConstantRestriction k n).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : Fintype.card (BooleanFunction n) = 2 ^ 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hncard, hcard] at hgood_prob
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  rw [le_div_iff₀ (by exact_mod_cast hpos)] at hgood_prob
  have h2R : (2 : ℝ) ^ (2 ^ n) ≤ 2 * ((noConstantRestriction k n).ncard : ℝ) := by
    cast_linarith
  have h2N : 2 ^ 2 ^ n ≤ 2 * (noConstantRestriction k n).ncard := by
    exact_mod_cast h2R
  have hpow1 : 2 ≤ 2 ^ (1 * n) := by
    simpa only [one_mul] using Nat.le_self_pow (by omega : n ≠ 0) 2
  exact h2N.trans (Nat.mul_le_mul_right _ hpow1)

/-- **`noConstantRestriction k` is `P/poly`-natural** whenever `2 * n + 3 ≤ 2 ^ k n` eventually. -/
theorem isNatural_PPoly_noConstantRestriction {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, 2 * n + 3 ≤ 2 ^ k n) :
    IsNatural PPoly (noConstantRestriction k) :=
  ⟨noConstantRestriction k, fun _ => le_rfl, isLarge_noConstantRestriction hk,
    truthTableLanguage_noConstantRestriction_mem_PPoly k⟩

/-! ### Håstad constant-restriction collapse and usefulness against `AC⁰` -/

namespace Unbounded

/-- **Finite-`n` Håstad constant-restriction collapse** [Hastad1986]: if a circuit `C` over the
unbounded fan-in basis computes `single f` with `C.size < 2 ^ t`, `2 ≤ t`, and
`k + t ≤ n / (16 * t + 1) ^ C.depth`, then `f` admits a constant restriction leaving at least `k`
coordinates free (`f ∉ noConstantRestriction …`). -/
theorem exists_constant_restriction_of_computes {n t k : ℕ} {f : BooleanFunction n}
    {C : Circuit signature n 1} (hC : C.Computes interpretation (single f))
    (ht : 2 ≤ t) (hsize : C.size < 2 ^ t)
    (hk : k + t ≤ n / (16 * t + 1) ^ C.depth) :
    ∃ ρ : PartialAssignment (Fin n), k ≤ ρ.free.card ∧
      ∃ b : Bool, ∀ x, ρ.Agrees x → f x = b := by
  classical
  have htℓ : t ≤ n / (16 * t + 1) ^ C.depth := (Nat.le_add_left t k).trans hk
  have hn : t * (16 * t + 1) ^ C.depth ≤ n :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).1 htℓ
  obtain ⟨ρ, hfree_ρ, hout⟩ := exists_shallow_of_computes hC ht hsize hn
  obtain ⟨T, hTeval, hTdepth⟩ := hout.exists_tree
  let y₀ : BitString n := fun _ => false
  let Q : Finset (Fin n) := T.queries y₀
  have hQcard : Q.card < t := (T.card_queries_le_depth y₀).trans_lt hTdepth
  let ρ' : PartialAssignment (Fin n) := ρ.assign (Q ∩ ρ.free) y₀
  have hQsub : Q ∩ ρ.free ⊆ ρ.free := inter_subset_right
  have hfree_ρ' : k ≤ ρ'.free.card := by
    rw [PartialAssignment.free_assign, card_sdiff_of_subset hQsub, hfree_ρ]
    have hleQ : (Q ∩ ρ.free).card ≤ Q.card := card_le_card inter_subset_left
    omega
  refine ⟨ρ', hfree_ρ', T.eval y₀, fun x hx => ?_⟩
  have hext : ρ'.Extends ρ := PartialAssignment.extends_assign hQsub y₀
  have hxρ : ρ.fill x = x := PartialAssignment.agrees_iff_fill_eq.1 (hext.agrees hx)
  let y : BitString n := fun i => if i ∈ ρ.free then x i else y₀ i
  have hfilly : ρ.fill y = x := by
    rw [← hxρ]
    funext i
    cases hρi : ρ i with
    | none =>
      have hi : i ∈ ρ.free := PartialAssignment.mem_free.2 hρi
      simp only [PartialAssignment.fill_of_eq_none hρi, y, hi, ↓reduceIte]
    | some c =>
      simp only [PartialAssignment.fill_of_eq_some hρi]
  have hQy : ∀ i ∈ Q, y i = y₀ i := by
    intro i hiQ
    by_cases hif : i ∈ ρ.free
    · have hi' : i ∈ Q ∩ ρ.free := mem_inter.2 ⟨hiQ, hif⟩
      have hρ'i : ρ' i = some (y₀ i) := PartialAssignment.assign_of_mem hi' y₀
      have hxi : x i = y₀ i := hx i (y₀ i) hρ'i
      simp only [y, hif, ↓reduceIte, hxi]
    · simp only [y, hif, ↓reduceIte]
  rw [← hfilly, ← hTeval y]
  exact T.eval_eq_of_forall_mem_queries hQy

end Unbounded

private theorem eventually_poly_log_lt_self {g : ℕ → ℕ} (hg : PolynomiallyBounded g) :
    ∀ᶠ n in atTop, g (Nat.log 2 n + 1) < n := by
  have hg' : PolynomiallyBounded (fun m => g (m + 1) + 1) := by fun_prop
  obtain ⟨M, hM⟩ := eventually_atTop.1 hg'.eventually_lt_two_pow
  refine (eventually_ge_atTop (max 1 (2 ^ M))).mono fun n hn => ?_
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnM : 2 ^ M ≤ n := (le_max_right _ _).trans hn
  have hlogM : M ≤ Nat.log 2 n := by
    have := Nat.log_monotone (b := 2) hnM
    rwa [Nat.log_pow one_lt_two] at this
  have hlt : g (Nat.log 2 n + 1) + 1 < 2 ^ Nat.log 2 n := hM (Nat.log 2 n) hlogM
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

/-- **`noConstantRestriction k` is useful against `AC⁰`** whenever `k n` is bounded by a
polynomial in `⌊log₂ n⌋ + 1` (for instance `k n = Nat.log 2 n + 3` or any polylogarithmic `k`). -/
theorem isUseful_AC0_noConstantRestriction {k : ℕ → ℕ} {pk : ℕ → ℕ}
    (hpk : PolynomiallyBounded pk) (hk : ∀ n, k n ≤ pk (Nat.log 2 n + 1)) :
    IsUseful AC0 (noConstantRestriction k) := by
  refine IsUseful.of_eventually_constDepth fun d s hs => ?_
  obtain ⟨a, b, hs_le⟩ := polynomiallyBounded_iff_le.1 hs
  let tBound : ℕ → ℕ := fun L => a + L * b + 2
  let totalPoly : ℕ → ℕ := fun L => (pk L + tBound L) * (16 * tBound L + 1) ^ d
  have htot : PolynomiallyBounded totalPoly := by
    dsimp only [totalPoly, tBound]
    fun_prop
  filter_upwards [eventually_poly_log_lt_self htot] with n hn C hCd hCs f hf hcomp
  let t : ℕ := Nat.log 2 (s n) + 2
  have ht2 : 2 ≤ t := Nat.le_add_left 2 _
  have hsize_lt : C.size < 2 ^ t := by
    have hlt1 : s n < 2 ^ (Nat.log 2 (s n) + 1) := Nat.lt_pow_succ_log_self one_lt_two (s n)
    have hle2 : 2 ^ (Nat.log 2 (s n) + 1) ≤ 2 ^ t := Nat.pow_le_pow_right two_pos (by omega)
    exact hCs.trans_lt (hlt1.trans_le hle2)
  have ht_le : t ≤ tBound (Nat.log 2 n + 1) := by
    set L := Nat.log 2 n + 1
    have hnL : n + 1 ≤ 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
    have ha2 : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
    have hs_pow : s n ≤ 2 ^ (a + L * b) := by
      calc s n ≤ a * (n + 1) ^ b := hs_le n
        _ ≤ 2 ^ a * (2 ^ L) ^ b := Nat.mul_le_mul ha2 (Nat.pow_le_pow_left hnL b)
        _ = 2 ^ (a + L * b) := by rw [← pow_mul, ← pow_add]
    have hlog_s : Nat.log 2 (s n) ≤ a + L * b := by
      have := Nat.log_monotone (b := 2) hs_pow
      rwa [Nat.log_pow one_lt_two] at this
    dsimp only [t, tBound]
    omega
  have hprod_le : (k n + t) * (16 * t + 1) ^ C.depth ≤ n := by
    calc (k n + t) * (16 * t + 1) ^ C.depth
        ≤ (pk (Nat.log 2 n + 1) + tBound (Nat.log 2 n + 1)) *
            (16 * tBound (Nat.log 2 n + 1) + 1) ^ d := by
          refine Nat.mul_le_mul (Nat.add_le_add (hk n) ht_le) ?_
          exact (Nat.pow_le_pow_left (by omega) C.depth).trans
            (Nat.pow_le_pow_right (by omega) hCd)
      _ = totalPoly (Nat.log 2 n + 1) := rfl
      _ ≤ n := hn.le
  have hk_div : k n + t ≤ n / (16 * t + 1) ^ C.depth :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 hprod_le
  exact hf (Unbounded.exists_constant_restriction_of_computes hcomp ht2 hsize_lt hk_div)

/-- At threshold `k n = Nat.log 2 n + 3`, `noConstantRestriction` is simultaneously
`P/poly`-natural and useful against the entire class `AC0`. -/
theorem isNatural_and_isUseful_AC0_noConstantRestriction_log :
    IsNatural PPoly (noConstantRestriction (fun n => Nat.log 2 n + 3)) ∧
      IsUseful AC0 (noConstantRestriction (fun n => Nat.log 2 n + 3)) := by
  refine ⟨isNatural_PPoly_noConstantRestriction ?_,
    isUseful_AC0_noConstantRestriction (pk := fun L => L + 2) (by fun_prop) fun n => by omega⟩
  refine (eventually_ge_atTop 1).mono fun n hn1 => ?_
  have hpow : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  calc 2 * n + 3 ≤ 4 * (n + 1) := by omega
    _ ≤ 4 * 2 ^ (Nat.log 2 n + 1) := Nat.mul_le_mul_left 4 hpow
    _ = 2 ^ (Nat.log 2 n + 3) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
        congr 1
        omega

/-- **No `IsExponentiallySecure` keyed family in `AC⁰`** [RazborovRudich1997; AroraBarak07]: if a
keyed family `F` of Boolean functions is computed by unbounded-fan-in `{AND, OR, NOT}` circuits of
fixed depth `d` and polynomially bounded size `s`, then `F` is *not* `IsExponentiallySecure`—that
is, `F` cannot resist `2 ^ (c n)`-gate full-truth-table De Morgan circuit distinguishers with
advantage `≤ 2 ^ (-c n)` for every `c`. (By contrast, [LinialMansourNisan1993] establishes the
stronger breakdown against 2-query PPT distinguishers via low average sensitivity and
quasipolynomial learning via Fourier concentration.) -/
theorem not_isExponentiallySecure_of_AC0
    {Key : ℕ → Type*} [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    {F : ∀ n, Key n → BooleanFunction n} {d : ℕ} {s : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hF : ∀ n key, ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (F n key)) ∧
        C.depth ≤ d ∧ C.size ≤ s n) :
    ¬ IsExponentiallySecure F := fun hsecure =>
  not_isUseful_constDepth_of_isNatural hs hF hsecure
    isNatural_and_isUseful_AC0_noConstantRestriction_log.1
    isNatural_and_isUseful_AC0_noConstantRestriction_log.2

end Cslib.Circuits.Boolean
