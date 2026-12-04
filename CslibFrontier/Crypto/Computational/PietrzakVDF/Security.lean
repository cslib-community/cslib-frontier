/-
Copyright (c) 2026 Contributors to the cslib-frontier Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PietrzakVDF.Scheme
public import CslibFrontier.Crypto.Computational.StrongRSA
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Computability.Probabilistic.OracleSimulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible

/-!
# Soundness of word-level Pietrzak VDF in the random-oracle model

This module formalizes the low-order assumption `SignedLowOrderHard` over the signed-unit quotient
`SignedUnit N := (ZMod N)ˣ ⧸ {±1}` (`QR_N^+`), non-vacuity and boundary exclusions, deterministic
forking extraction from two distinct challenges at the first dishonest halving round, and the
certified strict-PPT Fiat–Shamir soundness reduction `PietrzakFSSoundness`.

## Main definitions

* `Cslib.Crypto.isSignedLowOrderSolution`, `SignedLowOrderAdversary`, `signedLowOrderGame`,
  `Cslib.Crypto.SignedLowOrderHard`: computational low-order hardness assumption in `SignedUnit N`.
* `Cslib.Crypto.PietrzakVDF.PietrzakFSAdversary`, `pietrzakFSGame`, `PietrzakFSSoundness`:
  adaptive Fiat–Shamir soundness experiment in the word random-oracle model.
* `Cslib.Crypto.PietrzakVDF.pietrzakFSForkingAdversary`: strict-PPT two-pass forking reduction.

## Main results

* `Cslib.Crypto.not_signedLowOrderHard_of_witness`, `not_signedLowOrderHard_const_15`,
  `Cslib.Crypto.signedLowOrderHard_const_le_three`: non-vacuity and boundary exclusions.
* `Cslib.Crypto.PietrzakVDF.isSignedLowOrderSolution_of_fork`: algebraic extraction of a
  `SignedLowOrderHard` witness from two valid verifying transcripts that fork at a dishonest round.
* `Cslib.Crypto.PietrzakVDF.isPPT_pietrzakFSForkingAdversary`: uniform strict PPT certificate
  for the native saved-coin forking reduction.
* `Cslib.Crypto.SignedLowOrderHard.pietrzakFSSoundness_step_of_signedLowOrderHard`: Fiat–Shamir
  soundness step reducing `PietrzakFSSoundness` to `SignedLowOrderHard`.

## Scope

* VDF sequentiality (parallel-depth lower bounds `< T` / Rivest–Shamir–Wagner time-lock) is out of
  scope because no parallel-depth Turing or circuit complexity model exists in the library yet.

## References

* [K. Pietrzak, *Simple Verifiable Delay Functions*][Pietrzak2019].
* [D. Boneh, B. Bünz, B. Fisch, *A Survey of Two Verifiable Delay Functions*][BonehBunzFisch2018].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.PietrzakVDF
open scoped ENNReal NNReal BigOperators

/-! ### Signed-unit low-order assumption (`SignedLowOrderHard`) -/

/-- Valid nontrivial low-order element witness `(u, e)` in `SignedUnit N`: `u` is a canonical
non-identity signed unit (`u ≠ 1`), exponent `2 ≤ e`, and `u ^ e = 1` in `SignedUnit N`. -/
@[expose] def isSignedLowOrderSolution (N : ℕ) (sol : ℕ × ℕ) : Bool :=
  isSignedUnit N sol.1 && decide (sol.1 ≠ 1) && decide (2 ≤ sol.2) &&
    decide (signedPow N sol.1 sol.2 = 1)

@[fun_prop]
theorem computableInPolyTime_isSignedLowOrderSolution :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => isSignedLowOrderSolution p.1 p.2)
      (encProd encNat (encProd encNat encNat)) encBool := by
  let encIn := encProd encNat (encProd encNat encNat)
  have hN : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1) encIn encNat := by fun_prop
  have hu : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1) encIn encNat := by fun_prop
  have he : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2) encIn encNat := by fun_prop
  have h1 := computableInPolyTime_isSignedUnit hN hu
  have h2 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 ≠ 1)) encIn encBool := by
    have : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 = 1)) encIn encBool :=
      ComputableInPolyTime.decide_eq' hu (ComputableInPolyTime.const 1)
    have hnot :
        ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => !decide (p.2.1 = 1)) encIn encBool := by
      fun_prop
    simpa only [decide_not] using hnot
  have h3 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 2) he
  have h4 := ComputableInPolyTime.decide_eq' (computableInPolyTime_signedPow hN hu he)
    (ComputableInPolyTime.const 1)
  unfold isSignedLowOrderSolution
  fun_prop

theorem isSignedLowOrderSolution_iff {N u e : ℕ} :
    isSignedLowOrderSolution N (u, e) = true ↔
      ∃ hu : isSignedUnit N u = true, signedUnitOf N u hu ≠ 1 ∧ 2 ≤ e ∧
        (signedUnitOf N u hu) ^ e = 1 := by
  unfold isSignedLowOrderSolution
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hu, hne⟩, he⟩, hpow⟩
    have hN := isSignedUnit_one_lt hu
    refine ⟨hu, fun h1 => hne (signedUnitOf_inj hu (isSignedUnit_one hN)
      (h1.trans (signedUnitOf_one hN).symm)), he, ?_⟩
    rw [← signedUnitOf_signedPow hu e]
    simpa only [hpow] using signedUnitOf_one hN
  · rintro ⟨hu, hne, he, hpow⟩
    have hN := isSignedUnit_one_lt hu
    refine ⟨⟨⟨hu, fun h1 => hne (by subst h1; exact signedUnitOf_one hN)⟩, he⟩, ?_⟩
    apply signedUnitOf_inj (isSignedUnit_signedPow hu e) (isSignedUnit_one hN)
    rw [signedUnitOf_signedPow hu e, signedUnitOf_one hN, hpow]

/-- Adversary for the signed-unit low-order problem: receives unary security parameter `n` and
binary modulus `N`, and outputs a candidate pair `(u, e)`. -/
abbrev SignedLowOrderAdversary := ℕ → ℕ → ProbComp (ℕ × ℕ)

/-- Uniform strict-PPT admissibility predicate for `SignedLowOrderAdversary`. -/
abbrev SignedLowOrderAdversary.IsPPT (A : SignedLowOrderAdversary) : Prop :=
  IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) fun p => A p.1 p.2

/-- Security game for the signed-unit low-order problem on modulus sampler `setup`. -/
@[expose] noncomputable def signedLowOrderGame (setup : ℕ → PMF ℕ) (A : SignedLowOrderAdversary)
    (n : ℕ) : Game := do
  let N ← setup n
  let sol ← ProbComp.eval (A n N)
  return isSignedLowOrderSolution N sol

/-- The **computational signed-unit low-order hardness assumption**: no uniform strict-PPT
adversary finds a nontrivial low-order element `(u, e)` (`u ≠ 1`, `2 ≤ e`, `u ^ e = 1`) in the
signed-unit quotient `SignedUnit N := (ZMod N)ˣ ⧸ {±1}` (`QR_N^+`) generated by `setup`, except
with negligible probability.

This definition is **novel to this library**: it captures low-order hardness in the `{±1}` quotient
`SignedUnit N` ([BonehBunzFisch2018]; background context also in [Pietrzak2019]; eliminating the
unconditional order-2 element `-1 ∈ (ZMod N)ˣ`), quantifies over an arbitrary modulus sampler
`setup : ℕ → PMF ℕ`, allows binary-encoded exponents `2 ≤ e`, and charges uniform strict-PPT
adversaries (`SignedLowOrderAdversary.IsPPT`). It is implied by hardness of factoring safe-prime
RSA moduli and closely related to `StrongRSA` (while differing on group structure and oracleless
root/order extraction); it is plausible for safe-prime RSA/unknown-order moduli and false when
`setup` produces moduli with small nontrivial quotient order such as `N = 15`. -/
@[expose] def SignedLowOrderHard (setup : ℕ → PMF ℕ) : Prop :=
  ∀ A : SignedLowOrderAdversary, A.IsPPT →
    Negligible fun n => Game.succProbability (signedLowOrderGame setup A n)

/-- Any explicit low-order witness `(u, e)` for a fixed modulus `N` refutes `SignedLowOrderHard`
on the point-mass setup `fun _ => PMF.pure N`. -/
theorem not_signedLowOrderHard_of_witness {N u e : ℕ}
    (hw : isSignedLowOrderSolution N (u, e) = true) :
    ¬ SignedLowOrderHard (fun _ => PMF.pure N) := by
  intro hHard
  let A : SignedLowOrderAdversary := fun _ _ => pure (u, e)
  have hPPT : A.IsPPT := (ComputableInPolyTime.const (u, e)).isPPTOn
  have hneg := hHard A hPPT
  have hsucc : ∀ n, Game.succProbability (signedLowOrderGame (fun _ => PMF.pure N) A n) = 1 := by
    intro n
    simp [signedLowOrderGame, Game.succProbability, A, hw]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Non-vacuity witness: `N = 15` admits the nontrivial signed-unit order-2 element `(4, 2)`
(`4 ≢ ±1 [MOD 15]`, `4 ^ 2 ≡ 1 [MOD 15]`), so `SignedLowOrderHard` is false on `PMF.pure 15`. -/
theorem not_signedLowOrderHard_const_15 : ¬ SignedLowOrderHard (fun _ => PMF.pure 15) :=
  not_signedLowOrderHard_of_witness (by decide : isSignedLowOrderSolution 15 (4, 2) = true)

/-- Boundary exclusion: `-1 ≡ N - 1` is canonicalized modulo `{±1}` and never satisfies
`isSignedLowOrderSolution N (N - 1, e)`. -/
theorem isSignedLowOrderSolution_neg_one (N e : ℕ) :
    isSignedLowOrderSolution N (N - 1, e) = false := by
  by_contra htrue
  have h := Bool.eq_true_of_not_eq_false htrue
  obtain ⟨hu, hne, _⟩ := isSignedLowOrderSolution_iff.mp h
  have hN := isSignedUnit_one_lt hu
  rcases Nat.lt_trichotomy N 2 with h2 | rfl | h2
  · omega
  · simp [signedUnitOf_one] at hne
  · have habs : absMod N (N - 1) = 1 := by
      have hm : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
      rw [absMod, hm, Nat.sub_sub_self (by omega), min_eq_right (by omega)]
    have hunit := isSignedUnit_absMod hu
    rw [habs] at hunit
    omega

/-- Boundary exclusion: `0` is never a signed unit and fails `isSignedLowOrderSolution`. -/
theorem isSignedLowOrderSolution_zero (N e : ℕ) :
    isSignedLowOrderSolution N (0, e) = false := by
  simp [isSignedLowOrderSolution, isSignedUnit]
  omega

/-- Boundary exclusion: for `N ≤ 3`, `SignedUnit N` is trivial so no low-order witness exists. -/
theorem isSignedLowOrderSolution_le_three {N : ℕ} (hN : N ≤ 3) (sol : ℕ × ℕ) :
    isSignedLowOrderSolution N sol = false := by
  by_contra htrue
  obtain ⟨hu, hne, _⟩ := isSignedLowOrderSolution_iff.mp (Bool.eq_true_of_not_eq_false htrue)
  have h1 := isSignedUnit_one_lt hu
  have hhalf := absMod_le_half N sol.1
  rw [isSignedUnit_absMod hu] at hhalf
  have hgcd := isSignedUnit_gcd hu
  rcases show sol.1 = 0 ∨ sol.1 = 1 by omega with h0 | h1'
  · rw [h0] at hgcd; simp at hgcd; omega
  · exact hne (by
      rw [← signedUnitOf_one h1]
      simp only [signedUnitOf, h1'])

/-- For every degenerate modulus `N ≤ 3`, `SignedLowOrderHard (fun _ => PMF.pure N)` holds
vacuously because `SignedUnit N` has order `1`. -/
theorem signedLowOrderHard_const_le_three {N : ℕ} (hN : N ≤ 3) :
    SignedLowOrderHard (fun _ => PMF.pure N) := by
  intro A _
  have h0 : ∀ n, Game.succProbability (signedLowOrderGame (fun _ => PMF.pure N) A n) = 0 := by
    intro n
    simp [signedLowOrderGame, Game.succProbability, isSignedLowOrderSolution_le_three hN]
  negligible using fun n => (h0 n).le

namespace PietrzakVDF

/-! ### Algebraic fork witness extraction and bit-length bounds -/

private theorem signedUnitOf_congr {N a b : ℕ} (ha : isSignedUnit N a = true)
    (hb : isSignedUnit N b = true) (h : a = b) : signedUnitOf N a ha = signedUnitOf N b hb := by
  subst h; rfl

private theorem lowOrder_of_fork_lt {N t curx cury μ r₁ r₂ : ℕ}
    (hx : isSignedUnit N curx = true) (hy : isSignedUnit N cury = true)
    (hμ : isSignedUnit N μ = true) (hne : cury ≠ wordEval N (t + 1) curx) (hlt : r₁ < r₂)
    (h1 : (wordFold N (curx, cury) μ r₁).2 = wordEval N t (wordFold N (curx, cury) μ r₁).1)
    (h2 : (wordFold N (curx, cury) μ r₂).2 = wordEval N t (wordFold N (curx, cury) μ r₂).1) :
    let u := signedMul N μ (signedInv N (wordIterSquare N curx (2 ^ t)))
    isSignedLowOrderSolution N (u, r₂ - r₁) = true := by
  let gx := signedUnitOf N curx hx
  let gy := signedUnitOf N cury hy
  let gμ := signedUnitOf N μ hμ
  have heval_u : isSignedUnit N (wordEval N (t + 1) curx) = true := by
    rw [wordEval, wordIterSquare_eq_signedPow hx]; exact isSignedUnit_signedPow hx _
  have heval_t1 : signedUnitOf N (wordEval N (t + 1) curx) heval_u = eval gx (2 * 2 ^ t) := by
    rw [eval, ← signedUnitOf_signedPow hx (2 ^ (2 * 2 ^ t))]
    have heq : wordEval N (t + 1) curx = signedPow N curx (2 ^ (2 * 2 ^ t)) := by
      rw [wordEval, wordIterSquare_eq_signedPow hx, Nat.pow_succ, Nat.mul_comm _ 2]
    exact signedUnitOf_congr heval_u _ heq
  have hne_g : gy ≠ eval gx (2 * 2 ^ t) := fun h => hne <|
    signedUnitOf_inj hy heval_u (h.trans heval_t1.symm)
  have hfold_eq (r : ℕ) (hver : (wordFold N (curx, cury) μ r).2 =
      wordEval N t (wordFold N (curx, cury) μ r).1) :
      (foldInstance ⟨gx, gy⟩ gμ r).y = eval (foldInstance ⟨gx, gy⟩ gμ r).x (2 ^ t) := by
    let nx := (wordFold N (curx, cury) μ r).1
    let ny := (wordFold N (curx, cury) μ r).2
    have hnx : isSignedUnit N nx = true := isSignedUnit_signedMul (isSignedUnit_signedPow hx r) hμ
    have hny : isSignedUnit N ny = true := isSignedUnit_signedMul (isSignedUnit_signedPow hμ r) hy
    have hfx : (foldInstance ⟨gx, gy⟩ gμ r).x = signedUnitOf N nx hnx := by
      dsimp only [foldInstance]
      rw [← signedUnitOf_signedPow hx r, ← signedUnitOf_signedMul (isSignedUnit_signedPow hx r) hμ]
      exact signedUnitOf_congr _ hnx rfl
    have hfy : (foldInstance ⟨gx, gy⟩ gμ r).y = signedUnitOf N ny hny := by
      dsimp only [foldInstance]
      rw [← signedUnitOf_signedPow hμ r, ← signedUnitOf_signedMul (isSignedUnit_signedPow hμ r) hy]
      exact signedUnitOf_congr _ hny rfl
    rw [hfx, hfy, eval, ← signedUnitOf_signedPow hnx (2 ^ 2 ^ t)]
    refine signedUnitOf_congr _ _ (hver.trans ?_)
    rw [wordEval, wordIterSquare_eq_signedPow hnx]
  obtain ⟨hne_mid, _, hpow1⟩ := halving_lowOrder_of_fork ⟨gx, gy⟩ (2 ^ t) hne_g hlt
    (hfold_eq r₁ h1) (hfold_eq r₂ h2)
  have hmid_u : isSignedUnit N (wordIterSquare N curx (2 ^ t)) = true := by
    rw [wordIterSquare_eq_signedPow hx]; exact isSignedUnit_signedPow hx _
  have hu : isSignedUnit N (signedMul N μ (signedInv N (wordIterSquare N curx (2 ^ t)))) = true :=
    isSignedUnit_signedMul hμ (isSignedUnit_signedInv hmid_u)
  have hgu : signedUnitOf N (signedMul N μ (signedInv N (wordIterSquare N curx (2 ^ t)))) hu =
      gμ * (eval gx (2 ^ t))⁻¹ := by
    rw [signedUnitOf_signedMul hμ (isSignedUnit_signedInv hmid_u), signedUnitOf_signedInv hmid_u]
    congr 2
    rw [eval, ← signedUnitOf_signedPow hx (2 ^ 2 ^ t)]
    exact signedUnitOf_congr _ _ (wordIterSquare_eq_signedPow hx (2 ^ t))
  have hgu_ne : signedUnitOf N _ hu ≠ 1 := by
    rw [hgu]; intro h
    exact hne_mid (mul_inv_eq_one.mp h)
  dsimp only at hpow1
  have hge_2 : 2 ≤ r₂ - r₁ := by
    by_contra hlt2
    have he1 : r₂ - r₁ = 1 := by omega
    rw [he1, pow_one, ← hgu] at hpow1
    exact hgu_ne hpow1
  refine isSignedLowOrderSolution_iff.mpr ⟨hu, hgu_ne, hge_2, ?_⟩
  rw [hgu, hpow1]

/-- **Algebraic fork extraction**: from two accepted halvings `(x_j, y_j)` of a non-matching
claim `y_j ≠ wordEval N (t + 1) x_j` with common midpoint `μ` and distinct challenges `r₁ ≠ r₂`,
extracts a valid `SignedLowOrderHard` witness `(u, |r₁ - r₂|)`. -/
theorem isSignedLowOrderSolution_of_fork {N t curx cury μ r₁ r₂ : ℕ}
    (hx : isSignedUnit N curx = true) (hy : isSignedUnit N cury = true)
    (hμ : isSignedUnit N μ = true) (hne : cury ≠ wordEval N (t + 1) curx) (hr : r₁ ≠ r₂)
    (h1 : (wordFold N (curx, cury) μ r₁).2 = wordEval N t (wordFold N (curx, cury) μ r₁).1)
    (h2 : (wordFold N (curx, cury) μ r₂).2 = wordEval N t (wordFold N (curx, cury) μ r₂).1) :
    let u := signedMul N μ (signedInv N (wordIterSquare N curx (2 ^ t)))
    let e := if r₁ < r₂ then r₂ - r₁ else r₁ - r₂
    isSignedLowOrderSolution N (u, e) = true := by
  by_cases hlt : r₁ < r₂
  · simpa only [hlt, ↓reduceIte] using lowOrder_of_fork_lt hx hy hμ hne hlt h1 h2
  · have hlt' : r₂ < r₁ := by omega
    simpa only [hlt, ↓reduceIte] using lowOrder_of_fork_lt hx hy hμ hne hlt' h2 h1

private theorem ofBits_inj_of_length {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (h : ofBits l₁ = ofBits l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      have hbit : Nat.bit a (ofBits as) = Nat.bit b (ofBits bs) := h
      have hdiv : Nat.bodd (Nat.bit a (ofBits as)) = Nat.bodd (Nat.bit b (ofBits bs)) ∧
          Nat.div2 (Nat.bit a (ofBits as)) = Nat.div2 (Nat.bit b (ofBits bs)) := by
        rw [hbit]; exact ⟨rfl, rfl⟩
      simp only [Nat.bodd_bit, Nat.div2_bit] at hdiv
      rw [hdiv.1, ih (by simpa using hlen) hdiv.2]

private theorem length_encNat_ofBits_take_le (ans : List Bool) (w : ℕ) :
    (encNat (ofBits (ans.take w))).length ≤ w := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr ((Nat.foldr_bit_lt (ans.take w)).trans_le
    (Nat.pow_le_pow_right (by decide) (List.length_take_le (i := w) (l := ans))))

private theorem foldl_take_succ {α β : Type*} (f : β → α → β) (init : β) (l : List α)
    {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).foldl f init = f ((l.take i).foldl f init) (l[i]'hi) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-! ### Deterministic dishonest-round finder -/

/-- Witness returned by `findDishonestRound`. -/
structure DishonestWitness where
  /-- Whether a dishonest round was found. -/
  found : Bool
  /-- First dishonest halving round index `j < k`. -/
  round : ℕ
  /-- Sub-instance input `x_j` at round `j`. -/
  curX : ℕ
  /-- Sub-instance output `y_j` at round `j`. -/
  curY : ℕ
  /-- Submitted halving midpoint `μ_j` at round `j`. -/
  midpoint : ℕ
  deriving DecidableEq

/-- Polynomial-time encoding of `DishonestWitness`. -/
enc_structure encDishonestWitness : DishonestWitness where
  found : encBool, round : encUnary, curX : encNat, curY : encNat, midpoint : encNat

/-- Accumulator state while scanning halving rounds `0 .. k - 1`. -/
structure DishonestScan where
  /-- Current halving round index. -/
  stepIdx : ℕ
  /-- Current sub-instance input `x_j`. -/
  curX : ℕ
  /-- Current sub-instance output `y_j`. -/
  curY : ℕ
  /-- First dishonest witness recorded so far. -/
  witness : DishonestWitness
  deriving DecidableEq

/-- Bit-string encoding of `DishonestScan`. -/
enc_structure encDishonestScan : DishonestScan where
  stepIdx : encUnary, curX : encNat, curY : encNat, witness : encDishonestWitness

/-- One scan step in `findDishonestRound`. -/
@[expose] def findDishonestRoundStep (N k : ℕ) (π r : List ℕ)
    (acc : DishonestScan) : DishonestScan :=
  if acc.witness.found then ⟨acc.stepIdx + 1, acc.curX, acc.curY, acc.witness⟩
  else
    let μ := π.getD acc.stepIdx 0
    let ri := r.getD acc.stepIdx 0
    let next := wordFold N (acc.curX, acc.curY) μ ri
    let nextValid := decide (next.2 = wordEval N (k - (acc.stepIdx + 1)) next.1)
    let w := if nextValid then ⟨true, acc.stepIdx, acc.curX, acc.curY, μ⟩ else acc.witness
    ⟨acc.stepIdx + 1, next.1, next.2, w⟩

/-- Deterministically locate the first halving round `j < k` where `(curX, curY)` disagrees with
`wordEval N (k - j) curX` while the folded next pair agrees with `wordEval N (k - (j + 1))`. -/
@[expose] def findDishonestRound (N k x y : ℕ) (π r : List ℕ) : DishonestWitness :=
  (Nat.iterate (findDishonestRoundStep N k π r) k
    ⟨0, absMod N x, absMod N y, ⟨false, 0, 0, 0, 0⟩⟩).witness

private theorem wordEval_zero_of_unit {N x : ℕ} (hx : isSignedUnit N x = true) :
    wordEval N 0 x = signedMul N x x := by
  simp [wordEval, wordIterSquare, Function.iterate_one, isSignedUnit_absMod hx]

private theorem findDishonestRound_scan (N k x y : ℕ) (π r : List ℕ)
    (hπ : π.length = k) (hr : r.length = k) (hne0 : absMod N y ≠ wordEval N k (absMod N x))
    (m : ℕ) (hm : m ≤ k) :
    let scan := Nat.iterate (findDishonestRoundStep N k π r) m
      ⟨0, absMod N x, absMod N y, ⟨false, 0, 0, 0, 0⟩⟩
    scan.stepIdx = m ∧
    (scan.witness.found = false →
      (scan.curX, scan.curY) = ((π.zip r).take m).foldl
        (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y) ∧
      scan.curY ≠ wordEval N (k - m) scan.curX) ∧
    (scan.witness.found = true →
      scan.witness.round < m ∧ scan.witness.midpoint = π.getD scan.witness.round 0 ∧
      (scan.witness.curX, scan.witness.curY) =
        ((π.zip r).take scan.witness.round).foldl
          (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y) ∧
      scan.witness.curY ≠ wordEval N (k - scan.witness.round) scan.witness.curX ∧
      (wordFold N (scan.witness.curX, scan.witness.curY) scan.witness.midpoint
          (r.getD scan.witness.round 0)).2 =
        wordEval N (k - (scan.witness.round + 1))
          (wordFold N (scan.witness.curX, scan.witness.curY) scan.witness.midpoint
            (r.getD scan.witness.round 0)).1) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, List.take_zero, List.foldl_nil]
    exact ⟨trivial, fun _ => ⟨trivial, hne0⟩, fun h => by simp at h⟩
  | succ m ih =>
    obtain ⟨hidx, hfalse, htrue⟩ := ih (Nat.le_of_succ_le hm)
    rw [Function.iterate_succ_apply']
    set sc := Nat.iterate (findDishonestRoundStep N k π r) m
      ⟨0, absMod N x, absMod N y, ⟨false, 0, 0, 0, 0⟩⟩
    by_cases hf : sc.witness.found = true
    · obtain ⟨hrnd, hmid, hfold, hneq, hok⟩ := htrue hf
      simp only [findDishonestRoundStep, hf, ↓reduceIte]
      exact ⟨by simp [hidx], fun h => by simp at h,
        fun _ => ⟨by omega, hmid, hfold, hneq, hok⟩⟩
    · have hf' : sc.witness.found = false := Bool.eq_false_iff.mpr hf
      obtain ⟨hfold, hneq⟩ := hfalse hf'
      have hzip : m < (π.zip r).length := by simp [List.length_zip, hπ, hr]; omega
      have hzip_m : (π.zip r)[m]'hzip = (π.getD m 0, r.getD m 0) := by
        simp [List.getD_eq_getElem?_getD, hπ, hr, show m < k by omega]
      have hfold_succ := foldl_take_succ (fun cur (p : ℕ × ℕ) => wordFold N cur p.1 p.2)
        (absMod N x, absMod N y) (π.zip r) hzip
      rw [hzip_m, ← hfold] at hfold_succ
      simp only [findDishonestRoundStep, hf', Bool.false_eq_true, ↓reduceIte, hidx]
      by_cases hvalid : decide ((wordFold N (sc.curX, sc.curY) (π.getD m 0) (r.getD m 0)).2 =
          wordEval N (k - (m + 1)) (wordFold N (sc.curX, sc.curY) (π.getD m 0)
            (r.getD m 0)).1) = true
      · simp only [hvalid, ↓reduceIte]
        exact ⟨trivial, fun h => by simp at h, fun _ =>
          ⟨Nat.lt_succ_self m, trivial, hfold, hneq, decide_eq_true_eq.mp hvalid⟩⟩
      · have hvalid' : decide _ = false := Bool.eq_false_iff.mpr hvalid
        simp only [hvalid', Bool.false_eq_true, ↓reduceIte, hf']
        exact ⟨trivial, fun _ => ⟨hfold_succ.symm, decide_eq_false_iff_not.mp hvalid'⟩,
          fun h => by simp at h⟩

private theorem isSignedUnit_wordFold {N : ℕ} {cur : ℕ × ℕ} {μ : ℕ} (r : ℕ)
    (h1 : isSignedUnit N cur.1 = true) (h2 : isSignedUnit N cur.2 = true)
    (hμ : isSignedUnit N μ = true) :
    isSignedUnit N (wordFold N cur μ r).1 = true ∧
      isSignedUnit N (wordFold N cur μ r).2 = true :=
  ⟨isSignedUnit_signedMul (isSignedUnit_signedPow h1 r) hμ,
   isSignedUnit_signedMul (isSignedUnit_signedPow hμ r) h2⟩

private theorem wordFold_le_modulus_sec (N : ℕ) (cur : ℕ × ℕ) (μ r : ℕ) :
    (wordFold N cur μ r).1 ≤ N ∧ (wordFold N cur μ r).2 ≤ N := by
  have h1 := absMod_le_half N (signedPow N cur.1 r * μ)
  have h2 := absMod_le_half N (signedPow N μ r * cur.2)
  exact ⟨by unfold wordFold signedMul; omega, by unfold wordFold signedMul; omega⟩

/-- If `wordVerify k ⟨N, x, y⟩ ⟨π⟩ r = true` yet `y ≠ wordEval N k x`, then
`findDishonestRound N k x y π r` finds a round `j < k` with `found = true`, valid units along
the prefix, `curY ≠ wordEval N (k - j) curX`, and verified next round `j + 1`. -/
theorem findDishonestRound_spec {N k x y : ℕ} {π r : List ℕ}
    (hver : wordVerify k ⟨N, x, y⟩ ⟨π⟩ r = true) (hne : y ≠ wordEval N k x) :
    let w := findDishonestRound N k x y π r
    w.found = true ∧ w.round < k ∧ w.midpoint = π.getD w.round 0 ∧
      isSignedUnit N w.curX = true ∧ isSignedUnit N w.curY = true ∧
      isSignedUnit N w.midpoint = true ∧
      w.curY ≠ wordEval N (k - w.round) w.curX ∧
      (wordFold N (w.curX, w.curY) w.midpoint (r.getD w.round 0)).2 =
        wordEval N (k - (w.round + 1))
          (wordFold N (w.curX, w.curY) w.midpoint (r.getD w.round 0)).1 := by
  have hva := hver
  unfold wordVerify at hva
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hva
  obtain ⟨⟨⟨⟨⟨hx, hy⟩, hπ⟩, hr⟩, hπu⟩, hfin⟩ := hva
  have hne0 : absMod N y ≠ wordEval N k (absMod N x) := by
    rwa [isSignedUnit_absMod hx, isSignedUnit_absMod hy]
  have hfold_u : ∀ (l : List (ℕ × ℕ)) (init : ℕ × ℕ),
      isSignedUnit N init.1 = true → isSignedUnit N init.2 = true →
      (∀ p ∈ l, isSignedUnit N p.1 = true) →
      isSignedUnit N (l.foldl (fun cur p => wordFold N cur p.1 p.2) init).1 = true ∧
        isSignedUnit N (l.foldl (fun cur p => wordFold N cur p.1 p.2) init).2 = true := by
    intro l init h1 h2 hl
    induction l generalizing init h1 h2 with
    | nil => exact ⟨h1, h2⟩
    | cons p ps ih =>
      have hstep := isSignedUnit_wordFold p.2 h1 h2 (hl p (List.mem_cons_self ..))
      exact ih _ hstep.1 hstep.2 fun q hq => hl q (List.mem_cons_of_mem _ hq)
  obtain ⟨_, hfalse, htrue⟩ := findDishonestRound_scan N k x y π r hπ hr hne0 k le_rfl
  have hfound : (findDishonestRound N k x y π r).found = true := by
    by_contra hf
    obtain ⟨hfold, hneq⟩ := hfalse (Bool.eq_false_iff.mpr hf)
    have htake : (π.zip r).take k = π.zip r := by
      rw [List.take_of_length_le]; simp [List.length_zip, hπ, hr]
    rw [htake] at hfold
    have hu_full := hfold_u (π.zip r) (absMod N x, absMod N y)
      (by simpa [isSignedUnit_absMod hx] using hx)
      (by simpa [isSignedUnit_absMod hy] using hy)
      fun p hp => hπu p.1 (List.of_mem_zip hp).1
    rw [← hfold] at hfin hu_full
    exact hneq (by simpa only [Nat.sub_self, wordEval_zero_of_unit hu_full.1] using hfin)
  obtain ⟨hrnd, hmid, hfold, hneq, hok⟩ := htrue hfound
  have hu_pair := hfold_u ((π.zip r).take (findDishonestRound N k x y π r).round)
    (absMod N x, absMod N y) (by simpa [isSignedUnit_absMod hx] using hx)
    (by simpa [isSignedUnit_absMod hy] using hy) fun p hp =>
      hπu p.1 (List.of_mem_zip (List.mem_of_mem_take hp)).1
  dsimp only [findDishonestRound] at hu_pair
  rw [← hfold] at hu_pair
  have hmu : isSignedUnit N (findDishonestRound N k x y π r).midpoint = true := by
    dsimp only [findDishonestRound]
    rw [hmid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hπu _ (List.getElem_mem (by omega))
  exact ⟨hfound, hrnd, hmid, hu_pair.1, hu_pair.2, hmu, hneq, hok⟩

private theorem length_encNat_le_of_le_sec {a N : ℕ} (h : a ≤ N) :
    (encNat a).length ≤ (encNat N).length := by
  simp only [encNat_apply]; rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem length_encDishonestScan_le {N L km : ℕ} {sc : DishonestScan} (π : List ℕ)
    (hNL : (encNat N).length ≤ L) (hπL : (encList encNat π).length ≤ L)
    (hstep : sc.stepIdx ≤ km) (hx : sc.curX ≤ N) (hy : sc.curY ≤ N)
    (hrnd : sc.witness.round ≤ sc.stepIdx) (hwx : sc.witness.curX ≤ N) (hwy : sc.witness.curY ≤ N)
    (hwμ : sc.witness.midpoint = 0 ∨ sc.witness.midpoint ∈ π) :
    (encDishonestScan sc).length ≤ 4 * km + 10 * L + 16 := by
  have hx' := (length_encNat_le_of_le_sec hx).trans hNL
  have hy' := (length_encNat_le_of_le_sec hy).trans hNL
  have hwx' := (length_encNat_le_of_le_sec hwx).trans hNL
  have hwy' := (length_encNat_le_of_le_sec hwy).trans hNL
  have hwμ' : (encNat sc.witness.midpoint).length ≤ L + 1 := by
    rcases hwμ with h0 | hmem
    · simp [h0, encNat_apply]
    · exact (length_le_encList_of_mem encNat hmem).trans (by omega)
  enc_len [encDishonestScan_apply, encDishonestWitness_apply]

private abbrev ScanStepIn := ((ℕ × ℕ) × (List ℕ × List ℕ)) × DishonestScan

private abbrev encScanStepIn : ScanStepIn ↪ List Bool :=
  encProd (encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat)))
    encDishonestScan

private theorem findDishonestRoundStep_exp_bounded {rounds : ℕ → ℕ}
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    PolyBounded (fun q : ScanStepIn => (encScanStepIn q).length)
      (fun q : ScanStepIn => 2 ^ (rounds q.1.1.1 - (q.2.stepIdx + 1))) := by
  obtain ⟨c, d, hle⟩ := hbudget.exists_le
  refine PolyBounded.of_forall_le c d fun q => ?_
  refine (Nat.pow_le_pow_right (by decide) (by omega)).trans
    ((hle q.1.1.1).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))
  have hp1 := length_le_encProd_left encUnary encNat q.1.1
  have hp2 := length_le_encProd_left (encProd encUnary encNat)
    (encProd (encList encNat) (encList encNat)) q.1
  have hp3 := length_le_encProd_left
    (encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat)))
    encDishonestScan q
  simp only [encUnary_apply, List.length_replicate, id_eq, encScanStepIn] at hp1 ⊢
  omega

private theorem findDishonestRoundStep_param {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime
      (fun q : ScanStepIn =>
        findDishonestRoundStep q.1.1.2 (rounds q.1.1.1) q.1.2.1 q.1.2.2 q.2)
      encScanStepIn encDishonestScan := by
  have hn : ComputableInPolyTime (fun q : ScanStepIn => q.1.1.1) encScanStepIn encUnary := by
    fun_prop
  have hN : ComputableInPolyTime (fun q : ScanStepIn => q.1.1.2) encScanStepIn encNat := by
    fun_prop
  have hπ : ComputableInPolyTime (fun q : ScanStepIn => q.1.2.1) encScanStepIn
      (encList encNat) := by fun_prop
  have hr : ComputableInPolyTime (fun q : ScanStepIn => q.1.2.2) encScanStepIn
      (encList encNat) := by fun_prop
  have hidx : ComputableInPolyTime (fun q : ScanStepIn => q.2.stepIdx) encScanStepIn encUnary := by
    fun_prop
  have hx0 : ComputableInPolyTime (fun q : ScanStepIn => q.2.curX) encScanStepIn encNat := by
    fun_prop
  have hy0 : ComputableInPolyTime (fun q : ScanStepIn => q.2.curY) encScanStepIn encNat := by
    fun_prop
  have hw0 : ComputableInPolyTime (fun q : ScanStepIn => q.2.witness) encScanStepIn
      encDishonestWitness := by fun_prop
  have hfound : ComputableInPolyTime (fun q : ScanStepIn => q.2.witness.found) encScanStepIn
      encBool := by fun_prop
  have hμ := ComputableInPolyTime.listGetDWithInput hπ hidx 0
  have hri := ComputableInPolyTime.listGetDWithInput hr hidx 0
  have hnext := computableInPolyTime_wordFold hN (hx0.prod hy0) hμ hri
  have hexp := computableInPolyTime_two_pow_unary (ComputableInPolyTime.unary_sub'
    (hrounds.comp hn) (ComputableInPolyTime.unary_add' hidx (.const 1)))
    (findDishonestRoundStep_exp_bounded hbudget)
  have heval := computableInPolyTime_wordIterSquare.comp ((hN.prod hnext.fst').prod hexp)
  have hval := ComputableInPolyTime.decide_eq' hnext.snd' heval
  have hw := encDishonestWitness_mk_polyTime (.const true) hidx hx0 hy0 hμ
  have hw_if := ComputableInPolyTime.ite hval hw hw0
  have hb1 := encDishonestScan_mk_polyTime
    (ComputableInPolyTime.unary_add' hidx (.const 1)) hx0 hy0 hw0
  have hb2 := encDishonestScan_mk_polyTime
    (ComputableInPolyTime.unary_add' hidx (.const 1)) hnext.fst' hnext.snd' hw_if
  have hite := ComputableInPolyTime.ite hfound hb1 hb2
  rw [show (fun q : ScanStepIn =>
      findDishonestRoundStep q.1.1.2 (rounds q.1.1.1) q.1.2.1 q.1.2.2 q.2) =
      (fun q : ScanStepIn => if q.2.witness.found = true then
        ⟨q.2.stepIdx + 1, q.2.curX, q.2.curY, q.2.witness⟩
      else
        ⟨q.2.stepIdx + 1,
          (wordFold q.1.1.2 (q.2.curX, q.2.curY) (q.1.2.1.getD q.2.stepIdx 0)
            (q.1.2.2.getD q.2.stepIdx 0)).1,
          (wordFold q.1.1.2 (q.2.curX, q.2.curY) (q.1.2.1.getD q.2.stepIdx 0)
            (q.1.2.2.getD q.2.stepIdx 0)).2,
          if decide ((wordFold q.1.1.2 (q.2.curX, q.2.curY) (q.1.2.1.getD q.2.stepIdx 0)
              (q.1.2.2.getD q.2.stepIdx 0)).2 =
              wordIterSquare q.1.1.2
                (wordFold q.1.1.2 (q.2.curX, q.2.curY) (q.1.2.1.getD q.2.stepIdx 0)
                  (q.1.2.2.getD q.2.stepIdx 0)).1
                (2 ^ (rounds q.1.1.1 - (q.2.stepIdx + 1)))) = true then
            ⟨true, q.2.stepIdx, q.2.curX, q.2.curY, q.1.2.1.getD q.2.stepIdx 0⟩
          else q.2.witness⟩) from by
    funext q; simp only [findDishonestRoundStep, wordEval]; rfl]
  exact hite

private abbrev FindDishonestIn := (ℕ × ℕ) × (ℕ × ℕ) × (List ℕ × List ℕ)

private abbrev encFindDishonestIn : FindDishonestIn ↪ List Bool :=
  encProd (encProd encUnary encNat)
    (encProd (encProd encNat encNat) (encProd (encList encNat) (encList encNat)))

private def dishonestScanInv (rounds : ℕ → ℕ) (p : FindDishonestIn) (i : ℕ)
    (sc : DishonestScan) : Prop :=
  i ≤ rounds p.1.1 ∧ sc.stepIdx = i ∧ sc.curX ≤ p.1.2 ∧ sc.curY ≤ p.1.2 ∧
    sc.witness.round ≤ i ∧ sc.witness.curX ≤ p.1.2 ∧ sc.witness.curY ≤ p.1.2 ∧
    (sc.witness.midpoint = 0 ∨ sc.witness.midpoint ∈ p.2.2.1)

private theorem dishonestScanInv_step {rounds : ℕ → ℕ} {p : FindDishonestIn} {i : ℕ}
    {sc : DishonestScan} (hi : i + 1 ≤ rounds p.1.1) (hinv : dishonestScanInv rounds p i sc) :
    dishonestScanInv rounds p (i + 1)
      (findDishonestRoundStep p.1.2 (rounds p.1.1) p.2.2.1 p.2.2.2 sc) := by
  rcases hinv with ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only [dishonestScanInv, findDishonestRoundStep] at *
  split_ifs <;> dsimp only
  · exact ⟨hi, by omega, h2, h3, by omega, h5, h6, h7⟩
  · have hbd := wordFold_le_modulus_sec p.1.2 (sc.curX, sc.curY)
      (p.2.2.1.getD sc.stepIdx 0) (p.2.2.2.getD sc.stepIdx 0)
    have hm : p.2.2.1.getD sc.stepIdx 0 = 0 ∨ p.2.2.1.getD sc.stepIdx 0 ∈ p.2.2.1 := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : p.2.2.1[sc.stepIdx]? with
      | none => left; rfl
      | some _ => right; exact List.mem_of_getElem? hget
    exact ⟨hi, by omega, hbd.1, hbd.2, by omega, h2, h3, hm⟩
  · have hbd := wordFold_le_modulus_sec p.1.2 (sc.curX, sc.curY)
      (p.2.2.1.getD sc.stepIdx 0) (p.2.2.2.getD sc.stepIdx 0)
    exact ⟨hi, by omega, hbd.1, hbd.2, by omega, h5, h6, h7⟩

private theorem dishonestScan_size_le {rounds : ℕ → ℕ} {cr dr : ℕ}
    (hcr : ∀ p : FindDishonestIn, rounds p.1.1 ≤ cr * ((encFindDishonestIn p).length + 1) ^ dr)
    {p : FindDishonestIn} {i : ℕ} {sc : DishonestScan} (hi : i ≤ rounds p.1.1)
    (hinv : dishonestScanInv rounds p i sc) :
    (encDishonestScan sc).length ≤
      (4 * cr + 26) * ((encFindDishonestIn p).length + 1) ^ (dr + 1) := by
  rcases hinv with ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
  have hNle : (encNat p.1.2).length ≤ (encFindDishonestIn p).length :=
    (length_le_encProd_right encUnary encNat p.1).trans
      (length_le_encProd_left (encProd encUnary encNat) _ p)
  have hπle : (encList encNat p.2.2.1).length ≤ (encFindDishonestIn p).length :=
    ((length_le_encProd_left (encList encNat) (encList encNat) p.2.2).trans
      (length_le_encProd_right (encProd encNat encNat) _ p.2)).trans
      (length_le_encProd_right (encProd encUnary encNat) _ p)
  have hstep_le : sc.stepIdx ≤ cr * ((encFindDishonestIn p).length + 1) ^ dr := by
    calc sc.stepIdx = i := h1
      _ ≤ rounds p.1.1 := hi
      _ ≤ cr * ((encFindDishonestIn p).length + 1) ^ dr := hcr p
  have hbd := length_encDishonestScan_le p.2.2.1 hNle hπle hstep_le h2 h3 (by omega) h5 h6 h7
  have hL1 : 1 ≤ (encFindDishonestIn p).length + 1 := Nat.succ_pos _
  have hpow1 := Nat.le_self_pow (Nat.succ_ne_zero dr) ((encFindDishonestIn p).length + 1)
  have hpow2 := Nat.pow_le_pow_right hL1 (Nat.le_succ dr)
  have hpow3 := Nat.one_le_pow (dr + 1) _ hL1
  calc (encDishonestScan sc).length
      ≤ 4 * (cr * ((encFindDishonestIn p).length + 1) ^ dr) +
          10 * (encFindDishonestIn p).length + 16 := by omega
    _ ≤ 4 * (cr * ((encFindDishonestIn p).length + 1) ^ (dr + 1)) +
          10 * ((encFindDishonestIn p).length + 1) ^ (dr + 1) +
          16 * ((encFindDishonestIn p).length + 1) ^ (dr + 1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left cr hpow2))
          (Nat.mul_le_mul_left 10 (le_trans (Nat.le_succ _) hpow1))) (Nat.mul_le_mul_left 16 hpow3)
    _ = (4 * cr + 26) * ((encFindDishonestIn p).length + 1) ^ (dr + 1) := by ring

/-- `findDishonestRound` runs in deterministic polynomial time when `2 ^ rounds n` is
polynomially bounded. -/
theorem computableInPolyTime_findDishonestRound {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) × (List ℕ × List ℕ) =>
        findDishonestRound p.1.2 (rounds p.1.1) p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encProd (encProd encUnary encNat)
        (encProd (encProd encNat encNat) (encProd (encList encNat) (encList encNat))))
      encDishonestWitness := by
  change ComputableInPolyTime
    (fun p : FindDishonestIn =>
      findDishonestRound p.1.2 (rounds p.1.1) p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
    encFindDishonestIn encDishonestWitness
  have hpar : ComputableInPolyTime (fun p : FindDishonestIn => (p.1, p.2.2)) encFindDishonestIn
      (encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat))) := by
    fun_prop
  have hcount : ComputableInPolyTime (fun p : FindDishonestIn => rounds p.1.1)
      encFindDishonestIn encUnary := hrounds.comp (by fun_prop)
  have hN : ComputableInPolyTime (fun p : FindDishonestIn => p.1.2) encFindDishonestIn encNat := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : FindDishonestIn =>
        (⟨0, absMod p.1.2 p.2.1.1, absMod p.1.2 p.2.1.2, ⟨false, 0, 0, 0, 0⟩⟩ : DishonestScan))
      encFindDishonestIn encDishonestScan :=
    encDishonestScan_mk_polyTime (.const 0) (computableInPolyTime_absMod hN (by fun_prop))
      (computableInPolyTime_absMod hN (by fun_prop))
      (.const (⟨false, 0, 0, 0, 0⟩ : DishonestWitness))
  obtain ⟨cr, dr, hcr⟩ := hcount.polyBounded.exists_le
  obtain ⟨hiter, _⟩ := ComputableInPolyTime.iterateWith_spec
    (par := fun p : FindDishonestIn => (p.1, p.2.2))
    (count := fun p : FindDishonestIn => rounds p.1.1)
    (init := fun p : FindDishonestIn =>
      (⟨0, absMod p.1.2 p.2.1.1, absMod p.1.2 p.2.1.2, ⟨false, 0, 0, 0, 0⟩⟩ : DishonestScan))
    (step := fun q sc => findDishonestRoundStep q.1.2 (rounds q.1.1) q.2.1 q.2.2 sc)
    (encIn := encFindDishonestIn)
    hpar hcount hinit (findDishonestRoundStep_param hrounds hbudget)
    (dishonestScanInv rounds)
    (fun p => ⟨Nat.zero_le _, rfl,
      by have := absMod_le_half p.1.2 p.2.1.1; dsimp only; omega,
      by have := absMod_le_half p.1.2 p.2.1.2; dsimp only; omega,
      le_rfl, Nat.zero_le _, Nat.zero_le _, .inl rfl⟩)
    (fun _ _ _ hi hinv => dishonestScanInv_step hi hinv)
    (size := fun p => (4 * cr + 26) * ((encFindDishonestIn p).length + 1) ^ (dr + 1))
    (PolyBounded.of_forall_le (4 * cr + 26) (dr + 1) fun _ => le_rfl)
    (fun _ _ _ hi hinv => dishonestScan_size_le hcr hi hinv)
  have hwit : ComputableInPolyTime (fun sc : DishonestScan => sc.witness) encDishonestScan
      encDishonestWitness := by fun_prop
  rw [show (fun p : FindDishonestIn =>
      findDishonestRound p.1.2 (rounds p.1.1) p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) =
      (fun p : FindDishonestIn =>
        (Nat.iterate (findDishonestRoundStep p.1.2 (rounds p.1.1) p.2.2.1 p.2.2.2)
          (rounds p.1.1)
          ⟨0, absMod p.1.2 p.2.1.1, absMod p.1.2 p.2.1.2, ⟨false, 0, 0, 0, 0⟩⟩).witness) from
      funext fun p => rfl]
  exact hwit.comp hiter

/-! ### Fiat–Shamir soundness game -/

/-- Uniform oracle-PPT adversary breaking Fiat–Shamir soundness of word-level Pietrzak VDF. -/
abbrev PietrzakFSAdversary := ℕ → ℕ → WordOracleComp Unit (ℕ × ℕ × VdfProof)

/-- Uniform strict oracle-PPT admissibility predicate for `PietrzakFSAdversary`. -/
abbrev PietrzakFSAdversary.IsOraclePPT (A : PietrzakFSAdversary) : Prop :=
  IsOraclePPTOn (encProd encUnary encNat) (encProd encNat (encProd encNat encVdfProof))
    fun p => A p.1 p.2

/-- Fiat–Shamir soundness game in the word random-oracle model: given `N ← setup n`, the
adversary queries `wordHashHandler (challengeBits n)` and outputs `(x, y, prf)`; it wins when
`wordFSVerify` accepts `(N, x, y, prf)` against the shared cache and
`y ≠ wordEval N (rounds n) x`. -/
@[expose] noncomputable def pietrzakFSGame (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ)
    (A : PietrzakFSAdversary) (n : ℕ) : Game := do
  let N ← setup n
  let ((x, y, prf), cache) ←
    ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []
  let (acc, _) ← ProbOracleComp.runWith (wordHashHandler (challengeBits n))
    (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache
  return acc && decide (y ≠ wordEval N (rounds n) x)

/-- Fiat–Shamir soundness of Pietrzak VDF for setup `setup`, round schedule `rounds`, and
challenge bit-width `challengeBits`. -/
@[expose] def PietrzakFSSoundness (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ) : Prop :=
  ∀ A : PietrzakFSAdversary, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (pietrzakFSGame setup rounds challengeBits A n)

/-! ### Native saved-coin forking pass and reduction adversary -/

/-- Total polynomial-time decoder for `(x, y, prf)`. -/
private def vdfOutputDecoder : Decoder (encProd encNat (encProd encNat encVdfProof)) :=
  Decoder.nat.pair (Decoder.nat.pair vdfProofDecoder)

/-- One cached oracle entry in a native Pietrzak forking pass. -/
structure VdfForkEntry where
  /-- Encoded query word. -/
  query : List Bool
  /-- Challenge reply word. -/
  answer : List Bool
  /-- Zero-based index of this fresh query. -/
  index : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfForkEntry`. -/
enc_structure encVdfForkEntry : VdfForkEntry where
  query : encBits, answer : encBits, index : encUnary

/-- Native oracle-table state of a Pietrzak forking pass. -/
structure VdfForkState where
  /-- Recorded distinct queries (newest first). -/
  table : List VdfForkEntry
  /-- Number of distinct queries made so far. -/
  count : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfForkState`. -/
enc_structure encVdfForkState : VdfForkState where
  table : (encList encVdfForkEntry), count : encUnary

/-- Input to one native pass of the Pietrzak Fiat–Shamir forking reduction. -/
structure VdfForkPassInput where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- RSA or unknown-order modulus. -/
  modulus : ℕ
  /-- Adversary's saved coin tape. -/
  tape : List Bool
  /-- Presampled bank of oracle reply words. -/
  answers : List (List Bool)
  deriving DecidableEq

/-- Bit-string encoding of `VdfForkPassInput`. -/
enc_structure encVdfForkPassInput : VdfForkPassInput where
  secParam : encUnary, modulus : encNat, tape : encBits, answers : (encList encBits)

/-- Output of one native Pietrzak forking pass. -/
structure VdfForkPassOut where
  /-- One-based fork position (`0` for none). -/
  tag : ℕ
  /-- Dishonest halving round `j < rounds n`. -/
  round : ℕ
  /-- Sub-instance input `x_j`. -/
  curX : ℕ
  /-- Sub-instance output `y_j`. -/
  curY : ℕ
  /-- Midpoint `μ_j` submitted at round `j`. -/
  midpoint : ℕ
  /-- Challenge `r_j` received at round `j`. -/
  challenge : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfForkPassOut`. -/
enc_structure encVdfForkPassOut : VdfForkPassOut where
  tag : encUnary, round : encUnary, curX : encNat, curY : encNat, midpoint : encNat,
  challenge : encNat

private abbrev VdfStepIn := List (List Bool) × (Unit × List Bool) × VdfForkState

private def encVdfStepIn : VdfStepIn ↪ List Bool :=
  encProd (encList encBits) (encProd (encProd encUnit encBits) encVdfForkState)

private def vdfForkFreshFrom (p : VdfStepIn × List Bool) : List Bool × VdfForkState :=
  (p.2, ⟨⟨p.1.2.1.2, p.2, p.1.2.2.count⟩ :: p.1.2.2.table, p.1.2.2.count + 1⟩)

private def vdfForkSkipWith (p : VdfStepIn × List Bool) : List Bool × VdfForkState :=
  (p.2, p.1.2.2)

private def vdfForkStepProj (x : VdfStepIn) : List Bool × VdfForkState :=
  (x.2.2.table.find? (fun e => e.query == x.2.1.2)).elim
    ((x.1[x.2.2.count]?).elim (vdfForkSkipWith (x, [])) fun ans => vdfForkFreshFrom (x, ans))
    fun e => vdfForkSkipWith (x, e.answer)

/-- Deterministic answer-bank lookup/programming step on `VdfForkState`. -/
def vdfForkStep (answers : List (List Bool)) (req : Unit × List Bool) (st : VdfForkState) :
    List Bool × VdfForkState :=
  match st.table.find? (fun e => e.query == req.2) with
  | some e => (e.answer, st)
  | none =>
    match answers[st.count]? with
    | some ans => (ans, ⟨⟨req.2, ans, st.count⟩ :: st.table, st.count + 1⟩)
    | none => ([], st)

private theorem vdfForkStep_eq_proj (x : VdfStepIn) :
    vdfForkStep x.1 x.2.1 x.2.2 = vdfForkStepProj x := by
  rcases x with ⟨answers, req, st⟩
  simp only [vdfForkStep, vdfForkStepProj]
  cases st.table.find? (fun e => e.query == req.2) with
  | some e => rfl
  | none => cases answers[st.count]? <;> rfl

@[fun_prop]
theorem computableInPolyTime_vdfForkStep :
    ComputableInPolyTime
      (fun p : List (List Bool) × (Unit × List Bool) × VdfForkState =>
        vdfForkStep p.1 p.2.1 p.2.2)
      (encProd (encList encBits) (encProd (encProd encUnit encBits) encVdfForkState))
      (encProd encBits encVdfForkState) := by
  change ComputableInPolyTime (fun p : VdfStepIn => vdfForkStep p.1 p.2.1 p.2.2)
    encVdfStepIn (encProd encBits encVdfForkState)
  rw [show (fun p : VdfStepIn => vdfForkStep p.1 p.2.1 p.2.2) = vdfForkStepProj from
    funext vdfForkStep_eq_proj]
  have hfresh : ComputableInPolyTime vdfForkFreshFrom (encProd encVdfStepIn encBits)
      (encProd encBits encVdfForkState) := by
    unfold vdfForkFreshFrom; fun_prop
  have hskip : ComputableInPolyTime vdfForkSkipWith (encProd encVdfStepIn encBits)
      (encProd encBits encVdfForkState) := by
    unfold vdfForkSkipWith; fun_prop
  have hid : ComputableInPolyTime (fun x : VdfStepIn => x) encVdfStepIn encVdfStepIn := by
    fun_prop
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun x (e : VdfForkEntry) => e.query == x.2.1.2)
    (show ComputableInPolyTime (fun x : VdfStepIn => x.2.2.table) encVdfStepIn
      (encList encVdfForkEntry) by fun_prop)
    (by fun_prop)
  have hanswer := ComputableInPolyTime.getElem? (encA := encBits)
    (show ComputableInPolyTime (fun x : VdfStepIn => x.1) encVdfStepIn (encList encBits) by
      fun_prop)
    (show ComputableInPolyTime (fun x : VdfStepIn => x.2.2.count) encVdfStepIn encUnary by
      fun_prop)
  have hmiss := ComputableInPolyTime.optionElimWithInput hanswer
    (hskip.comp (hid.prod (ComputableInPolyTime.const [])))
    (body := fun x ans => vdfForkFreshFrom (x, ans)) hfresh
  exact ComputableInPolyTime.optionElimWithInput hfind hmiss
    (body := fun x e => vdfForkSkipWith (x, e.answer)) (hskip.comp (by fun_prop))

private theorem length_le_encList_bits {w : List Bool} {ws : List (List Bool)}
    (hw : w ∈ ws) : w.length ≤ (encList encBits ws).length := by
  simpa [encBits_apply] using length_le_encList_of_mem encBits hw

private theorem length_list_le_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a tl ih => simp; omega

private theorem length_encVdfForkState_cons_le (e : VdfForkEntry) (t : List VdfForkEntry) (c : ℕ) :
    (encVdfForkState ⟨e :: t, c + 1⟩).length ≤
      (encVdfForkState ⟨t, c⟩).length + 4 * (encVdfForkEntry e).length + 3 := by
  simp only [encVdfForkState_apply, length_encProd, length_encList, List.map_cons, List.sum_cons,
    encUnary_apply, List.length_replicate]
  omega

private theorem length_encVdfForkEntry_le (q ans : List Bool) (idx : ℕ) :
    (encVdfForkEntry ⟨q, ans, idx⟩).length = 2 * q.length + 2 * ans.length + idx + 2 := by
  simp only [encVdfForkEntry_apply, length_encProd, encBits_apply, encUnary_apply,
    List.length_replicate]
  omega

private def VdfForkInvariant (answers : List (List Bool)) (st : VdfForkState) : Prop :=
  st.count ≤ answers.length ∧
    (∀ e ∈ st.table, e.index < st.count ∧ answers[e.index]? = some e.answer)

private theorem vdfForkStep_preserve (answers : List (List Bool)) (req : Unit × List Bool)
    (st : VdfForkState) (hinv : VdfForkInvariant answers st) :
    let res := vdfForkStep answers req st
    VdfForkInvariant answers res.2 ∧
      res.1.length ≤ 32 * (req.2.length + (encList encBits answers).length + 1) ∧
      (encVdfForkState res.2).length ≤ (encVdfForkState st).length +
        32 * (req.2.length + (encList encBits answers).length + 1) := by
  rcases st with ⟨tab, cnt⟩
  rcases hinv with ⟨hcnt, hent⟩
  have hla : answers.length ≤ (encList encBits answers).length :=
    length_list_le_encList encBits answers
  simp only [vdfForkStep]
  cases hfind : tab.find? (fun e => e.query == req.2) with
  | some e =>
    dsimp only
    obtain ⟨_, hget⟩ := hent e (List.mem_of_find?_eq_some hfind)
    have hmem := List.mem_of_getElem? hget
    have he := length_le_encList_bits hmem
    exact ⟨⟨hcnt, hent⟩, by omega, by omega⟩
  | none =>
    dsimp only
    cases hans : answers[cnt]? with
    | none =>
      dsimp only
      exact ⟨⟨hcnt, hent⟩, by simp, by omega⟩
    | some ans =>
      dsimp only
      have hlt : cnt < answers.length := (List.getElem?_eq_some_iff.mp hans).1
      have hmem := List.mem_of_getElem? hans
      have ha := length_le_encList_bits hmem
      refine ⟨⟨by simp; omega, ?_⟩, by omega, ?_⟩
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | hold
        · exact ⟨Nat.lt_succ_self _, hans⟩
        · obtain ⟨hi, hg⟩ := hent e' hold
          exact ⟨Nat.lt_succ_of_lt hi, hg⟩
      · have h1 := length_encVdfForkState_cons_le ⟨req.2, ans, cnt⟩ tab cnt
        have h2 := length_encVdfForkEntry_le req.2 ans cnt
        omega

/-- Native saved-coin oracle replay for a Pietrzak adversary over `VdfForkState`. -/
noncomputable def vdfRunReplay {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit) (inp : VdfForkPassInput) :
    ProbComp (List Bool × VdfForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
      (fun req st => pure (vdfForkStep inp.answers req st)))
    (Turing.MultiTapePTM.runCoins machine (fun op word => ProbOracleComp.query (op, word)) inp.tape
      (encProd encUnary encNat (inp.secParam, inp.modulus)))).run ⟨[], 0⟩

/-- Uniform strict PPT certificate for `vdfRunReplay`. -/
theorem isPPTOn_vdfRunReplay {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit) :
    IsPPTOn encVdfForkPassInput (encProd encBits encVdfForkState) (vdfRunReplay machine) := by
  let prepare : VdfForkPassInput → List Bool × List Bool :=
    fun inp => (inp.tape, encProd encUnary encNat (inp.secParam, inp.modulus))
  have hprep : ComputableInPolyTime prepare encVdfForkPassInput (encProd encBits encBits) := by
    have ht : ComputableInPolyTime (fun inp : VdfForkPassInput => inp.tape) encVdfForkPassInput
        encBits := by fun_prop
    have hp := ComputableInPolyTime.encoding_comp
      (by fun_prop : ComputableInPolyTime (fun inp : VdfForkPassInput =>
        (inp.secParam, inp.modulus)) encVdfForkPassInput (encProd encUnary encNat))
    exact ht.prod hp
  have hhand : IsPPTOn
      (encProd encVdfForkPassInput (encProd (encProd encUnit encBits) encVdfForkState))
      (encProd encBits encVdfForkState)
      (fun ⟨inp, req, st⟩ => pure (vdfForkStep inp.answers req st)) := by
    have hproj : ComputableInPolyTime
        (fun p : VdfForkPassInput × (Unit × List Bool) × VdfForkState =>
          (p.1.answers, (p.2.1, p.2.2)))
        (encProd encVdfForkPassInput (encProd (encProd encUnit encBits) encVdfForkState))
        (encProd (encList encBits) (encProd (encProd encUnit encBits) encVdfForkState)) :=
      (by fun_prop : ComputableInPolyTime
        (fun p : VdfForkPassInput × (Unit × List Bool) × VdfForkState => p.1.answers)
        (encProd encVdfForkPassInput (encProd (encProd encUnit encBits) encVdfForkState))
        (encList encBits)).prod (by fun_prop)
    have hcomp : ComputableInPolyTime
        (fun p : VdfForkPassInput × (Unit × List Bool) × VdfForkState =>
          vdfForkStep p.1.answers p.2.1 p.2.2)
        (encProd encVdfForkPassInput (encProd (encProd encUnit encBits) encVdfForkState))
        (encProd encBits encVdfForkState) :=
      computableInPolyTime_vdfForkStep.comp hproj
    exact hcomp.isPPTOn
  have hres : ComputableInPolyTime
      (fun pair : VdfForkPassInput × List Bool =>
        32 * (pair.2.length + (encList encBits pair.1.answers).length + 1))
      (encProd encVdfForkPassInput encBits) encUnary := by
    have hq : ComputableInPolyTime (fun p : VdfForkPassInput × List Bool => p.2.length)
        (encProd encVdfForkPassInput encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (by fun_prop)
    have ha : ComputableInPolyTime
        (fun p : VdfForkPassInput × List Bool => (encList encBits p.1.answers).length)
        (encProd encVdfForkPassInput encBits) encUnary :=
      (ComputableInPolyTime.encoding_length (encList encBits)).comp (by fun_prop)
    exact ComputableInPolyTime.unary_mul' (.const 32)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hq ha) (.const 1))
  refine (Turing.MultiTapePTM.isOraclePPTOn_runCoins machine).run_interpret_preprocess
    (resources := fun inp q => 32 * (q.length + (encList encBits inp.answers).length + 1))
    hprep hhand (.const (⟨[], 0⟩ : VdfForkState))
    (fun inp st => VdfForkInvariant inp.answers st)
    (fun _ => ⟨Nat.zero_le _, fun _ h => by simp at h⟩) hres ?_
  intro inp req st hinv res hmem
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hmem
  subst hmem
  exact vdfForkStep_preserve inp.answers req st hinv

/-- Verifier-replay accumulator for Phase 2 of a native Pietrzak forking pass. -/
structure VdfVerifyScan where
  /-- Current halving round index. -/
  round : ℕ
  /-- Current sub-instance input `x_j`. -/
  curX : ℕ
  /-- Current sub-instance output `y_j`. -/
  curY : ℕ
  /-- Deterministic oracle table state. -/
  forkSt : VdfForkState
  /-- Reversed list of verifier challenges collected so far. -/
  revChal : List ℕ
  deriving DecidableEq

/-- Bit-string encoding of `VdfVerifyScan`. -/
enc_structure encVdfVerifyScan : VdfVerifyScan where
  round : encUnary, curX : encNat, curY : encNat, forkSt : encVdfForkState,
  revChal : (encList encNat)

/-- One deterministic verifier halving step against `VdfForkState`. -/
def vdfVerifyScanStep (challengeBits : ℕ → ℕ)
    (q : (ℕ × ℕ) × (VdfProof × List (List Bool))) (sc : VdfVerifyScan) : VdfVerifyScan :=
  match q with
  | ((secParam, modulus), (proof, answers)) =>
    let μ := proof.midpoints.getD sc.round 0
    let query := encVdfChallengeQuery ⟨modulus, sc.round, sc.curX, sc.curY, μ⟩
    let step := vdfForkStep answers ((), query) sc.forkSt
    let r := ofBits (step.1.take (challengeBits secParam))
    let next := wordFold modulus (sc.curX, sc.curY) μ r
    ⟨sc.round + 1, next.1, next.2, step.2, r :: sc.revChal⟩

private abbrev VdfVerifyStepIn := ((ℕ × ℕ) × (VdfProof × List (List Bool))) × VdfVerifyScan

private abbrev encVdfVerifyStepIn : VdfVerifyStepIn ↪ List Bool :=
  encProd (encProd (encProd encUnary encNat) (encProd encVdfProof (encList encBits)))
    encVdfVerifyScan

private theorem vdfVerifyScanStep_param {challengeBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    ComputableInPolyTime (fun p : VdfVerifyStepIn => vdfVerifyScanStep challengeBits p.1 p.2)
      encVdfVerifyStepIn encVdfVerifyScan := by
  have hn : ComputableInPolyTime (fun p : VdfVerifyStepIn => p.1.1.1) encVdfVerifyStepIn
      encUnary := by fun_prop
  have hN : ComputableInPolyTime (fun p : VdfVerifyStepIn => p.1.1.2) encVdfVerifyStepIn
      encNat := by fun_prop
  have hmid : ComputableInPolyTime (fun p : VdfVerifyStepIn => p.1.2.1.midpoints)
      encVdfVerifyStepIn (encList encNat) := by fun_prop
  have hans : ComputableInPolyTime (fun p : VdfVerifyStepIn => p.1.2.2) encVdfVerifyStepIn
      (encList encBits) := by fun_prop
  have hrnd : ComputableInPolyTime (fun p : VdfVerifyStepIn => p.2.round) encVdfVerifyStepIn
      encUnary := by fun_prop
  have hx : ComputableInPolyTime (fun p : VdfVerifyStepIn => p.2.curX) encVdfVerifyStepIn
      encNat := by fun_prop
  have hy : ComputableInPolyTime (fun p : VdfVerifyStepIn => p.2.curY) encVdfVerifyStepIn
      encNat := by fun_prop
  have hst : ComputableInPolyTime (fun p : VdfVerifyStepIn => p.2.forkSt) encVdfVerifyStepIn
      encVdfForkState := by fun_prop
  have hrev : ComputableInPolyTime (fun p : VdfVerifyStepIn => p.2.revChal) encVdfVerifyStepIn
      (encList encNat) := by fun_prop
  have hμ := ComputableInPolyTime.listGetDWithInput hmid hrnd 0
  have hq := ComputableInPolyTime.encoding_comp
    (encVdfChallengeQuery_mk_polyTime hN hrnd hx hy hμ)
  have hstep := computableInPolyTime_vdfForkStep.comp
    (hans.prod (((ComputableInPolyTime.const ()).prod hq).prod hst))
  have hr : ComputableInPolyTime (fun p : VdfVerifyStepIn =>
      ofBits ((vdfForkStep p.1.2.2 ((), encVdfChallengeQuery
        ⟨p.1.1.2, p.2.round, p.2.curX, p.2.curY, p.1.2.1.midpoints.getD p.2.round 0⟩)
        p.2.forkSt).1.take (challengeBits p.1.1.1))) encVdfVerifyStepIn encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.bitsTake.comp (hstep.fst'.prod (hchal.comp hn)))
  have hnext := computableInPolyTime_wordFold hN (hx.prod hy) hμ hr
  have hrnd1 := ComputableInPolyTime.unary_add' hrnd (.const 1)
  have hcons := (ComputableInPolyTime.cons encNat).comp (hr.prod hrev)
  dsimp only [Function.comp_def] at hrnd1 hnext hstep hcons
  exact encVdfVerifyScan_mk_polyTime hrnd1 hnext.fst' hnext.snd' hstep.snd' hcons

private theorem length_encVdfChallengeQuery_le (N r x y μ : ℕ) :
    (encVdfChallengeQuery ⟨N, r, x, y, μ⟩).length ≤
      16 * (encNat N).length + 4 * r + 8 * (encNat x).length + 4 * (encNat y).length +
        2 * (encNat μ).length + 16 := by
  simp only [encVdfChallengeQuery_apply, length_encProd, encUnary_apply, List.length_replicate]
  omega

private theorem length_encVdfVerifyScan_le (sc : VdfVerifyScan) :
    (encVdfVerifyScan sc).length ≤
      2 * sc.round + 4 * (encNat sc.curX).length + 8 * (encNat sc.curY).length +
        16 * (encVdfForkState sc.forkSt).length + 16 * (encList encNat sc.revChal).length + 16 := by
  simp only [encVdfVerifyScan_apply, length_encProd, encUnary_apply, List.length_replicate]
  omega

private theorem length_vdfVerifyForkStep_le (N r x y μ : ℕ) (answers : List (List Bool))
    (st : VdfForkState) (hxN : x ≤ N) (hyN : y ≤ N) {M : ℕ}
    (hNM : (encNat N).length ≤ M) (hrM : r ≤ M) (hμM : (encNat μ).length ≤ M)
    (hansM : (encList encBits answers).length ≤ M) :
    (encVdfForkState (vdfForkStep answers ((), encVdfChallengeQuery ⟨N, r, x, y, μ⟩) st).2).length ≤
      (encVdfForkState st).length + 512 * (M + 1) := by
  rcases st with ⟨tab, cnt⟩
  simp only [vdfForkStep]
  cases tab.find? _ with
  | some _ => dsimp only; omega
  | none =>
    dsimp only
    cases hans : answers[cnt]? with
    | none => dsimp only; omega
    | some ans =>
      dsimp only
      have hx' := (length_encNat_le_of_le_sec hxN).trans hNM
      have hy' := (length_encNat_le_of_le_sec hyN).trans hNM
      have hq := length_encVdfChallengeQuery_le N r x y μ
      have ha := length_le_encList_bits (List.mem_of_getElem? hans)
      have hcnt : cnt ≤ M :=
        ((List.getElem?_eq_some_iff.mp hans).1.le.trans
          (length_list_le_encList encBits answers)).trans hansM
      have h1 := length_encVdfForkState_cons_le
        ⟨encVdfChallengeQuery ⟨N, r, x, y, μ⟩, ans, cnt⟩ tab cnt
      have h2 := length_encVdfForkEntry_le (encVdfChallengeQuery ⟨N, r, x, y, μ⟩) ans cnt
      omega

private abbrev VdfVerifyPassIn := VdfForkPassInput × (List Bool × VdfForkState)

private abbrev encVdfVerifyPassIn : VdfVerifyPassIn ↪ List Bool :=
  encProd encVdfForkPassInput (encProd encBits encVdfForkState)

private def vdfVerifyInv (rounds challengeBits : ℕ → ℕ) (p : VdfVerifyPassIn) (i : ℕ)
    (sc : VdfVerifyScan) : Prop :=
  let N := p.1.modulus
  let dec := vdfOutputDecoder.decode p.2.1
  let k := rounds p.1.secParam
  let w := challengeBits p.1.secParam
  let L := (encVdfVerifyPassIn p).length
  let M := L + (encVdfProof dec.2.2).length + k
  i ≤ k ∧ sc.round = i ∧ sc.curX ≤ N ∧ sc.curY ≤ N ∧
    (encVdfForkState sc.forkSt).length ≤ (encVdfForkState p.2.2).length + i * (512 * (M + 1)) ∧
    (encList encNat sc.revChal).length ≤ i * (2 * w + 1)

private theorem length_encList_cons_nat (a : ℕ) (l : List ℕ) :
    (encList encNat (a :: l)).length = 2 * (encNat a).length + 1 + (encList encNat l).length := by
  simp only [length_encList, List.map_cons, List.sum_cons]

private theorem vdfVerifyInv_step (rounds challengeBits : ℕ → ℕ) (p : VdfVerifyPassIn)
    {i : ℕ} {sc : VdfVerifyScan} (hi : i + 1 ≤ rounds p.1.secParam)
    (hinv : vdfVerifyInv rounds challengeBits p i sc) :
    let dec := vdfOutputDecoder.decode p.2.1
    vdfVerifyInv rounds challengeBits p (i + 1)
      (vdfVerifyScanStep challengeBits
        ((p.1.secParam, p.1.modulus), (dec.2.2, p.1.answers)) sc) := by
  dsimp only [vdfVerifyInv, vdfVerifyScanStep] at hinv ⊢
  rcases hinv with ⟨_, hrnd, hx, hy, hst, hch⟩
  have hNM : (encNat p.1.modulus).length ≤ (encVdfVerifyPassIn p).length := by
    enc_len [encVdfVerifyPassIn, encVdfForkPassInput_apply]
  have hansM : (encList encBits p.1.answers).length ≤ (encVdfVerifyPassIn p).length := by
    enc_len [encVdfVerifyPassIn, encVdfForkPassInput_apply]
  let dec := vdfOutputDecoder.decode p.2.1
  let μ := dec.2.2.midpoints.getD sc.round 0
  have hμ_le : (encNat μ).length ≤ (encVdfProof dec.2.2).length + 1 := by
    dsimp only [μ]
    rw [List.getD_eq_getElem?_getD]
    cases hget : dec.2.2.midpoints[sc.round]? with
    | none => simp [encNat_apply]
    | some v =>
      have hv := length_le_encList_of_mem encNat (List.mem_of_getElem? hget)
      rw [show (encVdfProof dec.2.2).length = (encList encNat dec.2.2.midpoints).length from rfl]
      simp only [Option.getD_some]
      omega
  let ansStep := (vdfForkStep p.1.answers
    ((), encVdfChallengeQuery ⟨p.1.modulus, sc.round, sc.curX, sc.curY, μ⟩) sc.forkSt).1
  have hfold := wordFold_le_modulus_sec p.1.modulus (sc.curX, sc.curY) μ
    (ofBits (ansStep.take (challengeBits p.1.secParam)))
  let M := (encVdfVerifyPassIn p).length + (encVdfProof dec.2.2).length + rounds p.1.secParam
  have hgrow := length_vdfVerifyForkStep_le p.1.modulus sc.round sc.curX sc.curY μ p.1.answers
    sc.forkSt hx hy (M := M) (by dsimp only [M]; omega) (by dsimp only [M]; omega)
    (by dsimp only [M]; omega) (by dsimp only [M]; omega)
  refine ⟨hi, by simp [hrnd], hfold.1, hfold.2, ?_, ?_⟩
  · calc (encVdfForkState (vdfForkStep p.1.answers _ sc.forkSt).2).length
        ≤ (encVdfForkState sc.forkSt).length + 512 * (M + 1) := hgrow
      _ ≤ (encVdfForkState p.2.2).length + i * (512 * (M + 1)) + 512 * (M + 1) :=
          Nat.add_le_add_right hst (512 * (M + 1))
      _ = (encVdfForkState p.2.2).length + (i + 1) * (512 * (M + 1)) := by
          rw [Nat.add_assoc, Nat.succ_mul i]
  · rw [length_encList_cons_nat, Nat.succ_mul i]
    have hbit := length_encNat_ofBits_take_le ansStep (challengeBits p.1.secParam)
    dsimp only [ansStep, μ, dec] at hbit
    omega

private theorem vdfVerifyScan_polyTerms {L i R P W cr dr cd dd cw dw : ℕ}
    (hcr : R ≤ cr * (L + 1) ^ dr) (hcd : P ≤ cd * (L + 1) ^ dd) (hcw : W ≤ cw * (L + 1) ^ dw)
    (hi : i ≤ R) :
    let E := max dd (max dr dw) + 1
    i * (512 * (L + P + R + 1)) ≤ 512 * cr * (2 + cd + cr) * (L + 1) ^ (dr + E) ∧
      i * (2 * W + 1) ≤ cr * (2 * cw + 1) * (L + 1) ^ (dr + E) ∧
      i ≤ cr * (L + 1) ^ (dr + E) ∧ L ≤ (L + 1) ^ (dr + E) ∧ 1 ≤ (L + 1) ^ (dr + E) := by
  intro E
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have h1E : 1 ≤ (L + 1) ^ E := Nat.one_le_pow _ _ hL1
  have h1all : 1 ≤ (L + 1) ^ (dr + E) := Nat.one_le_pow _ _ hL1
  have hL_E : L ≤ (L + 1) ^ E :=
    (Nat.le_succ L).trans (Nat.le_self_pow (Nat.succ_ne_zero _) (L + 1))
  have hB_all : (L + 1) ^ E ≤ (L + 1) ^ (dr + E) :=
    Nat.pow_le_pow_right hL1 (Nat.le_add_left E dr)
  have hP : P ≤ cd * (L + 1) ^ E :=
    hcd.trans (Nat.mul_le_mul_left cd (Nat.pow_le_pow_right hL1 (by omega)))
  have hR : R ≤ cr * (L + 1) ^ E :=
    hcr.trans (Nat.mul_le_mul_left cr (Nat.pow_le_pow_right hL1 (by omega)))
  have hW : W ≤ cw * (L + 1) ^ E :=
    hcw.trans (Nat.mul_le_mul_left cw (Nat.pow_le_pow_right hL1 (by omega)))
  have hi_le : i ≤ cr * (L + 1) ^ dr := hi.trans hcr
  have hM : L + P + R + 1 ≤ (2 + cd + cr) * (L + 1) ^ E := by
    calc L + P + R + 1 ≤ (L + 1) ^ E + cd * (L + 1) ^ E + cr * (L + 1) ^ E + (L + 1) ^ E := by
          omega
      _ = (2 + cd + cr) * (L + 1) ^ E := by ring
  refine ⟨?_, ?_, ?_, hL_E.trans hB_all, h1all⟩
  · calc i * (512 * (L + P + R + 1))
        ≤ (cr * (L + 1) ^ dr) * (512 * ((2 + cd + cr) * (L + 1) ^ E)) :=
          Nat.mul_le_mul hi_le (Nat.mul_le_mul_left 512 hM)
      _ = 512 * cr * (2 + cd + cr) * ((L + 1) ^ dr * (L + 1) ^ E) := by ring
      _ = 512 * cr * (2 + cd + cr) * (L + 1) ^ (dr + E) := by rw [← Nat.pow_add]
  · calc i * (2 * W + 1) ≤ (cr * (L + 1) ^ dr) * (2 * (cw * (L + 1) ^ E) + (L + 1) ^ E) :=
          Nat.mul_le_mul hi_le (by omega)
      _ = cr * (2 * cw + 1) * ((L + 1) ^ dr * (L + 1) ^ E) := by ring
      _ = cr * (2 * cw + 1) * (L + 1) ^ (dr + E) := by rw [← Nat.pow_add]
  · exact hi_le.trans (Nat.mul_le_mul_left cr (Nat.pow_le_pow_right hL1 (Nat.le_add_right dr E)))

private theorem vdfVerifyScan_size_le {rounds challengeBits : ℕ → ℕ}
    {cr dr cd dd cw dw : ℕ}
    (hcr : ∀ p : VdfVerifyPassIn,
      rounds p.1.secParam ≤ cr * ((encVdfVerifyPassIn p).length + 1) ^ dr)
    (hcd : ∀ p : VdfVerifyPassIn,
      (encVdfProof (vdfOutputDecoder.decode p.2.1).2.2).length ≤
        cd * ((encVdfVerifyPassIn p).length + 1) ^ dd)
    (hcw : ∀ p : VdfVerifyPassIn,
      challengeBits p.1.secParam ≤ cw * ((encVdfVerifyPassIn p).length + 1) ^ dw)
    {p : VdfVerifyPassIn} {i : ℕ} {sc : VdfVerifyScan} (hi : i ≤ rounds p.1.secParam)
    (hinv : vdfVerifyInv rounds challengeBits p i sc) :
    (encVdfVerifyScan sc).length ≤
      (64 + 8192 * cr * (4 + cd + cr + cw)) *
        ((encVdfVerifyPassIn p).length + 1) ^ (dr + max dd (max dr dw) + 1) := by
  dsimp only [vdfVerifyInv] at hinv
  rcases hinv with ⟨_, hrnd, hx, hy, hst, hch⟩
  have hNle : (encNat p.1.modulus).length ≤ (encVdfVerifyPassIn p).length := by
    enc_len [encVdfVerifyPassIn, encVdfForkPassInput_apply]
  have hst0 : (encVdfForkState p.2.2).length ≤ (encVdfVerifyPassIn p).length := by
    enc_len [encVdfVerifyPassIn]
  set L := (encVdfVerifyPassIn p).length
  set E := max dd (max dr dw) + 1
  have hx' := (length_encNat_le_of_le_sec hx).trans hNle
  have hy' := (length_encNat_le_of_le_sec hy).trans hNle
  obtain ⟨hmul1, hmul2, hi_all, hL_all, h1_all⟩ :=
    vdfVerifyScan_polyTerms (hcr p) (hcd p) (hcw p) hi
  dsimp only [L, E] at *
  have hscan := length_encVdfVerifyScan_le sc
  calc (encVdfVerifyScan sc).length
      ≤ 2 * i + 12 * (encVdfVerifyPassIn p).length + 16 * ((encVdfVerifyPassIn p).length +
          i * (512 * ((encVdfVerifyPassIn p).length +
            (encVdfProof (vdfOutputDecoder.decode p.2.1).2.2).length + rounds p.1.secParam + 1))) +
          16 * (i * (2 * challengeBits p.1.secParam + 1)) + 16 := by omega
    _ ≤ 2 * (cr * ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1))) +
          28 * ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1)) +
          16 * (512 * cr * (2 + cd + cr) *
            ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1))) +
          16 * (cr * (2 * cw + 1) *
            ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1))) +
          16 * ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1)) := by omega
    _ ≤ (64 + 8192 * cr * (4 + cd + cr + cw)) *
          ((encVdfVerifyPassIn p).length + 1) ^ (dr + max dd (max dr dw) + 1) := by
          have heq :
              2 * (cr * ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1))) +
              28 * ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1)) +
              16 * (512 * cr * (2 + cd + cr) *
                ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1))) +
              16 * (cr * (2 * cw + 1) *
                ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1))) +
              16 * ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1)) =
              (44 + 8192 * cr * (2 + cd + cr) + cr * (2 + 16 * (2 * cw + 1))) *
                ((encVdfVerifyPassIn p).length + 1) ^ (dr + max dd (max dr dw) + 1) := by
            rw [Nat.add_assoc dr]; ring
          have heq' : 2 * (cr * ((encVdfVerifyPassIn p).length + 1) ^
                (dr + (max dd (max dr dw) + 1))) +
              28 * ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1)) +
              16 * (512 * cr * (2 + cd + cr) *
                ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1))) +
              16 * (cr * (2 * cw + 1) *
                ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1))) +
              16 * ((encVdfVerifyPassIn p).length + 1) ^ (dr + (max dd (max dr dw) + 1)) =
              (44 + 8192 * cr * (2 + cd + cr) + cr * (2 + 16 * (2 * cw + 1))) *
                ((encVdfVerifyPassIn p).length + 1) ^ (dr + max dd (max dr dw) + 1) := heq
          have hcoeff : 44 + 8192 * cr * (2 + cd + cr) + cr * (2 + 16 * (2 * cw + 1)) ≤
              64 + 8192 * cr * (4 + cd + cr + cw) := by nlinarith
          exact heq' ▸ Nat.mul_le_mul_right _ hcoeff

private theorem computableInPolyTime_vdfVerifyFinalScan {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    ComputableInPolyTime
      (fun p : VdfVerifyPassIn =>
        let dec := vdfOutputDecoder.decode p.2.1
        Nat.iterate (vdfVerifyScanStep challengeBits ((p.1.secParam, p.1.modulus), (dec.2.2,
          p.1.answers))) (rounds p.1.secParam)
          ⟨0, absMod p.1.modulus dec.1, absMod p.1.modulus dec.2.1, p.2.2, []⟩)
      encVdfVerifyPassIn encVdfVerifyScan := by
  have hdec : ComputableInPolyTime (fun p : VdfVerifyPassIn => vdfOutputDecoder.decode p.2.1)
      encVdfVerifyPassIn (encProd encNat (encProd encNat encVdfProof)) :=
    vdfOutputDecoder.computableInPolyTime.comp (by fun_prop)
  have hpar : ComputableInPolyTime
      (fun p : VdfVerifyPassIn =>
        ((p.1.secParam, p.1.modulus), ((vdfOutputDecoder.decode p.2.1).2.2, p.1.answers)))
      encVdfVerifyPassIn
      (encProd (encProd encUnary encNat) (encProd encVdfProof (encList encBits))) := by
    have hn : ComputableInPolyTime (fun p : VdfVerifyPassIn => p.1.secParam) encVdfVerifyPassIn
        encUnary := by fun_prop
    have hN : ComputableInPolyTime (fun p : VdfVerifyPassIn => p.1.modulus) encVdfVerifyPassIn
        encNat := by fun_prop
    have hans : ComputableInPolyTime (fun p : VdfVerifyPassIn => p.1.answers) encVdfVerifyPassIn
        (encList encBits) := by fun_prop
    exact (hn.prod hN).prod (hdec.snd'.snd'.prod hans)
  have hcount : ComputableInPolyTime (fun p : VdfVerifyPassIn => rounds p.1.secParam)
      encVdfVerifyPassIn encUnary := hrounds.comp (by fun_prop)
  have hN : ComputableInPolyTime (fun p : VdfVerifyPassIn => p.1.modulus) encVdfVerifyPassIn
      encNat := by fun_prop
  have hst : ComputableInPolyTime (fun p : VdfVerifyPassIn => p.2.2) encVdfVerifyPassIn
      encVdfForkState := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : VdfVerifyPassIn =>
        (⟨0, absMod p.1.modulus (vdfOutputDecoder.decode p.2.1).1,
          absMod p.1.modulus (vdfOutputDecoder.decode p.2.1).2.1, p.2.2, []⟩ : VdfVerifyScan))
      encVdfVerifyPassIn encVdfVerifyScan :=
    encVdfVerifyScan_mk_polyTime (.const 0) (computableInPolyTime_absMod hN hdec.fst')
      (computableInPolyTime_absMod hN hdec.snd'.fst') hst (.const [])
  obtain ⟨cr, dr, hcr⟩ := hcount.polyBounded.exists_le
  obtain ⟨cd, dd, hcd⟩ :=
    ((ComputableInPolyTime.encoding_length encVdfProof).comp hdec.snd'.snd').polyBounded.exists_le
  obtain ⟨cw, dw, hcw⟩ := (hchal.comp (by fun_prop :
    ComputableInPolyTime (fun p : VdfVerifyPassIn => p.1.secParam)
      encVdfVerifyPassIn encUnary)).polyBounded.exists_le
  obtain ⟨hiter, _⟩ := ComputableInPolyTime.iterateWith_spec
    (par := fun p : VdfVerifyPassIn =>
      ((p.1.secParam, p.1.modulus), ((vdfOutputDecoder.decode p.2.1).2.2, p.1.answers)))
    (count := fun p : VdfVerifyPassIn => rounds p.1.secParam)
    (init := fun p : VdfVerifyPassIn =>
      (⟨0, absMod p.1.modulus (vdfOutputDecoder.decode p.2.1).1,
        absMod p.1.modulus (vdfOutputDecoder.decode p.2.1).2.1, p.2.2, []⟩ : VdfVerifyScan))
    (step := vdfVerifyScanStep challengeBits) (encIn := encVdfVerifyPassIn)
    hpar hcount hinit (vdfVerifyScanStep_param hchal)
    (vdfVerifyInv rounds challengeBits)
    (fun p => by
      have hx0 := absMod_le_half p.1.modulus (vdfOutputDecoder.decode p.2.1).1
      have hy0 := absMod_le_half p.1.modulus (vdfOutputDecoder.decode p.2.1).2.1
      refine ⟨Nat.zero_le _, rfl, by dsimp only; omega, by dsimp only; omega, ?_, by simp⟩
      simp only [Nat.zero_mul, Nat.add_zero, le_rfl])
    (fun _ _ _ hi hinv => vdfVerifyInv_step rounds challengeBits _ hi hinv)
    (size := fun p => (64 + 8192 * cr * (4 + cd + cr + cw)) *
      ((encVdfVerifyPassIn p).length + 1) ^ (dr + max dd (max dr dw) + 1))
    (PolyBounded.of_forall_le _ _ fun _ => le_rfl)
    (fun _ _ _ hi hinv => vdfVerifyScan_size_le hcr hcd hcw hi hinv)
  exact hiter

private abbrev VdfVerifyFinishIn := (ℕ × ℕ) × (ℕ × ℕ) × (VdfProof × VdfVerifyScan)

private abbrev encVdfVerifyFinishIn : VdfVerifyFinishIn ↪ List Bool :=
  encProd (encProd encUnary encNat)
    (encProd (encProd encNat encNat) (encProd encVdfProof encVdfVerifyScan))

private def vdfFinishQueryWord
    (q : VdfVerifyFinishIn × (DishonestWitness × List ℕ)) : List Bool :=
  encVdfChallengeQuery ⟨q.1.1.2, q.2.1.round, q.2.1.curX, q.2.1.curY, q.2.1.midpoint⟩

private theorem computableInPolyTime_vdfFinishQueryWord :
    ComputableInPolyTime vdfFinishQueryWord
      (encProd encVdfVerifyFinishIn (encProd encDishonestWitness (encList encNat)))
      encBits := by
  unfold vdfFinishQueryWord
  exact ComputableInPolyTime.encoding_comp (encVdfChallengeQuery_mk_polyTime
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

private def vdfVerifyFinish (rounds : ℕ → ℕ) (q : VdfVerifyFinishIn) : VdfForkPassOut :=
  let (n, N) := q.1
  let (x, y) := q.2.1
  let (prf, finalScan) := q.2.2
  let k := rounds n
  let challenges := finalScan.revChal.reverse
  if wordVerify k ⟨N, x, y⟩ prf challenges && decide (y ≠ wordEval N k x) then
    let w := findDishonestRound N k x y prf.midpoints challenges
    let query := vdfFinishQueryWord (q, (w, challenges))
    (finalScan.forkSt.table.find? (fun e => e.query == query)).elim
      ⟨0, 0, 0, 0, 0, 0⟩
      fun e => ⟨e.index + 1, w.round, w.curX, w.curY, w.midpoint, challenges.getD w.round 0⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

private def vdfVerifyFinishHit
    (p : (VdfVerifyFinishIn × (DishonestWitness × List ℕ)) × VdfForkEntry) : VdfForkPassOut :=
  ⟨p.2.index + 1, p.1.2.1.round, p.1.2.1.curX, p.1.2.1.curY, p.1.2.1.midpoint,
    p.1.2.2.getD p.1.2.1.round 0⟩

private theorem computableInPolyTime_vdfVerifyFinish_hit :
    ComputableInPolyTime vdfVerifyFinishHit
      (encProd (encProd encVdfVerifyFinishIn (encProd encDishonestWitness (encList encNat)))
        encVdfForkEntry)
      encVdfForkPassOut := by
  let encP := encProd (encProd encVdfVerifyFinishIn (encProd encDishonestWitness (encList encNat)))
    encVdfForkEntry
  have hch : ComputableInPolyTime (fun r => r.1.2.2) encP (encList encNat) := by fun_prop
  have hr : ComputableInPolyTime (fun r => r.1.2.1.round) encP encUnary := by fun_prop
  have hget := ComputableInPolyTime.listGetDWithInput hch hr 0
  have h1 := ComputableInPolyTime.unary_add'
    (by fun_prop : ComputableInPolyTime (fun r => r.2.index) encP encUnary) (.const 1)
  unfold vdfVerifyFinishHit
  exact encVdfForkPassOut_mk_polyTime h1 hr (by fun_prop) (by fun_prop) (by fun_prop) hget

private theorem computableInPolyTime_vdfVerifyFinish {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime (vdfVerifyFinish rounds) encVdfVerifyFinishIn encVdfForkPassOut := by
  have hn : ComputableInPolyTime (fun p : VdfVerifyFinishIn => p.1.1) encVdfVerifyFinishIn
      encUnary := by fun_prop
  have hN : ComputableInPolyTime (fun p : VdfVerifyFinishIn => p.1.2) encVdfVerifyFinishIn
      encNat := by fun_prop
  have hx : ComputableInPolyTime (fun p : VdfVerifyFinishIn => p.2.1.1) encVdfVerifyFinishIn
      encNat := by fun_prop
  have hy : ComputableInPolyTime (fun p : VdfVerifyFinishIn => p.2.1.2) encVdfVerifyFinishIn
      encNat := by fun_prop
  have hprf : ComputableInPolyTime (fun p : VdfVerifyFinishIn => p.2.2.1) encVdfVerifyFinishIn
      encVdfProof := by fun_prop
  have hchals : ComputableInPolyTime (fun p : VdfVerifyFinishIn => p.2.2.2.revChal.reverse)
      encVdfVerifyFinishIn (encList encNat) := by fun_prop
  have hclaim := encVdfClaim_mk_polyTime hN hx hy
  have hver := computableInPolyTime_wordVerify.comp
    (((hrounds.comp hn).prod hclaim).prod (hprf.prod hchals))
  have heq := ComputableInPolyTime.decide_eq' hy
    ((computableInPolyTime_wordEval hrounds hbudget).comp (hn.prod (hN.prod hx)))
  have hneq : ComputableInPolyTime
      (fun p : VdfVerifyFinishIn => decide (p.2.1.2 ≠ wordEval p.1.2 (rounds p.1.1) p.2.1.1))
      encVdfVerifyFinishIn encBool := by
    simpa only [decide_not, Function.comp_def] using ComputableInPolyTime.bool_not.comp heq
  have hacc := ComputableInPolyTime.bool_and' hver hneq
  have hw := (computableInPolyTime_findDishonestRound hrounds hbudget).comp
    ((hn.prod hN).prod ((hx.prod hy).prod ((by fun_prop :
      ComputableInPolyTime (fun p : VdfVerifyFinishIn => p.2.2.1.midpoints)
        encVdfVerifyFinishIn (encList encNat)).prod hchals)))
  have htab : ComputableInPolyTime
      (fun q : VdfVerifyFinishIn × (DishonestWitness × List ℕ) => q.1.2.2.2.forkSt.table)
      (encProd encVdfVerifyFinishIn (encProd encDishonestWitness (encList encNat)))
      (encList encVdfForkEntry) := by fun_prop
  have htest : ComputableInPolyTime
      (fun r : (VdfVerifyFinishIn × (DishonestWitness × List ℕ)) × VdfForkEntry =>
        r.2.query == vdfFinishQueryWord r.1)
      (encProd (encProd encVdfVerifyFinishIn (encProd encDishonestWitness (encList encNat)))
        encVdfForkEntry)
      encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun r : (VdfVerifyFinishIn × (DishonestWitness × List ℕ)) × VdfForkEntry => r.2.query)
      (encProd (encProd encVdfVerifyFinishIn (encProd encDishonestWitness (encList encNat)))
        encVdfForkEntry) encBits).beq
      (computableInPolyTime_vdfFinishQueryWord.comp (by fun_prop))
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun q (e : VdfForkEntry) => e.query == vdfFinishQueryWord q) htab htest
  have hopt := (ComputableInPolyTime.optionElimWithInput hfind
    (ComputableInPolyTime.const (⟨0, 0, 0, 0, 0, 0⟩ : VdfForkPassOut))
    (body := fun q e => vdfVerifyFinishHit (q, e)) computableInPolyTime_vdfVerifyFinish_hit).comp
    ((by fun_prop : ComputableInPolyTime (fun p : VdfVerifyFinishIn => p)
      encVdfVerifyFinishIn encVdfVerifyFinishIn).prod (hw.prod hchals))
  change ComputableInPolyTime (fun p => vdfVerifyFinish rounds p)
    encVdfVerifyFinishIn encVdfForkPassOut
  simpa only [vdfVerifyFinish, vdfVerifyFinishHit, Function.comp_def] using
    ComputableInPolyTime.ite hacc hopt (.const (⟨0, 0, 0, 0, 0, 0⟩ : VdfForkPassOut))

/-- Replay Phase 2 verifier + dishonest-round extraction deterministically on `VdfForkState`. -/
def vdfVerifyPass (rounds challengeBits : ℕ → ℕ)
    (p : VdfForkPassInput × (List Bool × VdfForkState)) : VdfForkPassOut :=
  match p with
  | (inp, (outBits, forkSt)) =>
    let (x, (y, prf)) := vdfOutputDecoder.decode outBits
    let finalScan := Nat.iterate
      (vdfVerifyScanStep challengeBits ((inp.secParam, inp.modulus), (prf, inp.answers)))
      (rounds inp.secParam)
      ⟨0, absMod inp.modulus x, absMod inp.modulus y, forkSt, []⟩
    vdfVerifyFinish rounds ((inp.secParam, inp.modulus), (x, y), (prf, finalScan))

private theorem computableInPolyTime_vdfVerifyPass {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    ComputableInPolyTime (vdfVerifyPass rounds challengeBits)
      encVdfVerifyPassIn encVdfForkPassOut := by
  have hn : ComputableInPolyTime (fun p : VdfVerifyPassIn => p.1.secParam) encVdfVerifyPassIn
      encUnary := by fun_prop
  have hN : ComputableInPolyTime (fun p : VdfVerifyPassIn => p.1.modulus) encVdfVerifyPassIn
      encNat := by fun_prop
  have hdec := vdfOutputDecoder.computableInPolyTime.comp (by fun_prop :
    ComputableInPolyTime (fun p : VdfVerifyPassIn => p.2.1) encVdfVerifyPassIn encBits)
  have hfinal := computableInPolyTime_vdfVerifyFinalScan hrounds hchal
  exact (computableInPolyTime_vdfVerifyFinish hrounds hbudget).comp
    ((hn.prod hN).prod ((hdec.fst'.prod hdec.snd'.fst').prod (hdec.snd'.snd'.prod hfinal)))

/-- One full native pass of the Pietrzak Fiat–Shamir forking reduction. -/
noncomputable def pietrzakFSNativePass {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (inp : VdfForkPassInput) : ProbComp VdfForkPassOut := do
  let res ← vdfRunReplay machine inp
  return vdfVerifyPass rounds challengeBits (inp, res)

/-- Uniform strict PPT certificate for `pietrzakFSNativePass`. -/
theorem isPPTOn_pietrzakFSNativePass {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    IsPPTOn encVdfForkPassInput encVdfForkPassOut
      (pietrzakFSNativePass machine rounds challengeBits) :=
  (isPPTOn_vdfRunReplay machine).bind_with
    (computableInPolyTime_vdfVerifyPass hrounds hbudget hchal).isPPTOn

/-- Extract a candidate `SignedLowOrderHard` witness `(u, e)` from two native forking passes. -/
@[expose] def vdfForkExtract (n N : ℕ) (rounds : ℕ → ℕ) (first second : VdfForkPassOut) : ℕ × ℕ :=
  if first.tag != 0 && first.tag == second.tag && first.challenge != second.challenge then
    let t := rounds n - (first.round + 1)
    let u := signedMul N first.midpoint (signedInv N (wordIterSquare N first.curX (2 ^ t)))
    let e := if first.challenge < second.challenge
      then second.challenge - first.challenge
      else first.challenge - second.challenge
    (u, e)
  else (0, 0)

private theorem computableInPolyTime_vdfForkExtract {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) =>
        vdfForkExtract p.1.1 p.1.2 rounds p.2.1 p.2.2)
      (encProd (encProd encUnary encNat) (encProd encVdfForkPassOut encVdfForkPassOut))
      (encProd encNat encNat) := by
  let encIn := encProd (encProd encUnary encNat) (encProd encVdfForkPassOut encVdfForkPassOut)
  obtain ⟨c, d, hle⟩ := hbudget.exists_le
  have hexp_b : PolyBounded
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) => (encIn p).length)
      (fun p => 2 ^ (rounds p.1.1 - (p.2.1.round + 1))) := by
    refine PolyBounded.of_forall_le c d fun p => ?_
    refine (Nat.pow_le_pow_right (by decide) (by omega)).trans
      ((hle p.1.1).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))
    have hp1 := length_le_encProd_left encUnary encNat p.1
    have hp2 := length_le_encProd_left (encProd encUnary encNat)
      (encProd encVdfForkPassOut encVdfForkPassOut) p
    simp only [encUnary_apply, List.length_replicate, id_eq, encIn] at hp1 ⊢
    omega
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) => p.1.1)
      encIn encUnary := by fun_prop
  have hN : ComputableInPolyTime (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) => p.1.2)
      encIn encNat := by fun_prop
  have hrnd : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) => p.2.1.round) encIn encUnary := by
    fun_prop
  have hx : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) => p.2.1.curX) encIn encNat := by
    fun_prop
  have hμ : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) => p.2.1.midpoint) encIn encNat := by
    fun_prop
  have hc1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) => p.2.1.challenge) encIn encNat := by
    fun_prop
  have hc2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) => p.2.2.challenge) encIn encNat := by
    fun_prop
  have ht := ComputableInPolyTime.unary_sub' (hrounds.comp hn)
    (ComputableInPolyTime.unary_add' hrnd (.const 1))
  have hexp := computableInPolyTime_two_pow_unary ht hexp_b
  have hsq := computableInPolyTime_wordIterSquare.comp ((hN.prod hx).prod hexp)
  have hu := computableInPolyTime_signedMul hN hμ (computableInPolyTime_signedInv hN hsq)
  have he : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) =>
        if p.2.1.challenge < p.2.2.challenge then p.2.2.challenge - p.2.1.challenge
        else p.2.1.challenge - p.2.2.challenge) encIn encNat := by
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite
      (ComputableInPolyTime.binary_lt' hc1 hc2)
      (ComputableInPolyTime.binary_sub' hc2 hc1) (ComputableInPolyTime.binary_sub' hc1 hc2)
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) =>
        p.2.1.tag != 0 && p.2.1.tag == p.2.2.tag && p.2.1.challenge != p.2.2.challenge)
      encIn encBool := by fun_prop
  simpa only [vdfForkExtract, Function.comp_apply] using
    ComputableInPolyTime.ite hcond (hu.prod he) (.const (0, 0))

private theorem computableInPolyTime_unary_pow_const {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ∀ d : ℕ, ComputableInPolyTime (fun x => (f x) ^ d) encIn encUnary
  | 0 => by simpa only [pow_zero] using ComputableInPolyTime.const 1
  | d + 1 => by
    simpa only [pow_succ] using
      ComputableInPolyTime.unary_mul' (computableInPolyTime_unary_pow_const hf d) hf

/-- Native strict-PPT two-pass forking reduction from `PietrzakFSSoundness` to
`SignedLowOrderHard`. -/
noncomputable def pietrzakFSForkingAdversary {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) (rounds challengeBits : ℕ → ℕ) : SignedLowOrderAdversary := fun n N => do
  let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
  let q := B + rounds n + 1
  let tape ← BitString.sampleList B
  let answers ← OracleComp.replicate q (BitString.sampleList (challengeBits n))
  let answers' ← OracleComp.replicate q (BitString.sampleList (challengeBits n))
  let first ← pietrzakFSNativePass machine rounds challengeBits ⟨n, N, tape, answers⟩
  let spliced := answers.take (first.tag - 1) ++ answers'.drop (first.tag - 1)
  let second ← pietrzakFSNativePass machine rounds challengeBits ⟨n, N, tape, spliced⟩
  return vdfForkExtract n N rounds first second

private theorem computableInPolyTime_vdfTapeBudget (c d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => c * ((encProd encUnary encNat p).length + 1) ^ d)
      (encProd encUnary encNat) encUnary :=
  ComputableInPolyTime.unary_mul' (.const c) (computableInPolyTime_unary_pow_const
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.encoding_length (encProd encUnary encNat)) (.const 1)) d)

private theorem isPPTOn_vdfForkAnswers (c d : ℕ) {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    IsPPTOn (encProd encUnary encNat) (encList encBits) (fun p =>
      OracleComp.replicate (c * ((encProd encUnary encNat p).length + 1) ^ d + rounds p.1 + 1)
        (BitString.sampleList (challengeBits p.1))) := by
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encProd encUnary encNat) encUnary := by
    fun_prop
  have hq := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (computableInPolyTime_vdfTapeBudget c d) (hrounds.comp hn))
    (.const 1)
  exact (hchal.comp hn).sampleList.replicate hq

/-- Uniform strict PPT certificate for `pietrzakFSForkingAdversary`. -/
theorem isPPT_pietrzakFSForkingAdversary {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    (pietrzakFSForkingAdversary machine c d rounds challengeBits).IsPPT := by
  let enc0 := encProd encUnary encNat
  let enc1 := encProd enc0 encBits
  let enc2 := encProd enc1 (encList encBits)
  let enc3 := encProd enc2 (encList encBits)
  let enc4 := encProd enc3 encVdfForkPassOut
  have hans := isPPTOn_vdfForkAnswers c d hrounds hchal
  have hpass := isPPTOn_pietrzakFSNativePass machine hrounds hbudget hchal
  refine (computableInPolyTime_vdfTapeBudget c d).sampleList.bind_with ?_
  refine (hans.preprocess (by fun_prop : ComputableInPolyTime (fun s : (ℕ × ℕ) × List Bool =>
    s.1) enc1 enc0)).bind_with ?_
  refine (hans.preprocess (by fun_prop : ComputableInPolyTime
    (fun s : ((ℕ × ℕ) × List Bool) × List (List Bool) => s.1.1) enc2 enc0)).bind_with ?_
  refine (hpass.preprocess (encVdfForkPassInput_mk_polyTime
    (by fun_prop : ComputableInPolyTime (fun s : _ => s.1.1.1.1) enc3 encUnary)
    (by fun_prop : ComputableInPolyTime (fun s : _ => s.1.1.1.2) enc3 encNat)
    (by fun_prop : ComputableInPolyTime (fun s : _ => s.1.1.2) enc3 encBits)
    (by fun_prop : ComputableInPolyTime (fun s : _ => s.1.2) enc3
      (encList encBits)))).bind_with ?_
  have hspliced : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × List Bool) × List (List Bool)) × List (List Bool)) ×
          VdfForkPassOut =>
        s.1.1.2.take (s.2.tag - 1) ++ s.1.2.drop (s.2.tag - 1)) enc4 (encList encBits) := by
    have ht1 : ComputableInPolyTime (fun s : _ => s.1.1.2) enc4 (encList encBits) := by fun_prop
    have hd1 : ComputableInPolyTime (fun s : _ => s.1.2) enc4 (encList encBits) := by fun_prop
    have hsub := ComputableInPolyTime.unary_sub'
      (by fun_prop : ComputableInPolyTime (fun s : _ => s.2.tag) enc4 encUnary) (.const 1)
    exact (ComputableInPolyTime.listAppend encBits).comp
      ((ComputableInPolyTime.listTakeWithInput ht1 hsub).prod
        (ComputableInPolyTime.listDropWithInput hd1 hsub))
  refine (hpass.preprocess (encVdfForkPassInput_mk_polyTime
    (by fun_prop : ComputableInPolyTime (fun s : _ => s.1.1.1.1.1) enc4 encUnary)
    (by fun_prop : ComputableInPolyTime (fun s : _ => s.1.1.1.1.2) enc4 encNat)
    (by fun_prop : ComputableInPolyTime (fun s : _ => s.1.1.1.2) enc4 encBits)
    hspliced)).bind_with ?_
  have harg : ComputableInPolyTime
      (fun s : (((((ℕ × ℕ) × List Bool) × List (List Bool)) × List (List Bool)) ×
          VdfForkPassOut) × VdfForkPassOut =>
        ((s.1.1.1.1.1.1, s.1.1.1.1.1.2), (s.1.2, s.2)))
      (encProd enc4 encVdfForkPassOut)
      (encProd (encProd encUnary encNat) (encProd encVdfForkPassOut encVdfForkPassOut)) := by
    dsimp only [enc4, enc3, enc2, enc1, enc0]
    fun_prop
  exact ((computableInPolyTime_vdfForkExtract hrounds hbudget).comp harg).isPPTOn

/-! ### Typed random-oracle bridge and Fiat–Shamir soundness step -/

private abbrev WordQuerySpec : OracleSpec (List Bool) := fun _ : List Bool => List Bool

private abbrev liftWordQuery {α : Type} (p : OracleComp WordQuerySpec α) : WordOracleComp Unit α :=
  OracleComp.interpret
    (fun word => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), word)) p

private def vdfReplayPure {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (tape input : List Bool) : OracleComp WordQuerySpec (List Bool) :=
  Turing.MultiTapePTM.runCoins machine (fun _ word => OracleComp.query word) tape input

private theorem isQueryBounded_runConfigFromCoins {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (q : Unit → List Bool → OracleComp spec (List Bool))
    (hq : ∀ w, (q () w).IsQueryBounded 1) (coins : List Bool) {input : List Bool}
    (cfg : Turing.MultiTapeMachine.Config kTM Bool Control Unit input) :
    (Turing.MultiTapePTM.runConfigFromCoins machine q coins cfg).IsQueryBounded coins.length := by
  induction coins generalizing cfg with
  | nil => exact .pure cfg 0
  | cons bit cs ih =>
    rw [Turing.MultiTapePTM.runConfigFromCoins_cons, List.length_cons, Nat.add_comm]
    refine OracleComp.IsCostBounded.bind ?_ fun cfg' => ih cfg'
    cases hs : cfg.tapes.state with
    | none =>
      simp only [Turing.MultiTapePTM.runConfigFrom, Turing.MultiTapeMachine.runConfigFrom, hs]
      exact .pure cfg 1
    | some state =>
      simp only [Turing.MultiTapePTM.runConfigFrom, Turing.MultiTapeMachine.runConfigFrom,
        hs, map_pure, pure_bind]
      cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step a s m => exact .pure _ 1
      | query op next => exact (hq _).bind (n := 1) (m := 0) fun _ => .pure _ 0

private theorem isQueryBounded_vdfReplayPure {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit) (tape input : List Bool) :
    (vdfReplayPure machine tape input).IsQueryBounded tape.length := by
  rw [vdfReplayPure, Turing.MultiTapePTM.runCoins, Turing.MultiTapePTM.runFromCoins]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_runConfigFromCoins machine _ (fun _ => .query _) tape _)

private theorem liftWordQuery_runConfigFromCoins {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (coins : List Bool) {input : List Bool}
    (cfg : Turing.MultiTapeMachine.Config kTM Bool Control Unit input) :
    liftWordQuery (Turing.MultiTapePTM.runConfigFromCoins machine
        (fun _ word => OracleComp.query word) coins cfg) =
      Turing.MultiTapePTM.runConfigFromCoins machine
        (fun op word => ProbOracleComp.query (op, word)) coins cfg := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit cs ih =>
    rw [Turing.MultiTapePTM.runConfigFromCoins_cons, Turing.MultiTapePTM.runConfigFromCoins_cons]
    dsimp only [liftWordQuery]
    rw [OracleComp.interpret_bind]
    cases hs : cfg.tapes.state with
    | none =>
      simp [Turing.MultiTapePTM.runConfigFrom, Turing.MultiTapeMachine.runConfigFrom, hs]
    | some state =>
      simp only [Turing.MultiTapePTM.runConfigFrom, Turing.MultiTapeMachine.runConfigFrom,
        hs, map_pure, pure_bind]
      cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step a s m => exact ih _
      | query op next =>
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query]
        congr 1 with ans
        exact ih _

private theorem liftWordQuery_vdfReplayPure {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit) (tape input : List Bool) :
    liftWordQuery (vdfReplayPure machine tape input) =
      Turing.MultiTapePTM.runCoins machine (fun op word => ProbOracleComp.query (op, word))
        tape input := by
  simp only [vdfReplayPure, Turing.MultiTapePTM.runCoins, Turing.MultiTapePTM.runFromCoins,
    OracleComp.interpret_map, liftWordQuery_runConfigFromCoins]

private def wordFSVerifyStepPure (w N : ℕ) (proof : VdfProof) :
    ℕ × (ℕ × ℕ) → OracleComp WordQuerySpec (ℕ × (ℕ × ℕ))
  | (j, state) => do
    let μ := proof.midpoints.getD j 0
    let reply ← OracleComp.query (encVdfChallengeQuery ⟨N, j, state.1, state.2, μ⟩)
    let r := ofBits (reply.take w)
    return (j + 1, wordFold N state μ r)

private theorem liftWordQuery_wordFSVerifyStepPure (w N : ℕ) (proof : VdfProof) (k : ℕ)
    (st : ℕ × (ℕ × ℕ)) :
    liftWordQuery (OracleComp.iterate k (wordFSVerifyStepPure w N proof) st) =
      OracleComp.iterate k (wordFSVerifyStep w N proof) st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    dsimp only [liftWordQuery] at ih ⊢
    simp only [OracleComp.iterate, OracleComp.interpret_bind]
    rw [show (OracleComp.interpret (fun word => ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), word))
        (OracleComp.iterate k (wordFSVerifyStepPure w N proof) st)) =
      OracleComp.iterate k (wordFSVerifyStep w N proof) st from ih st]
    rfl

private structure VdfTypedEntry (w : ℕ) where
  query : List Bool
  answer : BitString w
  index : ℕ

private structure VdfTypedState (w : ℕ) where
  table : List (VdfTypedEntry w)
  count : ℕ

private def vdfForkStateOfTyped {w : ℕ} (st : VdfTypedState w) : VdfForkState :=
  ⟨st.table.map fun e => ⟨e.query, List.ofFn e.answer, e.index⟩, st.count⟩

private def vdfCacheOfTyped {w : ℕ} (st : VdfTypedState w) : List (List Bool × BitString w) :=
  st.table.map fun e => (e.query, e.answer)

private def vdfTypedStep (w : ℕ) (q : List Bool) :
    StateT (VdfTypedState w) (OracleComp (fun _ : List Bool => BitString w)) (List Bool) :=
  fun st =>
    match st.table.find? (fun e => e.query == q) with
    | some e => pure (List.ofFn e.answer, st)
    | none => (fun d => (List.ofFn d, ⟨⟨q, d, st.count⟩ :: st.table, st.count + 1⟩)) <$>
        OracleComp.query (spec := fun _ : List Bool => BitString w) q

private theorem find?_vdfForkStateOfTyped {w : ℕ} (st : VdfTypedState w) (q : List Bool) :
    (vdfForkStateOfTyped st).table.find? (fun e => e.query == q) =
      (st.table.find? (fun e => e.query == q)).map
        fun e => ⟨e.query, List.ofFn e.answer, e.index⟩ := by
  rcases st with ⟨tab, cnt⟩
  induction tab with
  | nil => rfl
  | cons hd tl ih =>
    simp only [vdfForkStateOfTyped, List.map_cons, List.find?_cons]
    cases hd.query == q
    · exact ih
    · rfl

private theorem lookup_vdfCacheOfTyped {w : ℕ} (st : VdfTypedState w) (q : List Bool) :
    @List.lookup (List Bool) (BitString w) instBEqOfDecidableEq q (vdfCacheOfTyped st) =
      (st.table.find? (fun e => e.query == q)).map VdfTypedEntry.answer := by
  rcases st with ⟨tab, cnt⟩
  induction tab with
  | nil => rfl
  | cons hd tl ih =>
    simp only [vdfCacheOfTyped, List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases h : hd.query = q
    · subst h; simp
    · simp only [beq_false_of_ne h]
      have hbeq : @BEq.beq _ instBEqOfDecidableEq q hd.query = false := by
        simpa [beq_iff_eq] using Ne.symm h
      simpa [hbeq, vdfCacheOfTyped] using ih

private theorem run_interpret_countingUniform_vdfTyped {α : Type} {w : ℕ}
    (p : OracleComp WordQuerySpec α) (st : VdfTypedState w) (cnt : ℕ) :
    ((OracleComp.interpret OracleComp.countingUniform
        ((OracleComp.interpret (vdfTypedStep w) p).run st)).run cnt).map
        (fun ((a, st'), _) => (a, vdfCacheOfTyped st')) =
      ProbOracleComp.runWith (wordHashHandler w) (liftWordQuery p) (vdfCacheOfTyped st) := by
  induction p using OracleComp.induction generalizing st cnt with
  | pure a =>
    simp [liftWordQuery, OracleComp.interpret_pure, StateT.run_pure, ProbOracleComp.runWith_pure,
      PMF.monad_pure_eq_pure, PMF.pure_map]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind, liftWordQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.monad_bind_eq_bind, PMF.map_bind]
    cases hfind : st.table.find? (fun e => e.query == q) with
    | some e =>
      have hl : @List.lookup _ _ instBEqOfDecidableEq q (vdfCacheOfTyped st) = some e.answer := by
        rw [lookup_vdfCacheOfTyped, hfind]; rfl
      have hL : ((vdfTypedStep w q).run st) = pure (List.ofFn e.answer, st) := by
        change vdfTypedStep w q st = _
        simp [vdfTypedStep, hfind]
      have hR : wordHashHandler w ((), q) (vdfCacheOfTyped st) =
          PMF.pure (List.ofFn e.answer, vdfCacheOfTyped st) := by
        change ((Protocols.ROMSignature.oracle (BitString w) q).run (vdfCacheOfTyped st)).map
            (Prod.map List.ofFn id) = _
        rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_some hl, PMF.pure_map]; rfl
      rw [hL, OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
        hR, PMF.pure_bind]
      exact ih (List.ofFn e.answer) st cnt
    | none =>
      have hl : @List.lookup _ _ instBEqOfDecidableEq q (vdfCacheOfTyped st) = none := by
        rw [lookup_vdfCacheOfTyped, hfind]; rfl
      have hL : ((OracleComp.interpret OracleComp.countingUniform ((vdfTypedStep w q).run st)).run
          cnt) = (PMF.uniformOfFintype (BitString w)).map fun d =>
            ((List.ofFn d, ⟨⟨q, d, st.count⟩ :: st.table, st.count + 1⟩), cnt + 1) := by
        change ((OracleComp.interpret OracleComp.countingUniform (vdfTypedStep w q st)).run cnt) = _
        simp only [vdfTypedStep, hfind, OracleComp.interpret_map, OracleComp.interpret_query,
          StateT.run_map, PMF.monad_map_eq_map]
        rw [show ((OracleComp.countingUniform q).run cnt) =
            (PMF.uniformOfFintype (BitString w)).map (·, cnt + 1) from rfl, PMF.map_comp]
        rfl
      have hR : wordHashHandler w ((), q) (vdfCacheOfTyped st) =
          (PMF.uniformOfFintype (BitString w)).map fun d =>
            (List.ofFn d, (q, d) :: vdfCacheOfTyped st) := by
        change ((Protocols.ROMSignature.oracle (BitString w) q).run (vdfCacheOfTyped st)).map
            (Prod.map List.ofFn id) = _
        rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_none hl, PMF.map_bind]
        simp only [PMF.pure_map, Prod.map_apply, id_eq]
        rfl
      rw [hL, hR, PMF.bind_map, PMF.bind_map]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString w))) (funext fun d => ?_)
      exact ih (List.ofFn d) ⟨⟨q, d, st.count⟩ :: st.table, st.count + 1⟩ (cnt + 1)

private theorem isQueryBounded_vdfTypedStep (w : ℕ) (q : List Bool) (st : VdfTypedState w) :
    ((vdfTypedStep w q).run st).IsQueryBounded 1 := by
  change ((vdfTypedStep w q st).IsQueryBounded 1)
  dsimp only [vdfTypedStep]
  cases st.table.find? (fun e => e.query == q) with
  | some e => exact .pure _ 1
  | none =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := fun _ : List Bool => BitString w) q)

private def vdfVerifyTypedAccStep (w N : ℕ) (prf : VdfProof) (sc : ℕ × ℕ × ℕ × List ℕ) :
    StateT (VdfTypedState w) (OracleComp (fun _ : List Bool => BitString w))
      (ℕ × ℕ × ℕ × List ℕ) := do
  let μ := prf.midpoints.getD sc.1 0
  let reply ← vdfTypedStep w (encVdfChallengeQuery ⟨N, sc.1, sc.2.1, sc.2.2.1, μ⟩)
  let r := ofBits (reply.take w)
  let next := wordFold N (sc.2.1, sc.2.2.1) μ r
  return (sc.1 + 1, next.1, next.2, r :: sc.2.2.2)

private def vdfVerifyTypedLoop (w k N : ℕ) (prf : VdfProof) (init : ℕ × ℕ × ℕ × List ℕ) :
    StateT (VdfTypedState w) (OracleComp (fun _ : List Bool => BitString w))
      (ℕ × ℕ × ℕ × List ℕ) :=
  match k with
  | 0 => pure init
  | k + 1 => do
    let sc ← vdfVerifyTypedLoop w k N prf init
    vdfVerifyTypedAccStep w N prf sc

private theorem isQueryBounded_vdfVerifyTypedLoop (w k N : ℕ) (prf : VdfProof)
    (init : ℕ × ℕ × ℕ × List ℕ) (st : VdfTypedState w) :
    ((vdfVerifyTypedLoop w k N prf init).run st).IsQueryBounded k := by
  induction k generalizing st with
  | zero => exact .pure _ 0
  | succ k ih =>
    simp only [vdfVerifyTypedLoop, StateT.run_bind]
    refine OracleComp.IsCostBounded.bind (ih st) fun ⟨sc, st'⟩ => ?_
    simp only [vdfVerifyTypedAccStep, StateT.run_bind, StateT.run_pure]
    exact (isQueryBounded_vdfTypedStep w _ st').bind fun _ => .pure _ 0

private def vdfTypedProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    OracleComp (fun _ : List Bool => BitString (challengeBits n)) (Option ℕ × VdfForkPassOut) := do
  let (outBits, st₁) ← (OracleComp.interpret (vdfTypedStep (challengeBits n))
    (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))).run ⟨[], 0⟩
  let dec := vdfOutputDecoder.decode outBits
  let (sc, st₂) ← (vdfVerifyTypedLoop (challengeBits n) (rounds n) N dec.2.2
    (0, absMod N dec.1, absMod N dec.2.1, [])).run st₁
  let out := vdfVerifyFinish rounds
    ((n, N), (dec.1, dec.2.1), (dec.2.2, ⟨sc.1, sc.2.1, sc.2.2.1, vdfForkStateOfTyped st₂,
      sc.2.2.2⟩))
  return (if out.tag = 0 then none else some (out.tag - 1), out)

private theorem isQueryBounded_vdfTypedProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    (vdfTypedProgram machine rounds challengeBits n N tape).IsQueryBounded
      (tape.length + rounds n + 1) := by
  refine OracleComp.IsCostBounded.mono ?_ (Nat.le_succ _)
  refine OracleComp.IsCostBounded.bind
    (OracleComp.IsCostBounded.run_interpret (fun q s => isQueryBounded_vdfTypedStep _ q s)
      (isQueryBounded_vdfReplayPure machine tape _) _) fun ⟨_, st₁⟩ => ?_
  refine OracleComp.IsCostBounded.bind (isQueryBounded_vdfVerifyTypedLoop _ (rounds n) N _ _ st₁)
    fun _ => .pure _ 0

private def vdfCoreProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    OracleComp (fun _ : List Bool => BitString (challengeBits n))
      (List Bool × (ℕ × ℕ × ℕ × List ℕ) × VdfTypedState (challengeBits n)) := do
  let (outBits, st₁) ← (OracleComp.interpret (vdfTypedStep (challengeBits n))
    (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))).run ⟨[], 0⟩
  let dec := vdfOutputDecoder.decode outBits
  let (sc, st₂) ← (vdfVerifyTypedLoop (challengeBits n) (rounds n) N dec.2.2
    (0, absMod N dec.1, absMod N dec.2.1, [])).run st₁
  return (outBits, sc, st₂)

private theorem isQueryBounded_vdfCoreProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    (vdfCoreProgram machine rounds challengeBits n N tape).IsQueryBounded
      (tape.length + rounds n) := by
  refine OracleComp.IsCostBounded.bind
    (OracleComp.IsCostBounded.run_interpret (fun q s => isQueryBounded_vdfTypedStep _ q s)
      (isQueryBounded_vdfReplayPure machine tape _) _) fun ⟨_, st₁⟩ =>
    OracleComp.IsCostBounded.bind (isQueryBounded_vdfVerifyTypedLoop _ (rounds n) N _ _ st₁)
      fun _ => .pure _ 0

private def vdfTypedFinishPair {w : ℕ} (rounds : ℕ → ℕ) (n N : ℕ)
    (p : List Bool × (ℕ × ℕ × ℕ × List ℕ) × VdfTypedState w) : Option ℕ × VdfForkPassOut :=
  let dec := vdfOutputDecoder.decode p.1
  let out := vdfVerifyFinish rounds ((n, N), (dec.1, dec.2.1),
    (dec.2.2, ⟨p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, vdfForkStateOfTyped p.2.2, p.2.1.2.2.2⟩))
  (if out.tag = 0 then none else some (out.tag - 1), out)

private theorem vdfTypedProgram_eq_map_vdfCoreProgram {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) :
    vdfTypedProgram machine rounds challengeBits n N tape =
      (vdfTypedFinishPair rounds n N) <$> vdfCoreProgram machine rounds challengeBits n N tape := by
  simp only [vdfTypedProgram, vdfCoreProgram, vdfTypedFinishPair, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_def]

private theorem map_dropChal_vdfVerifyTypedAccStep (w N : ℕ) (prf : VdfProof)
    (sc : ℕ × ℕ × ℕ × List ℕ) (st : VdfTypedState w) :
    ((vdfVerifyTypedAccStep w N prf sc).run st).map
        (fun (sc', st') => ((sc'.1, sc'.2.1, sc'.2.2.1), st')) =
      (OracleComp.interpret (vdfTypedStep w)
        (wordFSVerifyStepPure w N prf (sc.1, sc.2.1, sc.2.2.1))).run st := by
  change (fun (sc', st') => ((sc'.1, sc'.2.1, sc'.2.2.1), st')) <$>
      ((vdfVerifyTypedAccStep w N prf sc).run st) = _
  simp only [vdfVerifyTypedAccStep, wordFSVerifyStepPure, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem map_dropChal_vdfVerifyTypedLoop (w k N : ℕ) (prf : VdfProof)
    (init : ℕ × ℕ × ℕ × List ℕ) (st : VdfTypedState w) :
    ((vdfVerifyTypedLoop w k N prf init).run st).map
        (fun (sc, st') => ((sc.1, sc.2.1, sc.2.2.1), st')) =
      (OracleComp.interpret (vdfTypedStep w)
        (OracleComp.iterate k (wordFSVerifyStepPure w N prf)
          (init.1, init.2.1, init.2.2.1))).run st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    change (fun (sc, st') => ((sc.1, sc.2.1, sc.2.2.1), st')) <$>
        ((vdfVerifyTypedLoop w (k + 1) N prf init).run st) = _
    simp only [vdfVerifyTypedLoop, OracleComp.iterate, OracleComp.interpret_bind, StateT.run_bind]
    have hih := ih st
    change (fun (sc, st') => ((sc.1, sc.2.1, sc.2.2.1), st')) <$>
        ((vdfVerifyTypedLoop w k N prf init).run st) = _ at hih
    rw [← hih]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    congr 1
    funext ⟨sc, st'⟩
    simp only [Function.comp_apply, pure_bind]
    have hstep := map_dropChal_vdfVerifyTypedAccStep w N prf sc st'
    change (fun (sc', st') => ((sc'.1, sc'.2.1, sc'.2.2.1), st')) <$>
        ((vdfVerifyTypedAccStep w N prf sc).run st') = _ at hstep
    simpa only [map_eq_bind_pure_comp] using hstep

private theorem vdfVerifyTypedLoop_countingUniform_eq (w k N : ℕ) (prf : VdfProof)
    (init : ℕ × ℕ × ℕ × List ℕ) (st : VdfTypedState w) (cnt : ℕ) :
    ((OracleComp.interpret OracleComp.countingUniform
        ((vdfVerifyTypedLoop w k N prf init).run st)).run cnt).map
        (fun ((sc, st'), _) => ((sc.1, sc.2.1, sc.2.2.1), vdfCacheOfTyped st')) =
      ProbOracleComp.runWith (wordHashHandler w)
        (OracleComp.iterate k (wordFSVerifyStep w N prf) (init.1, init.2.1, init.2.2.1))
        (vdfCacheOfTyped st) := by
  let drop : (ℕ × ℕ × ℕ × List ℕ) × VdfTypedState w → (ℕ × ℕ × ℕ) × VdfTypedState w :=
    fun (sc, st') => ((sc.1, sc.2.1, sc.2.2.1), st')
  have hmap : ((OracleComp.interpret OracleComp.countingUniform
        ((vdfVerifyTypedLoop w k N prf init).run st)).run cnt).map
        (fun ((sc, st'), _) => ((sc.1, sc.2.1, sc.2.2.1), vdfCacheOfTyped st')) =
      ((OracleComp.interpret OracleComp.countingUniform
          (drop <$> ((vdfVerifyTypedLoop w k N prf init).run st))).run cnt).map
        (fun ((sc, st'), _) => (sc, vdfCacheOfTyped st')) := by
    rw [OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.map_comp]
    rfl
  rw [hmap, show drop <$> ((vdfVerifyTypedLoop w k N prf init).run st) =
    ((vdfVerifyTypedLoop w k N prf init).run st).map drop from rfl,
    map_dropChal_vdfVerifyTypedLoop, run_interpret_countingUniform_vdfTyped,
    ← liftWordQuery_wordFSVerifyStepPure w N prf k (init.1, init.2.1, init.2.2.1)]

private def VdfTypedAnswersInv {w : ℕ} (answers : List (BitString w)) (st : VdfTypedState w)
    (queries : List (List Bool)) : Prop :=
  st.count = queries.length ∧
    ∀ e ∈ st.table, e.index < queries.length ∧
      queries[e.index]? = some e.query ∧
      answers.getD e.index default = e.answer ∧
      st.table.find? (fun e' => e'.query == e.query) = some e

private theorem vdfTypedStep_preserve_find {w : ℕ} {q q0 : List Bool} {e : VdfTypedEntry w}
    (st : VdfTypedState w) (d : BitString w)
    (hnone : st.table.find? (fun e' => e'.query == q) = none)
    (hfind : st.table.find? (fun e' => e'.query == q0) = some e) :
    ((⟨q, d, st.count⟩ :: st.table).find? (fun e' => e'.query == q0)) = some e := by
  have hne : (q == q0) = false := by
    cases h : (q == q0) with
    | false => rfl
    | true =>
      have hqq0 : q = q0 := eq_of_beq h
      subst hqq0
      rw [hnone] at hfind
      cases hfind
  simp only [List.find?_cons, hne]
  exact hfind

private theorem vdfTypedAnswersInv_cons {w : ℕ} (answers : List (BitString w))
    (st : VdfTypedState w) (queries : List (List Bool)) (q : List Bool) (d : BitString w)
    (hinv : VdfTypedAnswersInv answers st queries)
    (hnone : st.table.find? (fun e' => e'.query == q) = none)
    (hd : d = (answers.drop queries.length).headD default) :
    VdfTypedAnswersInv answers ⟨⟨q, d, st.count⟩ :: st.table, st.count + 1⟩
      (queries ++ [q]) := by
  obtain ⟨hcount, hent⟩ := hinv
  refine ⟨by simp [hcount], fun e he => ?_⟩
  rcases List.mem_cons.mp he with rfl | hold
  · refine ⟨by simp [hcount], ?_, ?_, ?_⟩
    · rw [hcount, List.getElem?_concat_length]
    · rw [hd, hcount, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
    · simp
  · obtain ⟨hlt, hq, ha, hf⟩ := hent e hold
    refine ⟨by simp [Nat.lt_succ_of_lt hlt], ?_, ha, ?_⟩
    · rwa [List.getElem?_append_left hlt]
    · exact vdfTypedStep_preserve_find st d hnone hf

private theorem runWithAnswers_vdfTypedStep {w : ℕ} (answers : List (BitString w))
    (q : List Bool) (st : VdfTypedState w) (queries : List (List Bool))
    (hinv : VdfTypedAnswersInv answers st queries)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfTypedStep w q).run st) (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((vdfTypedStep w q).run st) (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      (∀ {q0 : List Bool} {e0 : VdfTypedEntry w},
        st.table.find? (fun e' => e'.query == q0) = some e0 →
        run.1.2.table.find? (fun e' => e'.query == q0) = some e0) ∧
      (∃ e, run.1.2.table.find? (fun e' => e'.query == q) = some e ∧
        run.1.1 = List.ofFn e.answer) ∧
      vdfForkStep (answers.map List.ofFn) ((), q) (vdfForkStateOfTyped st) =
        (run.1.1, vdfForkStateOfTyped run.1.2) := by
  dsimp only [vdfTypedStep, StateT.run] at hlen ⊢
  cases hfind : st.table.find? (fun e' => e'.query == q) with
  | some e =>
    simp only [OracleComp.runWithAnswers_pure, List.append_nil, vdfForkStep,
      find?_vdfForkStateOfTyped, hfind]
    exact ⟨hinv, fun {_ _} hf => hf, ⟨e, rfl, rfl⟩, rfl⟩
  | none =>
    rw [hfind] at hlen
    simp only [OracleComp.runWithAnswers_map_query] at hlen ⊢
    have hlt : queries.length < answers.length := by
      simp only [List.length_cons, List.length_nil] at hlen; omega
    have hcount := hinv.1
    set d := (answers.drop queries.length).headD default
    have hd_eq : d = answers[queries.length]'hlt := by
      simp only [d, List.headD_eq_head?_getD, List.head?_drop,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    have hinv' := vdfTypedAnswersInv_cons answers st queries q d hinv hfind rfl
    refine ⟨hinv', fun {_ _} hf0 => vdfTypedStep_preserve_find st d hfind hf0,
      ⟨⟨q, d, st.count⟩, by simp, rfl⟩, ?_⟩
    rw [vdfForkStep, find?_vdfForkStateOfTyped, hfind]
    simp only [Option.map_none, vdfForkStateOfTyped, hcount, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, hd_eq, List.map_cons]

private theorem runWithAnswers_interpret_vdfTypedStep {α : Type} {w : ℕ}
    (answers : List (BitString w)) (p : OracleComp WordQuerySpec α)
    (st : VdfTypedState w) (queries : List (List Bool))
    (hinv : VdfTypedAnswersInv answers st queries)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((OracleComp.interpret (vdfTypedStep w) p).run st)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((OracleComp.interpret (vdfTypedStep w) p).run st) (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      (OracleComp.interpret (m := StateT VdfForkState Id)
        (fun q s => vdfForkStep (answers.map List.ofFn) ((), q) s) p).run
        (vdfForkStateOfTyped st) =
      (run.1.1, vdfForkStateOfTyped run.1.2) := by
  induction p using OracleComp.induction generalizing st queries with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure,
      List.append_nil]
    exact ⟨hinv, rfl⟩
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind, OracleComp.runWithAnswers_bind] at hlen ⊢
    generalize hrun₁ : OracleComp.runWithAnswers default ((vdfTypedStep w q).run st)
      (answers.drop queries.length) = r₁ at hlen ⊢
    have hlen₁ : queries.length + r₁.2.length ≤ answers.length := by
      rw [List.length_append] at hlen; omega
    have hstep := runWithAnswers_vdfTypedStep answers q st queries hinv (by rw [hrun₁]; exact hlen₁)
    rw [hrun₁] at hstep
    obtain ⟨hinv₁, _, _, hfork⟩ := hstep
    have hlen₂ : (queries ++ r₁.2).length + (OracleComp.runWithAnswers default
        ((OracleComp.interpret (vdfTypedStep w) (cont r₁.1.1)).run r₁.1.2)
        (answers.drop (queries ++ r₁.2).length)).2.length ≤ answers.length := by
      simpa only [List.length_append, List.drop_drop, Nat.add_comm r₁.2.length,
        Nat.add_assoc] using hlen
    have hih := ih r₁.1.1 r₁.1.2 (queries ++ r₁.2) hinv₁ hlen₂
    have hdrop : (answers.drop queries.length).drop r₁.2.length =
        answers.drop (queries ++ r₁.2).length := by
      rw [List.drop_drop, List.length_append]
    dsimp only at hih ⊢
    rw [List.append_assoc, ← hdrop] at hih
    refine ⟨hih.1, ?_⟩
    change (vdfForkStep (answers.map List.ofFn) ((), q) (vdfForkStateOfTyped st) |> fun p =>
      (OracleComp.interpret (m := StateT VdfForkState Id)
        (fun q s => vdfForkStep (answers.map List.ofFn) ((), q) s) (cont p.1)).run p.2) = _
    rw [hfork]
    dsimp only
    exact hih.2

private theorem eval_vdfReplay_handler {α : Type} (answers : List (List Bool))
    (p : OracleComp WordQuerySpec α) (st : VdfForkState) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun req s => pure (vdfForkStep answers req s)))
      (liftWordQuery p)).run st) =
      PMF.pure ((OracleComp.interpret (m := StateT VdfForkState Id)
        (fun q s => vdfForkStep answers ((), q) s) p).run st) := by
  induction p using OracleComp.induction generalizing st with
  | pure a =>
    simp only [liftWordQuery, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
    rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, liftWordQuery, OracleComp.interpret_bind,
      OracleComp.interpret_query, StateT.run_bind]
    change ProbComp.eval (PFunctor.FreeM.bind (pure (vdfForkStep answers ((), q) st)) _) = _
    rw [PFunctor.FreeM.bind_eq_bind, pure_bind]
    exact ih (vdfForkStep answers ((), q) st).1 (vdfForkStep answers ((), q) st).2

private def VdfTypedLoopRecord {w : ℕ} (N : ℕ) (prf : VdfProof) (x y k : ℕ)
    (st : VdfTypedState w) (sc : ℕ × ℕ × ℕ × List ℕ) : Prop :=
  sc.1 = k ∧ sc.2.2.2.length = k ∧
    (sc.2.1, sc.2.2.1) = (prf.midpoints.zip sc.2.2.2.reverse).foldl
      (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y) ∧
    ∀ j < k,
      let cur := ((prf.midpoints.zip sc.2.2.2.reverse).take j).foldl
        (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y)
      let query := encVdfChallengeQuery ⟨N, j, cur.1, cur.2, prf.midpoints.getD j 0⟩
      ∃ e, st.table.find? (fun e' => e'.query == query) = some e ∧
        sc.2.2.2.reverse.getD j 0 = ofBits (List.ofFn e.answer)

private theorem zip_append_singleton_of_lt {α β : Type*} {a : List α} {b : List β}
    (hlt : b.length < a.length) (d : α) (x : β) :
    a.zip (b ++ [x]) = a.zip b ++ [(a.getD b.length d, x)] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  induction a generalizing b with
  | nil => simp at hlt
  | cons a₀ as ih =>
    cases b with
    | nil => simp
    | cons b₀ bs =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hlt
      simp only [List.cons_append, List.zip_cons_cons]
      congr 1
      exact ih hlt

private theorem vdfVerifyTypedLoop_record_step {w N k x y : ℕ} {prf : VdfProof}
    {answers : List (BitString w)} {st_k : VdfTypedState w} {sc_k : ℕ × ℕ × ℕ × List ℕ}
    {queries : List (List Bool)}
    (hπ : k < prf.midpoints.length)
    (hinv : VdfTypedAnswersInv answers st_k queries)
    (hrec : VdfTypedLoopRecord N prf x y k st_k sc_k)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfVerifyTypedAccStep w N prf sc_k).run st_k)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((vdfVerifyTypedAccStep w N prf sc_k).run st_k) (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      VdfTypedLoopRecord N prf x y (k + 1) run.1.2 run.1.1 := by
  set μ := prf.midpoints.getD sc_k.1 0
  set query := encVdfChallengeQuery ⟨N, sc_k.1, sc_k.2.1, sc_k.2.2.1, μ⟩
  have hstep_run : ((vdfVerifyTypedAccStep w N prf sc_k).run st_k) =
      (fun (reply, st') =>
        let r := ofBits (reply.take w)
        let next := wordFold N (sc_k.2.1, sc_k.2.2.1) μ r
        ((sc_k.1 + 1, next.1, next.2, r :: sc_k.2.2.2), st')) <$>
      ((vdfTypedStep w query).run st_k) := by
    simp only [vdfVerifyTypedAccStep, μ, query, StateT.run_bind, StateT.run_pure,
      map_eq_bind_pure_comp, Function.comp_def]
  simp only [hstep_run, OracleComp.runWithAnswers_map] at hlen ⊢
  generalize hr₀ : OracleComp.runWithAnswers default ((vdfTypedStep w query).run st_k)
    (answers.drop queries.length) = r₀ at hlen ⊢
  have hstep := runWithAnswers_vdfTypedStep answers query st_k queries hinv
    (by rw [hr₀]; exact hlen)
  rw [hr₀] at hstep
  obtain ⟨hinv', hpres, ⟨e, he_find, he_ans⟩, -⟩ := hstep
  obtain ⟨hk1, hklen, hkfold, hkj⟩ := hrec
  have htake : (List.ofFn e.answer).take w = List.ofFn e.answer :=
    List.take_of_length_le (by simp)
  have hrev_len : sc_k.2.2.2.reverse.length < prf.midpoints.length := by
    simp [hklen, hπ]
  have hzip : prf.midpoints.zip (sc_k.2.2.2.reverse ++ [ofBits (List.ofFn e.answer)]) =
      prf.midpoints.zip sc_k.2.2.2.reverse ++ [(μ, ofBits (List.ofFn e.answer))] := by
    simpa [μ, hk1, hklen] using
      zip_append_singleton_of_lt hrev_len 0 (ofBits (List.ofFn e.answer))
  refine ⟨hinv', by simp [hk1], by simp [hklen], ?_, fun j hj => ?_⟩
  · simp only [he_ans, htake, List.reverse_cons, hzip, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← hkfold, Prod.mk.eta]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · have hjlen : j < sc_k.2.2.2.reverse.length := by simp [hklen, hjlt]
      have htakej :
          (prf.midpoints.zip (sc_k.2.2.2.reverse ++ [ofBits (List.ofFn e.answer)])).take j =
          (prf.midpoints.zip sc_k.2.2.2.reverse).take j := by
        rw [hzip, List.take_append_of_le_length]
        simp [List.length_zip, hklen, hπ.le, hjlt.le]
      have hgetj : (sc_k.2.2.2.reverse ++ [ofBits (List.ofFn e.answer)]).getD j 0 =
          sc_k.2.2.2.reverse.getD j 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlen]
      obtain ⟨ej, hfj, hgj⟩ := hkj j hjlt
      simp only [he_ans, htake, List.reverse_cons, htakej, hgetj]
      exact ⟨ej, hpres hfj, hgj⟩
    · have htakek :
          (prf.midpoints.zip (sc_k.2.2.2.reverse ++ [ofBits (List.ofFn e.answer)])).take k =
          prf.midpoints.zip sc_k.2.2.2.reverse := by
        rw [hzip, List.take_append_of_le_length]
        · exact List.take_of_length_le (by simp [List.length_zip, hklen, hπ.le])
        · simp [List.length_zip, hklen, hπ.le]
      have hgetk : (sc_k.2.2.2.reverse ++ [ofBits (List.ofFn e.answer)]).getD k 0 =
          ofBits (List.ofFn e.answer) := by
        rw [List.getD_eq_getElem?_getD, show k = sc_k.2.2.2.reverse.length by simp [hklen],
          List.getElem?_concat_length]
        rfl
      rw [hjeq]
      simp only [he_ans, htake, List.reverse_cons, htakek, ← hkfold, hgetk]
      rw [← hk1]
      exact ⟨e, he_find, rfl⟩

private theorem vdfVerifyTypedLoop_runWithAnswers_succ_split (w k N x y : ℕ) (prf : VdfProof)
    (answers : List (BitString w)) (st : VdfTypedState w) (queries : List (List Bool))
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w (k + 1) N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let r₁ := OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)
    let r₂ := OracleComp.runWithAnswers default
      ((vdfVerifyTypedAccStep w N prf r₁.1.1).run r₁.1.2)
      (answers.drop (queries ++ r₁.2).length)
    queries.length + r₁.2.length ≤ answers.length ∧
      (queries ++ r₁.2).length + r₂.2.length ≤ answers.length ∧
      OracleComp.runWithAnswers default
        ((vdfVerifyTypedLoop w (k + 1) N prf (0, absMod N x, absMod N y, [])).run st)
        (answers.drop queries.length) =
      (r₂.1, r₁.2 ++ r₂.2) := by
  simp only [vdfVerifyTypedLoop, StateT.run_bind, OracleComp.runWithAnswers_bind] at hlen ⊢
  set r₁ := OracleComp.runWithAnswers default
    ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
    (answers.drop queries.length)
  have hdrop : (answers.drop queries.length).drop r₁.2.length =
      answers.drop (queries ++ r₁.2).length := by
    rw [List.drop_drop, List.length_append]
  rw [hdrop] at hlen ⊢
  simp only [List.length_append] at hlen ⊢
  exact ⟨by omega, by omega, trivial⟩

private theorem vdfVerifyTypedLoop_runWithAnswers_scan (w k N x y : ℕ) (prf : VdfProof)
    (answers : List (BitString w)) (st : VdfTypedState w) (queries : List (List Bool))
    (hinv : VdfTypedAnswersInv answers st queries)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      Nat.iterate (vdfVerifyScanStep (fun _ => w) ((0, N), (prf, answers.map List.ofFn))) k
        ⟨0, absMod N x, absMod N y, vdfForkStateOfTyped st, []⟩ =
        ⟨run.1.1.1, run.1.1.2.1, run.1.1.2.2.1, vdfForkStateOfTyped run.1.2,
          run.1.1.2.2.2⟩ := by
  induction k with
  | zero =>
    simp [vdfVerifyTypedLoop, StateT.run_pure, OracleComp.runWithAnswers_pure, hinv]
  | succ k ih =>
    obtain ⟨hlen₁, hlen₂, hsplit⟩ := vdfVerifyTypedLoop_runWithAnswers_succ_split
      w k N x y prf answers st queries hlen
    set r₁ := OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)
    obtain ⟨hinv₁, hscan₁⟩ := ih hlen₁
    set query := encVdfChallengeQuery
      ⟨N, r₁.1.1.1, r₁.1.1.2.1, r₁.1.1.2.2.1, prf.midpoints.getD r₁.1.1.1 0⟩
    have hacc_run : ((vdfVerifyTypedAccStep w N prf r₁.1.1).run r₁.1.2) =
        (fun (reply, st') =>
          let r := ofBits (reply.take w)
          let next := wordFold N (r₁.1.1.2.1, r₁.1.1.2.2.1)
            (prf.midpoints.getD r₁.1.1.1 0) r
          ((r₁.1.1.1 + 1, next.1, next.2, r :: r₁.1.1.2.2.2), st')) <$>
        ((vdfTypedStep w query).run r₁.1.2) := by
      simp only [vdfVerifyTypedAccStep, query, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, Function.comp_def]
    have hlen₂' : (queries ++ r₁.2).length + (OracleComp.runWithAnswers default
        ((vdfTypedStep w query).run r₁.1.2) (answers.drop (queries ++ r₁.2).length)).2.length ≤
        answers.length := by
      simpa only [hacc_run, OracleComp.runWithAnswers_map] using hlen₂
    obtain ⟨hinv₂, -, -, hfork⟩ := runWithAnswers_vdfTypedStep answers query r₁.1.2
      (queries ++ r₁.2) hinv₁ hlen₂'
    rw [hsplit, hacc_run, OracleComp.runWithAnswers_map]
    refine ⟨by simpa only [List.append_assoc] using hinv₂, ?_⟩
    rw [Function.iterate_succ_apply', hscan₁]
    dsimp only [vdfVerifyScanStep]
    rw [show encVdfChallengeQuery
        ⟨N, r₁.1.1.1, r₁.1.1.2.1, r₁.1.1.2.2.1, prf.midpoints.getD r₁.1.1.1 0⟩ = query from rfl,
      hfork]

private theorem vdfVerifyTypedLoop_runWithAnswers_record (w k N x y : ℕ) (prf : VdfProof)
    (answers : List (BitString w)) (st : VdfTypedState w) (queries : List (List Bool))
    (hπ : k ≤ prf.midpoints.length)
    (hinv : VdfTypedAnswersInv answers st queries)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    let run := OracleComp.runWithAnswers default
      ((vdfVerifyTypedLoop w k N prf (0, absMod N x, absMod N y, [])).run st)
      (answers.drop queries.length)
    VdfTypedAnswersInv answers run.1.2 (queries ++ run.2) ∧
      VdfTypedLoopRecord N prf x y k run.1.2 run.1.1 := by
  induction k with
  | zero =>
    simp only [vdfVerifyTypedLoop, StateT.run_pure, OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨hinv, ⟨rfl, rfl, by simp, fun j hj => by cases hj⟩⟩
  | succ k ih =>
    obtain ⟨hlen₁, hlen₂, hsplit⟩ := vdfVerifyTypedLoop_runWithAnswers_succ_split
      w k N x y prf answers st queries hlen
    obtain ⟨hinv₁, hrec₁⟩ := ih (Nat.le_of_succ_le hπ) hlen₁
    have hstep := vdfVerifyTypedLoop_record_step hπ hinv₁ hrec₁ hlen₂
    rw [hsplit]
    exact ⟨by simpa only [List.append_assoc] using hstep.1, hstep.2⟩

private theorem vdfVerifyScanStep_congr_w {w₁ w₂ : ℕ} (hw : w₁ = w₂) (n₁ n₂ N : ℕ)
    (prf : VdfProof) (answers : List (List Bool)) (c₁ c₂ : ℕ → ℕ)
    (hc₁ : c₁ n₁ = w₁) (hc₂ : c₂ n₂ = w₂) :
    vdfVerifyScanStep c₁ ((n₁, N), (prf, answers)) =
      vdfVerifyScanStep c₂ ((n₂, N), (prf, answers)) := by
  funext sc
  simp [vdfVerifyScanStep, hc₁, hc₂, hw]

private theorem findDishonestRound_cur_eq_foldl {N k x y : ℕ} {π r : List ℕ}
    (hver : wordVerify k ⟨N, x, y⟩ ⟨π⟩ r = true) (hne : y ≠ wordEval N k x) :
    let w := findDishonestRound N k x y π r
    (w.curX, w.curY) = ((π.zip r).take w.round).foldl
      (fun cur p => wordFold N cur p.1 p.2) (absMod N x, absMod N y) := by
  have hva := hver
  unfold wordVerify at hva
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hva
  obtain ⟨⟨⟨⟨⟨hx, hy⟩, hπ⟩, hr⟩, _⟩, -⟩ := hva
  have hne0 : absMod N y ≠ wordEval N k (absMod N x) := by
    rwa [isSignedUnit_absMod hx, isSignedUnit_absMod hy]
  obtain ⟨_, _, htrue⟩ := findDishonestRound_scan N k x y π r hπ hr hne0 k le_rfl
  have hfound : (findDishonestRound N k x y π r).found = true :=
    (findDishonestRound_spec hver hne).1
  exact (htrue hfound).2.2.1

private theorem tag_eq_succ_of_runWithAnswers {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    (answers : List (BitString (challengeBits n))) {idx : ℕ} {out : VdfForkPassOut}
    {qs : List (List Bool)}
    (hout : OracleComp.runWithAnswers default
      (vdfTypedProgram machine rounds challengeBits n N tape) answers = ((some idx, out), qs)) :
    out.tag = idx + 1 := by
  rw [vdfTypedProgram_eq_map_vdfCoreProgram, OracleComp.runWithAnswers_map] at hout
  rcases Prod.mk.inj hout with ⟨hpair, -⟩
  dsimp only [vdfTypedFinishPair] at hpair
  obtain ⟨htag, hout_eq⟩ := Prod.mk.inj hpair
  rw [hout_eq] at htag
  by_cases h0 : out.tag = 0
  · simp [h0] at htag
  · simp only [h0, ↓reduceIte, Option.some.injEq] at htag
    omega

private def vdfCoreWin (rounds : ℕ → ℕ) (n N : ℕ)
    (outBits : List Bool) (sc : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let dec := vdfOutputDecoder.decode outBits
  isSignedUnit N dec.1 && isSignedUnit N dec.2.1 &&
    decide (dec.2.2.midpoints.length = rounds n) &&
    dec.2.2.midpoints.all (isSignedUnit N) &&
    decide (sc.2.2.1 = signedMul N sc.2.1 sc.2.1) &&
    decide (dec.2.1 ≠ wordEval N (rounds n) dec.1)

private theorem runWithAnswers_vdfCoreProgram_spec {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    {q : ℕ} (h : Fin q → BitString (challengeBits n))
    {outBits : List Bool} {sc : ℕ × ℕ × ℕ × List ℕ} {st₂ : VdfTypedState (challengeBits n)}
    {qs : List (List Bool)}
    (hcore : OracleComp.runWithAnswers default
      (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) =
      ((outBits, sc, st₂), qs))
    (hlen : qs.length ≤ q)
    (hpre : (vdfOutputDecoder.decode outBits).2.2.midpoints.length = rounds n) :
    VdfTypedAnswersInv (List.ofFn h) st₂ qs ∧
      VdfTypedLoopRecord N (vdfOutputDecoder.decode outBits).2.2
        (vdfOutputDecoder.decode outBits).1 (vdfOutputDecoder.decode outBits).2.1
        (rounds n) st₂ sc := by
  rw [vdfCoreProgram, OracleComp.runWithAnswers_bind] at hcore
  generalize hrun₁ : OracleComp.runWithAnswers default
    ((OracleComp.interpret (vdfTypedStep (challengeBits n))
      (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))).run ⟨[], 0⟩)
    (List.ofFn h) = r₁ at hcore
  simp only [OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
    List.append_nil] at hcore
  generalize hrun₂ : OracleComp.runWithAnswers default
    ((vdfVerifyTypedLoop (challengeBits n) (rounds n) N (vdfOutputDecoder.decode r₁.1.1).2.2
      (0, absMod N (vdfOutputDecoder.decode r₁.1.1).1,
        absMod N (vdfOutputDecoder.decode r₁.1.1).2.1, [])).run r₁.1.2)
    ((List.ofFn h).drop r₁.2.length) = r₂ at hcore
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := Prod.mk.inj hcore
  have hlen_fn : (r₁.2 ++ r₂.2).length ≤ (List.ofFn h).length := by
    simp only [List.length_ofFn]; exact hlen
  have hstep₁ := runWithAnswers_interpret_vdfTypedStep (List.ofFn h)
    (vdfReplayPure machine tape (encProd encUnary encNat (n, N))) ⟨[], 0⟩ []
    ⟨rfl, fun _ hm => by simp at hm⟩
    (by simp only [List.length_nil, List.drop_zero, Nat.zero_add]; rw [hrun₁]
        rw [List.length_append] at hlen_fn; exact (Nat.le_add_right _ _).trans hlen_fn)
  dsimp only at hstep₁
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hstep₁
  rw [hrun₁] at hstep₁
  obtain ⟨hinv₂, hrec₂⟩ := vdfVerifyTypedLoop_runWithAnswers_record (challengeBits n) (rounds n) N
    (vdfOutputDecoder.decode r₁.1.1).1 (vdfOutputDecoder.decode r₁.1.1).2.1
    (vdfOutputDecoder.decode r₁.1.1).2.2 (List.ofFn h) r₁.1.2 r₁.2 (le_of_eq hpre.symm)
    hstep₁.1 (by rw [hrun₂]; rw [List.length_append] at hlen_fn; exact hlen_fn)
  rw [hrun₂] at hinv₂ hrec₂
  exact ⟨hinv₂, hrec₂⟩

private theorem validIndex_vdfCoreProgram_of_win {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    (q : ℕ) (hq : tape.length + rounds n + 1 ≤ q) (h : Fin q → BitString (challengeBits n))
    (run : (List Bool × (ℕ × ℕ × ℕ × List ℕ) × VdfTypedState (challengeBits n)) × List (List Bool))
    (hrun : OracleComp.runWithAnswers default
      (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) = run)
    (hpre : let dec := vdfOutputDecoder.decode run.1.1
      (isSignedUnit N dec.1 && isSignedUnit N dec.2.1 &&
        decide (dec.2.2.midpoints.length = rounds n) &&
        dec.2.2.midpoints.all (isSignedUnit N)) = true)
    (hfin : decide (run.1.2.1.2.2.1 = signedMul N run.1.2.1.2.1 run.1.2.1.2.1) = true)
    (hne : decide ((vdfOutputDecoder.decode run.1.1).2.1 ≠
      wordEval N (rounds n) (vdfOutputDecoder.decode run.1.1).1) = true) :
    let pair := vdfTypedFinishPair rounds n N run.1
    (OracleComp.validIndex q run.2.length pair.1).isSome = true := by
  have hbd : run.2.length ≤ tape.length + rounds n := by
    rw [← hrun]
    exact (isQueryBounded_vdfCoreProgram machine rounds challengeBits n N
      tape).length_runWithAnswers_le default (List.ofFn h)
  rcases run with ⟨⟨outBits, sc, st₂⟩, qs⟩
  dsimp only at hbd
  have hpre' : isSignedUnit N (vdfOutputDecoder.decode outBits).1 = true ∧
      isSignedUnit N (vdfOutputDecoder.decode outBits).2.1 = true ∧
      (vdfOutputDecoder.decode outBits).2.2.midpoints.length = rounds n ∧
      ∀ μ ∈ (vdfOutputDecoder.decode outBits).2.2.midpoints, isSignedUnit N μ = true := by
    simpa [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] using hpre
  obtain ⟨hinv₂, ⟨-, hklen, hkfold, hkj⟩⟩ := runWithAnswers_vdfCoreProgram_spec machine rounds
    challengeBits n N tape h hrun (by omega) hpre'.2.2.1
  set dec := vdfOutputDecoder.decode outBits
  set chals := sc.2.2.2.reverse
  have hver : wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true := by
    unfold wordVerify
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨hpre'.1, hpre'.2.1⟩, hpre'.2.2.1⟩, by simp [chals, hklen]⟩, hpre'.2.2.2⟩, ?_⟩
    simpa [← hkfold] using decide_eq_true_eq.mp hfin
  have hne' : dec.2.1 ≠ wordEval N (rounds n) dec.1 := decide_eq_true_eq.mp hne
  have hspec := findDishonestRound_spec hver hne'
  have hcur := findDishonestRound_cur_eq_foldl hver hne'
  set wdish := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
  obtain ⟨e, he_find, -⟩ := hkj wdish.round hspec.2.1
  have he_lt : e.index < qs.length := (hinv₂.2 e (List.mem_of_find?_eq_some he_find)).1
  have hx_cur : wdish.curX = (List.foldl (fun cur p => wordFold N cur p.1 p.2)
      (absMod N dec.1, absMod N dec.2.1)
      (List.take wdish.round (dec.2.2.midpoints.zip chals))).1 :=
    congrArg Prod.fst hcur
  have hy_cur : wdish.curY = (List.foldl (fun cur p => wordFold N cur p.1 p.2)
      (absMod N dec.1, absMod N dec.2.1)
      (List.take wdish.round (dec.2.2.midpoints.zip chals))).2 :=
    congrArg Prod.snd hcur
  have hmid_w : wdish.midpoint = dec.2.2.midpoints.getD wdish.round 0 := hspec.2.2.1
  have hfind_fork : (vdfForkStateOfTyped st₂).table.find? (fun e' => e'.query ==
      vdfFinishQueryWord (((n, N), (dec.1, dec.2.1), (dec.2.2,
        ⟨sc.1, sc.2.1, sc.2.2.1, vdfForkStateOfTyped st₂, sc.2.2.2⟩)), (wdish, chals))) =
      some ⟨e.query, List.ofFn e.answer, e.index⟩ := by
    rw [find?_vdfForkStateOfTyped]
    dsimp only [vdfFinishQueryWord]
    rw [hx_cur, hy_cur, hmid_w, he_find]
    rfl
  have htag : (vdfTypedFinishPair rounds n N (outBits, sc, st₂)).1 = some e.index := by
    dsimp only [dec, chals, wdish] at hver hne' hfind_fork
    simp only [vdfTypedFinishPair, vdfVerifyFinish, hver, decide_eq_true_eq.mpr hne',
      Bool.and_self, ↓reduceIte, hfind_fork, Option.elim_some, Nat.succ_ne_zero,
      Nat.add_sub_cancel]
  dsimp only
  rw [htag]
  exact Option.isSome_iff_exists.mpr ⟨⟨e.index, by omega⟩, by
    simp [OracleComp.validIndex, show e.index < q by omega, he_lt]⟩

private theorem pietrzakFSGame_at_modulus_tape_le_core {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ∀ n N s, ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) s)
    (n N : ℕ) :
    let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
    ((ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []).bind
      fun ((x, y, prf), cache) =>
        (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
          fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true ≤
      ((PMF.uniformOfFintype (BitString B)).bind fun tape =>
        ((OracleComp.interpret OracleComp.countingUniform
          (vdfCoreProgram machine rounds challengeBits n N (List.ofFn tape))).run 0).bind
          fun ((outBits, sc, _), _) => PMF.pure (vdfCoreWin rounds n N outBits sc)) true := by
  intro B
  have hdec : ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) [] =
      (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) []).map
          (Prod.map vdfOutputDecoder.decode id) := by
    have hmap : A n N = vdfOutputDecoder.decode <$>
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) := by
      rw [← comp_map, show vdfOutputDecoder.decode ∘
        encProd encNat (encProd encNat encVdfProof) = id from
        funext vdfOutputDecoder.decode_enc, id_map]
    conv_lhs => rw [hmap]
    rw [ProbOracleComp.runWith_map]
  rw [hdec, hrep n N [], PMF.map_bind, PMF.bind_bind]
  change ((PMF.uniformOfFintype (BitString B)).map List.ofFn |>.bind _) true ≤ _
  rw [PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun tape _ => ?_
  dsimp only [Function.comp_def]
  have h1 := run_interpret_countingUniform_vdfTyped (w := challengeBits n)
    (vdfReplayPure machine (List.ofFn tape) (encProd encUnary encNat (n, N))) ⟨[], 0⟩ 0
  have hphase1 : (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
      (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) (List.ofFn tape)
        (encProd encUnary encNat (n, N))) []).map (Prod.map vdfOutputDecoder.decode id) =
      ((OracleComp.interpret OracleComp.countingUniform
        ((OracleComp.interpret (vdfTypedStep (challengeBits n))
          (vdfReplayPure machine (List.ofFn tape) (encProd encUnary encNat (n, N)))).run
            ⟨[], 0⟩)).run 0).map
        (fun ((outBits, st₁), _) => (vdfOutputDecoder.decode outBits, vdfCacheOfTyped st₁)) := by
    rw [← liftWordQuery_vdfReplayPure, show (liftWordQuery _ : WordOracleComp _ _) =
      liftWordQuery _ from rfl, show ([] : List (List Bool × BitString (challengeBits n))) =
      vdfCacheOfTyped ⟨[], 0⟩ from rfl, ← h1, PMF.map_comp]
    rfl
  rw [hphase1, PMF.bind_map]
  simp only [vdfCoreProgram, OracleComp.interpret_bind, StateT.run_bind, PMF.monad_bind_eq_bind,
    OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
    PMF.bind_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨⟨outBits, st₁⟩, cnt₁⟩ _ => ?_
  dsimp only [Function.comp_def]
  set dec := vdfOutputDecoder.decode outBits
  by_cases hpre : (isSignedUnit N dec.1 && isSignedUnit N dec.2.1 &&
      decide (dec.2.2.midpoints.length = rounds n) &&
      dec.2.2.midpoints.all (isSignedUnit N)) = true
  · have hver_eq : wordFSVerify (challengeBits n) (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 =
        (fun final => decide (final.2.2 = signedMul N final.2.1 final.2.1)) <$>
          (OracleComp.iterate (rounds n) (wordFSVerifyStep (challengeBits n) N dec.2.2)
            (0, absMod N dec.1, absMod N dec.2.1)) := by
      simp only [wordFSVerify, hpre, ↓reduceIte, map_eq_bind_pure_comp]
      rfl
    rw [hver_eq, ProbOracleComp.runWith_map, PMF.bind_map]
    rw [← vdfVerifyTypedLoop_countingUniform_eq (challengeBits n) (rounds n) N dec.2.2
      (0, absMod N dec.1, absMod N dec.2.1, []) st₁ cnt₁, PMF.bind_map]
    dsimp only [dec] at hpre ⊢
    simp only [vdfCoreWin, Prod.map_apply, hpre, Bool.true_and, Function.comp_def]
    exact le_rfl
  · simp [wordFSVerify, hpre, ProbOracleComp.runWith_pure, PMF.pure_bind]

private theorem core_countingUniform_le_validIndex {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool) (q : ℕ)
    (hq : tape.length + rounds n + 1 ≤ q) :
    ((OracleComp.interpret OracleComp.countingUniform
      (vdfCoreProgram machine rounds challengeBits n N tape)).run 0).bind
        (fun ((outBits, sc, _), _) => PMF.pure (vdfCoreWin rounds n N outBits sc)) true ≤
      ((OracleComp.interpret OracleComp.countingUniform
        (vdfTypedProgram machine rounds challengeBits n N tape)).run 0).bind
          (fun run => PMF.pure (OracleComp.validIndex q run.2 run.1.1).isSome) true := by
  let defAns : BitString (challengeBits n) := default
  have hbd_core := (isQueryBounded_vdfCoreProgram machine rounds challengeBits n N tape).mono
    (show tape.length + rounds n ≤ q by omega)
  have hbd_prog := (isQueryBounded_vdfTypedProgram machine rounds challengeBits n N tape).mono hq
  rw [OracleComp.run_interpret_countingUniform_eq defAns _ hbd_core,
    OracleComp.run_interpret_countingUniform_eq defAns _ hbd_prog, PMF.bind_map, PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun h _ => ?_
  dsimp only [Function.comp_def, Nat.zero_add]
  have hcore_eq : OracleComp.runWithAnswers defAns
      (vdfTypedProgram machine rounds challengeBits n N tape) (List.ofFn h) =
      let r := OracleComp.runWithAnswers defAns
        (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h)
      (vdfTypedFinishPair rounds n N r.1, r.2) := by
    rw [vdfTypedProgram_eq_map_vdfCoreProgram, OracleComp.runWithAnswers_map]
  rw [hcore_eq]
  generalize hrun : OracleComp.runWithAnswers defAns
    (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) = run
  by_cases hwin : vdfCoreWin rounds n N run.1.1 run.1.2.1 = true
  · simp only [vdfCoreWin, Bool.and_eq_true] at hwin
    have hvis := validIndex_vdfCoreProgram_of_win machine rounds challengeBits n N tape q hq h
      run hrun (by simpa only [Bool.and_eq_true] using hwin.1.1) hwin.1.2 hwin.2
    simp [vdfCoreWin, hwin, hvis]
  · have hfalse : vdfCoreWin rounds n N run.1.1 run.1.2.1 = false := Bool.eq_false_iff.mpr hwin
    simp [hfalse]

private theorem pietrzakFSGame_at_modulus_le_validIndex {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ∀ n N s, ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) s)
    (n N : ℕ) :
    let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
    let q := B + rounds n + 1
    ((ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []).bind
      fun ((x, y, prf), cache) =>
        (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
          fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true ≤
      ((PMF.uniformOfFintype (BitString B)).bind fun tape =>
        ((OracleComp.interpret OracleComp.countingUniform
          (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).run 0).bind
          fun run => PMF.pure (OracleComp.validIndex q run.2 run.1.1).isSome) true := by
  refine (pietrzakFSGame_at_modulus_tape_le_core
    machine rounds challengeBits A c d hrep n N).trans ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun tape _ => ?_
  exact core_countingUniform_le_validIndex machine rounds challengeBits n N
    (List.ofFn tape) _ (by simp)

private theorem forkPassOut_find?_of_runWithAnswers {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    {q : ℕ} (hq : tape.length + rounds n + 1 ≤ q) (h : Fin q → BitString (challengeBits n))
    {j : Fin q} {out : VdfForkPassOut} {queries : List (List Bool)}
    (hout : OracleComp.runWithAnswers default
      (vdfTypedProgram machine rounds challengeBits n N tape) (List.ofFn h) =
      ((some j.val, out), queries)) :
    ∃ (outBits : List Bool) (sc : ℕ × ℕ × ℕ × List ℕ) (st₂ : VdfTypedState (challengeBits n))
      (e : VdfTypedEntry (challengeBits n)),
      let dec := vdfOutputDecoder.decode outBits
      let chals := sc.2.2.2.reverse
      let wdish := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
      wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true ∧
      dec.2.1 ≠ wordEval N (rounds n) dec.1 ∧
      VdfTypedAnswersInv (List.ofFn h) st₂ queries ∧
      VdfTypedLoopRecord N dec.2.2 dec.1 dec.2.1 (rounds n) st₂ sc ∧
      e.index = j.val ∧
      st₂.table.find? (fun e' => e'.query ==
        encVdfChallengeQuery ⟨N, wdish.round, wdish.curX, wdish.curY, wdish.midpoint⟩) = some e ∧
      out = ⟨e.index + 1, wdish.round, wdish.curX, wdish.curY, wdish.midpoint,
        chals.getD wdish.round 0⟩ := by
  have hbd : queries.length ≤ tape.length + rounds n + 1 := by
    have hb := (isQueryBounded_vdfTypedProgram machine rounds challengeBits n N
      tape).length_runWithAnswers_le default (List.ofFn h)
    rw [hout] at hb
    exact hb
  rw [vdfTypedProgram_eq_map_vdfCoreProgram, OracleComp.runWithAnswers_map] at hout
  generalize hcore : OracleComp.runWithAnswers default
    (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) = core at hout
  obtain ⟨⟨outBits, sc, st₂⟩, qs⟩ := core
  obtain ⟨hpair, rfl⟩ := Prod.mk.inj hout
  set dec := vdfOutputDecoder.decode outBits
  set chals := sc.2.2.2.reverse
  set finSc : VdfVerifyScan := ⟨sc.1, sc.2.1, sc.2.2.1, vdfForkStateOfTyped st₂, sc.2.2.2⟩
  dsimp only [vdfTypedFinishPair, vdfVerifyFinish] at hpair
  have hif : wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true ∧
      dec.2.1 ≠ wordEval N (rounds n) dec.1 := by
    by_cases hw : wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true
    · refine ⟨hw, fun hne => ?_⟩
      simp only [dec] at hne
      simp [hne] at hpair
    · simp only [Bool.not_eq_true] at hw
      simp only [dec, chals] at hw
      simp [hw] at hpair
  set wdish := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
  have hpair' := hpair
  have hver_d := hif.1
  have hne_d : decide (dec.2.1 ≠ wordEval N (rounds n) dec.1) = true :=
    decide_eq_true_eq.mpr hif.2
  dsimp only [dec, chals] at hver_d hne_d
  simp only [hver_d, hne_d, Bool.and_self, ↓reduceIte] at hpair'
  rw [find?_vdfForkStateOfTyped] at hpair'
  cases hte : st₂.table.find? (fun e' => e'.query ==
      vdfFinishQueryWord (((n, N), (dec.1, dec.2.1), (dec.2.2, finSc)), (wdish, chals))) with
  | none =>
    have hte' := hte
    dsimp only [dec, chals, finSc, wdish] at hte'
    simp [hte'] at hpair'
  | some e =>
    have hte' := hte
    dsimp only [dec, chals, finSc, wdish] at hte'
    simp only [hte', Option.map_some, Option.elim_some, Prod.mk.injEq, Nat.succ_ne_zero,
      ↓reduceIte, Option.some.injEq, Nat.add_sub_cancel] at hpair'
    have hver' := hif.1
    unfold wordVerify at hver'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hver'
    obtain ⟨hinv₂, hrec₂⟩ := runWithAnswers_vdfCoreProgram_spec machine rounds challengeBits n N
      tape h hcore (hbd.trans hq) hver'.1.1.1.2
    have hqeq : vdfFinishQueryWord (((n, N), (dec.1, dec.2.1), (dec.2.2, finSc)),
        (wdish, chals)) =
        encVdfChallengeQuery ⟨N, wdish.round, wdish.curX, wdish.curY, wdish.midpoint⟩ := rfl
    exact ⟨outBits, sc, st₂, e, hif.1, hif.2, hinv₂, hrec₂, hpair'.1,
      by rw [← hqeq]; exact hte, hpair'.2.symm⟩

private theorem forkPassOut_witness_of_runWithAnswers {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    {q : ℕ} (hq : tape.length + rounds n + 1 ≤ q) (h : Fin q → BitString (challengeBits n))
    {j : Fin q} {out : VdfForkPassOut} {queries : List (List Bool)}
    (hout : OracleComp.runWithAnswers default
      (vdfTypedProgram machine rounds challengeBits n N tape) (List.ofFn h) =
      ((some j.val, out), queries)) :
    let t := rounds n - (out.round + 1)
    isSignedUnit N out.curX = true ∧ isSignedUnit N out.curY = true ∧
      isSignedUnit N out.midpoint = true ∧
      out.curY ≠ wordEval N (t + 1) out.curX ∧
      (wordFold N (out.curX, out.curY) out.midpoint out.challenge).2 =
        wordEval N t (wordFold N (out.curX, out.curY) out.midpoint out.challenge).1 ∧
      out.round < rounds n ∧
      queries[j.val]? = some (encVdfChallengeQuery
        ⟨N, out.round, out.curX, out.curY, out.midpoint⟩) ∧
      out.challenge = ofBits (List.ofFn (h j)) := by
  obtain ⟨outBits, sc, st₂, e, hver, hne, hinv₂, ⟨-, -, -, hkj⟩, hidx, he_find, hout_eq⟩ :=
    forkPassOut_find?_of_runWithAnswers machine rounds challengeBits n N tape hq h hout
  have hspec := findDishonestRound_spec hver hne
  have hcur := findDishonestRound_cur_eq_foldl hver hne
  set dec := vdfOutputDecoder.decode outBits
  set chals := sc.2.2.2.reverse
  set wdish := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
  obtain ⟨e_rec, he_rec_find, he_rec_ans⟩ := hkj wdish.round hspec.2.1
  have he_q : e.query = encVdfChallengeQuery
      ⟨N, wdish.round, wdish.curX, wdish.curY, wdish.midpoint⟩ := by
    have he_beq : (e.query == encVdfChallengeQuery
        ⟨N, wdish.round, wdish.curX, wdish.curY, wdish.midpoint⟩) = true := by
      simpa using List.find?_some he_find
    exact eq_of_beq he_beq
  have he_eq : e = e_rec := by
    have hx_cur : wdish.curX = (List.foldl (fun cur p => wordFold N cur p.1 p.2)
        (absMod N dec.1, absMod N dec.2.1)
        (List.take wdish.round (dec.2.2.midpoints.zip chals))).1 :=
      congrArg Prod.fst hcur
    have hy_cur : wdish.curY = (List.foldl (fun cur p => wordFold N cur p.1 p.2)
        (absMod N dec.1, absMod N dec.2.1)
        (List.take wdish.round (dec.2.2.midpoints.zip chals))).2 :=
      congrArg Prod.snd hcur
    have hmid_w : wdish.midpoint = dec.2.2.midpoints.getD wdish.round 0 := hspec.2.2.1
    rw [hx_cur, hy_cur, hmid_w] at he_find
    rw [he_find] at he_rec_find
    exact Option.some.inj he_rec_find
  subst he_eq
  obtain ⟨-, hq_get, ha_get, -⟩ := hinv₂.2 e (List.mem_of_find?_eq_some he_find)
  have hq_rec : queries[j.val]? = some (encVdfChallengeQuery
      ⟨N, out.round, out.curX, out.curY, out.midpoint⟩) := by
    rw [hout_eq]; dsimp only; rw [← hidx, hq_get, he_q]
  have ha_rec : e.answer = h j := by
    rw [← ha_get, hidx]
    simp [List.getD_eq_getElem?_getD, j.isLt]
  have hlt_round : out.round < rounds n := by rw [hout_eq]; exact hspec.2.1
  have hsub : rounds n - out.round = rounds n - (out.round + 1) + 1 := by omega
  have hch : out.challenge = ofBits (List.ofFn e.answer) := by
    rw [hout_eq]; exact he_rec_ans
  have hchal_eq : out.challenge = ofBits (List.ofFn (h j)) := by
    rw [hch, ha_rec]
  refine ⟨by rw [hout_eq]; exact hspec.2.2.2.1, by rw [hout_eq]; exact hspec.2.2.2.2.1,
    by rw [hout_eq]; exact hspec.2.2.2.2.2.1, ?_, ?_,
    hlt_round, hq_rec, hchal_eq⟩
  · rw [← hsub, hout_eq]; exact hspec.2.2.2.2.2.2.1
  · rw [hout_eq]; exact hspec.2.2.2.2.2.2.2

private theorem isSignedLowOrderSolution_of_mem_support_fork {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N B : ℕ)
    {j : Fin (B + rounds n + 1)} {pos₁ pos₂ : Option ℕ} {out₁ out₂ : VdfForkPassOut}
    {qs₁ qs₂ : List (List Bool)}
    (hmem : some (j, ((pos₁, out₁), qs₁), ((pos₂, out₂), qs₂)) ∈
      (Probability.Forking.fork (PMF.uniformOfFintype (BitString B))
        (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) (B + rounds n + 1)
          fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).support) :
    isSignedLowOrderSolution N (vdfForkExtract n N rounds out₁ out₂) = true := by
  obtain ⟨tape, -, h, h', -, hne, hout₁, hout₂, hj₁, hj₂, -, query, hq₁, hq₂⟩ :=
    OracleComp.mem_support_fork hmem
  have hp1 : pos₁ = some j.val := hj₁
  have hp2 : pos₂ = some j.val := hj₂
  have hr₁ : OracleComp.runWithAnswers (default : BitString (challengeBits n))
      (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) (List.ofFn h) =
      ((some j.val, out₁), qs₁) := by
    rw [← hout₁, hp1]
  have hr₂ : OracleComp.runWithAnswers (default : BitString (challengeBits n))
      (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) (List.ofFn h') =
      ((some j.val, out₂), qs₂) := by
    rw [← hout₂, hp2]
  have htag1 := tag_eq_succ_of_runWithAnswers machine rounds challengeBits n N _ _ hr₁
  have htag2 := tag_eq_succ_of_runWithAnswers machine rounds challengeBits n N _ _ hr₂
  have hw1 := forkPassOut_witness_of_runWithAnswers machine rounds challengeBits n N
    (List.ofFn tape) (by simp) h hr₁
  have hw2 := forkPassOut_witness_of_runWithAnswers machine rounds challengeBits n N
    (List.ofFn tape) (by simp) h' hr₂
  dsimp only at hq₁ hq₂
  have hquery_eq : encVdfChallengeQuery ⟨N, out₁.round, out₁.curX, out₁.curY, out₁.midpoint⟩ =
      encVdfChallengeQuery ⟨N, out₂.round, out₂.curX, out₂.curY, out₂.midpoint⟩ :=
    (Option.some.inj (hq₁.symm.trans hw1.2.2.2.2.2.2.1)).symm.trans
      (Option.some.inj (hq₂.symm.trans hw2.2.2.2.2.2.2.1))
  obtain ⟨-, hrnd_eq, hx_eq, hy_eq, hμ_eq⟩ := VdfChallengeQuery.mk.inj
    (encVdfChallengeQuery.injective hquery_eq)
  have hchal_ne : out₁.challenge ≠ out₂.challenge := by
    rw [hw1.2.2.2.2.2.2.2, hw2.2.2.2.2.2.2.2]
    intro heq
    exact hne (funext fun i =>
      congrFun (List.ofFn_injective (ofBits_inj_of_length (by simp) heq)) i)
  have hfork := isSignedLowOrderSolution_of_fork hw1.1 hw1.2.1 hw1.2.2.1 hw1.2.2.2.1 hchal_ne
    hw1.2.2.2.2.1 (by rw [hrnd_eq, hx_eq, hy_eq, hμ_eq]; exact hw2.2.2.2.2.1)
  simpa [vdfForkExtract, htag1, htag2, hchal_ne] using hfork

private theorem pass_eval_eq_runWithAnswers {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (tape : List Bool)
    (h : Fin (tape.length + rounds n + 1) → BitString (challengeBits n)) :
    ProbComp.eval (pietrzakFSNativePass machine rounds challengeBits
        ⟨n, N, tape, (List.ofFn h).map List.ofFn⟩) =
      PMF.pure (OracleComp.runWithAnswers (default : BitString (challengeBits n))
        (vdfTypedProgram machine rounds challengeBits n N tape) (List.ofFn h)).1.2 := by
  have hbd_core : (OracleComp.runWithAnswers (default : BitString (challengeBits n))
      (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h)).2.length ≤
      (List.ofFn h).length := by
    rw [List.length_ofFn]
    exact ((isQueryBounded_vdfCoreProgram machine rounds challengeBits n N
      tape).length_runWithAnswers_le default (List.ofFn h)).trans (Nat.le_succ _)
  rw [vdfTypedProgram_eq_map_vdfCoreProgram, OracleComp.runWithAnswers_map]
  dsimp only [vdfTypedFinishPair]
  rw [vdfCoreProgram, OracleComp.runWithAnswers_bind] at hbd_core ⊢
  generalize hrun₁ : OracleComp.runWithAnswers (default : BitString (challengeBits n))
    ((OracleComp.interpret (vdfTypedStep (challengeBits n))
      (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))).run ⟨[], 0⟩)
    (List.ofFn h) = r₁ at hbd_core ⊢
  simp only [OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
    List.append_nil] at hbd_core ⊢
  generalize hrun₂ : OracleComp.runWithAnswers (default : BitString (challengeBits n))
    ((vdfVerifyTypedLoop (challengeBits n) (rounds n) N (vdfOutputDecoder.decode r₁.1.1).2.2
      (0, absMod N (vdfOutputDecoder.decode r₁.1.1).1,
        absMod N (vdfOutputDecoder.decode r₁.1.1).2.1, [])).run r₁.1.2)
    ((List.ofFn h).drop r₁.2.length) = r₂ at hbd_core ⊢
  have hstep₁ := runWithAnswers_interpret_vdfTypedStep (List.ofFn h)
    (vdfReplayPure machine tape (encProd encUnary encNat (n, N))) ⟨[], 0⟩ []
    ⟨rfl, fun _ hm => by simp at hm⟩
    (by simp only [List.length_nil, List.drop_zero, Nat.zero_add]; rw [hrun₁]
        rw [List.length_append] at hbd_core; exact (Nat.le_add_right _ _).trans hbd_core)
  dsimp only at hstep₁
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hstep₁
  rw [hrun₁] at hstep₁
  obtain ⟨-, hscan⟩ := vdfVerifyTypedLoop_runWithAnswers_scan (challengeBits n) (rounds n) N
    (vdfOutputDecoder.decode r₁.1.1).1 (vdfOutputDecoder.decode r₁.1.1).2.1
    (vdfOutputDecoder.decode r₁.1.1).2.2 (List.ofFn h) r₁.1.2 r₁.2 hstep₁.1
    (by rw [hrun₂]; rw [List.length_append] at hbd_core; exact hbd_core)
  rw [hrun₂] at hscan
  simp only [pietrzakFSNativePass, ProbComp.eval_bind, ProbComp.eval_pure, vdfRunReplay,
    ← liftWordQuery_vdfReplayPure, eval_vdfReplay_handler, PMF.pure_bind]
  rw [show ({ table := [], count := 0 } : VdfForkState) = vdfForkStateOfTyped ⟨[], 0⟩ from rfl,
    hstep₁.2]
  simp only [vdfVerifyPass]
  rw [vdfVerifyScanStep_congr_w rfl 0 n N (vdfOutputDecoder.decode r₁.1.1).2.2 _
    (fun _ => challengeBits n) challengeBits rfl rfl] at hscan
  rw [hscan]

private theorem eval_pietrzakFSForkingAdversary_eq {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) (rounds challengeBits : ℕ → ℕ) (n N : ℕ) :
    let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
    let q := B + rounds n + 1
    ((ProbComp.eval (pietrzakFSForkingAdversary machine c d rounds challengeBits n N)).map
      (isSignedLowOrderSolution N)) true =
      ((PMF.uniformOfFintype (BitString B)).bind fun tape =>
        (PMF.uniformOfFintype (Fin q → BitString (challengeBits n))).bind fun h =>
        (PMF.uniformOfFintype (Fin q → BitString (challengeBits n))).bind fun h' =>
          let first := (OracleComp.runWithAnswers (default : BitString (challengeBits n))
            (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) (List.ofFn h)).1.2
          let spliced := ((List.ofFn h).map List.ofFn).take (first.tag - 1) ++
            ((List.ofFn h').map List.ofFn).drop (first.tag - 1)
          (ProbComp.eval (pietrzakFSNativePass machine rounds challengeBits
            ⟨n, N, List.ofFn tape, spliced⟩)).bind fun second =>
            PMF.pure (isSignedLowOrderSolution N (vdfForkExtract n N rounds first second)))
        true := by
  intro B q
  simp only [pietrzakFSForkingAdversary, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map, BitString.eval_sampleList, BitString.uniformList,
    ProbComp.eval_replicate_sampleList, List.map_ofFn]
  refine congrFun (congrArg DFunLike.coe ?_) true
  rw [PMF.bind_map]
  congr 1
  funext tape
  dsimp only [Function.comp_def]
  rw [PMF.bind_map]
  congr 1
  funext h
  dsimp only [Function.comp_def]
  rw [PMF.bind_map]
  congr 1
  funext h'
  dsimp only [Function.comp_def]
  let g : Fin ((List.ofFn tape).length + rounds n + 1) → BitString (challengeBits n) :=
    h ∘ Fin.cast (by simp)
  have hlist : List.ofFn g = List.ofFn h :=
    List.ext_getElem (by simp) fun i hi _ => by simp only [List.getElem_ofFn]; rfl
  have hp1 := pass_eval_eq_runWithAnswers machine rounds challengeBits n N (List.ofFn tape) g
  rw [hlist, List.map_ofFn] at hp1
  dsimp only [Function.comp_def] at hp1
  rw [hp1, PMF.pure_bind]

private theorem fork_le_pietrzakFSForkingAdversary {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) (rounds challengeBits : ℕ → ℕ) (n N : ℕ) :
    let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
    let q := B + rounds n + 1
    ((Probability.Forking.fork (PMF.uniformOfFintype (BitString B))
      (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q
        fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).map
      Option.isSome) true ≤
      ((ProbComp.eval (pietrzakFSForkingAdversary machine c d rounds challengeBits n N)).map
        (isSignedLowOrderSolution N)) true := by
  intro B q
  rw [eval_pietrzakFSForkingAdversary_eq]
  simp only [Probability.Forking.fork, Probability.Forking.onTapes, PMF.map_bind,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_map]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun tape htape =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun h hh =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun h' hh' => ?_
  cases hvis₁ : (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q
      (fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) tape h).1 with
  | none => simp
  | some j =>
    generalize hrun₁ : OracleComp.runWithAnswers (default : BitString (challengeBits n))
      (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) (List.ofFn h) = r₁
    have hvis₁' : OracleComp.validIndex q r₁.2.length r₁.1.1 = some j := by
      rw [← hrun₁]; exact hvis₁
    have hpos₁ : r₁.1.1 = some j.val := (OracleComp.validIndex_eq_some hvis₁').1
    have htag₁ := tag_eq_succ_of_runWithAnswers machine rounds challengeBits n N (List.ofFn tape)
      (List.ofFn h) (by rw [hrun₁]; exact Prod.ext (Prod.ext hpos₁ rfl) rfl)
    have hspliced : ((List.ofFn h).map List.ofFn).take (r₁.1.2.tag - 1) ++
        ((List.ofFn h').map List.ofFn).drop (r₁.1.2.tag - 1) =
        (List.ofFn (Probability.Forking.splice j h h')).map List.ofFn := by
      rw [htag₁, Nat.add_sub_cancel, ← List.map_take, ← List.map_drop, ← List.map_append,
        ← Probability.Forking.ofFn_splice]
    rw [hspliced]
    let g2 : Fin ((List.ofFn tape).length + rounds n + 1) → BitString (challengeBits n) :=
      (Probability.Forking.splice j h h') ∘ Fin.cast (by simp [q])
    have hlist2 : List.ofFn g2 = List.ofFn (Probability.Forking.splice j h h') :=
      List.ext_getElem (by simp [q]) fun i hi _ => by simp only [List.getElem_ofFn]; rfl
    have hp2 := pass_eval_eq_runWithAnswers machine rounds challengeBits n N (List.ofFn tape) g2
    rw [hlist2] at hp2
    rw [hp2, PMF.pure_bind]
    by_cases hwin : (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q
        (fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) tape
          (Probability.Forking.splice j h h')).1 = some j ∧ h j ≠ h' j
    · have hmem : some (j, r₁, OracleComp.runWithAnswers (default : BitString (challengeBits n))
            (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))
            (List.ofFn (Probability.Forking.splice j h h'))) ∈
          (Probability.Forking.fork (PMF.uniformOfFintype (BitString B))
            (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q
              fun tape => vdfTypedProgram machine rounds challengeBits n N
                (List.ofFn tape))).support := by
        simp only [Probability.Forking.fork, Probability.Forking.onTapes, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.support_bind, Set.mem_iUnion, PMF.mem_support_pure_iff]
        refine ⟨tape, htape, h, hh, h', hh', ?_⟩
        rw [hvis₁]
        dsimp only
        split_ifs with hc
        · simp only [OracleComp.forkingAlgorithm, hrun₁]
        · exact (hc hwin).elim
      have hsol := isSignedLowOrderSolution_of_mem_support_fork machine rounds challengeBits n N B
        hmem
      dsimp only
      split_ifs with hc
      · rw [Option.isSome_some, hsol]
      · exact (hc hwin).elim
    · simp only [hwin, ↓reduceIte, Option.isSome_none]
      simp [PMF.pure_apply]

private theorem tsum_pmf_mul_sqrt_le_sqrt (p : PMF ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ N, 0 ≤ f N) (hf1 : ∀ N, f N ≤ 1) :
    (∑' N, (p N).toReal * √(f N)) ≤ √(∑' N, (p N).toReal * f N) := by
  have hp_sum : Summable fun N => (p N).toReal := Probability.PMF.summable_toReal p
  have hsf : Summable fun N => (p N).toReal * f N :=
    hp_sum.of_nonneg_of_le (fun N => mul_nonneg ENNReal.toReal_nonneg (hf0 N))
      (fun N => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 N))
  have hsrt : Summable fun N => (p N).toReal * √(f N) :=
    hp_sum.of_nonneg_of_le (fun N => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
      (fun N => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Real.sqrt_le_one.mpr (hf1 N)))
  refine le_of_tendsto hsrt.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun k => ?_)
  refine Real.le_sqrt_of_sq_le ?_
  let s := Finset.range k
  have hterm : ∑ N ∈ s, (p N).toReal * √(f N) =
      ∑ N ∈ s, √((p N).toReal) * √((p N).toReal * f N) := by
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, ← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  rw [hterm]
  refine (Finset.sum_mul_sq_le_sq_mul_sq s (fun N => √((p N).toReal))
    (fun N => √((p N).toReal * f N))).trans ?_
  have hs1 : ∑ N ∈ s, √((p N).toReal) ^ 2 ≤ 1 := by
    calc ∑ N ∈ s, √((p N).toReal) ^ 2 = ∑ N ∈ s, (p N).toReal :=
          Finset.sum_congr rfl fun N _ => Real.sq_sqrt ENNReal.toReal_nonneg
      _ ≤ ∑' N, (p N).toReal := hp_sum.sum_le_tsum s (fun _ _ => ENNReal.toReal_nonneg)
      _ = 1 := Probability.PMF.tsum_toReal p
  have hs2 : ∑ N ∈ s, √((p N).toReal * f N) ^ 2 ≤ ∑' N, (p N).toReal * f N := by
    calc ∑ N ∈ s, √((p N).toReal * f N) ^ 2 = ∑ N ∈ s, (p N).toReal * f N :=
          Finset.sum_congr rfl fun N _ =>
            Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hf0 N))
      _ ≤ ∑' N, (p N).toReal * f N :=
          hsf.sum_le_tsum s (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hf0 _))
  exact (mul_le_mul hs1 hs2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans
    (by simpa only [one_mul] using le_rfl)

private theorem pietrzakFSGame_perN_le {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ∀ n N s, ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) s)
    {n N Q : ℕ} (hqQ : c * ((encProd encUnary encNat (n, N)).length + 1) ^ d + rounds n + 1 ≤ Q) :
    (((ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []).bind
      fun ((x, y, prf), cache) =>
        (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
          fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true).toReal ≤
      (Q : ℝ) * ((1 : ℝ) / 2 ^ challengeBits n) +
        √((Q : ℝ) * (((ProbComp.eval (pietrzakFSForkingAdversary machine c d rounds
          challengeBits n N)).map (isSignedLowOrderSolution N)) true).toReal) := by
  let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
  let q := B + rounds n + 1
  have hqQ_real : (q : ℝ) ≤ Q := Nat.cast_le.mpr hqQ
  have hp_le := pietrzakFSGame_at_modulus_le_validIndex machine rounds challengeBits A c d hrep n N
  have hfork_le := fork_le_pietrzakFSForkingAdversary machine c d rounds challengeBits n N
  have hp_le' : ((ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []).bind
      fun ((x, y, prf), cache) =>
        (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
          fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true ≤
      ((PMF.uniformOfFintype (BitString B)).bind fun tape =>
        ((OracleComp.interpret OracleComp.countingUniform
          (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).run 0).bind
          fun run => PMF.pure (OracleComp.validIndex q run.2
            (OracleComp.forkNamedPosition run)).isSome) true + 0 :=
    hp_le.trans le_self_add
  have hfr := OracleComp.toReal_le_add_sqrt_fork_of_le (PMF.uniformOfFintype (BitString B))
    (fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))
    (default : BitString (challengeBits n))
    (fun tape => by
      simpa [B, q, List.length_ofFn] using
        isQueryBounded_vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))
    ENNReal.zero_ne_top hp_le' hfork_le (PMF.apply_ne_top _ true)
  simp only [ENNReal.toReal_zero, add_zero, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hfr
  refine hfr.trans (add_le_add ?_ (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right hqQ_real ENNReal.toReal_nonneg)))
  rw [div_eq_mul_inv, one_div]
  exact mul_le_mul_of_nonneg_right hqQ_real (by positivity)

private theorem pietrzakFSGame_succProbability_le {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ) (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ∀ n N s, ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) s)
    (Q : ℕ) (n : ℕ)
    (hQ : ∀ N ∈ (setup n).support,
      c * ((encProd encUnary encNat (n, N)).length + 1) ^ d + rounds n + 1 ≤ Q) :
    Game.succProbability (pietrzakFSGame setup rounds challengeBits A n) ≤
      (Q : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ challengeBits n) +
        NNReal.sqrt ((Q : ℝ≥0) * Game.succProbability (signedLowOrderGame setup
          (pietrzakFSForkingAdversary machine c d rounds challengeBits) n)) := by
  rw [← NNReal.coe_le_coe]
  push_cast [Real.coe_sqrt]
  simp only [pietrzakFSGame, signedLowOrderGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum]
  let c0 : ℝ := (Q : ℝ) * ((1 : ℝ) / 2 ^ challengeBits n)
  let f : ℕ → ℝ := fun N => (((ProbComp.eval (pietrzakFSForkingAdversary machine c d rounds
    challengeBits n N)).bind fun sol => PMF.pure (isSignedLowOrderSolution N sol)) true).toReal
  let g : ℕ → ℝ := fun N => (((ProbOracleComp.runWith (wordHashHandler (challengeBits n))
    (A n N) []).bind fun ((x, y, prf), cache) =>
      (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
        fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true).toReal
  have hp_sum : Summable fun N => ((setup n) N).toReal :=
    Probability.PMF.summable_toReal (setup n)
  have hsg : Summable fun N => ((setup n) N).toReal * g N :=
    hp_sum.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        ((ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one))
  have hf0 : ∀ N, 0 ≤ f N := fun _ => ENNReal.toReal_nonneg
  have hf1 : ∀ N, f N ≤ 1 := fun _ =>
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
  have hsrt : Summable fun N => ((setup n) N).toReal * √(f N) :=
    hp_sum.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
      (fun N => mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.sqrt_le_one.mpr (hf1 N)))
  have hs1 : Summable fun N => ((setup n) N).toReal * c0 := hp_sum.mul_right c0
  have hs2 : Summable fun N => √(Q : ℝ) * (((setup n) N).toReal * √(f N)) := hsrt.mul_left _
  have hle : ∑' N, ((setup n) N).toReal * g N ≤
      ∑' N, (((setup n) N).toReal * c0 + √(Q : ℝ) * (((setup n) N).toReal * √(f N))) := by
    refine hsg.tsum_le_tsum (fun N => ?_) (hs1.add hs2)
    by_cases hN : N ∈ (setup n).support
    · have hper := pietrzakFSGame_perN_le machine rounds challengeBits A c d hrep (hQ N hN)
      rw [← PMF.bind_pure_comp, Real.sqrt_mul (Nat.cast_nonneg _)] at hper
      calc ((setup n) N).toReal * g N
          ≤ ((setup n) N).toReal * (c0 + √(Q : ℝ) * √(f N)) :=
            mul_le_mul_of_nonneg_left hper ENNReal.toReal_nonneg
        _ = ((setup n) N).toReal * c0 + √(Q : ℝ) * (((setup n) N).toReal * √(f N)) := by ring
    · rw [PMF.mem_support_iff, not_not] at hN
      simp [hN]
  refine hle.trans ?_
  rw [hs1.tsum_add hs2, tsum_mul_right, Probability.PMF.tsum_toReal (setup n), one_mul,
    tsum_mul_left]
  refine add_le_add le_rfl ?_
  calc √(Q : ℝ) * ∑' N, ((setup n) N).toReal * √(f N)
      ≤ √(Q : ℝ) * √(∑' N, ((setup n) N).toReal * f N) :=
        mul_le_mul_of_nonneg_left (tsum_pmf_mul_sqrt_le_sqrt (setup n) f hf0 hf1)
          (Real.sqrt_nonneg _)
    _ = √((Q : ℝ) * ∑' N, ((setup n) N).toReal * f N) :=
        (Real.sqrt_mul (Nat.cast_nonneg _) _).symm

end PietrzakVDF

open PietrzakVDF in
/-- **Fiat–Shamir soundness step for word-level Pietrzak VDF**: under the signed-unit low-order
assumption `SignedLowOrderHard setup`, the non-interactive Fiat–Shamir word scheme is sound whenever
`setup n` emits moduli of polynomially bounded bit-length in `n`, `rounds` is unary polynomial-time
with `2 ^ rounds n` polynomially bounded, and `challengeBits` is unary polynomial-time with
negligible `2 ^ (-challengeBits n)`. -/
theorem SignedLowOrderHard.pietrzakFSSoundness_step_of_signedLowOrderHard
    {setup : ℕ → PMF ℕ} {rounds challengeBits : ℕ → ℕ}
    (hHard : SignedLowOrderHard setup)
    (hsetup : ∃ cN dN : ℕ, ∀ n, ∀ N ∈ (setup n).support, (encNat N).length ≤ cN * (n + 1) ^ dN)
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary)
    (hchal_neg : Negligible fun n => (1 : ℝ≥0) / 2 ^ challengeBits n) :
    PietrzakFSSoundness setup rounds challengeBits := by
  intro A hA
  obtain ⟨kTM, Control, hfin, machine, c, d, -, hrep⟩ := hA.exists_savedCoins
  let := hfin
  obtain ⟨cN, dN, hsetup_le⟩ := hsetup
  obtain ⟨cr, dr, hr_le⟩ := hrounds.polyBounded.exists_le
  have hr_len : ∀ n, rounds n ≤ cr * (n + 1) ^ dr := fun n => by
    simpa [encUnary_apply] using hr_le n
  let Qbound : ℕ → ℕ := fun n =>
    c * (2 * n + 2 + cN * (n + 1) ^ dN) ^ d + cr * (n + 1) ^ dr + 1
  have hQ_poly : PolynomiallyBounded Qbound := by dsimp only [Qbound]; fun_prop
  have hA_fork := hHard (pietrzakFSForkingAdversary machine c d rounds challengeBits)
    (isPPT_pietrzakFSForkingAdversary machine c d hrounds hbudget hchal)
  have hbound : ∀ n, Game.succProbability (pietrzakFSGame setup rounds challengeBits A n) ≤
      (Qbound n : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ challengeBits n) +
        NNReal.sqrt ((Qbound n : ℝ≥0) *
          Game.succProbability (signedLowOrderGame setup
            (pietrzakFSForkingAdversary machine c d rounds challengeBits) n)) := by
    intro n
    refine pietrzakFSGame_succProbability_le machine setup rounds challengeBits A c d
      (fun n' N' s => hrep (n', N') _ (wordHashHandler (challengeBits n')) s)
      (Qbound n) n fun N hN => ?_
    have hlenN := hsetup_le n N hN
    have hlenProd : (encProd encUnary encNat (n, N)).length ≤ 2 * n + 1 + cN * (n + 1) ^ dN := by
      enc_len
    have h1 : c * ((encProd encUnary encNat (n, N)).length + 1) ^ d ≤
        c * (2 * n + 2 + cN * (n + 1) ^ dN) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    have h2 := hr_len n
    dsimp only [Qbound]
    omega
  negligible using hbound

end Cslib.Crypto
