/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform.AffineLine
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.FieldTheory.Finite.Basic

/-!
# Rabin–Ben-Or Information-Checking Signatures

This module formalizes Rabin–Ben-Or (1989) three-party `(D, I, R)` information-checking signatures
(also called pseudosignatures) over prime fields `ZMod q` (toward `#5829`):

1. **Single-vector IC-signatures (`Signature`, `CheckVec`, `CheckVec.Verify`, `icGen`):**
   Dealer `D` shares `(s, y)` (`Signature q`) with intermediary `I` and `(b, c = s + y * b)`
   (`CheckVec q`) with receiver `R`, where `b ∈ (ZMod q)ˣ` is uniform nonzero (`icGen`).
   - **Completeness (`eval_icGen_verify`):** honest `I` passes `R`'s check with probability `1`.
   - **Privacy / Zero-knowledge (`eval_icGen_view_eq`, `icGen_receiverView_indep`):** for uniform
     `y : ZMod q` and uniform `b : (ZMod q)ˣ`, `R`'s view `(b.val, s + y * b.val)` is uniformly
     distributed over `(ZMod q)ˣ × ZMod q`, independent of `s`. Conversely, `b = 0` leaks `s`
     directly (`icGenZeroKey_distinguishes`, `icGenZeroKey_tag_ne_uniform`).
   - **Exact unforgeability (`eval_icForgeFieldGame_eq`, `eval_icForgeUnitsGame_eq`):** given
     `(s, y)` and any forged `(s', y')` with `s' ≠ s`, `R` accepts with exact probability
     `if y' = y then 0 else q⁻¹` over uniform `b : ZMod q` (so `≤ 1 / q`), and
     `if y' = y then 0 else (q - 1)⁻¹` over uniform `b : (ZMod q)ˣ` (so `≤ 1 / (q - 1)`).
2. **`k`-fold batch IC-signatures (`BatchSignature`, `BatchVerify`, `icBatchGen`):**
   Parallel repetition with `k` independent masks `y : Fin k → ZMod q` and keys `b` boosts adaptive
   unforgeability against arbitrary `adv : BatchSignature q k → ProbComp (BatchSignature q k)`
   to `≤ 1 / q ^ k` over `ZMod q` (`eval_icBatchForgeFieldAdvGame_le`) and `≤ 1 / (q - 1) ^ k`
   over `(ZMod q)ˣ` (`eval_icBatchForgeUnitsAdvGame_le`), while preserving completeness and exact
   privacy.
3. **Dealer-to-Intermediary consistency check (`dealerCheckAccept`, `dealerCheckGame`):**
   To certify consistency between `I`'s `(s, y)` and `R`'s `(b, c)` without leaking `s` or `b`, `D`
   provides an auxiliary pair `(s₀, y₀)` to `I` and tag `c₀` to `R`, `I` picks uniform `d : ZMod q`,
   and `R` checks `(s₀ + d * s) + (y₀ + d * y) * b = c₀ + d * c`. Honest executions always pass
   (`eval_dealerCheckGame_honest`), `R`'s transcript `(c₀, d, (s₁, y₁))` reveals nothing about
   `(s, y)` beyond `check.Verify sig` (`eval_dealerCheckTranscript_eq`), and any inconsistent
   `s + y * b ≠ c` passes for at most one challenge `d` (`eval_dealerCheckGame_cheat_eq`), so `R`
   catches a cheating dealer with exact probability `1 - 1 / q`
   (`probability_dealerCheckGame_caught`).

## Scope

This module models standalone information-theoretic `(D, I, R)` `ProbComp` games over prime fields
`ZMod q` (tracking `#5829`) rather than multi-round authenticated-channel executions or UC
realization. `icBatchGen` samples `k` independent keys in `(ZMod q)ˣ`, whereas `icForgeFieldGame`
and `icBatchForgeFieldAdvGame` also formalize keys in `ZMod q` for the textbook
`1 / q` / `1 / q ^ k` contrast and to isolate the `b = 0` privacy failure.

## References

* T. Rabin, M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest Majority*,
  STOC 1989, pp. 73–85.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC.ICSignature

open Cslib.Probability
open scoped ENNReal

/-! ### 1. Single-vector IC-signatures, completeness, privacy, and unforgeability -/

/-- Information-checking signature held by intermediary `I`: secret value `val` and blinding
offset `mask` over `ZMod q`. -/
@[ext] structure Signature (q : ℕ) where
  /-- Secret value `s` held by `I`. -/
  val : ZMod q
  /-- Blinding offset `y` held by `I`. -/
  mask : ZMod q
  deriving DecidableEq, Inhabited

/-- Verification vector held by receiver `R`: evaluation point `key = b` and MAC tag
`tag = c`. -/
@[ext] structure CheckVec (q : ℕ) where
  /-- Evaluation challenge / slope `b`. -/
  key : ZMod q
  /-- Expected tag `c = s + y * b`. -/
  tag : ZMod q
  deriving DecidableEq, Inhabited

/-- Receiver verification equation `sig.val + sig.mask * check.key = check.tag`. -/
def CheckVec.Verify {q : ℕ} (sig : Signature q) (check : CheckVec q) : Prop :=
  sig.val + sig.mask * check.key = check.tag

instance {q : ℕ} (sig : Signature q) (check : CheckVec q) :
    Decidable (check.Verify sig) :=
  inferInstanceAs (Decidable (sig.val + sig.mask * check.key = check.tag))

/-- Honest `(D, I, R)` key-and-signature generation for secret `s : ZMod q`: samples uniform mask
`y : ZMod q` and uniform nonzero key `b : (ZMod q)ˣ`, outputting `(I's signature, R's check)`. -/
noncomputable def icGen (q : ℕ) [NeZero q] (s : ZMod q) :
    ProbComp (Signature q × CheckVec q) := do
  let y ← $ᵗ ZMod q
  let b ← $ᵗ (ZMod q)ˣ
  return (⟨s, y⟩, ⟨b.val, s + y * b.val⟩)

/-- **Completeness (single vector)**: an honest pair `(sig, check) ← icGen q s` passes
`check.Verify sig` with probability `1`. -/
theorem eval_icGen_verify (q : ℕ) [NeZero q] (s : ZMod q) :
    (ProbComp.eval do
      let pair ← icGen q s
      return decide (pair.snd.Verify pair.fst)) true = 1 := by
  have hdec : ∀ y (b : (ZMod q)ˣ),
      decide ((⟨b.val, s + y * b.val⟩ : CheckVec q).Verify ⟨s, y⟩) = true :=
    fun _ _ => decide_eq_true rfl
  simp only [icGen, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, hdec, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

/-- Helper distribution characterization of `R`'s view `(b.val, s + y * b.val)` in `icGen q s` as
a uniform key `b ← (ZMod q)ˣ` paired with an independent uniform tag `c ← ZMod q`. -/
theorem eval_icGen_view_eq {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] (s : ZMod q) :
    (ProbComp.eval (icGen q s)).map Prod.snd =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).map fun c => (⟨b.val, c⟩ : CheckVec q) := by
  simp only [icGen, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_comm]
  refine congrArg (PMF.uniformOfFintype (ZMod q)ˣ).bind (funext fun b => ?_)
  have hb : b.val ≠ 0 := b.ne_zero
  calc ((PMF.uniformOfFintype (ZMod q)).bind fun y =>
          PMF.pure (⟨b.val, s + y * b.val⟩ : CheckVec q))
      = (PMF.uniformOfFintype (ZMod q)).map (fun y => (⟨b.val, s + y * b.val⟩ : CheckVec q)) :=
          rfl
    _ = ((PMF.uniformOfFintype (ZMod q)).map (fun y => s + b.val • y)).map
          (fun c => (⟨b.val, c⟩ : CheckVec q)) := by
          rw [PMF.map_comp]
          refine congrArg _ (funext fun y => ?_)
          simp [smul_eq_mul, mul_comm]
    _ = (PMF.uniformOfFintype (ZMod q)).map (fun c => (⟨b.val, c⟩ : CheckVec q)) := by
          rw [Cslib.Probability.PMF.map_add_smul_uniformOfFintype s hb]

/-- **Exact Receiver Privacy / Zero-Knowledge (single vector)**: for any two secrets
`s₁, s₂ : ZMod q`, `R`'s marginal view in `icGen` is identically distributed. -/
theorem icGen_receiverView_indep {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] (s₁ s₂ : ZMod q) :
    (ProbComp.eval (icGen q s₁)).map Prod.snd = (ProbComp.eval (icGen q s₂)).map Prod.snd := by
  rw [eval_icGen_view_eq s₁, eval_icGen_view_eq s₂]

/-- **Negative Privacy Witness (`b = 0`)**: when `R`'s key is `0`, `s + y * 0 = s` for every `y`,
so `R`'s view collapses to `PMF.pure ⟨0, s⟩` and distinguishes any `s₁ ≠ s₂`. -/
theorem icGenZeroKey_distinguishes {q : ℕ} [NeZero q] {s₁ s₂ : ZMod q} (h : s₁ ≠ s₂) :
    (PMF.uniformOfFintype (ZMod q)).map (fun y => (⟨0, s₁ + y * 0⟩ : CheckVec q)) ≠
      (PMF.uniformOfFintype (ZMod q)).map (fun y => (⟨0, s₂ + y * 0⟩ : CheckVec q)) := by
  have hcollapse (s : ZMod q) :
      (PMF.uniformOfFintype (ZMod q)).map (fun y => (⟨0, s + y * 0⟩ : CheckVec q)) =
        PMF.pure ⟨0, s⟩ := by
    have hfn : (fun y : ZMod q => (⟨0, s + y * 0⟩ : CheckVec q)) =
        Function.const (ZMod q) (⟨0, s⟩ : CheckVec q) := by
      ext y <;> simp
    rw [hfn, PMF.map_const]
  rw [hcollapse s₁, hcollapse s₂]
  intro heq
  have hval := congrArg (fun p : PMF (CheckVec q) => p ⟨0, s₁⟩) heq
  simp only [PMF.pure_apply, ↓reduceIte, CheckVec.ext_iff, true_and, h] at hval
  exact one_ne_zero hval

/-- **Negative Privacy Witness (`b = 0` non-uniformity)**: for prime `q` (`2 ≤ q`), the tag
distribution at `b = 0` is `PMF.pure s`, which is not uniform on `ZMod q`. -/
theorem icGenZeroKey_tag_ne_uniform {q : ℕ} [Fact (Nat.Prime q)] (s : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).map (fun y => s + y * 0) ≠ PMF.uniformOfFintype (ZMod q) := by
  have hfn : (fun y : ZMod q => s + y * 0) = Function.const (ZMod q) s := by
    ext y; simp
  rw [hfn, PMF.map_const]
  intro heq
  obtain ⟨t, ht⟩ : ∃ t : ZMod q, t ≠ s := by
    by_cases hs : s = 0
    · exact ⟨1, by rw [hs]; exact one_ne_zero⟩
    · exact ⟨0, Ne.symm hs⟩
  have hval := congrArg (fun p : PMF (ZMod q) => p t) heq
  simp only [PMF.pure_apply, PMF.uniformOfFintype_apply, ZMod.card, ht, ↓reduceIte] at hval
  exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top q)) hval.symm

/-- Forging game against `I` with a uniform field key `b ← $ᵗ ZMod q`. -/
noncomputable def icForgeFieldGame (q : ℕ) [NeZero q] (sig sig' : Signature q) :
    ProbComp Bool := do
  let b ← $ᵗ ZMod q
  return decide (sig'.val ≠ sig.val ∧ (⟨b, sig.val + sig.mask * b⟩ : CheckVec q).Verify sig')

/-- Forging game against `I` with a uniform unit key `b ← $ᵗ (ZMod q)ˣ`. -/
noncomputable def icForgeUnitsGame (q : ℕ) [NeZero q] (sig sig' : Signature q) :
    ProbComp Bool := do
  let b ← $ᵗ (ZMod q)ˣ
  return decide
    (sig'.val ≠ sig.val ∧ (⟨b.val, sig.val + sig.mask * b.val⟩ : CheckVec q).Verify sig')

private theorem forge_eq_iff {q : ℕ} (sig sig' : Signature q) (b : ZMod q) :
    (⟨b, sig.val + sig.mask * b⟩ : CheckVec q).Verify sig' ↔
      (sig'.mask - sig.mask) * b = sig.val - sig'.val := by
  simp only [CheckVec.Verify]
  constructor
  · intro h
    calc (sig'.mask - sig.mask) * b
        = (sig'.val + sig'.mask * b) - (sig'.val + sig.mask * b) := by ring
      _ = (sig.val + sig.mask * b) - (sig'.val + sig.mask * b) := by rw [h]
      _ = sig.val - sig'.val := by ring
  · intro h
    have h1 : sig'.mask * b - sig.mask * b = sig.val - sig'.val := by
      simpa only [sub_mul] using h
    calc sig'.val + sig'.mask * b
        = sig'.val + (sig'.mask * b - sig.mask * b) + sig.mask * b := by ring
      _ = sig.val + sig.mask * b := by rw [h1]; ring

/-- **Exact Unforgeability / Non-repudiation (field key `b : ZMod q`)**: for prime `q` and any
forged `sig'` with `sig'.val ≠ sig.val`, `icForgeFieldGame` accepts with exact probability `0` when
`sig'.mask = sig.mask` and `q⁻¹` when `sig'.mask ≠ sig.mask`. -/
theorem eval_icForgeFieldGame_eq {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] {sig sig' : Signature q}
    (hs : sig'.val ≠ sig.val) :
    (ProbComp.eval (icForgeFieldGame q sig sig')) true =
      if sig'.mask = sig.mask then 0 else (q : ℝ≥0∞)⁻¹ := by
  simp only [icForgeFieldGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  by_cases hy : sig'.mask = sig.mask
  · simp only [hy, ↓reduceIte]
    have hfalse : ∀ b : ZMod q,
        decide (sig'.val ≠ sig.val ∧ (⟨b, sig.val + sig.mask * b⟩ : CheckVec q).Verify sig') =
          false := by
      intro b
      simp only [decide_eq_false_iff_not, not_and, forge_eq_iff, hy, sub_self, zero_mul]
      intro _
      exact Ne.symm (sub_ne_zero.mpr hs.symm)
    simp [hfalse, PMF.bind_const]
  · simp only [hy, ↓reduceIte]
    let b₀ : ZMod q := (sig.val - sig'.val) * (sig'.mask - sig.mask)⁻¹
    have hm : sig'.mask - sig.mask ≠ 0 := sub_ne_zero.mpr hy
    have hiff : ∀ b : ZMod q,
        decide (sig'.val ≠ sig.val ∧ (⟨b, sig.val + sig.mask * b⟩ : CheckVec q).Verify sig') =
          decide (b₀ = b) := by
      intro b
      rw [decide_eq_decide, and_iff_right hs, forge_eq_iff]
      constructor
      · intro hb
        simp only [b₀]
        calc (sig.val - sig'.val) * (sig'.mask - sig.mask)⁻¹
            = ((sig'.mask - sig.mask) * b) * (sig'.mask - sig.mask)⁻¹ := by rw [hb]
          _ = b := by rw [mul_comm (sig'.mask - sig.mask) b, mul_assoc,
              mul_inv_cancel₀ hm, mul_one]
      · intro hb
        rw [← hb]
        simp only [b₀]
        rw [mul_comm (sig.val - sig'.val) _, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    simp only [hiff]
    rw [Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true b₀, ZMod.card]

/-- Unforgeability bound `≤ q⁻¹` in `ℝ≥0∞` (and `≤ 1 / q` in `ℝ`) over `ZMod q`. -/
theorem eval_icForgeFieldGame_le {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] (sig sig' : Signature q) :
    (ProbComp.eval (icForgeFieldGame q sig sig')) true ≤ (q : ℝ≥0∞)⁻¹ := by
  by_cases hs : sig'.val = sig.val
  · simp [icForgeFieldGame, hs]
  · rw [eval_icForgeFieldGame_eq hs]
    split_ifs
    · exact zero_le
    · exact le_rfl

/-- Real-valued `≤ 1 / q` unforgeability bound over `ZMod q`. -/
theorem probability_icForgeFieldGame_le {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (sig sig' : Signature q) :
    Pr[icForgeFieldGame q sig sig'] ≤ 1 / (q : ℝ) := by
  have h := eval_icForgeFieldGame_le sig sig'
  rw [one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr
    (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).pos.ne')) h

/-- **Exact Unforgeability / Non-repudiation (unit key `b : (ZMod q)ˣ`)**: for prime `q` and any
forged `sig'` with `sig'.val ≠ sig.val`, `icForgeUnitsGame` accepts with exact probability `0` when
`sig'.mask = sig.mask` and `(q - 1)⁻¹` when `sig'.mask ≠ sig.mask`. -/
theorem eval_icForgeUnitsGame_eq {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] {sig sig' : Signature q}
    (hs : sig'.val ≠ sig.val) :
    (ProbComp.eval (icForgeUnitsGame q sig sig')) true =
      if sig'.mask = sig.mask then 0 else ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [icForgeUnitsGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  by_cases hy : sig'.mask = sig.mask
  · simp only [hy, ↓reduceIte]
    have hfalse : ∀ b : (ZMod q)ˣ,
        decide (sig'.val ≠ sig.val ∧
            (⟨b.val, sig.val + sig.mask * b.val⟩ : CheckVec q).Verify sig') =
          false := by
      intro b
      simp only [decide_eq_false_iff_not, not_and, forge_eq_iff, hy, sub_self, zero_mul]
      intro _
      exact Ne.symm (sub_ne_zero.mpr hs.symm)
    simp [hfalse, PMF.bind_const]
  · simp only [hy, ↓reduceIte]
    have hm : sig'.mask - sig.mask ≠ 0 := sub_ne_zero.mpr hy
    have hdiff : sig.val - sig'.val ≠ 0 := sub_ne_zero.mpr hs.symm
    let b₀ : (ZMod q)ˣ :=
      Units.mk0 ((sig.val - sig'.val) * (sig'.mask - sig.mask)⁻¹)
        (mul_ne_zero hdiff (inv_ne_zero hm))
    have hiff : ∀ b : (ZMod q)ˣ,
        decide (sig'.val ≠ sig.val ∧
            (⟨b.val, sig.val + sig.mask * b.val⟩ : CheckVec q).Verify sig') =
          decide (b₀ = b) := by
      intro b
      rw [decide_eq_decide, and_iff_right hs, forge_eq_iff]
      constructor
      · intro hb
        apply Units.ext
        change (sig.val - sig'.val) * (sig'.mask - sig.mask)⁻¹ = b.val
        calc (sig.val - sig'.val) * (sig'.mask - sig.mask)⁻¹
            = ((sig'.mask - sig.mask) * b.val) * (sig'.mask - sig.mask)⁻¹ := by rw [hb]
          _ = b.val := by rw [mul_comm (sig'.mask - sig.mask) b.val, mul_assoc,
              mul_inv_cancel₀ hm, mul_one]
      · intro hb
        have hval : b₀.val = b.val := congrArg Units.val hb
        rw [← hval]
        change (sig'.mask - sig.mask) * ((sig.val - sig'.val) * (sig'.mask - sig.mask)⁻¹) =
          sig.val - sig'.val
        rw [mul_comm (sig.val - sig'.val) _, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    simp only [hiff]
    rw [Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true b₀, ZMod.card_units]

/-- Unit-key unforgeability bound `≤ (q - 1)⁻¹` in `ℝ≥0∞`. -/
theorem eval_icForgeUnitsGame_le {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] (sig sig' : Signature q) :
    (ProbComp.eval (icForgeUnitsGame q sig sig')) true ≤ ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  by_cases hs : sig'.val = sig.val
  · simp [icForgeUnitsGame, hs]
  · rw [eval_icForgeUnitsGame_eq hs]
    split_ifs
    · exact zero_le
    · exact le_rfl

/-- Real-valued unit-key unforgeability bound `≤ 1 / (q - 1)`. -/
theorem probability_icForgeUnitsGame_le {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (sig sig' : Signature q) :
    Pr[icForgeUnitsGame q sig sig'] ≤ 1 / ((q - 1 : ℕ) : ℝ) := by
  have h := eval_icForgeUnitsGame_le sig sig'
  have hpos : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime q).one_lt
  rw [one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos)) h

/-! ### 2. `k`-fold batch IC-signatures and adaptive soundness amplification -/

/-- `k`-fold batched IC-signature held by `I`: secret `val` and `k` independent masks `masks`. -/
@[ext] structure BatchSignature (q k : ℕ) where
  /-- Secret value `s`. -/
  val : ZMod q
  /-- Vector of `k` independent blinding offsets `y_0, …, y_{k-1}`. -/
  masks : Fin k → ZMod q
  deriving DecidableEq, Inhabited

/-- Verification predicate for a `k`-fold batch IC-signature against `k` check vectors. -/
def BatchVerify {q k : ℕ} (sig : BatchSignature q k)
    (checks : Fin k → CheckVec q) : Prop :=
  ∀ j : Fin k, (checks j).Verify ⟨sig.val, sig.masks j⟩

instance {q k : ℕ} (sig : BatchSignature q k) (checks : Fin k → CheckVec q) :
    Decidable (BatchVerify sig checks) :=
  inferInstanceAs (Decidable (∀ j : Fin k, (checks j).Verify ⟨sig.val, sig.masks j⟩))

/-- Honest `k`-fold key-and-signature generation for secret `s : ZMod q` with unit keys
`b : Fin k → (ZMod q)ˣ`. -/
noncomputable def icBatchGen (q k : ℕ) [NeZero q] (s : ZMod q) :
    ProbComp (BatchSignature q k × (Fin k → CheckVec q)) := do
  let masks ← $ᵗ (Fin k → ZMod q)
  let b ← $ᵗ (Fin k → (ZMod q)ˣ)
  return (⟨s, masks⟩, fun j => ⟨(b j).val, s + masks j * (b j).val⟩)

/-- **Completeness (`k`-fold batch)**: `icBatchGen q k s` passes `BatchVerify` with
probability `1`. -/
theorem eval_icBatchGen_verify (q k : ℕ) [NeZero q] (s : ZMod q) :
    (ProbComp.eval do
      let pair ← icBatchGen q k s
      return decide (BatchVerify pair.fst pair.snd)) true = 1 := by
  have hdec : ∀ masks (b : Fin k → (ZMod q)ˣ),
      decide (BatchVerify (⟨s, masks⟩ : BatchSignature q k)
        (fun j => ⟨(b j).val, s + masks j * (b j).val⟩)) = true :=
    fun _ _ => decide_eq_true (fun _ => rfl)
  simp only [icBatchGen, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, hdec, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

/-- **Exact Receiver Privacy (`k`-fold batch)**: for any `s₁, s₂ : ZMod q`, `R`'s `k`-vector view in
`icBatchGen` has identical distribution. -/
theorem icBatchGen_receiverView_indep {q k : ℕ} [NeZero q] [Fact (Nat.Prime q)] (s₁ s₂ : ZMod q) :
    (ProbComp.eval (icBatchGen q k s₁)).map Prod.snd =
      (ProbComp.eval (icBatchGen q k s₂)).map Prod.snd := by
  have hview (s : ZMod q) :
      (ProbComp.eval (icBatchGen q k s)).map Prod.snd =
        (PMF.uniformOfFintype (Fin k → (ZMod q)ˣ)).bind fun b =>
          (PMF.uniformOfFintype (Fin k → ZMod q)).map fun c =>
            (fun j : Fin k => (⟨(b j).val, c j⟩ : CheckVec q)) := by
    simp only [icBatchGen, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rw [PMF.bind_comm]
    refine congrArg (PMF.uniformOfFintype (Fin k → (ZMod q)ˣ)).bind (funext fun b => ?_)
    let e : (Fin k → ZMod q) ≃ (Fin k → ZMod q) :=
      { toFun := fun masks j => s + masks j * (b j).val
        invFun := fun c j => (c j - s) * ((b j).val)⁻¹
        left_inv := fun masks => by
          ext j
          simp only
          rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ (b j).ne_zero, mul_one]
        right_inv := fun c => by
          ext j
          simp only
          rw [mul_assoc, inv_mul_cancel₀ (b j).ne_zero, mul_one, add_sub_cancel] }
    calc ((PMF.uniformOfFintype (Fin k → ZMod q)).bind fun masks =>
            PMF.pure (fun j : Fin k => (⟨(b j).val, s + masks j * (b j).val⟩ : CheckVec q)))
        = (PMF.uniformOfFintype (Fin k → ZMod q)).map
            (fun masks (j : Fin k) => (⟨(b j).val, s + masks j * (b j).val⟩ : CheckVec q)) :=
            rfl
      _ = ((PMF.uniformOfFintype (Fin k → ZMod q)).map e).map
            (fun c (j : Fin k) => (⟨(b j).val, c j⟩ : CheckVec q)) := by
            rw [PMF.map_comp]
            rfl
      _ = (PMF.uniformOfFintype (Fin k → ZMod q)).map
            (fun c (j : Fin k) => (⟨(b j).val, c j⟩ : CheckVec q)) := by
            rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  rw [hview s₁, hview s₂]

/-- Adaptive `k`-fold forging game against `adv : BatchSignature q k → ProbComp _`
over uniform field keys `b : Fin k → ZMod q`. -/
noncomputable def icBatchForgeFieldAdvGame (q k : ℕ) [NeZero q] (s : ZMod q)
    (adv : BatchSignature q k → ProbComp (BatchSignature q k)) : ProbComp Bool := do
  let masks ← $ᵗ (Fin k → ZMod q)
  let sig : BatchSignature q k := ⟨s, masks⟩
  let sig' ← adv sig
  let b ← $ᵗ (Fin k → ZMod q)
  let checks : Fin k → CheckVec q := fun j => ⟨b j, sig.val + sig.masks j * b j⟩
  return decide (sig'.val ≠ sig.val ∧ BatchVerify sig' checks)

/-- Adaptive `k`-fold forging game against `adv` over uniform unit keys
`b : Fin k → (ZMod q)ˣ`. -/
noncomputable def icBatchForgeUnitsAdvGame (q k : ℕ) [NeZero q] (s : ZMod q)
    (adv : BatchSignature q k → ProbComp (BatchSignature q k)) : ProbComp Bool := do
  let masks ← $ᵗ (Fin k → ZMod q)
  let sig : BatchSignature q k := ⟨s, masks⟩
  let sig' ← adv sig
  let b ← $ᵗ (Fin k → (ZMod q)ˣ)
  let checks : Fin k → CheckVec q := fun j => ⟨(b j).val, sig.val + sig.masks j * (b j).val⟩
  return decide (sig'.val ≠ sig.val ∧ BatchVerify sig' checks)

private theorem batch_forging_subsingleton {q k : ℕ} [Fact (Nat.Prime q)]
    {sig sig' : BatchSignature q k} :
    {b : Fin k → ZMod q |
      sig'.val ≠ sig.val ∧
        BatchVerify sig' (fun j => ⟨b j, sig.val + sig.masks j * b j⟩)}.Subsingleton := by
  intro b₁ hb₁ b₂ hb₂
  rcases hb₁ with ⟨hs, h1⟩
  rcases hb₂ with ⟨_, h2⟩
  ext j
  have e1 : (sig'.masks j - sig.masks j) * b₁ j = sig.val - sig'.val :=
    (forge_eq_iff ⟨sig.val, sig.masks j⟩ ⟨sig'.val, sig'.masks j⟩ (b₁ j)).mp (h1 j)
  have e2 : (sig'.masks j - sig.masks j) * b₂ j = sig.val - sig'.val :=
    (forge_eq_iff ⟨sig.val, sig.masks j⟩ ⟨sig'.val, sig'.masks j⟩ (b₂ j)).mp (h2 j)
  have hm : sig'.masks j - sig.masks j ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1
    exact sub_ne_zero.mpr hs.symm e1.symm
  exact mul_left_cancel₀ hm (e1.trans e2.symm)

/-- **`k`-fold adaptive unforgeability (`b : Fin k → ZMod q`)**: any adaptive adversary succeeds
with probability at most `(q ^ k)⁻¹` in `ℝ≥0∞`. -/
theorem eval_icBatchForgeFieldAdvGame_le {q k : ℕ} [NeZero q] [Fact (Nat.Prime q)] (s : ZMod q)
    (adv : BatchSignature q k → ProbComp (BatchSignature q k)) :
    (ProbComp.eval (icBatchForgeFieldAdvGame q k s adv)) true ≤ ((q ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold icBatchForgeFieldAdvGame
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  apply Cslib.Probability.PMF.bind_apply_le_on_support
  intro masks _
  apply Cslib.Probability.PMF.bind_apply_le_on_support
  intro sig' _
  rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
  have hsub := @batch_forging_subsingleton q k _ ⟨s, masks⟩ sig'
  have hle := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton hsub
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hle

/-- Real-valued `k`-fold adaptive unforgeability bound `≤ 1 / q ^ k` over `ZMod q`. -/
theorem probability_icBatchForgeFieldAdvGame_le {q k : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s : ZMod q) (adv : BatchSignature q k → ProbComp (BatchSignature q k)) :
    Pr[icBatchForgeFieldAdvGame q k s adv] ≤ 1 / ((q ^ k : ℕ) : ℝ) := by
  have h := eval_icBatchForgeFieldAdvGame_le s adv
  have hpos : q ^ k ≠ 0 := pow_ne_zero k (Fact.out : Nat.Prime q).pos.ne'
  rw [one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos)) h

/-- **`k`-fold adaptive unforgeability (`b : Fin k → (ZMod q)ˣ`)**: any adaptive adversary succeeds
with probability at most `((q - 1) ^ k)⁻¹` in `ℝ≥0∞`. -/
theorem eval_icBatchForgeUnitsAdvGame_le {q k : ℕ} [NeZero q] [Fact (Nat.Prime q)] (s : ZMod q)
    (adv : BatchSignature q k → ProbComp (BatchSignature q k)) :
    (ProbComp.eval (icBatchForgeUnitsAdvGame q k s adv)) true ≤ (((q - 1) ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold icBatchForgeUnitsAdvGame
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  apply Cslib.Probability.PMF.bind_apply_le_on_support
  intro masks _
  apply Cslib.Probability.PMF.bind_apply_le_on_support
  intro sig' _
  rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
  have hsub :
      {b : Fin k → (ZMod q)ˣ |
        sig'.val ≠ s ∧
          BatchVerify sig' (fun j => ⟨(b j).val, s + masks j * (b j).val⟩)}.Subsingleton := by
    intro b₁ hb₁ b₂ hb₂
    have heq := @batch_forging_subsingleton q k _ ⟨s, masks⟩ sig'
      (fun j => (b₁ j).val) hb₁ (fun j => (b₂ j).val) hb₂
    ext j
    exact congrFun heq j
  have hle := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton hsub
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card_units] using hle

/-- Real-valued `k`-fold adaptive unforgeability bound `≤ 1 / (q - 1) ^ k` over `(ZMod q)ˣ`. -/
theorem probability_icBatchForgeUnitsAdvGame_le {q k : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (s : ZMod q) (adv : BatchSignature q k → ProbComp (BatchSignature q k)) :
    Pr[icBatchForgeUnitsAdvGame q k s adv] ≤ 1 / (((q - 1) ^ k : ℕ) : ℝ) := by
  have h := eval_icBatchForgeUnitsAdvGame_le s adv
  have hpos : (q - 1) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.sub_ne_zero_of_lt (Fact.out : Nat.Prime q).one_lt)
  rw [one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos)) h

/-! ### 3. Dealer-to-Intermediary consistency check (honest `I, R`, corrupt `D`) -/

/-- Receiver acceptance predicate in the Rabin–Ben-Or dealer consistency check: on primary
`(sig, check)`, auxiliary signature `aux`, auxiliary tag `auxTag`, and challenge `d`, checks
`(aux.val + d * sig.val) + (aux.mask + d * sig.mask) * check.key = auxTag + d * check.tag`. -/
def dealerCheckAccept {q : ℕ} (sig aux : Signature q) (check : CheckVec q)
    (auxTag d : ZMod q) : Bool :=
  decide ((⟨check.key, auxTag + d * check.tag⟩ : CheckVec q).Verify
    ⟨aux.val + d * sig.val, aux.mask + d * sig.mask⟩)

/-- Interactive dealer consistency-check game: `I` picks uniform `d ← $ᵗ ZMod q` and `R` evaluates
`dealerCheckAccept sig aux check auxTag d`. -/
noncomputable def dealerCheckGame (q : ℕ) [NeZero q] (sig aux : Signature q)
    (check : CheckVec q) (auxTag : ZMod q) : ProbComp Bool := do
  let d ← $ᵗ ZMod q
  return dealerCheckAccept sig aux check auxTag d

/-- **Consistency-check completeness**: if both the primary `(sig, check)` and auxiliary
`(aux, ⟨check.key, auxTag⟩)` pairs satisfy `Verify`, `dealerCheckGame` accepts with
probability `1`. -/
theorem eval_dealerCheckGame_honest {q : ℕ} [NeZero q] (sig aux : Signature q)
    (check : CheckVec q) (auxTag : ZMod q)
    (hprim : check.Verify sig) (haux : (⟨check.key, auxTag⟩ : CheckVec q).Verify aux) :
    (ProbComp.eval (dealerCheckGame q sig aux check auxTag)) true = 1 := by
  have hall : ∀ d : ZMod q, dealerCheckAccept sig aux check auxTag d = true := by
    intro d
    simp only [dealerCheckAccept, CheckVec.Verify]
    refine decide_eq_true ?_
    have hp : sig.val + sig.mask * check.key = check.tag := hprim
    have ha : aux.val + aux.mask * check.key = auxTag := haux
    calc (aux.val + d * sig.val) + (aux.mask + d * sig.mask) * check.key
        = (aux.val + aux.mask * check.key) + d * (sig.val + sig.mask * check.key) := by ring
      _ = auxTag + d * check.tag := by rw [ha, hp]
  simp only [dealerCheckGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    hall, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

/-- **Consistency-check zero-knowledge against corrupt `R`**: when `D` and `I` are honest
(`check.Verify sig`, uniform `(s₀, y₀)`, `auxTag = s₀ + y₀ * check.key`, `d ← $ᵗ ZMod q`),
`R`'s view `(auxTag, d, ⟨s₀ + d * sig.val, y₀ + d * sig.mask⟩)` equals a simulator sampling
`(d, s₁, y₁)` uniformly and computing `auxTag = s₁ + y₁ * check.key - d * check.tag`. -/
theorem eval_dealerCheckTranscript_eq {q : ℕ} [NeZero q] (sig : Signature q)
    (check : CheckVec q) (hprim : check.Verify sig) :
    (ProbComp.eval do
      let s₀ ← $ᵗ ZMod q
      let y₀ ← $ᵗ ZMod q
      let d ← $ᵗ ZMod q
      let sig₁ : Signature q := ⟨s₀ + d * sig.val, y₀ + d * sig.mask⟩
      return (s₀ + y₀ * check.key, d, sig₁)) =
    (ProbComp.eval do
      let d ← $ᵗ ZMod q
      let s₁ ← $ᵗ ZMod q
      let y₁ ← $ᵗ ZMod q
      return (s₁ + y₁ * check.key - d * check.tag, d, (⟨s₁, y₁⟩ : Signature q))) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  conv_lhs =>
    arg 2
    ext s₀
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg (PMF.uniformOfFintype (ZMod q)).bind (funext fun d => ?_)
  have hid : ∀ s₁ y₁ : ZMod q,
      (s₁ - d * sig.val) + (y₁ - d * sig.mask) * check.key =
        s₁ + y₁ * check.key - d * check.tag := by
    intro s₁ y₁
    have hp : sig.val + sig.mask * check.key = check.tag := hprim
    calc (s₁ - d * sig.val) + (y₁ - d * sig.mask) * check.key
        = s₁ + y₁ * check.key - d * (sig.val + sig.mask * check.key) := by ring
      _ = s₁ + y₁ * check.key - d * check.tag := by rw [hp]
  calc (PMF.uniformOfFintype (ZMod q)).bind (fun s₀ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y₀ =>
          PMF.pure (s₀ + y₀ * check.key, d,
            (⟨s₀ + d * sig.val, y₀ + d * sig.mask⟩ : Signature q)))
      = (PMF.uniformOfFintype (ZMod q)).bind (fun s₁ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y₀ =>
            PMF.pure (s₁ - d * sig.val + y₀ * check.key, d,
              (⟨s₁, y₀ + d * sig.mask⟩ : Signature q))) := by
          rw [← Cslib.Probability.PMF.uniformOfFintype_bind_sub_right (d * sig.val)]
          simp [sub_add_cancel]
    _ = (PMF.uniformOfFintype (ZMod q)).bind (fun s₁ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun y₁ =>
            PMF.pure (s₁ + y₁ * check.key - d * check.tag, d, (⟨s₁, y₁⟩ : Signature q))) := by
          refine congrArg (PMF.uniformOfFintype (ZMod q)).bind (funext fun s₁ => ?_)
          rw [← Cslib.Probability.PMF.uniformOfFintype_bind_sub_right (d * sig.mask)]
          refine congrArg (PMF.uniformOfFintype (ZMod q)).bind (funext fun y₁ => ?_)
          simp only [sub_add_cancel, hid s₁ y₁]

/-- **Exact dishonest-dealer detection**: if `¬ check.Verify sig`
(`sig.val + sig.mask * check.key ≠ check.tag`), then for ANY auxiliary choices `(aux, auxTag)`
by corrupt `D`, at most one challenge `d` passes (the unique root `d₀`), so `dealerCheckGame`
accepts with exact probability `q⁻¹`. -/
theorem eval_dealerCheckGame_cheat_eq {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (sig aux : Signature q) (check : CheckVec q) (auxTag : ZMod q)
    (hcheat : ¬ check.Verify sig) :
    (ProbComp.eval (dealerCheckGame q sig aux check auxTag)) true = (q : ℝ≥0∞)⁻¹ := by
  have hne : sig.val + sig.mask * check.key - check.tag ≠ 0 := sub_ne_zero.mpr hcheat
  let err : ZMod q := sig.val + sig.mask * check.key - check.tag
  let rhs : ZMod q := auxTag - (aux.val + aux.mask * check.key)
  let d₀ : ZMod q := rhs * err⁻¹
  have hiff : ∀ d : ZMod q, dealerCheckAccept sig aux check auxTag d = decide (d₀ = d) := by
    intro d
    simp only [dealerCheckAccept]
    rw [decide_eq_decide]
    have heq :
        ((⟨check.key, auxTag + d * check.tag⟩ : CheckVec q).Verify
          ⟨aux.val + d * sig.val, aux.mask + d * sig.mask⟩) ↔
          d * err = rhs := by
      simp only [CheckVec.Verify]
      constructor
      · intro h
        calc d * err
            = ((aux.val + d * sig.val) + (aux.mask + d * sig.mask) * check.key) -
                (aux.val + aux.mask * check.key) - d * check.tag := by simp only [err]; ring
          _ = (auxTag + d * check.tag) - (aux.val + aux.mask * check.key) - d * check.tag := by
              rw [h]
          _ = rhs := by simp only [rhs]; ring
      · intro h
        calc (aux.val + d * sig.val) + (aux.mask + d * sig.mask) * check.key
            = (aux.val + aux.mask * check.key) + d * err + d * check.tag := by
              simp only [err]; ring
          _ = (aux.val + aux.mask * check.key) + rhs + d * check.tag := by rw [h]
          _ = auxTag + d * check.tag := by simp only [rhs]; ring
    rw [heq]
    constructor
    · intro hd
      calc d₀ = (d * err) * err⁻¹ := by simp only [d₀, hd]
        _ = d := by rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    · intro hd
      rw [← hd]
      simp only [d₀]
      rw [mul_comm rhs _, mul_comm err⁻¹ rhs, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  simp only [dealerCheckGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hiff]
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true d₀, ZMod.card]

/-- Catching probability in `ℝ≥0∞`: a dishonest dealer (`¬ check.Verify sig`) is rejected by `R`
with exact probability `1 - q⁻¹`. -/
theorem eval_dealerCheckGame_cheat_false {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (sig aux : Signature q) (check : CheckVec q) (auxTag : ZMod q)
    (hcheat : ¬ check.Verify sig) :
    (ProbComp.eval (dealerCheckGame q sig aux check auxTag)) false = 1 - (q : ℝ≥0∞)⁻¹ := by
  have hsum := Cslib.Probability.PMF.apply_true_add_apply_false
    (ProbComp.eval (dealerCheckGame q sig aux check auxTag))
  rw [eval_dealerCheckGame_cheat_eq sig aux check auxTag hcheat] at hsum
  have hne : (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).pos.ne')
  exact (ENNReal.add_sub_cancel_left hne).symm.trans (congrArg (· - (q : ℝ≥0∞)⁻¹) hsum)

/-- Real-valued dishonest-dealer detection probability `= 1 - 1 / q`. -/
theorem probability_dealerCheckGame_caught {q : ℕ} [NeZero q] [Fact (Nat.Prime q)]
    (sig aux : Signature q) (check : CheckVec q) (auxTag : ZMod q)
    (hcheat : ¬ check.Verify sig) :
    ((ProbComp.eval (dealerCheckGame q sig aux check auxTag)) false).toReal = 1 - 1 / (q : ℝ) := by
  rw [eval_dealerCheckGame_cheat_false sig aux check auxTag hcheat]
  have hle : (q : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr (Fact.out : Nat.Prime q).pos)
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

end Cslib.Crypto.Protocols.MPC.ICSignature
