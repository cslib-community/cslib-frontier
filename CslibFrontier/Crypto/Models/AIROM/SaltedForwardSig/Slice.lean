/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
public import CslibFrontier.Crypto.Models.AIROM.Transport
public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Fresh
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Salted Forward-Secure Signatures: Epoch-Slice Programs

This module sets up the single-epoch hybrid step for the past-epoch forgery experiment. It views
the domain `Salt x ((K x E) + (K x (E x M)))` as slices `Salt x K x (E + (E x M))` indexed by the
salt and the epoch key, and splits an `(L + 1)`-epoch run into its epoch-0 slice values (the
epoch-0 signature `s` and the next key `u`) and the remaining `L`-epoch run.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedForwardSig.fsSliceEquiv`: slice view of the oracle domain.
* `Cslib.Crypto.AIROM.SaltedForwardSig.fsShiftOut`, `fsShiftAdv`: shift a forgery (and a forger)
  from an `(L + 1)`-epoch run to the `L`-epoch run after epoch 0.
* `Cslib.Crypto.AIROM.SaltedForwardSig.fsPre`, `fsRealV`, `fsSubV`, `fsFreshPt`, `fsBlindV`,
  `fsHitKey`: the remaining run, the real, shifted, and blind verifications, the claimed fresh
  epoch-0 point, and the epoch-0 key-hit predicate.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.abs_fsRealV_sub_fsBlindV_le`: real and blind verification
  agree unless the verified key equals the planted epoch-0 key.
* `Cslib.Crypto.AIROM.SaltedForwardSig.sum_fsHitKey_le`: at most one epoch-0 key is hit.
* `Cslib.Crypto.AIROM.SaltedForwardSig.prob_fsBlindV_eq`: blind verification splits into an
  epoch-0 fresh-point hit and the shifted sub-run verification.
-/

namespace Cslib.Crypto.AIROM.SaltedForwardSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K E M : Type}

/-! ### Slice View and Shifted Forgers -/

/-- Slice tags: `Sum.inl e` evolves and `Sum.inr (e, m)` signs. -/
public abbrev FSSliceTag (E M : Type) := E ⊕ (E × M)

/-- Slice view `(a, sk, tag)` of the salted forward-signature oracle domain. -/
@[expose] public def fsSliceEquiv : FSDomain Salt K E M ≃ Salt × K × FSSliceTag E M where
  toFun
    | (a, .inl (sk, e)) => (a, sk, .inl e)
    | (a, .inr (sk, em)) => (a, sk, .inr em)
  invFun
    | (a, sk, .inl e) => (a, .inl (sk, e))
    | (a, sk, .inr em) => (a, .inr (sk, em))
  left_inv := by
    rintro ⟨a, ⟨sk, e⟩ | ⟨sk, em⟩⟩
    · rfl
    · rfl
  right_inv := by
    rintro ⟨a, sk, e | em⟩
    · rfl
    · rfl

/-- The slice view of an evolution query. -/
@[simp] public theorem fsSliceEquiv_evolve (a : Salt) (e : E) (sk : K) :
    fsSliceEquiv (a, tagEvolve M e sk) = (a, sk, Sum.inl e) :=
  rfl

/-- The slice view of a signing query. -/
@[simp] public theorem fsSliceEquiv_sign (a : Salt) (e : E) (sk : K) (m : M) :
    fsSliceEquiv (a, tagSign e sk m) = (a, sk, Sum.inr (e, m)) :=
  rfl

/-- Shift a forgery on an `(L + 1)`-epoch run to the `L`-epoch run after epoch 0 (an epoch-0
forgery becomes `none`). -/
@[expose] public def fsShiftOut {L : ℕ} : Option (Fin (L + 1) × M × K) → Option (Fin L × M × K)
  | none => none
  | some (i, m, sigma) =>
    Fin.cases (motive := fun _ => Option (Fin L × M × K)) none (fun j => some (j, m, sigma)) i

/-- Sub-forger on the `L`-epoch run: sample the epoch-0 signature, run `B`, and shift. -/
@[expose] public noncomputable def fsShiftAdv [Fintype K] [Nonempty K] {L : ℕ}
    (B : FSView Salt K (L + 1) →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin (L + 1) × M × K))) :
    FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × M × K))
  | (a, sigs, skL) => do
    let s ← ProbOracleComp.sample ($ᵗ K)
    let out ← B (a, Fin.cons s sigs, skL)
    pure (fsShiftOut out)

/-- `fsShiftAdv` preserves the online query bound. -/
public theorem isQueryBounded_fsShiftAdv [Fintype K] [Nonempty K] {L T : ℕ}
    {B : FSView Salt K (L + 1) →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin (L + 1) × M × K))}
    (hB : ∀ c, (B c).IsQueryBounded T) : ∀ c, (fsShiftAdv B c).IsQueryBounded T
  | (a, sigs, skL) => by
    have h := (IsQueryBounded.sample ($ᵗ K)).bind fun s =>
      (hB (a, Fin.cons s sigs, skL)).bind fun out =>
        OracleComp.IsCostBounded.pure (fsShiftOut out) 0
    simp only [zero_add, add_zero] at h
    exact h

/-! ### Epoch-0 Split of an `(L + 1)`-Epoch Run -/

/-- Outcome of the remaining run: the key schedule of the `L`-epoch run and the forgery. -/
public abbrev FSOutcome (K M : Type) (L : ℕ) := (Fin (L + 1) → K) × Option (Fin (L + 1) × M × K)

variable [DecidableEq Salt] [DecidableEq K] [DecidableEq M] {L : ℕ}

/-- Remaining run after epoch 0, given the epoch-0 signature `s` and the next key `u`. -/
@[expose] public noncomputable def fsPre (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M)
    (B : FSView Salt K (L + 1) →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin (L + 1) × M × K)))
    (a : Salt) (s u : K) :
    ProbOracleComp (fun _ : FSDomain Salt K E M => K) (FSOutcome K M L) := do
  let res ← fsChainM a u (Fin.tail ep) (Fin.tail msg)
  let out ← B (a, Fin.cons s res.1, res.2 (Fin.last L))
  pure (res.2, out)

/-- Real verification of the forgery with epoch-0 key `k`. -/
@[expose] public noncomputable def fsRealV (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M)
    (a : Salt) (k : K) (v : FSOutcome K M L) :
    ProbOracleComp (fun _ : FSDomain Salt K E M => K) Bool :=
  fsVerifyM a ep msg (Fin.cons k v.1) v.2

/-- Verification of the shifted forgery in the `L`-epoch sub-run. -/
@[expose] public noncomputable def fsSubV (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M)
    (a : Salt) (v : FSOutcome K M L) : ProbOracleComp (fun _ : FSDomain Salt K E M => K) Bool :=
  fsVerifyM a (Fin.tail ep) (Fin.tail msg) v.1 (fsShiftOut v.2)

/-- The fresh epoch-0 slice point and value claimed by an epoch-0 forgery on a fresh message. -/
@[expose] public def fsFreshPt (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M)
    (v : FSOutcome K M L) : Option (FSSliceTag E M × K) :=
  match v.2 with
  | none => none
  | some (i, m, sigma) =>
    Fin.cases (motive := fun _ => Option (FSSliceTag E M × K))
      (if m = msg 0 then none else some (Sum.inr (ep 0, m), sigma)) (fun _ => none) i

/-- Blind verification: an epoch-0 forgery is checked against the fresh slice function `f`, and
later forgeries are verified in the sub-run. -/
@[expose] public noncomputable def fsBlindV (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M)
    (a : Salt) (f : FSSliceTag E M → K) (v : FSOutcome K M L) :
    ProbOracleComp (fun _ : Salt × K × FSSliceTag E M => K) Bool :=
  match fsFreshPt ep msg v with
  | some (x, sigma) => pure (decide (f x = sigma))
  | none => reindexProg fsSliceEquiv (fsSubV ep msg a v)

/-- Whether verifying the forgery in `v` reads the slice of the epoch-0 key `k`. -/
@[expose] public def fsHitKey (k : K) (v : FSOutcome K M L) : Bool :=
  match v.2 with
  | none => false
  | some (i, _, _) =>
    Fin.cases (motive := fun _ => Bool) false (fun j => decide (v.1 j.castSucc = k)) i

/-- Reindexing commutes with sequential composition. -/
public theorem reindexProg_bind {D₁ D₂ R α β : Type} (e : D₁ ≃ D₂)
    (p : ProbOracleComp (fun _ : D₁ => R) α) (g : α → ProbOracleComp (fun _ : D₁ => R) β) :
    reindexProg e (p >>= g) = reindexProg e p >>= fun v => reindexProg e (g v) := by
  simp [reindexProg]

/-- Reindexing a pure program is pure. -/
@[simp] public theorem reindexProg_pure {D₁ D₂ R α : Type} (e : D₁ ≃ D₂) (v : α) :
    reindexProg (R := R) e (pure v) = pure v :=
  rfl

private theorem abs_prob_sub_le_one (p q : ProbComp Bool) : |Pr[p] - Pr[q]| ≤ 1 := by
  have h := NNReal.coe_le_one.mpr (Game.advantage_le_one (ProbComp.eval p) (ProbComp.eval q))
  rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h

omit [DecidableEq Salt] in
private theorem fsRealV_succ_eq (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M) (a : Salt)
    (k : K) (keys : Fin (L + 1) → K) (j : Fin L) (m : M) (sigma : K) :
    fsRealV ep msg a k (keys, some (j.succ, m, sigma)) =
      fsVerifyM a (Fin.tail ep) (Fin.tail msg) keys (some (j, m, sigma)) := by
  simp only [fsRealV, fsVerifyM, ← Fin.succ_castSucc, Fin.cons_succ]
  rfl

private theorem abs_fsVerifyM_plant_le (ep : Fin L → E) (msg : Fin L → M) (a : Salt) (k : K)
    (H : Salt × K × FSSliceTag E M → K) (f : FSSliceTag E M → K) (keys : Fin (L + 1) → K)
    (j : Fin L) (m : M) (sigma : K) :
    |Pr[(reindexProg fsSliceEquiv (fsVerifyM a ep msg keys (some (j, m, sigma)))).run
        fun x => pure (plantOracle a k H f x)] -
      Pr[(reindexProg fsSliceEquiv (fsVerifyM a ep msg keys (some (j, m, sigma)))).run
        fun x => pure (H x)]| ≤ if keys j.castSucc = k then 1 else 0 := by
  by_cases hk : keys j.castSucc = k
  · simp only [hk, ↓reduceIte]
    exact abs_prob_sub_le_one _ _
  · simp only [hk, ↓reduceIte]
    have hpl : plantOracle a k H f (a, keys j.castSucc, Sum.inr (ep j, m)) =
        H (a, keys j.castSucc, Sum.inr (ep j, m)) := by
      simp [plantOracle, hk]
    simp only [fsVerifyM, run_reindexProg]
    split_ifs
    · simp
    · simp only [run_bind, run_query, fsSliceEquiv_sign, hpl]
      simp

/-- **Real versus blind verification.** The real verification under the planted oracle and the
blind verification under the original oracle differ only when the verified key is the planted
epoch-0 key. -/
public theorem abs_fsRealV_sub_fsBlindV_le (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M)
    (a : Salt) (k : K) (H : Salt × K × FSSliceTag E M → K) (f : FSSliceTag E M → K) :
    ∀ v : FSOutcome K M L,
      |Pr[(reindexProg fsSliceEquiv (fsRealV ep msg a k v)).run
          fun x => pure (plantOracle a k H f x)] -
        Pr[(fsBlindV ep msg a f v).run fun x => pure (H x)]| ≤ Pr[pure (fsHitKey k v)]
  | (keys, none) => by
    simp [fsRealV, fsBlindV, fsFreshPt, fsSubV, fsVerifyM, fsShiftOut, fsHitKey]
  | (keys, some (i, m, sigma)) => by
    induction i using Fin.cases with
    | zero =>
      by_cases hm : m = msg 0
      · simp [fsRealV, fsBlindV, fsFreshPt, fsSubV, fsVerifyM, fsShiftOut, fsHitKey, hm]
      · have hpl : plantOracle a k H f (a, k, Sum.inr (ep 0, m)) = f (Sum.inr (ep 0, m)) := by
          simp [plantOracle]
        simp only [fsRealV, fsBlindV, fsFreshPt, fsVerifyM, Fin.cases_zero, hm, ↓reduceIte,
          run_reindexProg, run_bind, run_query, Fin.castSucc_zero, Fin.cons_zero,
          fsSliceEquiv_sign, hpl, pure_bind, run_pure, sub_self, abs_zero]
        exact ENNReal.toReal_nonneg
    | succ j =>
      have h := abs_fsVerifyM_plant_le (Fin.tail ep) (Fin.tail msg) a k H f keys j m sigma
      rw [ProbComp.probability_pure]
      simp only [fsBlindV, fsFreshPt, Fin.cases_succ, fsRealV_succ_eq, fsSubV, fsShiftOut,
        fsHitKey, decide_eq_true_eq]
      exact h

omit [DecidableEq Salt] [DecidableEq M] in
/-- At most one epoch-0 key is hit by verifying a fixed forgery. -/
public theorem sum_fsHitKey_le [Fintype K] (v : FSOutcome K M L) :
    ∑ k : K, Pr[(pure (fsHitKey k v) : ProbComp Bool)] ≤ 1 := by
  rcases v with ⟨keys, _ | ⟨i, m, sigma⟩⟩
  · simp [fsHitKey]
  · induction i using Fin.cases with
    | zero => simp [fsHitKey]
    | succ j =>
      simp only [fsHitKey, Fin.cases_succ, ProbComp.probability_pure, decide_eq_true_eq]
      rw [Finset.sum_ite_eq Finset.univ (keys j.castSucc)]
      simp

omit [DecidableEq Salt] [DecidableEq K] in
/-- Every claimed fresh epoch-0 point lies outside the observed slice points. -/
public theorem fsFreshPt_ne (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M)
    (v : FSOutcome K M L) (x : FSSliceTag E M) (t : K) (h : fsFreshPt ep msg v = some (x, t)) :
    x ≠ Sum.inl (ep 0) ∧ x ≠ Sum.inr (ep 0, msg 0) := by
  rcases v with ⟨keys, _ | ⟨i, m, sigma⟩⟩
  · simp [fsFreshPt] at h
  · induction i using Fin.cases with
    | zero =>
      by_cases hm : m = msg 0
      · simp [fsFreshPt, hm] at h
      · simp only [fsFreshPt, Fin.cases_zero, hm, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        rw [← h.1]
        exact ⟨Sum.inr_ne_inl, fun he => hm (by simpa using he)⟩
    | succ j => simp [fsFreshPt] at h

omit [DecidableEq Salt] in
/-- **Blind split.** Blind verification succeeds exactly by a fresh epoch-0 hit or by the shifted
sub-run verification. -/
public theorem prob_fsBlindV_eq (ep : Fin (L + 1) → E) (msg : Fin (L + 1) → M) (a : Salt)
    (f : FSSliceTag E M → K) (H : Salt × K × FSSliceTag E M → K) (v : FSOutcome K M L) :
    Pr[(fsBlindV ep msg a f v).run fun x => pure (H x)] =
      freshHit f (fsFreshPt ep msg v) +
        Pr[(reindexProg fsSliceEquiv (fsSubV ep msg a v)).run fun x => pure (H x)] := by
  rcases hv : fsFreshPt ep msg v with _ | ⟨x, t⟩
  · simp [fsBlindV, hv, freshHit]
  · have hsub : fsSubV ep msg a v = pure false := by
      rcases v with ⟨keys, _ | ⟨i, m, sigma⟩⟩
      · simp [fsFreshPt] at hv
      · induction i using Fin.cases with
        | zero => simp [fsSubV, fsShiftOut, fsVerifyM]
        | succ j => simp [fsFreshPt] at hv
    simp only [fsBlindV, hv, freshHit, hsub, reindexProg_pure, run_pure]
    by_cases hf : f x = t
    · simp [hf]
    · simp [hf]

end Cslib.Crypto.AIROM.SaltedForwardSig
