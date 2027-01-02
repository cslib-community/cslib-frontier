/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slice-Planting and Key-Hit Helpers for `SaltedPolyAEAD` `INT-CTXT`

Internal definitions and lemmas isolating the `(a, k)`-slice planting and `dec`-returns-`none`
hit-counting reductions used by `CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IntCtxt`.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyAEAD

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

namespace IntCtxtInternal

variable {Salt K N AD Msg HK Tag State : Type} [AddCommGroup Msg] [AddCommGroup Tag]

/-- Ciphertext produced by the key-hit `INT-CTXT` loop on a fresh nonce. -/
private def intCt (hash : HK → AD × Msg → Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag) (iv : N) (ad : AD) (m : Msg) :
    PolyAEADCiphertext N AD Msg Tag :=
  let c := m + (f (.pad, iv)).pad
  ⟨iv, ad, c, hash (f (.authKey, iv)).authKey (ad, c) + (f (.tagMask, iv)).tagMask⟩

/-- Verification predicate checking whether `ct` is an unlogged valid forgery. -/
@[expose] public noncomputable def intDecOk (hash : HK → AD × Msg → Tag)
    (fKey : N → HK) (fMask : N → Tag)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct : PolyAEADCiphertext N AD Msg Tag) : Bool :=
  open scoped Classical in
  decide (ct ∉ log ∧ ct.tag = hash (fKey ct.nonce) (ct.ad, ct.body) + fMask ct.nonce)

omit [AddCommGroup Msg] in
/-- Classical characterization of `intDecOk`. -/
public theorem intDecOk_eq_true_iff (hash : HK → AD × Msg → Tag)
    (fKey : N → HK) (fMask : N → Tag)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct : PolyAEADCiphertext N AD Msg Tag) :
    intDecOk hash fKey fMask log ct = true ↔
      ct ∉ log ∧ ct.tag = hash (fKey ct.nonce) (ct.ad, ct.body) + fMask ct.nonce := by
  simp [intDecOk]

/-- Continuation for the key-hit loop. -/
private noncomputable def intHitCont
    (hash : HK → AD × Msg → Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (next : List (PolyAEADCiphertext N AD Msg Tag) →
      Option (State × PolyAEADReply N AD Msg Tag) → ProbComp Bool) :
    PolyAEADQuery N AD Msg Tag State ⊕ Bool → ProbComp Bool
  | .inr _ => pure false
  | .inl (.enc iv ad m st') => open scoped Classical in
    if iv ∈ log.map PolyAEADCiphertext.nonce then next log (some (st', .inl none))
    else
      let ct := intCt hash f iv ad m
      next (ct :: log) (some (st', .inl (some ct)))
  | .inl (.dec _ st') => next log (some (st', .inr none))

/-- Key-hit event loop tracking whether the adversary queries slice `(a, k)` during `INT-CTXT`. -/
public noncomputable def hitIntLoop [DecidableEq Salt] [DecidableEq K]
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) (k : K) (B : PolyAEADOnline Salt K N AD Msg HK Tag State) :
    ℕ → List (PolyAEADCiphertext N AD Msg Tag) →
      Option (State × PolyAEADReply N AD Msg Tag) → ProbComp Bool
  | 0, _, _ => pure false
  | r' + 1, log, st => do
    let vh ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if vh.2 then return true
    else intHitCont hash f log (hitIntLoop hash H f a k B r') vh.1

/-- Sum over keys `k` of the key-hit probability is bounded by `r * T`. -/
public theorem sum_hitIntLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) {B : PolyAEADOnline Salt K N AD Msg HK Tag State}
    (hB : ∀ st, (B (a, st)).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (PolyAEADCiphertext N AD Msg Tag))
      (st : Option (State × PolyAEADReply N AD Msg Tag)),
      ∑ k : K, Pr[hitIntLoop hash H f a k B r log st] ≤ ((r * T : ℕ) : ℝ)
  | 0, _, _ => by simp [hitIntLoop]
  | r' + 1, log, st => by
    refine (sum_evalFlag_le H a (hB st)
      (fun k => intHitCont hash f log (hitIntLoop hash H f a k B r'))
      (C := ((r' * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        rw [Nat.succ_mul]
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [intHitCont, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl qry => cases qry with
      | dec _ _ => exact sum_hitIntLoop_le hash H f a hB r' log _
      | enc _ _ _ _ =>
        dsimp only [intHitCont]
        split_ifs
        · exact sum_hitIntLoop_le hash H f a hB r' _ _
        · exact sum_hitIntLoop_le hash H f a hB r' _ _

/-- Continuation for the blind `INT-CTXT` loop. -/
private noncomputable def intBlindCont
    (hash : HK → AD × Msg → Tag)
    (fPad : N → Msg) (fKey : N → HK) (fMask : N → Tag)
    (log : List (PolyAEADCiphertext N AD Msg Tag)) (won : Bool)
    (next : List (PolyAEADCiphertext N AD Msg Tag) →
      Option (State × PolyAEADReply N AD Msg Tag) → Bool → ProbComp Bool) :
    PolyAEADQuery N AD Msg Tag State ⊕ Bool → ProbComp Bool
  | .inr _ => pure won
  | .inl (.enc iv ad m st') => open scoped Classical in
    if iv ∈ log.map PolyAEADCiphertext.nonce then next log (some (st', .inl none)) won
    else
      let c := m + fPad iv
      let ct : PolyAEADCiphertext N AD Msg Tag := ⟨iv, ad, c, hash (fKey iv) (ad, c) + fMask iv⟩
      next (ct :: log) (some (st', .inl (some ct))) won
  | .inl (.dec ct st') =>
    next log (some (st', .inr none)) (won || intDecOk hash fKey fMask log ct)

/-- Blind `INT-CTXT` loop driven by separated tables `(fPad, fKey, fMask)`. -/
public noncomputable def blindIntRaw
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADOnline Salt K N AD Msg HK Tag State)
    (fPad : N → Msg) (fKey : N → HK) (fMask : N → Tag) :
    ℕ → List (PolyAEADCiphertext N AD Msg Tag) →
      Option (State × PolyAEADReply N AD Msg Tag) → Bool → ProbComp Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won =>
    ((B (a, st)).run fun x => pure (H x)) >>=
      intBlindCont hash fPad fKey fMask log won (blindIntRaw hash H a B fPad fKey fMask r')

private noncomputable def intRealCont
    (hash : HK → AD × Msg → Tag) (a : Salt) (k : K)
    (B : PolyAEADOnline Salt K N AD Msg HK Tag State) (r' : ℕ)
    (log : List (PolyAEADCiphertext N AD Msg Tag)) (won : Bool) :
    PolyAEADQuery N AD Msg Tag State ⊕ Bool →
      ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool
  | .inr _ => pure won
  | .inl (.enc iv ad m st') => open scoped Classical in
      if iv ∈ log.map PolyAEADCiphertext.nonce then
        polyAEADIntCtxtLoop hash a k B r' log (some (st', .inl none)) won
      else do
        let oPad ← ProbOracleComp.query (a, k, (.pad, iv))
        let oKey ← ProbOracleComp.query (a, k, (.authKey, iv))
        let oMask ← ProbOracleComp.query (a, k, (.tagMask, iv))
        let c := m + oPad.pad
        let ct : PolyAEADCiphertext N AD Msg Tag :=
          ⟨iv, ad, c, hash oKey.authKey (ad, c) + oMask.tagMask⟩
        polyAEADIntCtxtLoop hash a k B r' (ct :: log) (some (st', .inl (some ct))) won
  | .inl (.dec ct st') => open scoped Classical in do
      let oKey ← ProbOracleComp.query (a, k, (.authKey, ct.nonce))
      let oMask ← ProbOracleComp.query (a, k, (.tagMask, ct.nonce))
      let ok := decide (ct ∉ log ∧ ct.tag = hash oKey.authKey (ct.ad, ct.body) + oMask.tagMask)
      polyAEADIntCtxtLoop hash a k B r' log (some (st', .inr none)) (won || ok)

/-- Distance between the planted `INT-CTXT` loop and `blindIntRaw` is at most `hitIntLoop`. -/
public theorem abs_intCtxtLoop_plant_sub_blind_le [DecidableEq Salt] [DecidableEq K]
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) (k : K) (B : PolyAEADOnline Salt K N AD Msg HK Tag State) :
    ∀ (r : ℕ) (log : List (PolyAEADCiphertext N AD Msg Tag))
      (st : Option (State × PolyAEADReply N AD Msg Tag)) (won : Bool),
      |Pr[(polyAEADIntCtxtLoop hash a k B r log st won).run
            fun x => pure (plantOracle a k H f x)] -
        Pr[blindIntRaw hash H a B
            (fun iv => (f (.pad, iv)).pad)
            (fun iv => (f (.authKey, iv)).authKey)
            (fun iv => (f (.tagMask, iv)).tagMask) r log st won]| ≤
        Pr[hitIntLoop hash H f a k B r log st]
  | 0, _, _, won => by simp [polyAEADIntCtxtLoop, blindIntRaw, hitIntLoop]
  | r' + 1, log, st, won => by
    classical
    let fPad : N → Msg := fun iv => (f (.pad, iv)).pad
    let fKey : N → HK := fun iv => (f (.authKey, iv)).authKey
    let fMask : N → Tag := fun iv => (f (.tagMask, iv)).tagMask
    let cReal := intRealCont hash a k B r' log won
    let cBlind : PolyAEADQuery N AD Msg Tag State ⊕ Bool →
        ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool :=
      fun resp => ProbOracleComp.sample
        (intBlindCont hash fPad fKey fMask log won
          (blindIntRaw hash H a B fPad fKey fMask r') resp)
    have ha : polyAEADIntCtxtLoop hash a k B (r' + 1) log st won = B (a, st) >>= cReal :=
      congrArg (B (a, st) >>= ·) (funext fun r => by
        cases r with
        | inr _ => rfl
        | inl q => cases q <;> simp [cReal, intRealCont])
    have hb : Pr[blindIntRaw hash H a B fPad fKey fMask (r' + 1) log st won] =
        Pr[(B (a, st) >>= cBlind).run fun x => pure (H x)] := by
      rw [blindIntRaw, run_bind]
      simp [cBlind, run_sample]
    rw [ha, hb, hitIntLoop]
    refine abs_plant_step_le H f a k cReal cBlind
      (intHitCont hash f log (hitIntLoop hash H f a k B r')) fun resp => ?_
    cases resp with
    | inr _ => simp [cReal, intRealCont, cBlind, intBlindCont, intHitCont]
    | inl qry => cases qry with
      | dec _ _ =>
        simpa [cReal, intRealCont, cBlind, intBlindCont, intHitCont, intDecOk, plantOracle,
          run_sample, fKey, fMask] using
          abs_intCtxtLoop_plant_sub_blind_le hash H f a k B r' log _ _
      | enc _ _ _ _ =>
        dsimp only [cReal, intRealCont, cBlind, intBlindCont, intHitCont]
        split_ifs
        · simpa [run_sample] using
            abs_intCtxtLoop_plant_sub_blind_le hash H f a k B r' log _ won
        · simpa [intCt, plantOracle, run_bind, run_query, run_sample, fPad, fKey, fMask] using
            abs_intCtxtLoop_plant_sub_blind_le hash H f a k B r' _ _ won

/-- Latch-free `INT-CTXT` loop computing the disjunction of forgery indicators. -/
@[expose] public noncomputable def intHitCount
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADOnline Salt K N AD Msg HK Tag State)
    (fPad : N → Msg) (fKey : N → HK) (fMask : N → Tag) :
    ℕ → List (PolyAEADCiphertext N AD Msg Tag) →
      Option (State × PolyAEADReply N AD Msg Tag) → ProbComp Bool
  | 0, _, _ => pure false
  | r' + 1, log, st => open scoped Classical in do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr _ => pure false
    | .inl (.enc iv ad m st') =>
      if iv ∈ log.map PolyAEADCiphertext.nonce then
        intHitCount hash H a B fPad fKey fMask r' log (some (st', .inl none))
      else
        let c := m + fPad iv
        let ct : PolyAEADCiphertext N AD Msg Tag := ⟨iv, ad, c, hash (fKey iv) (ad, c) + fMask iv⟩
        intHitCount hash H a B fPad fKey fMask r' (ct :: log) (some (st', .inl (some ct)))
    | .inl (.dec ct st') =>
      let ok := intDecOk hash fKey fMask log ct
      let rest ← intHitCount hash H a B fPad fKey fMask r' log (some (st', .inr none))
      pure (ok || rest)

/-- `blindIntRaw` probability is bounded by `(if won then 1 else 0) + Pr[intHitCount]`. -/
public theorem blindIntRaw_le_hitCount
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADOnline Salt K N AD Msg HK Tag State)
    (fPad : N → Msg) (fKey : N → HK) (fMask : N → Tag) :
    ∀ (r : ℕ) (log : List (PolyAEADCiphertext N AD Msg Tag))
      (st : Option (State × PolyAEADReply N AD Msg Tag)) (won : Bool),
      Pr[blindIntRaw hash H a B fPad fKey fMask r log st won] ≤
        (if won then (1 : ℝ) else 0) +
          Pr[intHitCount hash H a B fPad fKey fMask r log st]
  | 0, _, _, won => by
    cases won
    · simp [blindIntRaw, intHitCount]
    · simp [blindIntRaw, intHitCount]
  | r' + 1, log, st, true => by
    simp only [↓reduceIte]
    linarith [Probability.PMF.toReal_apply_le_one
        (ProbComp.eval (blindIntRaw hash H a B fPad fKey fMask (r' + 1) log st true)) true,
      ENNReal.toReal_nonneg (a := ProbComp.eval
        (intHitCount hash H a B fPad fKey fMask (r' + 1) log st) true)]
  | r' + 1, log, st, false => by
    classical
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [blindIntRaw, intHitCount, ProbComp.eval_bind, ProbComp.eval_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (Probability.PMF.bind_apply_mono_on_support _ true fun resp _ =>
        (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_)
    cases resp with
    | inr _ => simp [intBlindCont]
    | inl qry => cases qry with
      | enc _ _ _ _ =>
        dsimp only [intBlindCont]
        split_ifs
        · simpa using blindIntRaw_le_hitCount hash H a B fPad fKey fMask r' log _ false
        · simpa using blindIntRaw_le_hitCount hash H a B fPad fKey fMask r' _ _ false
      | dec ct st' =>
        simp only [intBlindCont, Bool.false_or]
        cases hok : intDecOk hash fKey fMask log ct with
        | true =>
          have h1 : Pr[intHitCount hash H a B fPad fKey fMask r' log (some (st', .inr none)) >>=
              fun rest => pure (true || rest)] = 1 := by
            rw [ProbComp.probability_bind]
            simpa [Bool.true_or] using Probability.PMF.toReal_true_add_toReal_false _
          have hle := Probability.PMF.toReal_apply_le_one
            (ProbComp.eval (blindIntRaw hash H a B fPad fKey fMask r' log
              (some (st', .inr none)) true)) true
          exact hle.trans_eq h1.symm
        | false =>
          have h0 : Pr[intHitCount hash H a B fPad fKey fMask r' log (some (st', .inr none)) >>=
              fun rest => pure (false || rest)] =
              Pr[intHitCount hash H a B fPad fKey fMask r' log (some (st', .inr none))] := by
            simp [Bool.false_or]
          rw [h0]
          simpa using blindIntRaw_le_hitCount hash H a B fPad fKey fMask r' log
            (some (st', .inr none)) false

end IntCtxtInternal

end Cslib.Crypto.AIROM.SaltedPolyAEAD
