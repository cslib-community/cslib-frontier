/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.SliceHelpers
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.Positivity

/-!
# `IND$-CPA` `BF-ROM` Security of Salted Stream-Mask + Universal-Hash AEAD

This module proves the unconditional `(P, T)`-`BF-ROM` `IND$-CPA` bound for `SaltedPolyAEAD`.
Because fresh nonces are enforced by the experiment and every fresh encryption derives independent
uniform `(pad, authKey, tagMask)` values from the salted oracle slice, the blind `IND$-CPA`
advantage is identically zero for every hash function `hash` and all finite additive commutative
groups `Msg` and `Tag`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPolyAEAD.bfrom_saltedPolyAEAD_indCpa_le`: unconditional `(P, T)`-
  `BF-ROM` bound `P / (|Salt| * |K|) + ((q + 1) * T) / |K|`.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyAEAD

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section BlindIndCpa

variable {Salt K N AD Msg HK Tag State : Type} [AddCommGroup Msg] [AddCommGroup Tag]

private def cpaCt (hash : HK → AD × Msg → Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag) (iv : N) (ad : AD) (m : Msg) :
    PolyAEADCiphertext N AD Msg Tag :=
  let c := m + (f (.pad, iv)).pad
  ⟨iv, ad, c, hash (f (.authKey, iv)).authKey (ad, c) + (f (.tagMask, iv)).tagMask⟩

private noncomputable def hitCpaLoop [DecidableEq Salt] [DecidableEq K]
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) (k : K) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ℕ → List N → Option (State × Option (PolyAEADCiphertext N AD Msg Tag)) → ProbComp Bool
  | 0, _, st =>
    Prod.snd <$> (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
  | r' + 1, used, st => open scoped Classical in do
    let vh ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if vh.2 then return true
    else match vh.1 with
      | .inr _ => pure false
      | .inl (iv, ad, m, st') =>
        if iv ∈ used then hitCpaLoop hash H f a k B r' used (some (st', none))
        else hitCpaLoop hash H f a k B r' (iv :: used) (some (st', some (cpaCt hash f iv ad m)))

private theorem hitCpaLoop_zero [DecidableEq Salt] [DecidableEq K]
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) (k : K) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State)
    (used : List N) (st : Option (State × Option (PolyAEADCiphertext N AD Msg Tag))) :
    hitCpaLoop hash H f a k B 0 used st =
      evalFlag H a k false (B (a, st)) (fun _ => pure false) := by
  unfold hitCpaLoop evalFlag
  rw [map_eq_pure_bind]
  exact congrArg (_ >>= ·) (funext fun ⟨_, hit⟩ => by cases hit <;> rfl)

private noncomputable def cpaHitCont
    (hash : HK → AD × Msg → Tag) (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (used : List N)
    (next : List N → Option (State × Option (PolyAEADCiphertext N AD Msg Tag)) → ProbComp Bool) :
    (N × AD × Msg × State) ⊕ Bool → ProbComp Bool
  | .inr _ => pure false
  | .inl (iv, ad, m, st') => open scoped Classical in
    if iv ∈ used then next used (some (st', none))
    else next (iv :: used) (some (st', some (cpaCt hash f iv ad m)))

private theorem sum_hitCpaLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) {B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (PolyAEADCiphertext N AD Msg Tag))),
      ∑ k : K, Pr[hitCpaLoop hash H f a k B r used st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, used, st => by
    simp_rw [hitCpaLoop_zero]
    simpa using sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, used, st => by
    let step (k : K) := cpaHitCont hash f used (hitCpaLoop hash H f a k B r')
    refine (sum_evalFlag_le H a (hB (a, st)) step (C := (((r' + 1) * T : ℕ) : ℝ))
      fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [step, cpaHitCont, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl _ =>
      dsimp only [step, cpaHitCont]
      split_ifs
      · exact sum_hitCpaLoop_le hash H f a hB r' _ _
      · exact sum_hitCpaLoop_le hash H f a hB r' _ _

private noncomputable def blindCpaRaw
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State)
    (fPad : N → Msg) (fKey : N → HK) (fMask : N → Tag) :
    ℕ → List N → Option (State × Option (PolyAEADCiphertext N AD Msg Tag)) → ProbComp Bool
  | 0, _, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => open scoped Classical in do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl (iv, ad, m, st') =>
      if iv ∈ used then blindCpaRaw hash H a B fPad fKey fMask r' used (some (st', none))
      else
        let c := m + fPad iv
        let ct : PolyAEADCiphertext N AD Msg Tag := ⟨iv, ad, c, hash (fKey iv) (ad, c) + fMask iv⟩
        blindCpaRaw hash H a B fPad fKey fMask r' (iv :: used) (some (st', some ct))

private noncomputable abbrev blindCpaRealLoop
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ℕ → List N → Option (State × Option (PolyAEADCiphertext N AD Msg Tag)) → ProbComp Bool :=
  blindCpaRaw hash H a B
    (fun iv => (f (.pad, iv)).pad)
    (fun iv => (f (.authKey, iv)).authKey)
    (fun iv => (f (.tagMask, iv)).tagMask)

private noncomputable def cpaRealCont
    (hash : HK → AD × Msg → Tag) (a : Salt) (k : K)
    (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State)
    (r' : ℕ) (used : List N) :
    (N × AD × Msg × State) ⊕ Bool →
      ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool
  | .inr b => pure b
  | .inl (iv, ad, m, st') => open scoped Classical in
    if iv ∈ used then polyAEADCpaRealLoop hash a k B r' used (some (st', none))
    else do
      let oPad ← ProbOracleComp.query (a, k, (.pad, iv))
      let oKey ← ProbOracleComp.query (a, k, (.authKey, iv))
      let oMask ← ProbOracleComp.query (a, k, (.tagMask, iv))
      let c := m + oPad.pad
      let ct : PolyAEADCiphertext N AD Msg Tag :=
        ⟨iv, ad, c, hash oKey.authKey (ad, c) + oMask.tagMask⟩
      polyAEADCpaRealLoop hash a k B r' (iv :: used) (some (st', some ct))

private noncomputable def cpaBlindCont
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State)
    (r' : ℕ) (used : List N) :
    (N × AD × Msg × State) ⊕ Bool →
      ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool
  | .inr b => pure b
  | .inl (iv, ad, m, st') => open scoped Classical in
    ProbOracleComp.sample <|
      if iv ∈ used then blindCpaRealLoop hash H f a B r' used (some (st', none))
      else blindCpaRealLoop hash H f a B r' (iv :: used)
        (some (st', some (cpaCt hash f iv ad m)))

private theorem abs_cpaRealLoop_plant_sub_blind_le [DecidableEq Salt] [DecidableEq K]
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) (k : K) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (PolyAEADCiphertext N AD Msg Tag))),
      |Pr[(polyAEADCpaRealLoop hash a k B r used st).run
            fun x => pure (plantOracle a k H f x)] -
        Pr[blindCpaRealLoop hash H f a B r used st]| ≤
        Pr[hitCpaLoop hash H f a k B r used st]
  | 0, used, st => by
    let c : (N × AD × Msg × State) ⊕ Bool →
        ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have h0 : Pr[blindCpaRealLoop hash H f a B 0 used st] =
        Pr[(B (a, st) >>= c).run fun x => pure (H x)] := by
      dsimp only [blindCpaRealLoop]
      rw [blindCpaRaw, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by cases r <;> simp [c]))
    rw [polyAEADCpaRealLoop, h0, hitCpaLoop_zero]
    exact abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c]
  | r' + 1, used, st => by
    classical
    let cReal := cpaRealCont hash a k B r' used
    let cBlind := cpaBlindCont hash H f a B r' used
    let hStep := cpaHitCont hash f used (hitCpaLoop hash H f a k B r')
    have ha : polyAEADCpaRealLoop hash a k B (r' + 1) used st = B (a, st) >>= cReal :=
      congrArg (B (a, st) >>= ·) (funext fun r => by cases r <;> simp [cReal, cpaRealCont])
    have hb : Pr[blindCpaRealLoop hash H f a B (r' + 1) used st] =
        Pr[(B (a, st) >>= cBlind).run fun x => pure (H x)] := by
      dsimp only [blindCpaRealLoop]
      rw [blindCpaRaw, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by
        cases r <;> simp [cBlind, cpaBlindCont, cpaCt]))
    have hhit : evalFlag H a k false (B (a, st)) hStep =
        hitCpaLoop hash H f a k B (r' + 1) used st := by
      rw [evalFlag, hitCpaLoop]
      refine congrArg (_ >>= ·) (funext fun vh => ?_)
      cases vh.2
      · cases vh.1 <;> rfl
      · rfl
    rw [ha, hb, ← hhit]
    refine abs_plant_step_le H f a k cReal cBlind hStep fun resp => ?_
    cases resp with
    | inr _ => simp [cReal, cpaRealCont, cBlind, cpaBlindCont, hStep, cpaHitCont]
    | inl _ =>
      dsimp only [cReal, cpaRealCont, cBlind, cpaBlindCont, hStep, cpaHitCont]
      split_ifs
      · simpa [run_sample] using
          abs_cpaRealLoop_plant_sub_blind_le hash H f a k B r' used _
      · simpa [cpaCt, plantOracle, run_bind, run_query, run_sample] using
          abs_cpaRealLoop_plant_sub_blind_le hash H f a k B r' _ _

private theorem cpaCylAvg_eq_ideal
    [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (fKey : N → HK) (a : Salt) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (PolyAEADCiphertext N AD Msg Tag)))
      (J : Finset N) (zP : N → Msg) (zT : N → Tag),
      (∀ iv, iv ∈ J ↔ iv ∈ used) →
      cpaCylAvg J zP zT (fun fPad fMask =>
        Pr[blindCpaRaw hash H a B fPad fKey fMask r used st]) =
        (1 / (Fintype.card Msg : ℝ) ^ J.card) * (1 / (Fintype.card Tag : ℝ) ^ J.card) *
          Pr[(polyAEADCpaIdealLoop a B r used st).run fun x => pure (H x)]
  | 0, used, st, J, zP, zT, _ => by
    have hconst (fPad : N → Msg) (fMask : N → Tag) :
        Pr[blindCpaRaw hash H a B fPad fKey fMask 0 used st] =
          Pr[(polyAEADCpaIdealLoop a B 0 used st).run fun x => pure (H x)] := by
      simp only [blindCpaRaw, polyAEADCpaIdealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
    simp_rw [hconst]
    exact cpaCylAvg_const J zP zT _
  | r' + 1, used, st, J, zP, zT, hJ => by
    classical
    let realCont : (N × AD × Msg × State) ⊕ Bool → (N → Msg) → (N → Tag) → ProbComp Bool
      | .inr b, _, _ => pure b
      | .inl (iv, ad, m, st'), fPad, fMask =>
        if iv ∈ used then blindCpaRaw hash H a B fPad fKey fMask r' used (some (st', none))
        else blindCpaRaw hash H a B fPad fKey fMask r' (iv :: used)
          (some (st', some ⟨iv, ad, m + fPad iv, hash (fKey iv) (ad, m + fPad iv) + fMask iv⟩))
    let idealCont : (N × AD × Msg × State) ⊕ Bool → ProbComp Bool
      | .inr b => pure b
      | .inl (iv, ad, _, st') =>
        if iv ∈ used then
          (polyAEADCpaIdealLoop a B r' used (some (st', none))).run fun x => pure (H x)
        else ProbComp.uniform Msg >>= fun c => ProbComp.uniform Tag >>= fun t =>
          (polyAEADCpaIdealLoop a B r' (iv :: used) (some (st', some ⟨iv, ad, c, t⟩))).run
            fun x => pure (H x)
    have hr (fPad : N → Msg) (fMask : N → Tag) :
        blindCpaRaw hash H a B fPad fKey fMask (r' + 1) used st =
          ((B (a, st)).run fun x => pure (H x)) >>= fun resp => realCont resp fPad fMask :=
      congrArg (_ >>= ·) (funext fun
        | .inr _ => rfl
        | .inl (iv, ad, m, st') => by by_cases hmem : iv ∈ used <;> simp [realCont, hmem])
    have hi : (polyAEADCpaIdealLoop a B (r' + 1) used st).run (fun x => pure (H x)) =
        ((B (a, st)).run fun x => pure (H x)) >>= idealCont :=
      (run_bind _ _ _).trans <| congrArg (_ >>= ·) (funext fun
        | .inr _ => rfl
        | .inl (iv, ad, _, st') => by
          by_cases hmem : iv ∈ used <;> simp [idealCont, hmem, run_bind, run_sample])
    simp_rw [hr, hi]
    refine cpaCylAvg_sample_eq J zP zT ((B (a, st)).run fun x => pure (H x)) realCont idealCont
      fun
      | .inr b => by simpa [realCont, idealCont] using cpaCylAvg_const J zP zT _
      | .inl (iv, ad, m, st') => by
        by_cases hmem : iv ∈ used
        · simpa only [realCont, idealCont, hmem, ↓reduceIte] using
            cpaCylAvg_eq_ideal hash H fKey a B r' used (some (st', none)) J zP zT hJ
        · have hiv : iv ∉ J := fun h => hmem ((hJ iv).mp h)
          have hJ' (x : N) : x ∈ insert iv J ↔ x ∈ iv :: used := by simp [hJ x]
          simpa only [realCont, idealCont, hmem, ↓reduceIte] using
            cpaCylAvg_fresh_shift_eq J zP zT hiv m (fun c => hash (fKey iv) (ad, c))
              (fun c t fPad fMask => blindCpaRaw hash H a B fPad fKey fMask r' (iv :: used)
                (some (st', some ⟨iv, ad, c, t⟩)))
              (fun c t => (polyAEADCpaIdealLoop a B r' (iv :: used)
                (some (st', some ⟨iv, ad, c, t⟩))).run fun x => pure (H x))
              fun uP uT => cpaCylAvg_eq_ideal hash H fKey a B r' (iv :: used)
                (some (st', some ⟨iv, ad, m + uP, hash (fKey iv) (ad, m + uP) + uT⟩))
                (insert iv J) (Function.update zP iv uP) (Function.update zT iv uT) hJ'

private theorem avg_blindCpa_eq_ideal
    [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) (q : ℕ) :
    ∑ f : PolyAEADInput N → PolyAEADOut Msg HK Tag,
      (uniformOracle (PolyAEADInput N) (PolyAEADOut Msg HK Tag) f).toReal *
        Pr[blindCpaRealLoop hash H f a B q [] none] =
      Pr[(polyAEADCpaIdealLoop a B q [] none).run fun x => pure (H x)] := by
  rw [sum_uniformOracle_polyAEADInput_eq
    (fun fPad fKey fMask => Pr[blindCpaRaw hash H a B fPad fKey fMask q [] none])]
  have hinner (fKey : N → HK) :
      ∑ fPad : N → Msg, (uniformOracle N Msg fPad).toReal *
        ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
          Pr[blindCpaRaw hash H a B fPad fKey fMask q [] none] =
        Pr[(polyAEADCpaIdealLoop a B q [] none).run fun x => pure (H x)] := by
    simpa [cpaCylAvg_empty] using cpaCylAvg_eq_ideal hash H fKey a B q [] none ∅
      (fun _ => 0) (fun _ => 0) (by simp)
  rw [Finset.sum_congr rfl fun _ _ => Finset.mul_sum .., Finset.sum_comm]
  simp_rw [mul_left_comm (uniformOracle N Msg _).toReal, ← Finset.mul_sum, hinner,
    ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

end BlindIndCpa

/-! ### Main `BF-ROM` `IND$-CPA` Theorem -/

/-- **Unconditional `(P, T)`-`BF-ROM` `IND$-CPA` Bound for `SaltedPolyAEAD`.** Valid for all
`P, q, T : Nat` without any universal-hash assumption on `hash`. -/
public theorem bfrom_saltedPolyAEAD_indCpa_le
    {Salt K N AD Msg HK Tag State : Type} {P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag)
    (O : BitFixingOracle (PolyAEADDomain Salt K N) (PolyAEADOut Msg HK Tag) P)
    (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (polyAEADCpaRealExp hash q) B)
      (bfromGame O (polyAEADCpaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let : Fintype (PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag) := Pi.instFintype
  have heq := bfrom_salted_adv_eq_avg O
    (fun a k => polyAEADCpaRealLoop hash a k B q [] none)
    (fun a => polyAEADCpaIdealLoop a B q [] none)
  simp only [bfromGame, polyAEADCpaRealExp, polyAEADCpaIdealExp] at heq ⊢
  rw [heq]
  simpa using bfrom_slice_avg_le (err := 0) O
    (fun a k H => Pr[(polyAEADCpaRealLoop hash a k B q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[blindCpaRealLoop hash H f a B q [] none])
    (fun a k H f => Pr[hitCpaLoop hash H f a k B q [] none])
    (fun a H => Pr[(polyAEADCpaIdealLoop a B q [] none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => abs_cpaRealLoop_plant_sub_blind_le hash H f a k B q [] none)
    (fun a H f => sum_hitCpaLoop_le hash H f a hB q [] none)
    (fun a H => by simp [avg_blindCpa_eq_ideal hash H a B q])

end Cslib.Crypto.AIROM.SaltedPolyAEAD
