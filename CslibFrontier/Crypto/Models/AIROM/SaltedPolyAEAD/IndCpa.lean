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
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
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
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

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

private theorem sum_hitCpaLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) {B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (PolyAEADCiphertext N AD Msg Tag))),
      ∑ k : K, Pr[hitCpaLoop hash H f a k B r used st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, used, st => by
    have heq (k : K) : hitCpaLoop hash H f a k B 0 used st =
        evalFlag H a k false (B (a, st)) (fun _ => pure false) := by
      unfold hitCpaLoop evalFlag
      rw [map_eq_pure_bind]
      exact congrArg (_ >>= ·) (funext fun ⟨_, hit⟩ => by
        cases hit
        · rfl
        · rfl)
    simp_rw [heq]
    simpa using sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, used, st => by
    let step (k : K) : (N × AD × Msg × State) ⊕ Bool → ProbComp Bool
      | .inr _ => pure false
      | .inl (iv, ad, m, st') => open scoped Classical in
          if iv ∈ used then hitCpaLoop hash H f a k B r' used (some (st', none))
          else hitCpaLoop hash H f a k B r' (iv :: used) (some (st', some (cpaCt hash f iv ad m)))
    refine (sum_evalFlag_le H a (hB (a, st)) step (C := (((r' + 1) * T : ℕ) : ℝ))
      fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [step, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl _ =>
      dsimp only [step]
      split_ifs
      · exact sum_hitCpaLoop_le hash H f a hB r' _ _
      · exact sum_hitCpaLoop_le hash H f a hB r' _ _

private noncomputable def blindCpaRealLoop
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ℕ → List N → Option (State × Option (PolyAEADCiphertext N AD Msg Tag)) → ProbComp Bool
  | 0, _, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => open scoped Classical in do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl (iv, ad, m, st') =>
      if iv ∈ used then blindCpaRealLoop hash H f a B r' used (some (st', none))
      else blindCpaRealLoop hash H f a B r' (iv :: used) (some (st', some (cpaCt hash f iv ad m)))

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
      rw [blindCpaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by
        cases r
        · simp [c]
        · simp [c]))
    have hh : Pr[hitCpaLoop hash H f a k B 0 used st] =
        Pr[evalFlag H a k false (B (a, st)) fun _ => pure false] := by
      rw [hitCpaLoop, evalFlag, map_eq_pure_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun ⟨_, hit⟩ => by
        cases hit
        · rfl
        · rfl))
    rw [polyAEADCpaRealLoop, h0, hh]
    exact abs_plant_step_le H f a k c c _ fun resp => by
      cases resp
      · simp [c]
      · simp [c]
  | r' + 1, used, st => by
    classical
    let cReal : (N × AD × Msg × State) ⊕ Bool →
        ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool
      | .inr b => pure b
      | .inl (iv, ad, m, st') =>
          if iv ∈ used then polyAEADCpaRealLoop hash a k B r' used (some (st', none))
          else do
            let oPad ← ProbOracleComp.query (a, k, (.pad, iv))
            let oKey ← ProbOracleComp.query (a, k, (.authKey, iv))
            let oMask ← ProbOracleComp.query (a, k, (.tagMask, iv))
            let c := m + oPad.pad
            let ct : PolyAEADCiphertext N AD Msg Tag :=
              ⟨iv, ad, c, hash oKey.authKey (ad, c) + oMask.tagMask⟩
            polyAEADCpaRealLoop hash a k B r' (iv :: used) (some (st', some ct))
    let cBlind : (N × AD × Msg × State) ⊕ Bool →
        ProbOracleComp (fun _ : PolyAEADDomain Salt K N => PolyAEADOut Msg HK Tag) Bool
      | .inr b => pure b
      | .inl (iv, ad, m, st') => ProbOracleComp.sample <|
          if iv ∈ used then blindCpaRealLoop hash H f a B r' used (some (st', none))
          else blindCpaRealLoop hash H f a B r' (iv :: used)
            (some (st', some (cpaCt hash f iv ad m)))
    let hStep : (N × AD × Msg × State) ⊕ Bool → ProbComp Bool
      | .inr _ => pure false
      | .inl (iv, ad, m, st') =>
          if iv ∈ used then hitCpaLoop hash H f a k B r' used (some (st', none))
          else hitCpaLoop hash H f a k B r' (iv :: used) (some (st', some (cpaCt hash f iv ad m)))
    have ha : polyAEADCpaRealLoop hash a k B (r' + 1) used st = B (a, st) >>= cReal :=
      congrArg (B (a, st) >>= ·) (funext fun r => by
        cases r
        · simp [cReal]
        · simp [cReal])
    have hb : Pr[blindCpaRealLoop hash H f a B (r' + 1) used st] =
        Pr[(B (a, st) >>= cBlind).run fun x => pure (H x)] := by
      rw [blindCpaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by
        cases r
        · simp [cBlind]
        · simp [cBlind]))
    rw [ha, hb]
    refine abs_plant_step_le H f a k cReal cBlind hStep fun resp => ?_
    cases resp with
    | inr _ => simp [cReal, cBlind, hStep]
    | inl _ =>
      dsimp only [cReal, cBlind, hStep]
      split_ifs
      · simpa [run_sample] using
          abs_cpaRealLoop_plant_sub_blind_le hash H f a k B r' used _
      · simpa [cpaCt, plantOracle, run_bind, run_query, run_sample] using
          abs_cpaRealLoop_plant_sub_blind_le hash H f a k B r' _ _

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

private theorem blindCpaRealLoop_eq_raw
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (f : PolyAEADInput N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (PolyAEADCiphertext N AD Msg Tag))),
      blindCpaRealLoop hash H f a B r used st =
        blindCpaRaw hash H a B
          (fun iv => (f (.pad, iv)).pad)
          (fun iv => (f (.authKey, iv)).authKey)
          (fun iv => (f (.tagMask, iv)).tagMask) r used st
  | 0, _, _ => rfl
  | r' + 1, used, st => by
    classical
    unfold blindCpaRealLoop blindCpaRaw
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      rcases p with ⟨iv, ad, m, st'⟩
      by_cases hmem : iv ∈ used
      · simp only [hmem, ↓reduceIte]
        exact blindCpaRealLoop_eq_raw hash H f a B r' used _
      · simp only [hmem, ↓reduceIte, cpaCt]
        exact blindCpaRealLoop_eq_raw hash H f a B r' _ _

private noncomputable def cpaCylAvg [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (J : Finset N) (zP : N → Msg) (zT : N → Tag)
    (φ : (N → Msg) → (N → Tag) → ℝ) : ℝ :=
  open scoped Classical in
  ∑ fPad : N → Msg, (uniformOracle N Msg fPad).toReal *
    (if ∀ x ∈ J, fPad x = zP x then
      ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
        (if ∀ x ∈ J, fMask x = zT x then φ fPad fMask else 0)
    else 0)

omit [AddCommGroup Msg] [AddCommGroup Tag] in
private theorem cpaCylAvg_sample_eq [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag] {α : Type}
    (J : Finset N) (zP : N → Msg) (zT : N → Tag) (p : ProbComp α)
    (g : α → (N → Msg) → (N → Tag) → ProbComp Bool) (h : α → ProbComp Bool) {c : ℝ}
    (hpt : ∀ v, cpaCylAvg J zP zT (fun fPad fMask => Pr[g v fPad fMask]) = c * Pr[h v]) :
    cpaCylAvg J zP zT (fun fPad fMask => Pr[p >>= fun v => g v fPad fMask]) = c * Pr[p >>= h] := by
  classical
  induction p using OracleComp.induction with
  | pure v => exact hpt v
  | query_bind d cont ih =>
    have hunif (next : Fin (d + 1) → ProbComp Bool) :
        Pr[OracleComp.query d >>= next] =
          ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ u : Fin (d + 1), Pr[next u] := by
      change Pr[ProbComp.unifFin d >>= next] = _
      rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]
    have hswap (φ : Fin (d + 1) → (N → Msg) → (N → Tag) → ℝ) :
        cpaCylAvg J zP zT (fun fPad fMask => ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ u, φ u fPad fMask) =
          ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ u, cpaCylAvg J zP zT (φ u) := by
      unfold cpaCylAvg
      calc _ = ∑ fPad, ∑ fMask, ∑ u,
              ((d + 1 : ℕ) : ℝ)⁻¹ * ((uniformOracle N Msg fPad).toReal *
                (if ∀ x ∈ J, fPad x = zP x then (uniformOracle N Tag fMask).toReal *
                  (if ∀ x ∈ J, fMask x = zT x then φ u fPad fMask else 0) else 0)) := by
              refine Finset.sum_congr rfl fun fPad _ => ?_
              split_ifs
              · simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun fMask _ => by
                  split_ifs
                  · rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun u _ => by ring
                  · simp
              · simp
        _ = ∑ u, ∑ fPad, ∑ fMask,
              ((d + 1 : ℕ) : ℝ)⁻¹ * ((uniformOracle N Msg fPad).toReal *
                (if ∀ x ∈ J, fPad x = zP x then (uniformOracle N Tag fMask).toReal *
                  (if ∀ x ∈ J, fMask x = zT x then φ u fPad fMask else 0) else 0)) :=
              (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
        _ = _ := by
              simp_rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun fPad _ => ?_
              by_cases h : ∀ x ∈ J, fPad x = zP x
              · simp
              · simp [h]
    have hba1 (fPad : N → Msg) (fMask : N → Tag) :
        (PFunctor.FreeM.bind (OracleComp.query d) cont >>= fun v => g v fPad fMask) =
          OracleComp.query d >>= fun u => cont u >>= fun v => g v fPad fMask :=
      bind_assoc (m := ProbComp) _ _ _
    have hba2 : (PFunctor.FreeM.bind (OracleComp.query d) cont >>= h) =
        OracleComp.query d >>= fun u => cont u >>= h :=
      bind_assoc (m := ProbComp) _ _ _
    simp_rw [hba1, hba2, hunif]
    rw [hswap, mul_left_comm c]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => ih u

omit [AddCommGroup Msg] [AddCommGroup Tag] in
private theorem cpaCylAvg_split_fresh [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (J : Finset N) (zP : N → Msg) (zT : N → Tag) {iv : N} (hiv : iv ∉ J)
    (φ : Msg → Tag → (N → Msg) → (N → Tag) → ℝ) :
    cpaCylAvg J zP zT (fun fPad fMask => φ (fPad iv) (fMask iv) fPad fMask) =
      ∑ uP : Msg, ∑ uT : Tag,
        cpaCylAvg (insert iv J) (Function.update zP iv uP) (Function.update zT iv uT)
          (φ uP uT) := by
  classical
  unfold cpaCylAvg
  rw [sum_uniform_cylinder_split J zP hiv]
  refine Finset.sum_congr rfl fun uP _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun fPad _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hP : ∀ x ∈ insert iv J, fPad x = Function.update zP iv uP x
  · have hfiv : fPad iv = uP := by simpa using hP iv (Finset.mem_insert_self _ _)
    rw [ite_eq_left hP, sum_uniform_cylinder_split J zT hiv]
    refine Finset.sum_congr rfl fun uT _ => ?_
    rw [ite_eq_left hP]
    refine Finset.sum_congr rfl fun fMask _ => ?_
    by_cases hTm : ∀ x ∈ insert iv J, fMask x = Function.update zT iv uT x
    · have hmiv : fMask iv = uT := by simpa using hTm iv (Finset.mem_insert_self _ _)
      dsimp only
      rw [ite_eq_left hTm, ite_eq_left hTm, hfiv, hmiv]
    · rw [ite_eq_right hTm, ite_eq_right hTm]
  · rw [ite_eq_right hP]
    symm
    exact Finset.sum_eq_zero fun uT _ => ite_eq_right hP

private theorem cpa_step_fresh_eq
    [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (fKey : N → HK) (a : Salt) (B : PolyAEADCpaOnline Salt K N AD Msg HK Tag State)
    (r' : ℕ) (used : List N) (J : Finset N) (zP : N → Msg) (zT : N → Tag)
    (hJ : ∀ x, x ∈ J ↔ x ∈ used) {iv : N} (hmem : iv ∉ used) (ad : AD) (m : Msg) (st' : State)
    (ih : ∀ (used' : List N) (st'' : Option (State × Option (PolyAEADCiphertext N AD Msg Tag)))
      (J' : Finset N) (zP' : N → Msg) (zT' : N → Tag),
      (∀ x, x ∈ J' ↔ x ∈ used') →
      cpaCylAvg J' zP' zT' (fun fPad fMask =>
        Pr[blindCpaRaw hash H a B fPad fKey fMask r' used' st'']) =
        (1 / (Fintype.card Msg : ℝ) ^ J'.card) * (1 / (Fintype.card Tag : ℝ) ^ J'.card) *
          Pr[(polyAEADCpaIdealLoop a B r' used' st'').run fun x => pure (H x)]) :
    cpaCylAvg J zP zT (fun fPad fMask =>
      let c := m + fPad iv
      Pr[blindCpaRaw hash H a B fPad fKey fMask r' (iv :: used)
        (some (st', some ⟨iv, ad, c, hash (fKey iv) (ad, c) + fMask iv⟩))]) =
      (1 / (Fintype.card Msg : ℝ) ^ J.card) * (1 / (Fintype.card Tag : ℝ) ^ J.card) *
        Pr[(ProbComp.uniform Msg >>= fun c => ProbComp.uniform Tag >>= fun t =>
          (polyAEADCpaIdealLoop a B r' (iv :: used)
            (some (st', some ⟨iv, ad, c, t⟩))).run fun x => pure (H x))] := by
  have hiv : iv ∉ J := fun h => hmem ((hJ iv).mp h)
  have hJ' (x : N) : x ∈ insert iv J ↔ x ∈ iv :: used := by
    simp [Finset.mem_insert, List.mem_cons, hJ x]
  have hM : (Fintype.card Msg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : (Fintype.card Tag : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cpaCylAvg_split_fresh J zP zT hiv (fun uP uT fPad fMask =>
    Pr[blindCpaRaw hash H a B fPad fKey fMask r' (iv :: used)
      (some (st', some ⟨iv, ad, m + uP, hash (fKey iv) (ad, m + uP) + uT⟩))])]
  simp_rw [ih (iv :: used) _ (insert iv J) _ _ hJ', Finset.card_insert_of_notMem hiv, pow_succ,
    ← Finset.mul_sum]
  have hshiftT (uP : Msg) :
      ∑ uT : Tag, Pr[(polyAEADCpaIdealLoop a B r' (iv :: used)
        (some (st', some ⟨iv, ad, m + uP, hash (fKey iv) (ad, m + uP) + uT⟩))).run
        fun x => pure (H x)] =
      ∑ t : Tag, Pr[(polyAEADCpaIdealLoop a B r' (iv :: used)
        (some (st', some ⟨iv, ad, m + uP, t⟩))).run fun x => pure (H x)] :=
    Equiv.sum_comp (Equiv.addLeft (hash (fKey iv) (ad, m + uP)))
      (fun t => Pr[(polyAEADCpaIdealLoop a B r' (iv :: used)
        (some (st', some ⟨iv, ad, m + uP, t⟩))).run fun x => pure (H x)])
  simp_rw [hshiftT]
  have hshiftP :
      ∑ x : Msg, ∑ t : Tag, Pr[(polyAEADCpaIdealLoop a B r' (iv :: used)
        (some (st', some ⟨iv, ad, m + x, t⟩))).run fun x => pure (H x)] =
      ∑ c : Msg, ∑ t : Tag, Pr[(polyAEADCpaIdealLoop a B r' (iv :: used)
        (some (st', some ⟨iv, ad, c, t⟩))).run fun x => pure (H x)] :=
    Equiv.sum_comp (Equiv.addLeft m)
      (fun c => ∑ t : Tag, Pr[(polyAEADCpaIdealLoop a B r' (iv :: used)
        (some (st', some ⟨iv, ad, c, t⟩))).run fun x => pure (H x)])
  rw [hshiftP]
  simp_rw [ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ← Finset.mul_sum]
  field_simp [hM, hT]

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
    classical
    have hconst (fPad : N → Msg) (fMask : N → Tag) :
        Pr[blindCpaRaw hash H a B fPad fKey fMask 0 used st] =
          Pr[(polyAEADCpaIdealLoop a B 0 used st).run fun x => pure (H x)] := by
      simp only [blindCpaRaw, polyAEADCpaIdealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by
        cases resp
        · simp
        · simp))
    unfold cpaCylAvg
    simp_rw [hconst, sum_uniform_cylinder_const J zT _, sum_uniform_cylinder_const J zP _,
      mul_assoc]
  | r' + 1, used, st, J, zP, zT, hJ => by
    classical
    let realCont (resp : (N × AD × Msg × State) ⊕ Bool) (fPad : N → Msg) (fMask : N → Tag) :
        ProbComp Bool := match resp with
      | .inr b => pure b
      | .inl (iv, ad, m, st') =>
        if iv ∈ used then blindCpaRaw hash H a B fPad fKey fMask r' used (some (st', none))
        else
          let c := m + fPad iv
          blindCpaRaw hash H a B fPad fKey fMask r' (iv :: used)
            (some (st', some ⟨iv, ad, c, hash (fKey iv) (ad, c) + fMask iv⟩))
    let idealCont : (N × AD × Msg × State) ⊕ Bool → ProbComp Bool
      | .inr b => pure b
      | .inl (iv, ad, _, st') =>
        if iv ∈ used then
          (polyAEADCpaIdealLoop a B r' used (some (st', none))).run fun x => pure (H x)
        else
          ProbComp.uniform Msg >>= fun c => ProbComp.uniform Tag >>= fun t =>
            (polyAEADCpaIdealLoop a B r' (iv :: used)
              (some (st', some ⟨iv, ad, c, t⟩))).run fun x => pure (H x)
    have hr (fPad : N → Msg) (fMask : N → Tag) :
        blindCpaRaw hash H a B fPad fKey fMask (r' + 1) used st =
          ((B (a, st)).run fun x => pure (H x)) >>= fun resp => realCont resp fPad fMask :=
      congrArg (_ >>= ·) (funext fun resp => by
        cases resp with
        | inr _ => rfl
        | inl p =>
          rcases p with ⟨_, _, _, _⟩
          dsimp only [realCont]
          split_ifs
          · rfl
          · rfl)
    have hi : (polyAEADCpaIdealLoop a B (r' + 1) used st).run (fun x => pure (H x)) =
        ((B (a, st)).run fun x => pure (H x)) >>= idealCont := by
      rw [polyAEADCpaIdealLoop, run_bind]
      exact congrArg (_ >>= ·) (funext fun resp => by
        cases resp with
        | inr _ => rfl
        | inl p =>
          rcases p with ⟨_, _, _, _⟩
          dsimp only [idealCont]
          split_ifs
          · simp
          · simp [run_bind, run_sample])
    simp_rw [hr, hi]
    refine cpaCylAvg_sample_eq J zP zT ((B (a, st)).run fun x => pure (H x)) realCont idealCont
      fun resp => ?_
    cases resp with
    | inr b =>
      unfold cpaCylAvg
      simp_rw [realCont, idealCont, sum_uniform_cylinder_const J zT _,
        sum_uniform_cylinder_const J zP _, mul_assoc]
    | inl p =>
      rcases p with ⟨iv, ad, m, st'⟩
      by_cases hmem : iv ∈ used
      · simpa only [realCont, idealCont, hmem, ↓reduceIte] using
          cpaCylAvg_eq_ideal hash H fKey a B r' used (some (st', none)) J zP zT hJ
      · simpa only [realCont, idealCont, hmem, ↓reduceIte] using
          cpa_step_fresh_eq hash H fKey a B r' used J zP zT hJ hmem ad m st'
            (cpaCylAvg_eq_ideal hash H fKey a B r')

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
  simp_rw [blindCpaRealLoop_eq_raw]
  rw [sum_uniformOracle_polyAEADInput_eq
    (fun fPad fKey fMask => Pr[blindCpaRaw hash H a B fPad fKey fMask q [] none])]
  have hinner (fKey : N → HK) :
      ∑ fPad : N → Msg, (uniformOracle N Msg fPad).toReal *
        ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
          Pr[blindCpaRaw hash H a B fPad fKey fMask q [] none] =
        Pr[(polyAEADCpaIdealLoop a B q [] none).run fun x => pure (H x)] := by
    simpa [cpaCylAvg] using cpaCylAvg_eq_ideal hash H fKey a B q [] none ∅
      (fun _ => 0) (fun _ => 0) (by simp)
  calc ∑ fPad : N → Msg, (uniformOracle N Msg fPad).toReal *
          ∑ fKey : N → HK, (uniformOracle N HK fKey).toReal *
            ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
              Pr[blindCpaRaw hash H a B fPad fKey fMask q [] none]
      = ∑ fKey : N → HK, (uniformOracle N HK fKey).toReal *
          ∑ fPad : N → Msg, (uniformOracle N Msg fPad).toReal *
            ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
              Pr[blindCpaRaw hash H a B fPad fKey fMask q [] none] := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    _ = ∑ fKey : N → HK, (uniformOracle N HK fKey).toReal *
          Pr[(polyAEADCpaIdealLoop a B q [] none).run fun x => pure (H x)] :=
        Finset.sum_congr rfl fun fKey _ => congrArg (_ * ·) (hinner fKey)
    _ = Pr[(polyAEADCpaIdealLoop a B q [] none).run fun x => pure (H x)] := by
        rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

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
