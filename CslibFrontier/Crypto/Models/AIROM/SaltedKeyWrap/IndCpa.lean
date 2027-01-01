/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `IND$-CPA` Security and Shared Blind Engine for Salted SIV Key Wrapping

Concrete `BF-ROM` and `AI-ROM` `IND$-CPA` bounds, asymptotic `Negligible` corollary, and shared
blind-simulation lemmas reused by `CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IndCca`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindCca

variable {Salt K State : Type} {kLen : ℕ}

/-- State transition of the blind `IND-CCA` oracle given an independent slice `f`. -/
@[expose] public def kwBlindStep (f : SaltedKeyWrapInput kLen → BitString kLen)
    (log : List (BitString kLen × WrappedKey kLen)) :
    SaltedKeyWrapQuery kLen State →
      List (BitString kLen × WrappedKey kLen) × Option (State × SaltedKeyWrapReply kLen)
  | .wrap sk st' =>
    if sk ∈ log.map Prod.fst then (log, some (st', .inl none))
    else
      let ct : WrappedKey kLen := ⟨f (.inl sk), sk + f (.inr (f (.inl sk)))⟩
      ((sk, ct) :: log, some (st', .inl (some ct)))
  | .unwrap ct st' =>
    if ct ∈ log.map Prod.snd then (log, some (st', .inr none))
    else
      let sk' := ct.body + f (.inr ct.siv)
      let r := if f (.inl sk') = ct.siv then some sk' else none
      (log, some (st', .inr r))

/-- Key-hit monitor for the blind `IND-CCA` / `IND$-CPA` simulation. -/
@[expose] public noncomputable def hitKWCcaLoop [DecidableEq Salt] [DecidableEq K]
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (wk : K) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → List (BitString kLen × WrappedKey kLen) →
      Option (State × SaltedKeyWrapReply kLen) → ProbComp Bool
  | 0, _, st =>
    Prod.snd <$> (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a wk)).run false
  | r' + 1, log, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a wk)).run false
    if hit then return true
    else match resp with
      | .inr _ => pure false
      | .inl qry =>
        let ns := kwBlindStep f log qry
        hitKWCcaLoop H f a wk B r' ns.1 ns.2

/-- Union bound on the sum over wrapping keys of the `IND-CCA` / `IND$-CPA` key-hit monitor. -/
public theorem sum_hitKWCcaLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K] {T : ℕ}
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) {B : SaltedKeyWrapOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      ∑ wk : K, Pr[hitKWCcaLoop H f a wk B r log st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, log, st => by
    have heq (wk : K) : hitKWCcaLoop H f a wk B 0 log st =
        evalFlag H a wk false (B (a, st)) (fun _ => pure false) := by
      unfold hitKWCcaLoop evalFlag
      rw [map_eq_pure_bind]
      congr 1
      funext ⟨_, hit⟩
      cases hit <;> rfl
    simp_rw [heq]
    simpa using sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, log, st => by
    refine (sum_evalFlag_le H a (hB (a, st))
      (fun wk resp => match resp with
        | .inr _ => pure false
        | .inl qry =>
          let ns := kwBlindStep f log qry
          hitKWCcaLoop H f a wk B r' ns.1 ns.2)
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl qry => exact sum_hitKWCcaLoop_le H f a hB r' _ _

/-- Blind real `IND-CCA` loop answering wrap/unwrap queries with an independent slice `f`. -/
@[expose] public noncomputable def blindCcaRealLoop
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → List (BitString kLen × WrappedKey kLen) →
      Option (State × SaltedKeyWrapReply kLen) → ProbComp Bool
  | 0, _, st => do
    match ← (B (a, st)).run fun x => pure (H x) with | .inr b => pure b | _ => pure false
  | r' + 1, log, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr b => pure b
    | .inl qry => let ns := kwBlindStep f log qry; blindCcaRealLoop H f a B r' ns.1 ns.2

/-- Blind `IND$-CPA` / null-unwrap loop making queries only to the independent slice `f`. -/
@[expose] public noncomputable def blindCcaNullUnwrapLoop
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → List (BitString kLen) → Option (State × SaltedKeyWrapReply kLen) →
      ProbOracleComp (fun _ : SaltedKeyWrapInput kLen => BitString kLen) Bool
  | 0, _, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, skLog, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl (.wrap sk st') =>
      if sk ∈ skLog then blindCcaNullUnwrapLoop H a B r' skLog (some (st', .inl none))
      else do
        let siv ← ProbOracleComp.query (.inl sk)
        let pad ← ProbOracleComp.query (.inr siv)
        blindCcaNullUnwrapLoop H a B r' (sk :: skLog) (some (st', .inl (some ⟨siv, sk + pad⟩)))
    | .inl (.unwrap _ st') => blindCcaNullUnwrapLoop H a B r' skLog (some (st', .inr none))

/-- Separate the planted-slice real `IND-CCA` loop from `blindCcaRealLoop` by `hitKWCcaLoop`. -/
public theorem abs_saltedKeyWrapCcaRealLoop_plant_sub_blind_le
    [DecidableEq Salt] [DecidableEq K]
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (wk : K) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      |Pr[(saltedKeyWrapCcaRealLoop a wk B r log st).run
            fun x => pure (plantOracle a wk H f x)] -
        Pr[blindCcaRealLoop H f a B r log st]| ≤ Pr[hitKWCcaLoop H f a wk B r log st]
  | 0, log, st => by
    let c : SaltedKeyWrapQuery kLen State ⊕ Bool →
        ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have h0 : Pr[blindCcaRealLoop H f a B 0 log st] =
        Pr[(B (a, st) >>= c).run fun x => pure (H x)] := by
      rw [blindCcaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by cases r <;> simp [c]))
    have hh : Pr[hitKWCcaLoop H f a wk B 0 log st] =
        Pr[evalFlag H a wk false (B (a, st)) fun _ => pure false] := by
      rw [hitKWCcaLoop, evalFlag, map_eq_pure_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun ⟨_, hit⟩ => by cases hit <;> rfl))
    rw [saltedKeyWrapCcaRealLoop, h0, hh]
    exact abs_plant_step_le H f a wk c c _ fun resp => by cases resp <;> simp [c]
  | r' + 1, log, st => by
    let c₂ : SaltedKeyWrapQuery kLen State ⊕ Bool →
        ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
      | .inr b => pure b
      | .inl qry => ProbOracleComp.sample
          (let ns := kwBlindStep f log qry
           blindCcaRealLoop H f a B r' ns.1 ns.2)
    let h : SaltedKeyWrapQuery kLen State ⊕ Bool → ProbComp Bool
      | .inr _ => pure false
      | .inl qry =>
        let ns := kwBlindStep f log qry
        hitKWCcaLoop H f a wk B r' ns.1 ns.2
    have hb : Pr[blindCcaRealLoop H f a B (r' + 1) log st] =
        Pr[(B (a, st) >>= c₂).run fun x => pure (H x)] := by
      rw [blindCcaRealLoop, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by cases r <;> simp [c₂]))
    rw [saltedKeyWrapCcaRealLoop, hb]
    refine abs_plant_step_le H f a wk _ c₂ h fun resp => ?_
    cases resp with
    | inr _ => simp [c₂, h]
    | inl qry =>
      cases qry <;> dsimp only [c₂, h, kwBlindStep] <;> split_ifs <;>
        simpa [plantOracle, *] using
          abs_saltedKeyWrapCcaRealLoop_plant_sub_blind_le H f a wk B r' _ _

private noncomputable abbrev kwUnifOracle (kLen : ℕ) :
    PMF (SaltedKeyWrapInput kLen → BitString kLen) :=
  uniformOracle (SaltedKeyWrapInput kLen) (BitString kLen)

private theorem abs_cylinderAcc_blindWrap_used_le
    (J : Finset (SaltedKeyWrapInput kLen)) (z : SaltedKeyWrapInput kLen → BitString kLen)
    (p : ProbOracleComp (fun _ : SaltedKeyWrapInput kLen => BitString kLen) Bool)
    (q0 : ProbComp Bool) :
    |cylinderAcc (kwUnifOracle kLen) J z p - (1 / (2 ^ kLen : ℝ) ^ J.card) * Pr[q0]| ≤
      1 / (2 ^ kLen : ℝ) ^ J.card := by
  have h1 := (cylinderAcc_le_cylinder (kwUnifOracle kLen) J z p).trans_eq (by
    rw [kwUnifOracle, uniformOracle_cylinder_toReal,
      show (Fintype.card (BitString kLen) : ℝ) = (2 ^ kLen : ℝ) by simp [BitString]])
  have h2 : (1 / (2 ^ kLen : ℝ) ^ J.card) * Pr[q0] ≤ 1 / (2 ^ kLen : ℝ) ^ J.card :=
    mul_le_of_le_one_right (by positivity) (Probability.PMF.toReal_apply_le_one _ _)
  have h0 := cylinderAcc_nonneg (kwUnifOracle kLen) J z p
  exact abs_sub_le_iff.mpr
    ⟨by linarith [show 0 ≤ (1 / (2 ^ kLen : ℝ) ^ J.card) * Pr[q0] by positivity], by linarith⟩

private theorem abs_cylinderAcc_query_unif_le
    (e : BitString kLen ≃ BitString kLen)
    (J : Finset (SaltedKeyWrapInput kLen)) (z : SaltedKeyWrapInput kLen → BitString kLen)
    {x : SaltedKeyWrapInput kLen} (hx : x ∉ J)
    (p : BitString kLen → ProbOracleComp (fun _ : SaltedKeyWrapInput kLen => BitString kLen) Bool)
    (q : BitString kLen → ProbComp Bool) {bound : ℝ}
    (h : ∀ u, |cylinderAcc (kwUnifOracle kLen) (insert x J) (Function.update z x u) (p u) -
        (1 / (2 ^ kLen : ℝ) ^ (J.card + 1)) * Pr[q (e u)]| ≤
        bound / (2 ^ kLen : ℝ) ^ (J.card + 1)) :
    |cylinderAcc (kwUnifOracle kLen) J z (ProbOracleComp.query x >>= p) -
      (1 / (2 ^ kLen : ℝ) ^ J.card) * Pr[($ᵗ BitString kLen) >>= q]| ≤
      bound / (2 ^ kLen : ℝ) ^ J.card := by
  have hcard : (Fintype.card (BitString kLen) : ℝ) = (2 ^ kLen : ℝ) := by simp [BitString]
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr x) >>= p) - _| ≤ _
  rw [cylinderAcc_split_coord _ z hx, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard,
    ← Equiv.sum_comp e (fun c => Pr[q c]), Finset.sum_div, Finset.mul_sum,
    show ∑ u, (1 / (2 ^ kLen : ℝ) ^ J.card) * (Pr[q (e u)] / (2 ^ kLen : ℝ)) =
      ∑ u, (1 / (2 ^ kLen : ℝ) ^ (J.card + 1)) * Pr[q (e u)] from
      Finset.sum_congr rfl fun _ _ => by
        rw [pow_succ, one_div, one_div, div_eq_mul_inv, mul_inv]
        ring, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ _ fun u _ => h u).trans_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul, hcard, pow_succ]
  field_simp [(by positivity : (0 : ℝ) < (2 ^ kLen : ℝ)).ne']

private theorem abs_cylinderAcc_blindWrap_step_le
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen)
    {r' : ℕ} {skLog : List (BitString kLen)} {usedSiv : Finset (BitString kLen)}
    {sk : BitString kLen} {st' : State} {J : Finset (SaltedKeyWrapInput kLen)}
    {z : SaltedKeyWrapInput kLen → BitString kLen}
    (hinv : ∀ x ∈ J, match x with | .inl s => s ∈ skLog | .inr v => v ∈ usedSiv)
    (hskLog : sk ∉ skLog)
    (ih : ∀ (sL : List (BitString kLen)) (uS : Finset (BitString kLen))
      (st : Option (State × SaltedKeyWrapReply kLen))
      (J1 : Finset (SaltedKeyWrapInput kLen)) (z1 : SaltedKeyWrapInput kLen → BitString kLen),
      (∀ x ∈ J1, match x with | .inl s => s ∈ sL | .inr v => v ∈ uS) →
      |cylinderAcc (kwUnifOracle kLen) J1 z1 (blindCcaNullUnwrapLoop H a B r' sL st) -
        (1 / (2 ^ kLen : ℝ) ^ J1.card) *
          Pr[(saltedKeyWrapCcaIdealLoop a B r' sL st).run fun x => pure (H x)]| ≤
        ((uS.card * r' + r'.choose 2 : ℕ) : ℝ) / ((2 ^ kLen : ℝ) * (2 ^ kLen : ℝ) ^ J1.card)) :
    |cylinderAcc (kwUnifOracle kLen) J z
        (ProbOracleComp.query (.inl sk) >>= fun siv =>
          ProbOracleComp.query (.inr siv) >>= fun pad =>
            blindCcaNullUnwrapLoop H a B r' (sk :: skLog)
              (some (st', .inl (some ⟨siv, sk + pad⟩)))) -
      (1 / (2 ^ kLen : ℝ) ^ J.card) *
        Pr[(ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun siv =>
          ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun body =>
            saltedKeyWrapCcaIdealLoop a B r' (sk :: skLog)
              (some (st', .inl (some ⟨siv, body⟩)))).run fun x => pure (H x)]| ≤
      ((usedSiv.card * (r' + 1) + (r' + 1).choose 2 : ℕ) : ℝ) /
        ((2 ^ kLen : ℝ) * (2 ^ kLen : ℝ) ^ J.card) := by
  have hcard : (Fintype.card (BitString kLen) : ℝ) = (2 ^ kLen : ℝ) := by simp [BitString]
  have h1J : Sum.inl sk ∉ J := fun h => hskLog (hinv _ h)
  let bound0 : ℝ := (((usedSiv.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) / (2 ^ kLen : ℝ)
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr (.inl sk)) >>= _) - _| ≤ _
  rw [cylinderAcc_split_coord _ z h1J, show (1 / (2 ^ kLen : ℝ) ^ J.card) *
      Pr[(ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun siv =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun body =>
          saltedKeyWrapCcaIdealLoop a B r' (sk :: skLog)
            (some (st', .inl (some ⟨siv, body⟩)))).run fun x => pure (H x)] =
      ∑ siv : BitString kLen, (1 / (2 ^ kLen : ℝ) ^ (J.card + 1)) *
        Pr[(ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun body =>
          saltedKeyWrapCcaIdealLoop a B r' (sk :: skLog)
            (some (st', .inl (some ⟨siv, body⟩)))).run fun x => pure (H x)] by
    rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [pow_succ, one_div, one_div, div_eq_mul_inv, mul_inv]
      ring, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ siv : BitString kLen, _
      ≤ ∑ siv : BitString kLen,
          (if siv ∈ usedSiv then (1 : ℝ) else bound0) / (2 ^ kLen : ℝ) ^ (J.card + 1) :=
        Finset.sum_le_sum fun siv _ => by
          by_cases hsiv : siv ∈ usedSiv
          · rw [ite_eq_left hsiv, ← Finset.card_insert_of_notMem h1J]
            exact abs_cylinderAcc_blindWrap_used_le _ _ _ _
          · rw [ite_eq_right hsiv, run_bind, run_sample, ← Finset.card_insert_of_notMem h1J]
            have h2J : Sum.inr siv ∉ insert (.inl sk) J := fun h =>
              (Finset.mem_insert.mp h).elim (by simp) fun hm => hsiv (hinv _ hm)
            refine abs_cylinderAcc_query_unif_le (.addLeft sk) _ _ h2J _ _ (bound := bound0)
              fun pad => ?_
            simpa [Finset.card_insert_of_notMem h1J, Finset.card_insert_of_notMem h2J,
              Finset.card_insert_of_notMem hsiv, bound0, div_div, mul_comm (2 ^ kLen : ℝ)] using
              ih (sk :: skLog) (insert siv usedSiv) (some (st', .inl (some ⟨siv, sk + pad⟩)))
                (insert (.inr siv) (insert (.inl sk) J))
                (Function.update (Function.update z (.inl sk) siv) (.inr siv) pad) fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hx1
                  · exact Finset.mem_insert_self _ _
                  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                    · exact List.mem_cons_self
                    · cases x with
                      | inl u => exact List.mem_cons_of_mem _ (hinv (.inl u) hx2)
                      | inr v => exact Finset.mem_insert_of_mem (hinv (.inr v) hx2)
    _ ≤ (usedSiv.card : ℝ) / (2 ^ kLen : ℝ) ^ (J.card + 1) +
          (2 ^ kLen : ℝ) * (bound0 / (2 ^ kLen : ℝ) ^ (J.card + 1)) := by
        rw [← Finset.sum_div, Fintype.sum_ite_mem_const, mul_one, hcard, add_div, mul_div_assoc]
        gcongr
        exact sub_le_self _ (Nat.cast_nonneg _)
    _ = ((usedSiv.card * (r' + 1) + (r' + 1).choose 2 : ℕ) : ℝ) /
          ((2 ^ kLen : ℝ) * (2 ^ kLen : ℝ) ^ J.card) := by
        have hchoose : usedSiv.card + ((usedSiv.card + 1) * r' + r'.choose 2) =
            usedSiv.card * (r' + 1) + (r' + 1).choose 2 := by
          nlinarith [Nat.choose_succ_succ r' 1, Nat.choose_one_right r']
        dsimp only [bound0]
        rw [pow_succ (2 ^ kLen : ℝ) J.card]
        simp only [← hchoose, Nat.cast_add, Nat.cast_mul]
        field_simp [pow_ne_zero kLen (two_ne_zero : (2 : ℝ) ≠ 0)]

private theorem abs_cylinderAcc_blindNullUnwrap_sub_ideal_le
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ∀ (r : ℕ) (skLog : List (BitString kLen)) (usedSiv : Finset (BitString kLen))
      (st : Option (State × SaltedKeyWrapReply kLen))
      (J : Finset (SaltedKeyWrapInput kLen)) (z : SaltedKeyWrapInput kLen → BitString kLen),
      (∀ x ∈ J, match x with | .inl sk => sk ∈ skLog | .inr siv => siv ∈ usedSiv) →
      |cylinderAcc (kwUnifOracle kLen) J z (blindCcaNullUnwrapLoop H a B r skLog st) -
        (1 / (2 ^ kLen : ℝ) ^ J.card) *
          Pr[(saltedKeyWrapCcaIdealLoop a B r skLog st).run fun x => pure (H x)]| ≤
        ((usedSiv.card * r + r.choose 2 : ℕ) : ℝ) / ((2 ^ kLen : ℝ) * (2 ^ kLen : ℝ) ^ J.card)
  | 0, _, _, st, J, z, _ => by
    rw [blindCcaNullUnwrapLoop, saltedKeyWrapCcaIdealLoop, run_bind]
    refine (abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_).trans (by positivity)
    cases resp with
    | inl _ => simp [cylinderAcc_pure_false]
    | inr b => cases b <;> simp only [kwUnifOracle, cylinderAcc_pure_true, cylinderAcc_pure_false,
        uniformOracle_cylinder_toReal, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, one_div, run_pure, ProbComp.eval_pure, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, ENNReal.toReal_one, mul_zero,
        mul_one, sub_self, abs_zero, le_refl]
  | r' + 1, skLog, usedSiv, st, J, z, hinv => by
    rw [blindCcaNullUnwrapLoop, saltedKeyWrapCcaIdealLoop, run_bind]
    refine abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_
    cases resp with
    | inr b =>
      refine (le_of_eq ?_).trans (by positivity)
      cases b <;> simp only [kwUnifOracle, cylinderAcc_pure_true, cylinderAcc_pure_false,
        uniformOracle_cylinder_toReal, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, one_div, run_pure, ProbComp.eval_pure, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, ENNReal.toReal_one, mul_zero,
        mul_one, sub_self, abs_zero]
    | inl qry => cases qry with
      | unwrap _ _ =>
        exact (abs_cylinderAcc_blindNullUnwrap_sub_ideal_le H a B r' skLog usedSiv _ J z
          hinv).trans (by gcongr <;> exact Nat.le_succ r')
      | wrap sk _ =>
        dsimp only
        by_cases hskLog : sk ∈ skLog
        · rw [ite_eq_left hskLog, ite_eq_left hskLog]
          exact (abs_cylinderAcc_blindNullUnwrap_sub_ideal_le H a B r' skLog usedSiv _ J z
            hinv).trans (by gcongr <;> exact Nat.le_succ r')
        · rw [ite_eq_right hskLog, ite_eq_right hskLog]
          exact abs_cylinderAcc_blindWrap_step_le H a B hinv hskLog
            (abs_cylinderAcc_blindNullUnwrap_sub_ideal_le H a B r')

/-- Average blind `IND$-CPA` distinguishing gap is at most `q.choose 2 / 2 ^ kLen`. -/
public theorem saltedKeyWrap_blindIndCpa_avg_le
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) (q : ℕ) :
    |(∑ f : SaltedKeyWrapInput kLen → BitString kLen,
        (uniformOracle (SaltedKeyWrapInput kLen) (BitString kLen) f).toReal *
          Pr[(blindCcaNullUnwrapLoop H a B q [] none).run fun x => pure (f x)]) -
      Pr[(saltedKeyWrapCcaIdealLoop a B q [] none).run fun x => pure (H x)]| ≤
      ((q.choose 2 : ℕ) : ℝ) / (2 ^ kLen : ℝ) := by
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, zero_mul, zero_add, pow_zero, div_one, one_mul, mul_one] using
    abs_cylinderAcc_blindNullUnwrap_sub_ideal_le H a B q [] ∅ none ∅ (fun _ _ => false)
      (fun _ hx => absurd hx (Finset.notMem_empty _))

private theorem blindCcaRealLoop_embed_eq
    (B : Salt × Option (State × Option (WrappedKey kLen)) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
        ((BitString kLen × State) ⊕ Bool))
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen) (a : Salt) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      Pr[blindCcaRealLoop H f a (embedSaltedKeyWrapCpaOnline B) r log st] =
        Pr[(blindCcaNullUnwrapLoop H a (embedSaltedKeyWrapCpaOnline B) r
          (log.map Prod.fst) st).run fun x => pure (f x)]
  | 0, _, _ => by
    rw [blindCcaRealLoop, blindCcaNullUnwrapLoop, run_bind, run_sample]
    exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
  | r' + 1, log, st => by
    rw [blindCcaRealLoop, blindCcaNullUnwrapLoop, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (fun ν : PMF Bool => (ν true).toReal)
      (Probability.PMF.bind_congr_on_support _ _ _ fun resp hsup => ?_)
    have of_prob_eq {p1 p2 : ProbComp Bool} (h : Pr[p1] = Pr[p2]) :
        ProbComp.eval p1 = ProbComp.eval p2 := by
      have ht := (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h
      have h1 := (ProbComp.eval p1).tsum_coe
      have h2 := (ProbComp.eval p2).tsum_coe
      rw [tsum_bool] at h1 h2
      have h1' : ProbComp.eval p1 false + ProbComp.eval p1 true = 1 := h1
      rw [ht] at h1'
      have hf := (ENNReal.add_left_inj (PMF.apply_ne_top (ProbComp.eval p2) true)).mp
        (h1'.trans h2.symm)
      ext b
      cases b <;> assumption
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | wrap sk st' =>
        dsimp only [kwBlindStep]
        split_ifs
        · exact of_prob_eq (blindCcaRealLoop_embed_eq B H f a r' log _)
        · exact of_prob_eq (by
            let ct : WrappedKey kLen := ⟨f (.inl sk), sk + f (.inr (f (.inl sk)))⟩
            have h := blindCcaRealLoop_embed_eq B H f a r' ((sk, ct) :: log)
              (some (st', .inl (some ct)))
            rw [List.map_cons] at h
            simpa only [run_bind, run_query, pure_bind] using h)
      | unwrap _ _ =>
        simp only [embedSaltedKeyWrapCpaOnline, run_bind, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hsup
        obtain ⟨r0, _, hr0⟩ := hsup
        cases r0 <;> simp [ProbComp.eval_pure] at hr0

/-- Rewrite the `BF-ROM` `IND-CCA` / `IND$-CPA` advantage as a salt/key/oracle average. -/
public theorem bfrom_saltedKeyWrapCca_eq_avg
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype (SaltedKeyWrapDomain Salt K kLen → BitString kLen)]
    {P q : ℕ} (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : SaltedKeyWrapOnline Salt K State kLen) :
    (Game.advantage (bfromGame O (saltedKeyWrapCcaRealExp q) B)
      (bfromGame O (saltedKeyWrapCcaIdealExp q) B) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ wk : K,
        ∑ H, (O.toPMF H).toReal *
          (Pr[(saltedKeyWrapCcaRealLoop a wk B q [] none).run fun x => pure (H x)] -
            Pr[(saltedKeyWrapCcaIdealLoop a B q [] none).run fun x => pure (H x)])| := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfromGame, bfromGame, evalAgainstOracle, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  have hr : ∑ H, (O.toPMF H).toReal * Pr[(saltedKeyWrapCcaRealExp q B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ wk : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedKeyWrapCcaRealLoop a wk B q [] none).run fun x => pure (H x)] := by
    simp_rw [saltedKeyWrapCcaRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
  have hi : ∑ H, (O.toPMF H).toReal * Pr[(saltedKeyWrapCcaIdealExp q B).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ wk : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedKeyWrapCcaIdealLoop a B q [] none).run fun x => pure (H x)] := by
    have h1 : ∑ H, (O.toPMF H).toReal *
          Pr[(saltedKeyWrapCcaIdealExp q B).run fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          Pr[(saltedKeyWrapCcaIdealLoop a B q [] none).run fun x => pure (H x)] := by
      simp_rw [saltedKeyWrapCcaIdealExp, run_bind, run_sample, ProbComp.probability_bind,
        ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
        div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    rw [h1]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne'])
  rw [hr, hi, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]

end BlindCca

/-! ### Main `IND$-CPA` Security Theorems -/

/-- **BF-ROM Salted Key-Wrap `IND$-CPA` Bound.** Valid for all `P, q, T : Nat`. -/
public theorem bfrom_saltedKeyWrap_indCpa_le {Salt K State : Type} {kLen P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : Salt × Option (State × Option (WrappedKey kLen)) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
        ((BitString kLen × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedKeyWrapCpaRealExp q) B)
      (bfromGame O (saltedKeyWrapCpaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 ^ kLen : ℝ) := by
  let : Fintype (SaltedKeyWrapDomain Salt K kLen → BitString kLen) := Pi.instFintype
  let Be := embedSaltedKeyWrapCpaOnline B
  change (Game.advantage (bfromGame O (saltedKeyWrapCcaRealExp q) Be)
    (bfromGame O (saltedKeyWrapCcaIdealExp q) Be) : ℝ) ≤ _
  rw [bfrom_saltedKeyWrapCca_eq_avg O Be]
  exact bfrom_slice_avg_le O
    (fun a wk H => Pr[(saltedKeyWrapCcaRealLoop a wk Be q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindCcaNullUnwrapLoop H a Be q [] none).run fun x => pure (f x)])
    (fun a wk H f => Pr[hitKWCcaLoop H f a wk Be q [] none])
    (fun a H => Pr[(saltedKeyWrapCcaIdealLoop a Be q [] none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a wk H f => by
      have he := blindCcaRealLoop_embed_eq B H f a q [] none
      rw [List.map_nil] at he
      rw [← he]
      exact abs_saltedKeyWrapCcaRealLoop_plant_sub_blind_le H f a wk Be q [] none)
    (fun a H f =>
      sum_hitKWCcaLoop_le H f a (isQueryBounded_embedSaltedKeyWrapCpaOnline hB) q [] none)
    (fun a H => saltedKeyWrap_blindIndCpa_avg_le H a Be q)

/-- **AI-ROM Salted Key-Wrap `IND$-CPA` Bound.** Valid for `1 <= P` and `0 < slack`. -/
public theorem airom_saltedKeyWrap_indCpa_le {Salt K State : Type} {kLen S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (A : AIROMAdversary (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) S
      (Salt × Option (State × Option (WrappedKey kLen))) ((BitString kLen × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedKeyWrapCpaRealGame q A) (saltedKeyWrapCpaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 ^ kLen : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h := airom_to_bfrom_distinguish_of_le (saltedKeyWrapCpaRealExp q)
    (saltedKeyWrapCpaIdealExp q)
    (fun _ hB => isQueryBounded_saltedKeyWrapCcaRealExp
      (isQueryBounded_embedSaltedKeyWrapCpaOnline hB))
    (fun _ hB => isQueryBounded_saltedKeyWrapCcaIdealExp
      (isQueryBounded_embedSaltedKeyWrapCpaOnline hB))
    A hA hP hslack (fun O σ => bfrom_saltedKeyWrap_indCpa_le O (A.online σ) (hA.online_bounded σ))
  exact (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage
    (airomGame_congr_decEq _ _ _ _) (airomGame_congr_decEq _ _ _ _)))).trans h

/-- Shared asymptotic algebra step for `IND-CCA` and `IND$-CPA`. -/
public theorem saltedKeyWrap_cca_step_le {Salt K : Type} {kLen S q T lam : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (hSK : S * 2 ^ lam ≤ Fintype.card Salt * Fintype.card K)
    (hK : 2 ^ lam ≤ Fintype.card K) (hLen : lam ≤ kLen) :
    let Q : ℕ := (q + 1) * (T + 2)
    let P : ℕ := (S + (lam + 1)) * Q * 2 ^ (lam / 2)
    let poly : ℕ := (lam + 2) * Q + (q + 1) * T + q + q * q + 2
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ kLen : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (2 ^ kLen : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (Q : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((lam + 1 : ℕ) : ℝ)) ≤
      (poly : ℝ) / (2 : ℝ) ^ (lam / 2) + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
  intro Q P poly
  have hQ : 1 ≤ Q := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hdiv (a : ℝ) (c : ℕ) (ha : 0 ≤ a) (hc : 2 ^ lam ≤ c) : a / c ≤ a / (2 : ℝ) ^ (lam / 2) :=
    div_le_div_of_nonneg_left ha (by positivity)
      ((pow_le_pow_right₀ one_le_two (Nat.div_le_self lam 2)).trans (by exact_mod_cast hc))
  have ht1 : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤
      (((lam + 2) * Q : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) := by
    have hpow := hK.trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Salt)))
    have h2m : 2 ^ (lam / 2) * 2 ^ (lam / 2) ≤ 2 ^ lam :=
      (pow_add 2 _ _).symm ▸ Nat.pow_le_pow_right two_pos (by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hSK_nat := (Nat.add_le_add hSK (Nat.mul_le_mul_left (lam + 1) hpow)).trans_eq
      (show Fintype.card Salt * Fintype.card K + (lam + 1) * (Fintype.card Salt * Fintype.card K) =
        (lam + 2) * (Fintype.card Salt * Fintype.card K) by ring)
    have hmul := Nat.mul_le_mul_left Q (((Nat.mul_le_mul_left (S + (lam + 1)) h2m).trans_eq
      (by ring : (S + (lam + 1)) * 2 ^ lam = S * 2 ^ lam + (lam + 1) * 2 ^ lam)).trans hSK_nat)
    exact_mod_cast (hmul.trans_eq' (show Q * ((S + (lam + 1)) * (2 ^ (lam / 2) * 2 ^ (lam / 2))) =
      P * 2 ^ (lam / 2) by ring)).trans_eq (by ring)
  have ht2 := hdiv (((q + 1) * T : ℕ) : ℝ) _ (Nat.cast_nonneg _) hK
  have ht3 : (q : ℝ) / (2 ^ kLen : ℝ) ≤ (q : ℝ) / (2 : ℝ) ^ (lam / 2) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      hdiv (q : ℝ) (2 ^ kLen) (Nat.cast_nonneg _) (Nat.pow_le_pow_right two_pos hLen)
  have ht4 : (q.choose 2 : ℝ) / (2 ^ kLen : ℝ) ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) := by
    have hch : (q.choose 2 : ℝ) ≤ ((q * q : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_two_right q ▸
        (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact (div_le_div_of_nonneg_right hch (by positivity)).trans (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        hdiv ((q * q : ℕ) : ℝ) (2 ^ kLen) (Nat.cast_nonneg _) (Nat.pow_le_pow_right two_pos hLen))
  have ht5 : 2 * Real.log 2 * ((S : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (Q : ℝ) / (P : ℝ) ≤
      2 / (2 : ℝ) ^ (lam / 2) := by
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
    have hpos : (0 : ℝ) < ((S + (lam + 1) : ℕ) : ℝ) * (Q : ℝ) :=
      by exact_mod_cast Nat.mul_pos (Nat.add_pos_right S (Nat.succ_pos lam)) hQ
    rw [← Nat.cast_add S (lam + 1),
      show (P : ℝ) = ((S + (lam + 1) : ℕ) : ℝ) * (Q : ℝ) * (2 : ℝ) ^ (lam / 2) by
        rw [show P = (S + (lam + 1)) * Q * 2 ^ (lam / 2) from rfl,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]]
    refine (div_le_div_of_nonneg_right (by gcongr : 2 * Real.log 2 * ((S + (lam + 1) : ℕ) : ℝ) *
      (Q : ℝ) ≤ 2 * 1 * ((S + (lam + 1) : ℕ) : ℝ) * (Q : ℝ)) (by positivity)).trans_eq ?_
    field_simp [left_ne_zero_of_mul hpos.ne', right_ne_zero_of_mul hpos.ne']
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have hrhs : (((lam + 2) * Q : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) +
      (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) + (q : ℝ) / (2 : ℝ) ^ (lam / 2) +
      ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ (lam / 2) + 2 / (2 : ℝ) ^ (lam / 2) =
      (poly : ℝ) / (2 : ℝ) ^ (lam / 2) := by
    simp only [poly, Q]
    push_cast
    ring
  linarith

/-- **Asymptotic `AI-ROM` Salted Key-Wrap `IND$-CPA` Security.** -/
public theorem negligible_airom_saltedKeyWrap_indCpa
    {Salt K State : ℕ → Type} {kLen S q T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ kLen lam)
    (A : ∀ lam, AIROMAdversary (SaltedKeyWrapDomain (Salt lam) (K lam) (kLen lam))
      (BitString (kLen lam)) (S lam)
      (Salt lam × Option (State lam × Option (WrappedKey (kLen lam))))
      ((BitString (kLen lam) × State lam) ⊕ Bool))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (saltedKeyWrapCpaRealGame (q lam) (A lam))
        (saltedKeyWrapCpaIdealGame (q lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam =>
    (lam + 2) * ((q lam + 1) * (T lam + 2)) + (q lam + 1) * T lam + q lam + q lam * q lam + 2
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.advantage (saltedKeyWrapCpaRealGame (q lam) (A lam))
        (saltedKeyWrapCpaIdealGame (q lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ (lam / 2) + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hSK, hK, hLen, hA] with lam hSKn hKn hLenn hAn
    set P : ℕ := (S lam + (lam + 1)) * ((q lam + 1) * (T lam + 2)) * 2 ^ (lam / 2)
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _))
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) (Nat.pow_pos two_pos)
    have hb := airom_saltedKeyWrap_indCpa_le (q := q lam) (P := P)
      (slack := ((lam + 1 : ℕ) : ℝ)) (A lam) hAn hP (by positivity)
    have hnn : (0 : ℝ) ≤ (q lam : ℝ) / (2 ^ kLen lam : ℝ) := by positivity
    linarith [saltedKeyWrap_cca_step_le (q := q lam) (T := T lam) hSKn hKn hLenn]
  negligible eventually hle

end Cslib.Crypto.AIROM
