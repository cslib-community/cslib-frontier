/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Internal Slice-Decoupling Hybrid for Salted Updatable Encryption

Internal helper module (imported privately by
`CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.IndCpa`, not re-exported by the umbrella)
defining `ueCpaHybridLoop` and `ueCpaHybridExp` and proving the slice-decoupling bound
`ueCpaHybrid_decouple_le` by `Finset.induction_on U` via `SaltedSlice.bfrom_slice_avg_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedUpdatableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section SliceHybrid

variable {Salt K N State : Type} {E mLen : ℕ}

/-- Read an epoch pad from the decoupled table `f` if `e` is in `done`, or from the oracle `H`. -/
@[expose] public noncomputable def ueReadPad (done : Finset (Fin E)) (a : Salt) (ks : Fin E → K)
    (f : Fin E → N → BitString mLen) (e : Fin E) (r : N) :
    ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) (BitString mLen) :=
  if e ∈ done then pure (f e r) else ProbOracleComp.query (a, ks e, r)

private theorem isQueryBounded_ueReadPad (done : Finset (Fin E)) (a : Salt) (ks : Fin E → K)
    (f : Fin E → N → BitString mLen) (e : Fin E) (r : N) :
    (ueReadPad done a ks f e r).IsQueryBounded 1 := by
  unfold ueReadPad
  split_ifs
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · exact IsQueryBounded.query _

/-- Hybrid `IND$-CPA` loop reading decoupled uniform pads for epochs in `done` and querying the
salted oracle `H` for all other epochs. -/
@[expose] public noncomputable def ueCpaHybridLoop [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (done : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (f : Fin E → N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ℕ → Option (State × UECpaReply N mLen) →
      ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) Bool
  | rem, last => open scoped Classical in do
    match ← B ⟨a, fun e => ks e.val, last⟩ with
    | .guess b => return b
    | .query req st =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        match req with
        | .enc e m =>
          let r ← ProbOracleComp.sample ($ᵗ N)
          let p ← ueReadPad done a ks f e r
          ueCpaHybridLoop corrupt tokSet done a ks f B rem' (some (st, .enc ⟨r, m + p⟩))
        | .upd e₁ e₂ r₁ =>
          if (e₁, e₂) ∈ tokSet then
            let r₂ ← ProbOracleComp.sample ($ᵗ N)
            let p₁ ← ueReadPad done a ks f e₁ r₁
            let p₂ ← ueReadPad done a ks f e₂ r₂
            ueCpaHybridLoop corrupt tokSet done a ks f B rem' (some (st, .upd (some ⟨r₂, p₁ + p₂⟩)))
          else
            ueCpaHybridLoop corrupt tokSet done a ks f B rem' (some (st, .upd none))

private theorem isQueryBounded_ueCpaHybridLoop [Fintype N] [Nonempty N] {T : ℕ}
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (done : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (f : Fin E → N → BitString mLen)
    {B : UECpaOnline Salt K E corrupt N State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (last : Option (State × UECpaReply N mLen)),
      (ueCpaHybridLoop corrupt tokSet done a ks f B rem last).IsQueryBounded
        ((rem + 1) * T + 2 * rem)
  | 0, _ => by
    unfold ueCpaHybridLoop
    refine ((hB _).bind (m := 0) fun act => ?_).mono (by omega)
    cases act <;> exact OracleComp.IsCostBounded.pure _ 0
  | rem + 1, _ => by
    unfold ueCpaHybridLoop
    refine ((hB _).bind (m := (rem + 1) * T + 2 * rem + 2) fun act => ?_).mono (by
      have hT : (rem + 1 + 1) * T = (rem + 1) * T + T := Nat.add_mul (rem + 1) 1 T |>.trans
        (by rw [Nat.one_mul])
      omega)
    cases act with
    | guess b => exact (OracleComp.IsCostBounded.pure b 0).mono (by omega)
    | query req st =>
      cases req with
      | enc e m =>
        exact ((IsQueryBounded.sample ($ᵗ N)).bind fun r =>
          (isQueryBounded_ueReadPad done a ks f e r).bind fun p =>
            isQueryBounded_ueCpaHybridLoop corrupt tokSet done a ks f hB rem
              (some (st, .enc ⟨r, m + p⟩))).mono (by omega)
      | upd e₁ e₂ r₁ =>
        dsimp only
        classical
        split_ifs
        · exact ((IsQueryBounded.sample ($ᵗ N)).bind fun r₂ =>
            (isQueryBounded_ueReadPad done a ks f e₁ r₁).bind fun p₁ =>
              (isQueryBounded_ueReadPad done a ks f e₂ r₂).bind fun p₂ =>
                isQueryBounded_ueCpaHybridLoop corrupt tokSet done a ks f hB rem
                  (some (st, .upd (some ⟨r₂, p₁ + p₂⟩)))).mono (by omega)
        · exact (isQueryBounded_ueCpaHybridLoop corrupt tokSet done a ks f hB rem
            (some (st, .upd none))).mono (by omega)

private theorem ueCpaHybridLoop_empty [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    (a : Salt) (ks : Fin E → K) (f : Fin E → N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ∀ (rem : ℕ) (last : Option (State × UECpaReply N mLen)),
      ueCpaHybridLoop corrupt tokSet ∅ a ks f B rem last =
        ueCpaRealLoop corrupt tokSet a ks B rem last
  | 0, _ => by
    rw [ueCpaHybridLoop, ueCpaRealLoop]
    congr 1
  | rem + 1, _ => by
    rw [ueCpaHybridLoop, ueCpaRealLoop]
    congr 1; funext act
    cases act with
    | guess _ => rfl
    | query req _ =>
      cases req with
      | enc e m =>
        simp only [ueReadPad, Finset.notMem_empty, ↓reduceIte, ueEncM, bind_assoc, pure_bind]
        congr 1; funext _; congr 1; funext _
        exact ueCpaHybridLoop_empty corrupt tokSet a ks f B rem _
      | upd e₁ e₂ r₁ =>
        dsimp only
        classical
        split_ifs
        · simp only [ueReadPad, Finset.notMem_empty, ↓reduceIte, ueTokGenM, bind_assoc, pure_bind]
          congr 1; funext _; congr 1; funext _; congr 1; funext _
          exact ueCpaHybridLoop_empty corrupt tokSet a ks f B rem _
        · exact ueCpaHybridLoop_empty corrupt tokSet a ks f B rem _

private theorem run_ueCpaHybridLoop_insert_plant
    [DecidableEq Salt] [DecidableEq K] [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (done : Finset (Fin E))
    (e : Fin E) (he : e ∉ done) (heC : e ∉ corrupt) (a : Salt) (k : K) (ks : Fin E → K)
    (f : Fin E → N → BitString mLen) (g : N → BitString mLen)
    (H : UEDomain Salt K N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ∀ (rem : ℕ) (last : Option (State × UECpaReply N mLen)),
      (ueCpaHybridLoop corrupt tokSet done a (Function.update ks e k) f B rem last).run
          (fun x => pure (plantOracle a k H g x)) =
        (ueCpaHybridLoop corrupt tokSet (insert e done) a ks (Function.update f e g) B
            rem last).run
          (fun x => pure (plantOracle a k H g x))
  | 0, _ => by
    have hck : (fun c : corrupt => Function.update ks e k c.val) = fun c : corrupt => ks c.val :=
      funext fun c => Function.update_of_ne (fun (h : c.val = e) => heC (h ▸ c.property)) _ _
    rw [ueCpaHybridLoop, ueCpaHybridLoop, hck]
  | rem + 1, _ => by
    have hck : (fun c : corrupt => Function.update ks e k c.val) = fun c : corrupt => ks c.val :=
      funext fun c => Function.update_of_ne (fun (h : c.val = e) => heC (h ▸ c.property)) _ _
    have hread (e' : Fin E) (r : N) :
        (ueReadPad done a (Function.update ks e k) f e' r).run
            (fun x => pure (plantOracle a k H g x)) =
          (ueReadPad (insert e done) a ks (Function.update f e g) e' r).run
            (fun x => pure (plantOracle a k H g x)) := by
      unfold ueReadPad
      by_cases hmem : e' ∈ done
      · have hne : e' ≠ e := fun h => he (h ▸ hmem)
        simp [hmem, Finset.mem_insert_of_mem hmem, Function.update_of_ne hne]
      · by_cases heq : e' = e
        · subst heq; simp [hmem, plantOracle]
        · simp [hmem, heq]
    rw [ueCpaHybridLoop, ueCpaHybridLoop, hck, run_bind, run_bind]
    congr 1; funext act
    cases act with
    | guess _ => rfl
    | query req _ =>
      cases req with
      | enc e' _ =>
        simp only [run_bind, run_sample]
        congr 1; funext r
        rw [hread e' r]
        congr 1; funext _
        exact run_ueCpaHybridLoop_insert_plant corrupt tokSet done e he heC a k ks f g H B rem _
      | upd e₁ e₂ r₁ =>
        dsimp only
        classical
        split_ifs
        · simp only [run_bind, run_sample]
          congr 1; funext r₂
          rw [hread e₁ r₁]
          congr 1; funext _
          rw [hread e₂ r₂]
          congr 1; funext _
          exact run_ueCpaHybridLoop_insert_plant corrupt tokSet done e he heC a k ks f g H B rem _
        · exact run_ueCpaHybridLoop_insert_plant corrupt tokSet done e he heC a k ks f g H B rem _

private theorem pmf_update_avg {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i : ι) (F : (ι → α) → PMF β) :
    (PMF.uniformOfFintype (ι → α)).bind F =
      (PMF.uniformOfFintype (ι → α)).bind fun f =>
        (PMF.uniformOfFintype α).bind fun v => F (Function.update f i v) :=
  (Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (p := fun _ : ι → α => i) (fun _ _ => rfl) F).symm

/-- Hybrid `IND$-CPA` experiment with decoupled uniform pad tables for epochs in `done`. -/
@[expose] public noncomputable def ueCpaHybridExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (done : Finset (Fin E)) (q : ℕ)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ks ← ProbOracleComp.sample ($ᵗ (Fin E → K))
  let f ← ProbOracleComp.sample ($ᵗ (Fin E → N → BitString mLen))
  ueCpaHybridLoop corrupt tokSet done a ks f B q none

private theorem ueCpaHybridExp_step_fixed_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N] {P q T : ℕ}
    (O : BitFixingOracle (UEDomain Salt K N) (BitString mLen) P)
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    (done : Finset (Fin E)) (e : Fin E) (he : e ∉ done) (heC : e ∉ corrupt)
    (ks : Fin E → K) (f : Fin E → N → BitString mLen)
    (B : UECpaOnline Salt K E corrupt N State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype K).bind fun k =>
          ProbComp.eval ((ueCpaHybridLoop corrupt tokSet done a (Function.update ks e k) f B
            q none).run fun x => pure (H x)))
      (O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype K).bind fun _ =>
          (uniformOracle N (BitString mLen)).bind fun g =>
            ProbComp.eval ((ueCpaHybridLoop corrupt tokSet (insert e done) a ks
              (Function.update f e g) B q none).run fun x => pure (H x))) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T + 2 * q : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let realRun a k (H : UEDomain Salt K N → BitString mLen) :=
    Pr[(ueCpaHybridLoop corrupt tokSet done a (Function.update ks e k) f B
      q none).run fun x => pure (H x)]
  let blindRun a (H : UEDomain Salt K N → BitString mLen) (g : N → BitString mLen) :=
    Pr[(ueCpaHybridLoop corrupt tokSet (insert e done) a ks
      (Function.update f e g) B q none).run fun x => pure (H x)]
  let hitRun a k (H : UEDomain Salt K N → BitString mLen) (g : N → BitString mLen) :=
    Pr[evalFlag H a k false
      (ueCpaHybridLoop corrupt tokSet (insert e done) a ks (Function.update f e g) B q none)
      (fun _ => pure false)]
  let idealRun a (H : UEDomain Salt K N → BitString mLen) :=
    ∑ g : N → BitString mLen, (uniformOracle N (BitString mLen) g).toReal * blindRun a H g
  have havg := bfrom_slice_avg_le O realRun blindRun hitRun idealRun
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg,
      Probability.PMF.sum_mul_le _ _ 1 fun _ => Probability.PMF.toReal_apply_le_one _ _⟩)
    (budget := (((q + 1) * T + 2 * q : ℕ) : ℝ)) (err := 0)
    (fun a k H g => by
      have hpl := run_ueCpaHybridLoop_insert_plant corrupt tokSet done e he heC a k ks f g H B
        q none
      simpa only [realRun, blindRun, hitRun, hpl, bind_pure] using
        abs_plant_step_le H g a k
          (p := ueCpaHybridLoop corrupt tokSet (insert e done) a ks
            (Function.update f e g) B q none)
          pure pure (fun _ => pure false) (fun _ => by simp [run_pure, ProbComp.eval_pure]))
    (fun a H g => by
      simpa only [hitRun, zero_add] using sum_evalFlag_le H a
        (isQueryBounded_ueCpaHybridLoop corrupt tokSet (insert e done) a ks
          (Function.update f e g) hB q none)
        (fun _ _ => pure false) (C := 0) (by simp))
    (fun _ _ => by simp [idealRun])
  have hrew : (Game.advantage
      (O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype K).bind fun k =>
          ProbComp.eval ((ueCpaHybridLoop corrupt tokSet done a (Function.update ks e k) f B
            q none).run fun x => pure (H x)))
      (O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype K).bind fun _ =>
          (uniformOracle N (BitString mLen)).bind fun g =>
            ProbComp.eval ((ueCpaHybridLoop corrupt tokSet (insert e done) a ks
              (Function.update f e g) B q none).run fun x => pure (H x))) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| := by
    simp only [Game.coe_advantage, Game.coe_succProbability, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum, realRun, idealRun, blindRun]
    congr 1
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun H _ => ?_
    simp_rw [← Finset.mul_sum]
    ring
  rw [hrew]
  simpa only [add_zero] using havg

private theorem ueCpaHybridExp_step_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N] {P q T : ℕ}
    (O : BitFixingOracle (UEDomain Salt K N) (BitString mLen) P)
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    (done : Finset (Fin E)) (e : Fin E) (he : e ∉ done) (heC : e ∉ corrupt)
    (B : UECpaOnline Salt K E corrupt N State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet done q B))
      (evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet (insert e done) q B)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T + 2 * q : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have hL : evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet done q B) =
      (PMF.uniformOfFintype (Fin E → K)).bind fun ks =>
      (PMF.uniformOfFintype (Fin E → N → BitString mLen)).bind fun f =>
      O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype K).bind fun k =>
        ProbComp.eval ((ueCpaHybridLoop corrupt tokSet done a (Function.update ks e k) f B
          q none).run fun x => pure (H x)) := by
    simp only [evalAgainstOracle, ueCpaHybridExp, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    rw [bind_comm_triple, PMF.bind_comm, pmf_update_avg e]
    refine congrArg _ (funext fun ks => ?_)
    have hinner (k : K) :
        ((PMF.uniformOfFintype Salt).bind fun a =>
          (PMF.uniformOfFintype (Fin E → N → BitString mLen)).bind fun f =>
            O.toPMF.bind fun H => ProbComp.eval
              ((ueCpaHybridLoop corrupt tokSet done a (Function.update ks e k) f B q none).run
                fun x => pure (H x))) =
        (PMF.uniformOfFintype (Fin E → N → BitString mLen)).bind fun f =>
          O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
            ProbComp.eval
              ((ueCpaHybridLoop corrupt tokSet done a (Function.update ks e k) f B q none).run
                fun x => pure (H x)) := by
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun _ => PMF.bind_comm ..)
    simp_rw [hinner]
    exact bind_comm_triple _ _ _ _ _
  have hR : evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet (insert e done) q B) =
      (PMF.uniformOfFintype (Fin E → K)).bind fun ks =>
      (PMF.uniformOfFintype (Fin E → N → BitString mLen)).bind fun f =>
      O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype K).bind fun _ =>
        (uniformOracle N (BitString mLen)).bind fun g =>
          ProbComp.eval ((ueCpaHybridLoop corrupt tokSet (insert e done) a ks
            (Function.update f e g) B q none).run fun x => pure (H x)) := by
    simp only [evalAgainstOracle, ueCpaHybridExp, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, uniformOracle]
    rw [bind_comm_triple, PMF.bind_comm]
    refine congrArg _ (funext fun ks => ?_)
    rw [PMF.bind_comm, pmf_update_avg e]
    refine congrArg _ (funext fun f => ?_)
    rw [PMF.bind_comm]
    simp_rw [PMF.bind_comm (p := PMF.uniformOfFintype (N → BitString mLen))]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun H => congrArg _ (funext fun a => ?_))
    exact (PMF.bind_const _ _).symm
  rw [hL, hR]
  exact Game.advantage_bind_le _ _ _ fun ks => Game.advantage_bind_le _ _ _ fun f =>
    ueCpaHybridExp_step_fixed_le O corrupt tokSet done e he heC ks f B hB

/-- Decouple all epoch slices in `U` (disjoint from `corrupt`) into independent uniform pad
tables `f : Fin E -> N -> BitString mLen`. -/
public theorem ueCpaHybrid_decouple_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N] {P q T : ℕ}
    (O : BitFixingOracle (UEDomain Salt K N) (BitString mLen) P)
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    (U : Finset (Fin E)) (hDisj : Disjoint U corrupt)
    (B : UECpaOnline Salt K E corrupt N State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (ueCpaRealExp corrupt tokSet q) B)
      (evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet U q B)) : ℝ) ≤
      (U.card : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (U.card : ℝ) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have hreal : bfromGame O (ueCpaRealExp corrupt tokSet q) B =
      evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet ∅ q B) := by
    simp only [bfromGame_eq, ueCpaRealExp, ueCpaHybridExp, evalAgainstOracle, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
    simp_rw [ueCpaHybridLoop_empty]
    exact (PMF.bind_const _ _).symm
  rw [hreal]
  induction U using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hdisj_s : Disjoint s corrupt :=
      Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hDisj
    have heC : e ∉ corrupt := Finset.disjoint_left.mp hDisj (Finset.mem_insert_self e s)
    have hstep := ueCpaHybridExp_step_le (q := q) O corrupt tokSet s e he heC B hB
    have htri := NNReal.coe_le_coe.mpr
      (Game.advantage_triangle (evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet ∅ q B))
        (evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet s q B))
        (evalAgainstOracle O.toPMF (ueCpaHybridExp corrupt tokSet (insert e s) q B)))
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
    rw [NNReal.coe_add] at htri
    rw [add_mul, one_mul, add_div, add_mul, one_mul, add_div]
    linarith [ih hdisj_s]

end SliceHybrid

/-! ### Lazy Uniform Table and Bad-Event Helpers -/

section LazyHelpers

variable {mLen : ℕ}

/-- Uniform table over `A -> BitString mLen` with coordinates fixed wherever `tbl x = some v`. -/
@[expose] public noncomputable def evalUnifTable {α : Type} [Fintype α] [DecidableEq α]
    (tbl : α → Option (BitString mLen)) : PMF (α → BitString mLen) :=
  (PMF.uniformOfFintype (α → BitString mLen)).bind fun g =>
    PMF.pure fun x => (tbl x).getD (g x)

/-- An empty partial table induces the uniform distribution on total functions. -/
public theorem evalUnifTable_none {α : Type} [Fintype α] [DecidableEq α] :
    evalUnifTable (mLen := mLen) (fun _ : α => none) =
      PMF.uniformOfFintype (α → BitString mLen) := by
  simp only [evalUnifTable, Option.getD_none]
  exact PMF.bind_pure _

/-- Read one coordinate `x0` lazily from `evalUnifTable tbl`, sampling uniformly if unread. -/
public theorem evalUnifTable_bind_read {α β : Type} [Fintype α] [DecidableEq α]
    (tbl : α → Option (BitString mLen)) (x₀ : α)
    (k : BitString mLen → (α → BitString mLen) → PMF β) :
    (evalUnifTable tbl).bind (fun f => k (f x₀) f) =
      match tbl x₀ with
      | some v => (evalUnifTable tbl).bind (fun f => k v f)
      | none => (PMF.uniformOfFintype (BitString mLen)).bind fun v =>
          (evalUnifTable (Function.update tbl x₀ (some v))).bind (fun f => k v f) := by
  cases hx : tbl x₀ with
  | some v =>
    simp only [evalUnifTable, PMF.bind_bind]
    exact congrArg _ (funext fun g => by simp [PMF.pure_bind, hx])
  | none =>
    have hsplit := (Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
      (p := fun _ : α → BitString mLen => x₀) (fun _ _ => rfl)
      (fun g => k ((tbl x₀).getD (g x₀)) (fun x => (tbl x).getD (g x)))).symm
    simp only [evalUnifTable, PMF.bind_bind, PMF.pure_bind]
    rw [hsplit, PMF.bind_comm]
    refine congrArg _ (funext fun v => congrArg _ (funext fun g => ?_))
    have hfun : (fun x => (tbl x).getD (Function.update g x₀ v x)) =
        fun x => (Function.update tbl x₀ (some v) x).getD (g x) := by
      funext x
      by_cases hxx : x = x₀
      · subst hxx; simp [hx]
      · simp [Function.update_of_ne hxx]
    rw [show (tbl x₀).getD (Function.update g x₀ v x₀) = v by simp [hx], hfun]

/-- Identical-until-bad difference bound for two `PMF (Bool x Bool)` distributions agreeing on
all `(_, false)` outcomes. -/
public theorem abs_sub_le_of_eq_false {μ₁ μ₂ : PMF (Bool × Bool)}
    (heq : ∀ b : Bool, μ₁ (b, false) = μ₂ (b, false)) :
    |((μ₁.map Prod.fst) true).toReal - ((μ₂.map Prod.fst) true).toReal| ≤
      ((μ₂.map Prod.snd) true).toReal := by
  have hfst (μ : PMF (Bool × Bool)) :
      ((μ.map Prod.fst) true).toReal = (μ (true, false)).toReal + (μ (true, true)).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), add_comm]
  have hsnd (μ : PMF (Bool × Bool)) :
      ((μ.map Prod.snd) true).toReal = (μ (false, true)).toReal + (μ (true, true)).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), add_comm]
  have hsum (μ : PMF (Bool × Bool)) :
      (μ (false, false)).toReal + (μ (false, true)).toReal +
        (μ (true, false)).toReal + (μ (true, true)).toReal = 1 := by
    have ht := Probability.PMF.sum_toReal μ
    rw [Fintype.sum_prod_type] at ht
    simp only [Fintype.sum_bool] at ht
    linarith
  have hb : (μ₁ (false, true)).toReal + (μ₁ (true, true)).toReal =
      (μ₂ (false, true)).toReal + (μ₂ (true, true)).toReal := by
    linarith [hsum μ₁, hsum μ₂, congrArg ENNReal.toReal (heq false),
      congrArg ENNReal.toReal (heq true)]
  rw [hfst μ₁, hfst μ₂, hsnd μ₂, congrArg ENNReal.toReal (heq true), abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := μ₁ (true, true)),
    ENNReal.toReal_nonneg (a := μ₂ (true, true)), ENNReal.toReal_nonneg (a := μ₁ (false, true)),
    ENNReal.toReal_nonneg (a := μ₂ (false, true))]

/-- One-time-pad shift reindexing on an unread coordinate of `evalUnifTable`. -/
public theorem evalUnifTable_shift_step
    {α : Type} [Fintype α] [DecidableEq α]
    (tbl : α → Option (BitString mLen)) (x₀ : α) (shift : BitString mLen) (hx : tbl x₀ = none)
    (kR : BitString mLen → (α → BitString mLen) → PMF (Bool × Bool))
    (kI : BitString mLen → PMF (Bool × Bool)) (b : Bool)
    (hih : ∀ v : BitString mLen,
      ((evalUnifTable (Function.update tbl x₀ (some v))).bind (kR (shift + v))) (b, false) =
        kI (shift + v) (b, false)) :
    ((evalUnifTable tbl).bind fun f => kR (shift + f x₀) f) (b, false) =
      ((PMF.uniformOfFintype (BitString mLen)).bind kI) (b, false) := by
  rw [evalUnifTable_bind_read tbl x₀ (fun v f => kR (shift + v) f), hx]
  dsimp only
  simp_rw [PMF.bind_apply (p := PMF.uniformOfFintype (BitString mLen)), hih]
  change ((PMF.uniformOfFintype (BitString mLen)).bind fun v => kI (shift + v)) (b, false) = _
  rw [← Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft shift)]
  exact congrArg (fun p : PMF (Bool × Bool) => p (b, false))
    (congrArg _ (funext fun u => by simp [BitString.add_cancel_left]))

/-- Inserting an entry into a partial table preserves coverage by `insert x0.2 s`. -/
public theorem tbl_upd_inv {E : ℕ} {N : Type} [DecidableEq N]
    (t : Fin E × N → Option (BitString mLen)) (s : Finset N)
    (hi : ∀ x, (t x).isSome → x.2 ∈ s) (x₀ : Fin E × N) (v : BitString mLen) :
    ∀ x, (Function.update t x₀ (some v) x).isSome → x.2 ∈ insert x₀.2 s := by
  intro x hx
  by_cases hxx : x = x₀
  · subst hxx; simp
  · rw [Function.update_of_ne hxx] at hx
    exact Finset.mem_insert_of_mem (hi x hx)

/-- Any coordinate whose second component is absent from `s` is unread in `t`. -/
public theorem tbl_none_of {E : ℕ} {N : Type}
    (t : Fin E × N → Option (BitString mLen)) (s : Finset N)
    (hi : ∀ x, (t x).isSome → x.2 ∈ s) (x₀ : Fin E × N) (hn : x₀.2 ∉ s) : t x₀ = none := by
  cases hx : t x₀ with
  | none => rfl
  | some _ => exact absurd (hi x₀ (by simp [hx])) hn

/-- Expected value of `if r in s then 1 else B` under a uniform draw from `N`. -/
public theorem prob_unif_hit_le {N : Type} [Fintype N] [Nonempty N] [DecidableEq N]
    {s : Finset N} {B : ℝ} (hB : 0 ≤ B) :
    (Fintype.card N : ℝ)⁻¹ * ∑ r : N, (if r ∈ s then (1 : ℝ) else B) ≤
      (s.card : ℝ) / (Fintype.card N : ℝ) + B := by
  have hN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos (α := N)
  calc (Fintype.card N : ℝ)⁻¹ * ∑ r : N, (if r ∈ s then (1 : ℝ) else B)
      ≤ (Fintype.card N : ℝ)⁻¹ * ∑ r : N, ((if r ∈ s then (1 : ℝ) else 0) + B) := by
        gcongr with r _; split_ifs <;> linarith
    _ = (s.card : ℝ) / (Fintype.card N : ℝ) + B := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        field_simp [hN.ne']

end LazyHelpers

end Cslib.Crypto.AIROM.SaltedUpdatableEnc
