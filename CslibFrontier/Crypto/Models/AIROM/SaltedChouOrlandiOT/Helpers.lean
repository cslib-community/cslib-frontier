/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
import CslibFrontier.Crypto.Models.AIROM.Transport
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Cylinder, Bit-Fixing Slice, and Tracing Helpers for Salted Chou-Orlandi OT

Infrastructure shared between the both-key recovery reduction (`BothKeys.lean`) and the
real-vs-ideal simulator reduction (`Simulator.lean`):

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.extendBitFixingOracle`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.cylinderAcc_eq_scaled_bfrom`: exact identity expressing
  `cylinderAcc O.toPMF J z prog` as `(1 / |R| ^ |J|) * Pr[evalAgainstOracle O'.toPMF prog]`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.bitFixingOracle_toPMF_double_resample`: domain-agnostic
  two-coordinate resampling identity for `BitFixingOracle.toPMF` under range equivalences.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.card_saltedCoOt_fixed_le`: at most `P` challenge pairs
  `(s, a)` hit any fixed coordinate `(s, <a smul g, _, _>)` in `O.fixed` under injective
  `k |-> k smul g`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.evalAgainstOracle_sample_salt_scalar`: pull uniform
  `(s, a) <- $t Salt x ZMod q` outside `evalAgainstOracle`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.simulateState_coOtTrace_query_inl`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.simulateState_coOtTrace_query_inr`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.support_len_coOtTrace_le`: single-step unfolding and
  log-length bound for `simulateState coOtTrace`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.cylinderAcc_coOtTrace_abs_sub_le`: shared stage-1
  `cylinderAcc` induction coupling a direct run against a `coOtTrace`-logged continuation.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-- Extend a `P`-bit-fixing oracle `O` by additionally fixing the coordinates in `J` to `z`. -/
@[expose] public def extendBitFixingOracle {D R : Type} [DecidableEq D] {P : ℕ}
    (O : BitFixingOracle D R P) (J : Finset D) (z : D → R) :
    BitFixingOracle D R (P + J.card) where
  fixed := O.fixed ∪ J
  card_le := (Finset.card_union_le O.fixed J).trans (Nat.add_le_add_right O.card_le J.card)
  vals x := if x ∈ O.fixed then O.vals x else z x

/-- On any cylinder `J` disjoint from `O.fixed`, `cylinderAcc O.toPMF J z prog` equals
`(1 / |R| ^ |J|) * Pr[evalAgainstOracle (extendBitFixingOracle O J z).toPMF prog]`. -/
public theorem cylinderAcc_eq_scaled_bfrom {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle D R P) {J : Finset D} (hJI : Disjoint J O.fixed) (z : D → R)
    (prog : ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc O.toPMF J z prog =
      ((1 : ℝ) / (Fintype.card R : ℝ) ^ J.card) *
        Pr[evalAgainstOracle (extendBitFixingOracle O J z).toPMF prog] := by
  classical
  have hcardU : (O.fixed ∪ J).card = O.fixed.card + J.card :=
    Finset.card_union_of_disjoint hJI.symm
  have hleD : O.fixed.card + J.card ≤ Fintype.card D :=
    hcardU ▸ Finset.card_le_univ (O.fixed ∪ J)
  have hpow : ((1 : ℝ) / (Fintype.card R : ℝ) ^ J.card) *
      ((1 : ℝ) / (Fintype.card R : ℝ) ^ (Fintype.card D - (O.fixed ∪ J).card)) =
      (1 : ℝ) / (Fintype.card R : ℝ) ^ (Fintype.card D - O.fixed.card) := by
    rw [hcardU, one_div_mul_one_div, ← pow_add]
    congr 2
    omega
  rw [cylinderAcc, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [toPMF_apply_eq O H, toPMF_apply_eq (extendBitFixingOracle O J z) H]
  by_cases hJ : ∀ x ∈ J, H x = z x
  · by_cases hF : ∀ x ∈ O.fixed, H x = O.vals x
    · have hU : ∀ x ∈ (extendBitFixingOracle O J z).fixed,
          H x = (extendBitFixingOracle O J z).vals x := fun x hx => by
        rcases Finset.mem_union.mp hx with hxF | hxJ
        · simp only [extendBitFixingOracle, hxF, ↓reduceIte, hF x hxF]
        · have hxNotF : x ∉ O.fixed := Finset.disjoint_left.mp hJI hxJ
          simp only [extendBitFixingOracle, hxNotF, ↓reduceIte, hJ x hxJ]
      rw [ite_eq_left hJ, ite_eq_left hF, ite_eq_left hU]
      dsimp only [extendBitFixingOracle]
      rw [← mul_assoc, hpow]
    · have hnotU : ¬ ∀ x ∈ (extendBitFixingOracle O J z).fixed,
          H x = (extendBitFixingOracle O J z).vals x := fun h => hF fun x hx => by
        simpa only [extendBitFixingOracle, hx, ↓reduceIte] using h x (Finset.mem_union_left J hx)
      rw [ite_eq_left hJ, ite_eq_right hF, ite_eq_right hnotU, zero_mul, mul_zero]
  · have hnotU : ¬ ∀ x ∈ (extendBitFixingOracle O J z).fixed,
        H x = (extendBitFixingOracle O J z).vals x := fun h => hJ fun x hx => by
      have hxNotF : x ∉ O.fixed := Finset.disjoint_left.mp hJI hx
      simpa only [extendBitFixingOracle, hxNotF, ↓reduceIte] using
        h x (Finset.mem_union_right O.fixed hx)
    rw [ite_eq_right hJ, ite_eq_right hnotU, zero_mul, mul_zero]

/-- Domain-agnostic two-coordinate resampling identity for `BitFixingOracle.toPMF`: updating two
unfixed coordinates `q0, q1` via independent uniform samples mapped through range equivalences
`e0, e1` preserves `O'.toPMF`. -/
public theorem bitFixingOracle_toPMF_double_resample {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {P' : ℕ}
    (O' : BitFixingOracle D R P') {q0 q1 : D} (hq0 : q0 ∉ O'.fixed) (hq1 : q1 ∉ O'.fixed)
    (e0 e1 : R ≃ R) :
    O'.toPMF = PMF.bind O'.toPMF fun H =>
      (PMF.uniformOfFintype R).bind fun y0 =>
        (PMF.uniformOfFintype R).map fun y1 =>
          Function.update (Function.update H q1 (e1 y1)) q0 (e0 y0) := by
  classical
  conv_lhs => rw [← O'.toPMF_bind_update_uniform hq0, ← O'.toPMF_bind_update_uniform hq1]
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind O'.toPMF) (funext fun H => ?_)
  rw [PMF.bind_map]
  conv_lhs =>
    arg 1
    rw [← Probability.PMF.uniformOfFintype_map_equiv e1]
  rw [PMF.bind_map]
  conv_lhs =>
    arg 2
    ext y1
    rw [Function.comp_apply, Function.comp_apply,
      ← Probability.PMF.uniformOfFintype_map_equiv e0, PMF.map_comp]
  exact PMF.bind_comm _ _ fun y1 y0 =>
    PMF.pure (Function.update (Function.update H q1 (e1 y1)) q0 (e0 y0))

/-- Under injective `k |-> k smul g`, at most `P` challenge pairs `(s, a)` hit any fixed coordinate
`(s, <a smul g, _, _>)` in `O.fixed`. -/
public theorem card_saltedCoOt_fixed_le {Salt G : Type} {q mLen P : ℕ} [NeZero q]
    [Fintype Salt] [SMul (ZMod q) G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g)
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P) :
    open scoped Classical in
    (Finset.univ.filter fun p : Salt × ZMod q =>
      ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g).card ≤ P := by
  classical
  let f : Salt × ZMod q → Salt × G := fun (s, a) => (s, a • g)
  have hf_inj : Function.Injective f := fun ⟨s1, a1⟩ ⟨s2, a2⟩ heq => by
    obtain ⟨rfl, ha⟩ := Prod.mk.inj heq
    exact congrArg (s1, ·) (hg ha)
  have hsub : (Finset.univ.filter fun p : Salt × ZMod q =>
      ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g).image f ⊆
      O.fixed.image (fun (s, t) => (s, t.senderMsg)) := by
    intro y hy
    obtain ⟨⟨s, a⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t, ht, hmsg⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_image.mpr ⟨(s, t), ht, by simp only [f, hmsg]⟩
  calc (Finset.univ.filter fun p : Salt × ZMod q =>
          ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g).card
      = ((Finset.univ.filter fun p : Salt × ZMod q =>
          ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g).image f).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (O.fixed.image (fun (s, t) => (s, t.senderMsg))).card := Finset.card_le_card hsub
    _ ≤ O.fixed.card := Finset.card_image_le
    _ ≤ P := O.card_le

/-- Average probability over uniform `(s, a) <- $t Salt x ZMod q` in `evalAgainstOracle`. -/
public theorem evalAgainstOracle_sample_salt_scalar {Salt D R : Type} {q : ℕ} [NeZero q]
    [Fintype Salt] [Nonempty Salt]
    (μ : PMF (D → R)) (loop : Salt → ZMod q → ProbOracleComp (fun _ : D => R) Bool) :
    Pr[evalAgainstOracle μ
        (ProbOracleComp.sample ($ᵗ Salt) >>= fun s =>
          ProbOracleComp.sample ($ᵗ ZMod q) >>= fun a => loop s a)] =
      ((Fintype.card Salt : ℝ) * (q : ℝ))⁻¹ *
        ∑ s : Salt, ∑ a : ZMod q, Pr[evalAgainstOracle μ (loop s a)] := by
  have heq : evalAgainstOracle μ
        (ProbOracleComp.sample ($ᵗ Salt) >>= fun s =>
          ProbOracleComp.sample ($ᵗ ZMod q) >>= fun a => loop s a) =
      (PMF.uniformOfFintype Salt).bind fun s =>
        (PMF.uniformOfFintype (ZMod q)).bind fun a =>
          evalAgainstOracle μ (loop s a) := by
    simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun s => ?_)
    exact PMF.bind_comm _ _ _
  rw [heq, Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
    ZMod.card q, ← Finset.mul_sum, ← mul_assoc, mul_inv]

/-- Step lemma for `simulateState coOtTrace` on a private coin flip `Sum.inl m`. -/
public theorem simulateState_coOtTrace_query_inl {Salt G α : Type} {mLen : ℕ} (m : ℕ)
    (cont : probOracleSpec (fun _ : SaltedCoOtDomain Salt G => BitString mLen) (Sum.inl m) →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (log : List (SaltedCoOtDomain Salt G)) :
    (ProbOracleComp.simulateState coOtTrace (OracleComp.query (Sum.inl m) >>= cont)).run log =
      OracleComp.query (Sum.inl m) >>= fun a =>
        (ProbOracleComp.simulateState coOtTrace (cont a)).run log := by
  change (ProbOracleComp.simulateState coOtTrace
    (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run log = _
  rw [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift]
  change (OracleComp.query (Sum.inl m) >>= fun a => pure (a, log)) >>= _ = _
  rw [bind_assoc]
  exact congrArg (OracleComp.query (Sum.inl m) >>= ·) (funext fun a => pure_bind _ _)

/-- Step lemma for `simulateState coOtTrace` on an external oracle query `Sum.inr x`. -/
public theorem simulateState_coOtTrace_query_inr {Salt G α : Type} {mLen : ℕ}
    (x : SaltedCoOtDomain Salt G)
    (cont : probOracleSpec (fun _ : SaltedCoOtDomain Salt G => BitString mLen) (Sum.inr x) →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (log : List (SaltedCoOtDomain Salt G)) :
    (ProbOracleComp.simulateState coOtTrace (OracleComp.query (Sum.inr x) >>= cont)).run log =
      OracleComp.query (Sum.inr x) >>= fun r =>
        (ProbOracleComp.simulateState coOtTrace (cont r)).run (x :: log) := by
  change (ProbOracleComp.simulateState coOtTrace (ProbOracleComp.query x >>= cont)).run log = _
  rw [simulateState_bind, simulateState_query, StateT.run_bind]
  rfl

/-- Every log produced by `simulateState coOtTrace` on a `T`-query-bounded program has length at
most `T`. -/
public theorem support_len_coOtTrace_le {Salt G α : Type} {mLen T : ℕ}
    (H : SaltedCoOtDomain Salt G → BitString mLen)
    {prog : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α}
    (hp : prog.IsQueryBounded T) (out : α) (log : List (SaltedCoOtDomain Salt G))
    (hmem : (out, log) ∈ (ProbComp.eval
      (((ProbOracleComp.simulateState coOtTrace prog).run []).run
        fun x => pure (H x))).support) :
    log.length ≤ T := by
  have hrun := run_simulateState coOtTrace prog [] (fun x => pure (H x))
  have hrunW : ProbComp.eval
      (((ProbOracleComp.simulateState coOtTrace prog).run []).run fun x => pure (H x)) =
      ProbOracleComp.runWith
        (OracleComp.traceHandler (fun x => PMF.pure (H x)) (fun x _ => [x])) prog [] := by
    rw [hrun, eval_runState]
    congr 1
    funext x l
    simp only [coOtTrace, OracleComp.traceHandler_apply, StateT.run, map_eq_pure_bind,
      run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure]
    exact (PMF.pure_bind (H x) fun a => PMF.pure (a, [x] ++ l)).symm
  rw [hrunW] at hmem
  have hle := length_le_of_mem_support_runWith_traceHandler hp
    (fun x => PMF.pure (H x)) (fun x _ => [x]) (fun _ _ => le_rfl) hmem
  simpa only [List.length_nil, zero_add] using hle

/-- Shared stage-1 `cylinderAcc` induction coupling `p >>= kReal` against a `coOtTrace`-logged
execution with continuations `kSim` and `kBad`, allowing an additive cylinder term `c * Pr[cyl]`. -/
public theorem cylinderAcc_coOtTrace_abs_sub_le {Salt G α : Type} {mLen P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P) (c : ℝ)
    (kReal : α → ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool)
    (kSim kBad : α → List (SaltedCoOtDomain Salt G) →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool)
    (hleaf : ∀ (J : Finset (SaltedCoOtDomain Salt G))
      (z : SaltedCoOtDomain Salt G → BitString mLen)
      (log : List (SaltedCoOtDomain Salt G)),
      Disjoint J O.fixed → (∀ x, x ∉ O.fixed → (x ∈ log ↔ x ∈ J)) → ∀ a : α,
      |cylinderAcc O.toPMF J z (kReal a) - cylinderAcc O.toPMF J z (kSim a log)| ≤
        c * Pr[O.toPMF, {H | ∀ u ∈ J, H u = z u}] + cylinderAcc O.toPMF J z (kBad a log))
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α) :
    ∀ (J : Finset (SaltedCoOtDomain Salt G)) (z : SaltedCoOtDomain Salt G → BitString mLen)
      (log : List (SaltedCoOtDomain Salt G)),
      Disjoint J O.fixed → (∀ x, x ∉ O.fixed → (x ∈ log ↔ x ∈ J)) →
      |cylinderAcc O.toPMF J z (p >>= kReal) -
        cylinderAcc O.toPMF J z ((ProbOracleComp.simulateState coOtTrace p).run log >>=
          fun (a, log') => kSim a log')| ≤
        c * Pr[O.toPMF, {H | ∀ u ∈ J, H u = z u}] +
        cylinderAcc O.toPMF J z ((ProbOracleComp.simulateState coOtTrace p).run log >>=
          fun (a, log') => kBad a log') := by
  induction p using OracleComp.induction with
  | pure a =>
    intro J z log hJI hlog
    simpa only [pure_bind, simulateState_pure, StateT.run_pure] using hleaf J z log hJI hlog a
  | query_bind qx cont ih =>
    intro J z log hJI hlog
    cases qx with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
          OracleComp.query (Sum.inl m) >>= cont from rfl,
        bind_assoc, simulateState_coOtTrace_query_inl, bind_assoc, bind_assoc,
        cylinderAcc_query_inl, cylinderAcc_query_inl, cylinderAcc_query_inl,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ih i J z log hJI hlog)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹)
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hmul
    | inr x =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont =
          OracleComp.query (Sum.inr x) >>= cont from rfl,
        bind_assoc, simulateState_coOtTrace_query_inr, bind_assoc, bind_assoc]
      have hfix : ∀ H ∈ O.toPMF.support, ∀ u ∈ O.fixed, H u = O.vals u :=
        fun H hH => (O.mem_support_toPMF_iff H).mp hH
      by_cases hxF : x ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z hfix hxF,
          cylinderAcc_query_inr_fixed O.toPMF J z hfix hxF,
          cylinderAcc_query_inr_fixed O.toPMF J z hfix hxF]
        exact ih (O.vals x) J z (x :: log) hJI fun u hu => by
          simp only [List.mem_cons, show u ≠ x from fun h => hu (h ▸ hxF), false_or, hlog u hu]
      · by_cases hxJ : x ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hxJ,
            cylinderAcc_query_inr_mem O.toPMF z hxJ,
            cylinderAcc_query_inr_mem O.toPMF z hxJ]
          exact ih (z x) J z (x :: log) hJI fun u hu => by
            by_cases hux : u = x
            · simp only [hux, List.mem_cons, true_or, hxJ]
            · simp only [List.mem_cons, hux, false_or, hlog u hu]
        · rw [cylinderAcc_split_coord O.toPMF z hxJ, cylinderAcc_split_coord O.toPMF z hxJ,
            cylinderAcc_split_coord O.toPMF z hxJ, ← Finset.sum_sub_distrib]
          have hJI' : Disjoint (insert x J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hxF, hJI⟩
          have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
            (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
              ih r (insert x J) (Function.update z x r) (x :: log) hJI' fun u hu => by
                simp only [List.mem_cons, Finset.mem_insert, hlog u hu])
          rw [Finset.sum_add_distrib] at hsum
          have hcyl : ∑ r : BitString mLen,
                c * Pr[O.toPMF, {H | ∀ u ∈ insert x J, H u = Function.update z x r u}] =
              c * Pr[O.toPMF, {H | ∀ u ∈ J, H u = z u}] := by
            simp_rw [O.toPMF_cylinder_toReal hJI', O.toPMF_cylinder_toReal hJI,
              Finset.card_insert_of_notMem hxJ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              BitString.card, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
            field_simp [(show (0 : ℝ) < (2 : ℝ) ^ mLen by positivity).ne']
          linarith

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
