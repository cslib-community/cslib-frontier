/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Games
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` IND1-Secrecy Reduction for Salted PVSS

Proves the concrete `P`-`BF-ROM` IND1-secrecy reduction `bfrom_saltedPvssInd1_le` for salted
Schoenmakers `(t + 1)`-out-of-`n` PVSS against any static corrupt coalition `I` of `<= t` parties
(i.e., `< t + 1`, with `I subseteq J` and `J.card = shamir.threshold = t`), combining:

1. **Zero-knowledge proof simulation**: outside the at most `P` coordinates fixed in `O.fixed`,
   `BitFixingOracle.toPMF_bind_update_uniform` and Chaum-Pedersen special-HVZK relabeling
   `z_i = w_i + c * f(x_i)` replace the honest parallel dealing proof by a witness-free
   programmed-oracle simulation, incurring `P / (|Salt| * q ^ |Party|)` per side.
2. **Exact zero-loss DDH embedding**: relabeling honest secret keys by `sk_i * x^(-1)`
   (`pk_i = sk_i * g`), replacing Shamir randomness by uniform coalition shares `sigma_J` via
   `Shamir.uniformOfFintype_map_restrict_share` and
   `Shamir.Feldman.interpCoeffCommitOfShares_eq_commit`, and computing
   `Y_i = sk_i * evalCommit C (point i)` outside `J` identifies the simulated real and random
   experiments exactly with the trapdoor-free DDH target games `saltedPvssDDHRealGame` and
   `saltedPvssDDHRandGame` (parameterized by `(O, B)`; see #25914 for the concrete/computational
   efficiency scope).

## Main results

* `Cslib.Crypto.AIROM.SaltedPVSS.bfrom_saltedPvssInd1_le`: concrete `P`-`BF-ROM` IND1-secrecy
  reduction `2 * P / (|Salt| * q ^ |Party|) + Adv(saltedPvssDDHRealGame, saltedPvssDDHRandGame)`
  for an arbitrary online distinguisher `B` (no query-bound parameter `T`).
-/

namespace Cslib.Crypto.AIROM.SaltedPVSS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing

section CoreReduction

variable {q : ℕ} [Fact q.Prime] {Salt Party G : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]

private noncomputable def ind1FixedReal {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I)
    (x : (ZMod q)ˣ) (sk : Party → (ZMod q)ˣ) (s : ZMod q) (r : Shamir.Randomness shamir) (U : G)
    (a : Salt) (w : Party → ZMod q) : Game :=
  let h : G := (x : ZMod q) • g
  let setup : PVSS.Setup q Party G := ⟨shamir, g, h⟩
  let pk : Party → G := fun i => (sk i : ZMod q) • h
  let d := PVSS.deal setup pk r s
  let t : Party → G × G := fun i => (w i • g, w i • pk i)
  O.toPMF.bind fun H =>
    let c := H (dealOracleInput a pk d t)
    let z : Party → ZMod q := fun i => w i + c * PVSS.evalPoly shamir (PVSS.polyVec shamir r s) i
    ProbComp.eval ((B ⟨a, h, pk, fun i => sk i.val, d.commit, d.encShare, ⟨t, z⟩, U⟩).run
      fun qry => pure (H qry))

private noncomputable def ind1FixedSim {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I)
    (x : (ZMod q)ˣ) (sk : Party → (ZMod q)ˣ) (s : ZMod q) (r : Shamir.Randomness shamir) (U : G)
    (a : Salt) : Game :=
  let h : G := (x : ZMod q) • g
  let setup : PVSS.Setup q Party G := ⟨shamir, g, h⟩
  let pk : Party → G := fun i => (sk i : ZMod q) • h
  let d := PVSS.deal setup pk r s
  (PMF.uniformOfFintype (ZMod q)).bind fun cSim =>
  (PMF.uniformOfFintype (Party → ZMod q)).bind fun z =>
  O.toPMF.bind fun H =>
    let t : Party → G × G := fun i =>
      (z i • g - cSim • PVSS.evalCommit setup d.commit i, z i • pk i - cSim • d.encShare i)
    ProbComp.eval ((B ⟨a, h, pk, fun i => sk i.val, d.commit, d.encShare, ⟨t, z⟩, U⟩).run
      fun qry => pure (Function.update H (dealOracleInput a pk d t) cSim qry))

private noncomputable def ind1FixedSimW {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I)
    (x : (ZMod q)ˣ) (sk : Party → (ZMod q)ˣ) (s : ZMod q) (r : Shamir.Randomness shamir) (U : G)
    (a : Salt) (w : Party → ZMod q) : Game :=
  let h : G := (x : ZMod q) • g
  let setup : PVSS.Setup q Party G := ⟨shamir, g, h⟩
  let pk : Party → G := fun i => (sk i : ZMod q) • h
  let d := PVSS.deal setup pk r s
  let t : Party → G × G := fun i => (w i • g, w i • pk i)
  (PMF.uniformOfFintype (ZMod q)).bind fun cSim =>
  O.toPMF.bind fun H =>
    let z : Party → ZMod q := fun i =>
      w i + cSim * PVSS.evalPoly shamir (PVSS.polyVec shamir r s) i
    ProbComp.eval ((B ⟨a, h, pk, fun i => sk i.val, d.commit, d.encShare, ⟨t, z⟩, U⟩).run
      fun qry => pure (Function.update H (dealOracleInput a pk d t) cSim qry))

omit [Nonempty Salt] in
private theorem ind1FixedSim_eq_bind_simW {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I)
    (x : (ZMod q)ˣ) (sk : Party → (ZMod q)ˣ) (s : ZMod q) (r : Shamir.Randomness shamir) (U : G)
    (a : Salt) :
    ind1FixedSim shamir I g O B x sk s r U a =
      (PMF.uniformOfFintype (Party → ZMod q)).bind fun w =>
        ind1FixedSimW shamir I g O B x sk s r U a w := by
  let h : G := (x : ZMod q) • g
  let setup : PVSS.Setup q Party G := ⟨shamir, g, h⟩
  let pk : Party → G := fun i => (sk i : ZMod q) • h
  let d := PVSS.deal setup pk r s
  let f : Party → ZMod q := fun i => PVSS.evalPoly shamir (PVSS.polyVec shamir r s) i
  dsimp only [ind1FixedSim, ind1FixedSimW]
  refine (congrArg (PMF.bind _) (funext fun cSim => ?_)).trans (PMF.bind_comm _ _ _)
  conv_lhs =>
    rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight fun i => cSim * f i),
      PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun w => ?_)
  have ht : (fun i => ((w i + cSim * f i) • g - cSim • PVSS.evalCommit setup d.commit i,
      (w i + cSim * f i) • pk i - cSim • d.encShare i)) = fun i => (w i • g, w i • pk i) := by
    funext i
    have hrel := PVSS.deal_dleq_relation setup pk r s i
    dsimp only [setup, d, f, PVSS.evalCommit] at hrel ⊢
    simp only [add_smul, mul_smul, ← hrel.1, ← hrel.2, add_sub_cancel_right]
  simp only [Function.comp_def, Equiv.coe_addRight, Pi.add_apply]
  dsimp only [setup, d, pk, h, f] at ht
  rw [ht]
  rfl

private theorem ind1Fixed_advantage_le {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I : Finset Party) (g : G) (hg : g ≠ 0)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I)
    (x : (ZMod q)ˣ) (sk : Party → (ZMod q)ˣ) (s : ZMod q) (r : Shamir.Randomness shamir) (U : G) :
    (Game.advantage
      ((PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (Party → ZMod q)).bind fun w =>
          ind1FixedReal shamir I g O B x sk s r U a w)
      ((PMF.uniformOfFintype Salt).bind fun a =>
        ind1FixedSim shamir I g O B x sk s r U a) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) := by
  let h : G := (x : ZMod q) • g
  let setup : PVSS.Setup q Party G := ⟨shamir, g, h⟩
  let pk : Party → G := fun i => (sk i : ZMod q) • h
  let d := PVSS.deal setup pk r s
  let emb : Salt × (Party → ZMod q) → SaltedPVSSDomain Salt Party G shamir.threshold :=
    fun p => dealOracleInput p.1 pk d fun i => (p.2 i • g, p.2 i • pk i)
  have hemb : Function.Injective emb := by
    intro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ heq
    simp only [emb, dealOracleInput, Prod.mk.injEq, Sum.inl.injEq,
      SaltedPVSSDealInput.mk.injEq] at heq
    obtain ⟨ha, -, -, -, ht⟩ := heq
    exact Prod.ext ha (funext fun i =>
      smul_left_injective (ZMod q) hg (Prod.mk.inj (congrFun ht i)).1)
  have hpair (F : Salt → (Party → ZMod q) → Game) :
      ((PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (Party → ZMod q)).bind (F a)) =
      (PMF.uniformOfFintype (Salt × (Party → ZMod q))).bind (fun p => F p.1 p.2) := by
    simpa only [Equiv.refl_apply] using
      Probability.PMF.uniformOfFintype_bind_bind_equiv
        (Equiv.refl (Salt × (Party → ZMod q))) (fun p => F p.1 p.2)
  simp_rw [ind1FixedSim_eq_bind_simW, hpair]
  have hcard : (Fintype.card (Salt × (Party → ZMod q)) : ℝ) =
      (Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party := by
    simp [Fintype.card_prod, ZMod.card]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum, hcard]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (g := fun p =>
      if emb p ∈ O.fixed then (1 : ℝ) else 0) fun p _ => by
        by_cases hfix : emb p ∈ O.fixed
        · simpa only [hfix, ↓reduceIte] using NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
        · have heq : ind1FixedReal shamir I g O B x sk s r U p.1 p.2 =
              ind1FixedSimW shamir I g O B x sk s r U p.1 p.2 := by
            unfold ind1FixedReal ind1FixedSimW
            conv_lhs => rw [← O.toPMF_bind_update_uniform hfix]
            rw [PMF.bind_bind]
            simp only [PMF.bind_map, Function.comp_def, emb, setup, d, pk, h, Function.update_self]
            exact PMF.bind_comm _ _ _
          simp [hfix, heq]) (by positivity)).trans ?_
  rw [Finset.sum_boole]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Finset.card_le_card_of_injOn emb
    (s := Finset.univ.filter fun p => emb p ∈ O.fixed) (t := O.fixed)
    (fun _ hp => (Finset.mem_filter.mp hp).2) fun _ _ _ _ h => hemb h).trans O.card_le

private def skRelabelEquiv (I : Finset Party) (x : (ZMod q)ˣ) :
    (Party → (ZMod q)ˣ) ≃ (Party → (ZMod q)ˣ) where
  toFun sk i := if i ∈ I then sk i else sk i * x⁻¹
  invFun sk i := if i ∈ I then sk i else sk i * x
  left_inv sk := funext fun i => by by_cases hi : i ∈ I <;> simp [hi]
  right_inv sk := funext fun i => by by_cases hi : i ∈ I <;> simp [hi]

omit [Fintype G] [DecidableEq G] in
private theorem deal_relabel_eq (shamir : Shamir.Params (ZMod q) Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (hJ : J.card = shamir.threshold) (g : G)
    (x : (ZMod q)ˣ) (sk : Party → (ZMod q)ˣ) (s : ZMod q) (r : Shamir.Randomness shamir) :
    let h : G := (x : ZMod q) • g
    let setup : PVSS.Setup q Party G := ⟨shamir, g, h⟩
    let pk' : Party → G := fun i => if i ∈ I then (sk i : ZMod q) • h else (sk i : ZMod q) • g
    let C' := Shamir.Feldman.interpCoeffCommitOfShares shamir g J (s • g)
      (fun l : J => Shamir.share shamir r s l.val)
    (fun i => ((skRelabelEquiv I x sk i : (ZMod q)ˣ) : ZMod q) • h) = pk' ∧
    (fun i : I => skRelabelEquiv I x sk i.val) = (fun i : I => sk i.val) ∧
    PVSS.dealCommit setup (PVSS.polyVec shamir r s) = C' ∧
    PVSS.dealEncShares setup pk' (PVSS.polyVec shamir r s) = fun i =>
      if i ∈ J then Shamir.share shamir r s i • pk' i
      else (sk i : ZMod q) • Shamir.Feldman.evalCommit C' (shamir.point i) := by
  intro h setup pk' C'
  have hC' : C' = Shamir.Feldman.commit shamir g r s :=
    Shamir.Feldman.interpCoeffCommitOfShares_eq_commit shamir g hJ.ge s r
  refine ⟨funext fun i => ?_, funext fun i => by simp [skRelabelEquiv, i.property], ?_, ?_⟩
  · by_cases hi : i ∈ I
    · simp [skRelabelEquiv, pk', hi]
    · simp only [skRelabelEquiv, Equiv.coe_fn_mk, pk', hi, ↓reduceIte, Units.val_mul,
        Units.val_inv_eq_inv_val, h, smul_smul, mul_assoc, inv_mul_cancel₀ x.ne_zero, mul_one]
  · rw [hC']
    funext j
    cases j using Fin.cases <;> rfl
  · rw [hC']
    funext i
    dsimp only [PVSS.dealEncShares, setup, pk']
    rw [PVSS.evalPoly_polyVec_eq_share]
    by_cases hi : i ∈ J
    · simp [hi]
    · have hni : i ∉ I := fun hmem => hi (hIJ hmem)
      simp only [hi, hni, ↓reduceIte, Shamir.Feldman.evalCommit_commit,
        smul_comm (sk i : ZMod q)]

private theorem ind1Sim_eq_ddhBody {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (hJ : J.card = shamir.threshold) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I)
    (x : (ZMod q)ˣ) (s : ZMod q) (U : G) :
    ((PMF.uniformOfFintype (Party → (ZMod q)ˣ)).bind fun sk =>
      (PMF.uniformOfFintype (Shamir.Randomness shamir)).bind fun r =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          ind1FixedSim shamir I g O B x sk s r U a) =
      saltedPvssDDHBody shamir I J g O B ((x : ZMod q) • g) (s • g) U := by
  let h : G := (x : ZMod q) • g
  let setup : PVSS.Setup q Party G := ⟨shamir, g, h⟩
  have hsk_map := Probability.PMF.uniformOfFintype_map_equiv (skRelabelEquiv I x)
  conv_lhs => rw [← hsk_map, PMF.bind_map]
  simp_rw [Function.comp_def, PMF.bind_comm (PMF.uniformOfFintype (Shamir.Randomness shamir))]
  rw [PMF.bind_comm, saltedPvssDDHBody]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun sk => ?_))
  conv_rhs => rw [← Shamir.uniformOfFintype_map_restrict_share shamir J hJ.le s, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  obtain ⟨hpk, hcor, hC, hY⟩ := deal_relabel_eq shamir I J hIJ hJ g x sk s r
  let body (pk : Party → G) (cor : I → (ZMod q)ˣ)
      (C : Fin (shamir.threshold + 1) → G) (Y : Party → G) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun cSim =>
    (PMF.uniformOfFintype (Party → ZMod q)).bind fun z =>
    O.toPMF.bind fun H =>
      let t : Party → G × G := fun i =>
        (z i • g - cSim • Shamir.Feldman.evalCommit C (shamir.point i),
         z i • pk i - cSim • Y i)
      ProbComp.eval ((B ⟨a, h, pk, cor, C, Y, ⟨t, z⟩, U⟩).run fun qry =>
        pure (Function.update H (a, Sum.inl ⟨pk, C, Y, t⟩) cSim qry))
  change body _ _ _ _ = body _ _ _ _
  rw [hpk, hcor]
  dsimp only [PVSS.deal, setup] at hC hY ⊢
  rw [hC, hY]
  simp only [dite_eq_ite]

private theorem ind1_bind_comm {α β γ δ ε ζ : Type}
    (μO : PMF α) (μa : PMF β) (μx : PMF γ) (μsk : PMF δ) (μs : PMF ε) (μr : PMF ζ)
    (k : α → β → γ → δ → ε → ζ → Game) :
    (μO.bind fun H => μa.bind fun a => μx.bind fun x => μsk.bind fun sk =>
      μs.bind fun s => μr.bind fun r => k H a x sk s r) =
    μx.bind fun x => μsk.bind fun sk => μs.bind fun s => μr.bind fun r =>
      μa.bind fun a => μO.bind fun H => k H a x sk s r := by
  rw [PMF.bind_comm]
  simp_rw [PMF.bind_comm μO]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

private theorem bfrom_ind1_sim_avg_le {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I : Finset Party) (g : G) (hg : g ≠ 0)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I)
    (Ulaw : (ZMod q)ˣ → ZMod q → PMF G) :
    (Game.advantage
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun x =>
        (PMF.uniformOfFintype (Party → (ZMod q)ˣ)).bind fun sk =>
        (PMF.uniformOfFintype (ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (Shamir.Randomness shamir)).bind fun r =>
        (Ulaw x s).bind fun U =>
        (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (Party → ZMod q)).bind fun w =>
          ind1FixedReal shamir I g O B x sk s r U a w)
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun x =>
        (PMF.uniformOfFintype (Party → (ZMod q)ˣ)).bind fun sk =>
        (PMF.uniformOfFintype (ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (Shamir.Randomness shamir)).bind fun r =>
        (Ulaw x s).bind fun U =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          ind1FixedSim shamir I g O B x sk s r U a) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) :=
  Game.advantage_bind_le _ _ _ fun x =>
    Game.advantage_bind_le _ _ _ fun sk =>
      Game.advantage_bind_le _ _ _ fun s =>
        Game.advantage_bind_le _ _ _ fun r =>
          Game.advantage_bind_le _ _ _ fun U =>
            ind1Fixed_advantage_le shamir I g hg O B x sk s r U

private theorem bfrom_ind1Real_sim_le {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (hJ : J.card = shamir.threshold) (g : G) (hg : g ≠ 0)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I) :
    (Game.advantage (bfromGame O (saltedPvssInd1RealExp shamir I g) B)
      (saltedPvssDDHRealGame shamir I J g O B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) := by
  refine (le_of_eq ?_).trans (bfrom_ind1_sim_avg_le shamir I g hg O B
    (fun x s => PMF.pure (s • ((x : ZMod q) • g))))
  congr 2
  · rw [bfromGame_eq, evalAgainstOracle, saltedPvssInd1RealExp]
    simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.pure_bind]
    refine (ind1_bind_comm O.toPMF _ _ _ _ _ _).trans ?_
    simp_rw [PMF.bind_comm O.toPMF]
    rfl
  · rw [saltedPvssDDHRealGame]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp_rw [PMF.pure_bind,
      show ∀ s : ZMod q, ((x : ZMod q) * s) • g = s • ((x : ZMod q) • g) from
        fun s => by rw [mul_comm, smul_smul],
      ← ind1Sim_eq_ddhBody shamir I J hIJ hJ g O B x]
    exact PMF.bind_comm _ _ _

private theorem bfrom_ind1Rand_sim_le {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (hJ : J.card = shamir.threshold) (g : G) (hg : g ≠ 0)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I) :
    (Game.advantage (bfromGame O (saltedPvssInd1RandExp shamir I g) B)
      (saltedPvssDDHRandGame shamir I J g O B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) := by
  refine (le_of_eq ?_).trans (bfrom_ind1_sim_avg_le shamir I g hg O B
    (fun x _ => (PMF.uniformOfFintype (ZMod q)).map fun u => u • ((x : ZMod q) • g)))
  congr 2
  · rw [bfromGame_eq, evalAgainstOracle, saltedPvssInd1RandExp]
    simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.bind_map, Function.comp_def]
    refine (ind1_bind_comm O.toPMF _ _ _ _ _ _).trans <|
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))))
    refine (congrArg (PMF.bind _) (funext fun _ => ?_)).trans (PMF.bind_comm _ _ _)
    rw [PMF.bind_comm]
    simp_rw [PMF.bind_comm O.toPMF]
    rw [PMF.bind_comm]
    rfl
  · rw [saltedPvssDDHRandGame]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp_rw [PMF.bind_map, Function.comp_def]
    have hu (s : ZMod q) :
        ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
          saltedPvssDDHBody shamir I J g O B ((x : ZMod q) • g) (s • g) (u • g)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun u =>
          saltedPvssDDHBody shamir I J g O B ((x : ZMod q) • g) (s • g)
            (u • ((x : ZMod q) • g)) := by
      conv_lhs =>
        rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulLeft₀ (x : ZMod q) x.ne_zero),
          PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun _ => by
        simp only [Function.comp_def, Equiv.mulLeft₀_apply, smul_smul, mul_comm])
    simp_rw [hu, ← ind1Sim_eq_ddhBody shamir I J hIJ hJ g O B x,
      PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (Party → (ZMod q)ˣ))]
    exact congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _))

/-- **`P`-BF-ROM Salted PVSS IND1-Secrecy Reduction.** For any static corrupt coalition
`I subseteq J` with `J.card = shamir.threshold` (`= t < t + 1`), any generator `g : G`, any
`P`-bit-fixing oracle `O`, and any (unrestricted, query-unbounded) online distinguisher `B`,
IND1-secrecy advantage is bounded by `2 * P / (|Salt| * q ^ |Party|)` plus the trapdoor-free DDH
distinguishing advantage of `(O, B)` (concrete intermediate reduction step; see #25914 for the
computational-efficiency gap). Valid at all boundaries (`g = 0`, `P = 0`, `|Salt| = 1`,
`|Party| = 0`). -/
public theorem bfrom_saltedPvssInd1_le {P : ℕ} (shamir : Shamir.Params (ZMod q) Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (hJ : J.card = shamir.threshold) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I) :
    (Game.advantage
      (bfromGame O (saltedPvssInd1RealExp shamir I g) B)
      (bfromGame O (saltedPvssInd1RandExp shamir I g) B) : ℝ) ≤
      2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) +
        (Game.advantage
          (saltedPvssDDHRealGame shamir I J g O B)
          (saltedPvssDDHRandGame shamir I J g O B) : ℝ) := by
  by_cases hg : g = 0
  · subst hg
    have heq : bfromGame O (saltedPvssInd1RealExp shamir I 0) B =
        bfromGame O (saltedPvssInd1RandExp shamir I 0) B := by
      simp only [bfromGame_eq, evalAgainstOracle, saltedPvssInd1RealExp, saltedPvssInd1RandExp,
        smul_zero, run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, PMF.bind_const]
    rw [heq, Game.advantage_self, NNReal.coe_zero]
    positivity
  have h1 := bfrom_ind1Real_sim_le shamir I J hIJ hJ g hg O B
  have h2 := bfrom_ind1Rand_sim_le shamir I J hIJ hJ g hg O B
  set gR := bfromGame O (saltedPvssInd1RealExp shamir I g) B
  set gI := bfromGame O (saltedPvssInd1RandExp shamir I g) B
  set dR := saltedPvssDDHRealGame shamir I J g O B
  set dI := saltedPvssDDHRandGame shamir I J g O B
  have htri1 : (Game.advantage gR gI : ℝ) ≤ (Game.advantage gR dR : ℝ) + Game.advantage dR gI := by
    exact_mod_cast Game.advantage_triangle gR dR gI
  have htri2 : (Game.advantage dR gI : ℝ) ≤ (Game.advantage dR dI : ℝ) + Game.advantage gI dI := by
    have h := Game.advantage_triangle dR dI gI
    rw [Game.advantage_comm dI gI] at h
    exact_mod_cast h
  have htwo : (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) +
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) =
      2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ Fintype.card Party) := by ring
  linarith

end CoreReduction

end Cslib.Crypto.AIROM.SaltedPVSS
