/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.Defs
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` Pre-Hit and Selective DDH Reductions for Salted RO IPFE

Proves the `(P, T)`-`BF-ROM` pre-challenge mask-hitting bound and the Abdalla-Bourse-De Caro-
Pointcheval selective IND-CPA reduction to the trapdoor-free DDH target games for the salted RO
IPFE scheme in `CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.Defs`:

1. **Unconditional pre-challenge mask-hitting bound** (`bfrom_saltedIPFEPreHit_le`): reusing
   `Cslib.ProbOracleComp.sum_predHitProb_le` from
   `CslibFrontier/Languages/Probabilistic/Oracle/Latch.lean`, any `T`-query adversary hits
   `(a, (mpk, r • g), *)` before `.challenge` with probability at most `(q + 2) * T / |F|`.
2. **Conditional `#25914` selective IND-CPA DDH reduction** (`bfrom_saltedIPFE_le` and
   `bfrom_saltedIPFE_le_of_ddh_le`): proves exact `PMF` equalities
   `saltedIPFEDDHRealGame g q side O B = bfromGame O (saltedIPFEExp g q side) B` and
   `saltedIPFEDDHRandGame g q false O B = saltedIPFEDDHRandGame g q true O B`, yielding the
   triangle-inequality bound into the trapdoor-free `@[expose]` DDH target games
   `saltedIPFEDDHRealGame` and `saltedIPFEDDHRandGame`.

## Scope disclosure

For `T >= 1`, `bfrom_saltedIPFE_le` and `bfrom_saltedIPFE_le_of_ddh_le` are intermediate
reduction steps conditioned directly on the proof-built `BF-ROM` DDH target games
`saltedIPFEDDHRealGame` and `saltedIPFEDDHRandGame` (with no adversary efficiency class or
reduction efficiency certificate; see `#25914`). Standalone computational DDH security of salted
RO IPFE remains open, and for `T >= 1` bounding those target games requires `P < |F|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFEPreHit_le`: unconditional `(P, T)`-`BF-ROM`
  pre-challenge mask-hitting bound `(q + 2) * T / |F|`.
* `Cslib.Crypto.AIROM.SaltedInnerProdFE.saltedIPFEDDHRealGame_eq_bfrom`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.saltedIPFEDDHRandGame_false_eq_true`: exact game
  identities for the selective DDH hybrid.
* `Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFE_le`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFE_le_of_ddh_le`: `(P, T)`-`BF-ROM`
  selective IND-CPA reduction to the trapdoor-free DDH target games.
-/

namespace Cslib.Crypto.AIROM.SaltedInnerProdFE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unconditional Pre-Challenge Mask-Hitting Bound -/

section PreHit

variable {F G Salt State : Type} {ell : ℕ}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt]
  [DecidableEq Salt] in
private theorem prob_simulateState_latch_eq_predHitProb
    (H : SaltedIPFEDomain Salt G ell → G)
    (pred : SaltedIPFEDomain Salt G ell → Bool)
    (prog : ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool) (b : Bool) :
    Pr[((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
          (fun d _ => pred d)) prog).run b >>= fun res => pure res.2).run fun x => pure (H x)] =
      ((ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q))
        prog b).toOuterMeasure {x | x.2 = true}).toReal := by
  have heval :
      ProbComp.eval (((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
          (fun d _ => pred d)) prog).run b).run fun x => pure (H x)) =
      ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q)) prog b := by
    rw [ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState]
    congr 2 with d s
    change (ProbComp.eval (((fun r => (r, s || pred d)) <$>
      ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G) d).run
      fun q => pure (H q))) _ =
      (PMF.map (fun r => (r, s || pred d)) (PMF.pure (H d))) _
    rw [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_map, ProbComp.eval_pure]
  let μ := ProbOracleComp.runWith
    (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q)) prog b
  have hlhs : Pr[((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
          (fun d _ => pred d)) prog).run b >>= fun res => pure res.2).run fun x => pure (H x)] =
      ∑ x : Bool × Bool, (μ x).toReal * if x.2 = true then 1 else 0 := by
    rw [ProbOracleComp.run_bind, ProbComp.probability_bind, heval]
    refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
    cases x.2 <;> simp [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_apply]
  have hrhs : (μ.toOuterMeasure {x | x.2 = true}).toReal =
      ∑ x : Bool × Bool, (μ x).toReal * if x.2 = true then 1 else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
      by_cases hx : x.2 = true <;> simp [Set.indicator, hx, PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.2 = true <;> simp [Set.indicator, hx]
  rw [hlhs, hrhs]

private noncomputable def preHitBody (g : G) (q : ℕ) (a : Salt) (s : Fin ell → F) (r : F)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool :=
  (ProbOracleComp.simulateState
    (OracleComp.latchHandler
      (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
      (fun d _ => match d with
        | (qa, (qmpk, qc0), _) =>
            decide (qa = a ∧ qmpk = saltedIPFEMpkGen g s ∧ qc0 = r • g)))
    (saltedIPFEPreCore a (saltedIPFEMpkGen g s) (saltedIPFEKeyGen s) q B)).run false >>=
    fun res => pure res.2

omit [Fintype G] [Fintype Salt] [Nonempty Salt] in
private theorem preHitBody_fixed_le [Finite G] {q T : ℕ}
    {g : G} (hg : Function.Bijective fun k : F => k • g)
    (B : SaltedIPFEOnline F G Salt State ell)
    (hB : ∀ c, (B c).IsQueryBounded T)
    (H : SaltedIPFEDomain Salt G ell → G) (a : Salt) (s : Fin ell → F) :
    (Fintype.card F : ℝ)⁻¹ * ∑ r : F,
      Pr[(preHitBody g q a s r B).run fun x => pure (H x)] ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  let : Fintype G := Fintype.ofFinite G
  let mpk := saltedIPFEMpkGen g s
  let proj : SaltedIPFEDomain Salt G ell → Option G := fun d =>
    match d with
    | (qa, (qmpk, qc0), _) => if qa = a ∧ qmpk = mpk then some qc0 else none
  have hpred (c0 : G) (d : SaltedIPFEDomain Salt G ell) :
      (match d with | (qa, (qmpk, qc0), _) => decide (qa = a ∧ qmpk = mpk ∧ qc0 = c0)) =
        decide (proj d = some c0) := by
    rcases d with ⟨qa, ⟨qmpk, qc0⟩, i⟩
    by_cases h : qa = a ∧ qmpk = mpk
    · simp [proj, h]
    · simp only [proj, h, ↓reduceIte]
      rw [decide_eq_false (fun ⟨ha, hm, _⟩ => h ⟨ha, hm⟩), decide_eq_false (by simp)]
  let e : F ≃ G := Equiv.ofBijective (fun r : F => r • g) hg
  have hsum_le : ∑ c0 : G,
      ProbOracleComp.predHitProb H (fun d => decide (proj d = some c0))
        (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B) ≤
      (((q + 2) * T : ℕ) : ℝ) :=
    ProbOracleComp.sum_predHitProb_le H proj
      (isQueryBounded_saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q hB)
  have hrew (r : F) :
      Pr[(preHitBody g q a s r B).run fun x => pure (H x)] =
      ProbOracleComp.predHitProb H (fun d => decide (proj d = some (e r)))
        (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B) := by
    unfold preHitBody
    have hp_eq : (fun (d : SaltedIPFEDomain Salt G ell) (_ : G) =>
        match d with
        | (qa, (qmpk, qc0), _) => decide (qa = a ∧ qmpk = mpk ∧ qc0 = r • g)) =
        fun d _ => decide (proj d = some (r • g)) :=
      funext fun d => funext fun _ => hpred (r • g) d
    change Pr[((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
          (fun d _ => match d with
            | (qa, (qmpk, qc0), _) => decide (qa = a ∧ qmpk = mpk ∧ qc0 = r • g)))
        (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B)).run false >>=
        fun res => pure res.2).run fun x => pure (H x)] = _
    rw [hp_eq]
    exact prob_simulateState_latch_eq_predHitProb H
      (fun d => decide (proj d = some (r • g)))
      (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B) false
  simp_rw [hrew]
  rw [e.sum_comp (fun c0 =>
    ProbOracleComp.predHitProb H (fun d => decide (proj d = some c0))
      (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- **Unconditional `(P, T)`-`BF-ROM` Pre-Challenge Mask-Hitting Bound.** For every bit-fixing
oracle `O` and every `T`-query adversary `B`, the probability that `B` queries any coordinate of
`(a, (mpk, r * g), *)` before requesting `.challenge` is at most `(q + 2) * T / |F|`, proved via
`Cslib.ProbOracleComp.sum_predHitProb_le`. -/
public theorem bfrom_saltedIPFEPreHit_le {P q T : ℕ}
    {g : G} (hg : Function.Bijective fun k : F => k • g)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedIPFEPreHitExp g q) B) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hF : (0 : ℝ) < Fintype.card (Fin ell → F) := by
    exact_mod_cast Fintype.card_pos (α := Fin ell → F)
  have havg (H : SaltedIPFEDomain Salt G ell → G) :
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        (Fintype.card (Fin ell → F) : ℝ)⁻¹ * ∑ s : Fin ell → F,
          (Fintype.card F : ℝ)⁻¹ * ∑ r : F,
            Pr[(preHitBody g q a s r B).run fun x => pure (H x)] ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have h2 (a : Salt) :
        (Fintype.card (Fin ell → F) : ℝ)⁻¹ * ∑ s : Fin ell → F,
          (Fintype.card F : ℝ)⁻¹ * ∑ r : F,
            Pr[(preHitBody g q a s r B).run fun x => pure (H x)] ≤
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
        preHitBody_fixed_le hg B hB H a s) (inv_nonneg.mpr hF.le)).trans_eq <| by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hF.ne']
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h2 a)
      (inv_nonneg.mpr hS.le)).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hS.ne']
  rw [Game.coe_succProbability]
  change (O.toPMF.bind (fun H =>
    ProbComp.eval ((do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let s ← ProbOracleComp.sample ($ᵗ (Fin ell → F))
      let r ← ProbOracleComp.sample ($ᵗ F)
      preHitBody g q a s r B).run fun x => pure (H x))) true).toReal ≤ _
  simp only [Probability.PMF.bind_apply_toReal, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  exact Probability.PMF.sum_mul_le O.toPMF _ _ fun H => by
    have h := havg H
    simp_rw [Finset.mul_sum] at h ⊢
    exact h

end PreHit

/-! ### Exact DDH Identities and Conditional `(P, T)`-`BF-ROM` Reduction -/

section DDHReduction

variable {F G Salt State : Type} {ell : ℕ}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

omit [Fintype F] [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
private theorem preLoop_congr_keyOf
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G)
    (keyOf1 keyOf2 : (Fin ell → F) → F)
    (hkey : ∀ y, innerProd y x0 = innerProd y x1 → keyOf1 y = keyOf2 y)
    (c0 : G) (encOf : (Fin ell → G) → SaltedIPFECiphertext G ell)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ∀ (rem : ℕ) (lastKey : Option F) (st : State),
      saltedIPFEPreLoop x0 x1 a mpk keyOf1 c0 encOf B rem lastKey st =
        saltedIPFEPreLoop x0 x1 a mpk keyOf2 c0 encOf B rem lastKey st := fun rem lastKey st => by
  have hpost (ct : SaltedIPFECiphertext G ell) :
      ∀ (r : ℕ) (lk : Option F) (st' : State),
        saltedIPFEPostLoop x0 x1 a mpk keyOf1 ct B r lk st' =
          saltedIPFEPostLoop x0 x1 a mpk keyOf2 ct B r lk st' := by
    intro r
    induction r with
    | zero =>
      intro lk st'
      unfold saltedIPFEPostLoop
      refine congrArg (_ >>= ·) (funext fun act => by cases act <;> rfl)
    | succ r ih =>
      intro lk st'
      unfold saltedIPFEPostLoop
      refine congrArg (_ >>= ·) (funext fun act => ?_)
      cases act with
      | keyQuery y st'' =>
        by_cases h : innerProd y x0 = innerProd y x1
        · simp only [h, ↓reduceIte, hkey y h, ih]
        · simp only [h, ↓reduceIte]
      | _ => rfl
  induction rem generalizing lastKey st with
  | zero =>
    unfold saltedIPFEPreLoop
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | challenge st' =>
      exact congrArg (_ >>= ·) (funext fun pad => hpost (encOf pad) 0 none st')
    | _ => rfl
  | succ rem ih =>
    unfold saltedIPFEPreLoop
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | keyQuery y st' =>
      by_cases h : innerProd y x0 = innerProd y x1
      · simp only [h, ↓reduceIte, hkey y h, ih]
      · simp only [h, ↓reduceIte]
    | challenge st' =>
      exact congrArg (_ >>= ·) (funext fun pad => hpost (encOf pad) (rem + 1) none st')
    | _ => rfl

omit [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
private theorem eval_saltedIPFEDDHBody_reparam (g : G) (q : ℕ) (side : Bool)
    (a : Salt) (alpha r e : F) (H : SaltedIPFEDomain Salt G ell → G)
    (B : SaltedIPFEOnline F G Salt State ell) :
    (PMF.uniformOfFintype (Fin ell → F)).bind (fun s' =>
      ProbComp.eval ((saltedIPFEDDHBody g q side a (alpha • g) (r • g)
        ((r * alpha + e) • g) s' B).run fun x => pure (H x))) =
    (PMF.uniformOfFintype (Fin ell → F)).bind (fun s =>
      ProbComp.eval ((do
        match ← B ⟨a, none, none, none, none⟩ with
        | .commit x0 x1 st =>
          let mpk := saltedIPFEMpkGen g s
          let delta (i : Fin ell) : F := if side then x0 i - x1 i else x1 i - x0 i
          let x := if side then x1 else x0
          let encOf (pad : Fin ell → G) : SaltedIPFECiphertext G ell :=
            ⟨r • g, fun i => r • mpk i + (x i + e * delta i) • g + pad i⟩
          saltedIPFEPreLoop x0 x1 a mpk (saltedIPFEKeyGen s) (r • g) encOf B q none st
        | .guess b => pure b
        | .keyQuery _ _ => pure false
        | .challenge _ => pure false).run fun x => pure (H x))) := by
  simp only [saltedIPFEDDHBody, run_bind, ProbComp.eval_bind]
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (Fin ell → F))]
  refine congrArg (PMF.bind _) (funext fun act => ?_)
  cases act with
  | guess b => rfl
  | keyQuery _ _ => rfl
  | challenge _ => rfl
  | commit x0 x1 st =>
    let delta (i : Fin ell) : F := if side then x0 i - x1 i else x1 i - x0 i
    let shift : (Fin ell → F) ≃ (Fin ell → F) := Equiv.addRight (fun i => alpha * delta i)
    conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv shift, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun s' => ?_)
    have hmpk : (fun i : Fin ell => s' i • g + delta i • (alpha • g)) =
        saltedIPFEMpkGen g (shift s') := by
      funext i
      simp only [saltedIPFEMpkGen, shift, Equiv.coe_addRight, Pi.add_apply, ← mul_smul, ← add_smul]
      congr 1
      ring
    have hkey (y : Fin ell → F) (hadm : innerProd y x0 = innerProd y x1) :
        saltedIPFEKeyGen s' y = saltedIPFEKeyGen (shift s') y := by
      have hshift_eq : (shift s' : Fin ell → F) = fun i => s' i + alpha * delta i := rfl
      rw [saltedIPFEKeyGen, saltedIPFEKeyGen, hshift_eq, innerProd_add_right,
        innerProd_smul_right, innerProd_diff_eq_zero hadm side, mul_zero, add_zero]
    have henc (pad : Fin ell → G) :
        (⟨r • g, fun i => s' i • (r • g) + delta i • ((r * alpha + e) • g) +
          (if side then x1 else x0) i • g + pad i⟩ : SaltedIPFECiphertext G ell) =
        ⟨r • g, fun i => r • saltedIPFEMpkGen g (shift s') i +
          ((if side then x1 else x0) i + e * delta i) • g + pad i⟩ := by
      congr 1
      funext i
      simp only [saltedIPFEMpkGen, shift, Equiv.coe_addRight, Pi.add_apply, smul_add,
        ← mul_smul, add_smul]
      have h1 : (s' i * r) • g + (delta i * (r * alpha)) • g =
          (r * s' i) • g + (r * (alpha * delta i)) • g := by
        rw [← add_smul, ← add_smul]
        congr 1
        ring
      have h2 : (delta i * e) • g = (e * delta i) • g := by
        congr 1
        ring
      rw [h2, show (s' i * r) • g + ((delta i * (r * alpha)) • g + (e * delta i) • g) =
          ((s' i * r) • g + (delta i * (r * alpha)) • g) + (e * delta i) • g by abel, h1]
      abel
    have henc_fn :
        (fun pad : Fin ell → G =>
          (⟨r • g, fun i => s' i • (r • g) + delta i • ((r * alpha + e) • g) +
            (if side then x1 else x0) i • g + pad i⟩ : SaltedIPFECiphertext G ell)) =
        fun pad => ⟨r • g, fun i => r • saltedIPFEMpkGen g (shift s') i +
          ((if side then x1 else x0) i + e * delta i) • g + pad i⟩ := funext henc
    dsimp only [Function.comp_def]
    rw [hmpk, henc_fn]
    exact congrArg
      (fun p : ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool =>
        ProbComp.eval (p.run fun x => pure (H x)))
      (preLoop_congr_keyOf x0 x1 a (saltedIPFEMpkGen g (shift s'))
        (saltedIPFEKeyGen s') (saltedIPFEKeyGen (shift s')) hkey (r • g) _ B q none st)

/-- **Exact Real-DDH Identity.** For every `P`, `q`, `side`, `O`, and `B`,
`saltedIPFEDDHRealGame` equals `bfromGame O (saltedIPFEExp g q side) B`. -/
public theorem saltedIPFEDDHRealGame_eq_bfrom {P q : ℕ}
    (g : G) (side : Bool)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell) :
    saltedIPFEDDHRealGame g q side O B = bfromGame O (saltedIPFEExp g q side) B := by
  unfold saltedIPFEDDHRealGame saltedIPFEDDHRealExp bfromGame evalAgainstOracle saltedIPFEExp
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [show (PMF.uniformOfFintype F).bind (fun alpha =>
      (PMF.uniformOfFintype F).bind fun r =>
        (PMF.uniformOfFintype (Fin ell → F)).bind fun s' =>
          ProbComp.eval ((saltedIPFEDDHBody g q side a (alpha • g) (r • g)
            ((r * alpha) • g) s' B).run fun x => pure (H x))) =
      (PMF.uniformOfFintype F).bind (fun alpha =>
        (PMF.uniformOfFintype F).bind fun r =>
          (PMF.uniformOfFintype (Fin ell → F)).bind fun s =>
            ProbComp.eval ((saltedIPFEBody g q side a s r B).run fun x => pure (H x))) from by
    refine congrArg (PMF.bind _) (funext fun alpha => congrArg (PMF.bind _) (funext fun r => ?_))
    rw [show (r * alpha) • g = (r * alpha + 0) • g by rw [add_zero]]
    refine (eval_saltedIPFEDDHBody_reparam g q side a alpha r 0 H B).trans ?_
    refine congrArg (PMF.bind _) (funext fun s => congrArg ProbComp.eval
      (congrArg (fun p : ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool =>
        p.run fun x => pure (H x)) ?_))
    unfold saltedIPFEBody
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | commit x0 x1 st => simp only [zero_mul, add_zero]
    | _ => rfl]
  simp only [PMF.bind_const]
  exact PMF.bind_comm _ _ _

/-- **Exact Random-DDH Symmetry Identity.** For every `P`, `q`, `O`, and `B`,
`saltedIPFEDDHRandGame g q false O B = saltedIPFEDDHRandGame g q true O B`. -/
public theorem saltedIPFEDDHRandGame_false_eq_true {P q : ℕ}
    (g : G)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell) :
    saltedIPFEDDHRandGame g q false O B = saltedIPFEDDHRandGame g q true O B := by
  have hside (side : Bool) :
      saltedIPFEDDHRandGame g q side O B =
        O.toPMF.bind fun H =>
          (PMF.uniformOfFintype Salt).bind fun a =>
            (PMF.uniformOfFintype F).bind fun r =>
              (PMF.uniformOfFintype F).bind fun e =>
                (PMF.uniformOfFintype (Fin ell → F)).bind fun s =>
                  ProbComp.eval ((do
                    match ← B ⟨a, none, none, none, none⟩ with
                    | .commit x0 x1 st =>
                      let mpk := saltedIPFEMpkGen g s
                      let encOf (pad : Fin ell → G) : SaltedIPFECiphertext G ell :=
                        ⟨r • g, fun i => r • mpk i + (x0 i + e * (x1 i - x0 i)) • g + pad i⟩
                      saltedIPFEPreLoop x0 x1 a mpk (saltedIPFEKeyGen s) (r • g) encOf B q none st
                    | .guess b => pure b
                    | .keyQuery _ _ => pure false
                    | .challenge _ => pure false).run fun x => pure (H x)) := by
    unfold saltedIPFEDDHRandGame saltedIPFEDDHRandExp bfromGame evalAgainstOracle
    refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    trans (PMF.uniformOfFintype F).bind fun alpha =>
      (PMF.uniformOfFintype F).bind fun r =>
        (PMF.uniformOfFintype F).bind fun e =>
          (PMF.uniformOfFintype (Fin ell → F)).bind fun s =>
            ProbComp.eval ((do
              match ← B ⟨a, none, none, none, none⟩ with
              | .commit x0 x1 st =>
                let mpk := saltedIPFEMpkGen g s
                let encOf (pad : Fin ell → G) : SaltedIPFECiphertext G ell :=
                  ⟨r • g, fun i => r • mpk i + (x0 i + e * (x1 i - x0 i)) • g + pad i⟩
                saltedIPFEPreLoop x0 x1 a mpk (saltedIPFEKeyGen s) (r • g) encOf B q none st
              | .guess b => pure b
              | .keyQuery _ _ => pure false
              | .challenge _ => pure false).run fun x => pure (H x))
    · refine congrArg (PMF.bind _) (funext fun alpha => congrArg (PMF.bind _) (funext fun r => ?_))
      let eShift : F ≃ F := Equiv.addLeft (r * alpha)
      conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv eShift, PMF.bind_map]
      have hre (e : F) := eval_saltedIPFEDDHBody_reparam g q side a alpha r e H B
      dsimp only [Function.comp_def, eShift, Equiv.coe_addLeft]
      simp_rw [hre]
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · let flip : F ≃ F := Equiv.subLeft (1 : F)
        conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv flip, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun e => congrArg (PMF.bind _) (funext fun s => ?_))
        have hlin (x0 x1 : Fin ell → F) (i : Fin ell) :
            x1 i + flip e * (x0 i - x1 i) = x0 i + e * (x1 i - x0 i) := by
          change x1 i + (1 - e) * (x0 i - x1 i) = x0 i + e * (x1 i - x0 i)
          ring
        simp only [↓reduceIte, hlin]
    · simp only [PMF.bind_const]
      refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun e =>
        congrArg (PMF.bind _) (funext fun s => ?_)))
      simp only [run_bind, ProbComp.eval_bind]
  rw [hside false, hside true]

/-- **Conditional `(P, T)`-`BF-ROM` Selective IND-CPA DDH Reduction.** Reduces the selective
IND-CPA distinguishing advantage of salted RO IPFE directly to the sum of the two trapdoor-free
`BF-ROM` DDH target advantages (`side = false` and `side = true`). -/
public theorem bfrom_saltedIPFE_le {P q : ℕ}
    (g : G)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell) :
    (Game.advantage (bfromGame O (saltedIPFEExp g q false) B)
      (bfromGame O (saltedIPFEExp g q true) B) : ℝ) ≤
      (Game.advantage (saltedIPFEDDHRealGame g q false O B)
        (saltedIPFEDDHRandGame g q false O B) : ℝ) +
      (Game.advantage (saltedIPFEDDHRealGame g q true O B)
        (saltedIPFEDDHRandGame g q true O B) : ℝ) := by
  have h1 := saltedIPFEDDHRealGame_eq_bfrom (q := q) g false O B
  have h2 := saltedIPFEDDHRealGame_eq_bfrom (q := q) g true O B
  have hsym := saltedIPFEDDHRandGame_false_eq_true (q := q) g O B
  rw [← h1, ← h2]
  have htri := Game.advantage_triangle
    (saltedIPFEDDHRealGame g q false O B)
    (saltedIPFEDDHRandGame g q false O B)
    (saltedIPFEDDHRealGame g q true O B)
  have hswap : (Game.advantage (saltedIPFEDDHRandGame g q false O B)
      (saltedIPFEDDHRealGame g q true O B) : ℝ) =
      (Game.advantage (saltedIPFEDDHRealGame g q true O B)
      (saltedIPFEDDHRandGame g q true O B) : ℝ) := by
    rw [hsym, Game.coe_advantage, Game.coe_advantage, abs_sub_comm]
  exact (NNReal.coe_le_coe.mpr htri).trans_eq (by rw [NNReal.coe_add, hswap])

/-- **Conditional `(P, T)`-`BF-ROM` Selective IND-CPA Bound (`2 * eps_ddh` form).** Intermediate
reduction step (see `#25914`): bounds selective IND-CPA advantage by `2 * eps_ddh` whenever both
trapdoor-free DDH target games have advantage at most `eps_ddh`. -/
public theorem bfrom_saltedIPFE_le_of_ddh_le {P q : ℕ} {eps_ddh : ℝ}
    (g : G)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell)
    (hDDH : ∀ side : Bool,
      (Game.advantage (saltedIPFEDDHRealGame g q side O B)
        (saltedIPFEDDHRandGame g q side O B) : ℝ) ≤ eps_ddh) :
    (Game.advantage (bfromGame O (saltedIPFEExp g q false) B)
      (bfromGame O (saltedIPFEExp g q true) B) : ℝ) ≤ 2 * eps_ddh := by
  have h := bfrom_saltedIPFE_le (q := q) g O B
  linarith [hDDH false, hDDH true]

end DDHReduction

end Cslib.Crypto.AIROM.SaltedInnerProdFE
