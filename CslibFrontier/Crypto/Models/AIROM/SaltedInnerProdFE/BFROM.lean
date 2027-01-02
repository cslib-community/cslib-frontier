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
   `(a, (mpk, r * g), *)` before `.challenge` with probability at most `(q + 2) * T / |F|`.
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

* `Cslib.Crypto.AIROM.SaltedInnerProdFE.prob_saltedIPFEPreHitExp_le`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFEPreHit_le`: unconditional fixed-oracle
  and `(P, T)`-`BF-ROM` pre-challenge mask-hitting bounds `(q + 2) * T / |F|`.
* `Cslib.Crypto.AIROM.SaltedInnerProdFE.saltedIPFEDDHRealGame_eq_bfrom`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.saltedIPFEDDHRandGame_false_eq_true`: exact game
  identities for the selective DDH hybrid.
* `Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFE_le`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.bfrom_saltedIPFE_le_of_ddh_le`: `(P, T)`-`BF-ROM`
  selective IND-CPA reduction to the trapdoor-free DDH target games.
-/

namespace Cslib.Crypto.AIROM.SaltedInnerProdFE

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Unconditional Pre-Challenge Mask-Hitting Bound -/

section PreHit

variable {F G Salt State : Type} {ell : ℕ}
  [CommRing F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt]
  [DecidableEq Salt] in
private theorem prob_simulateState_latch_eq_predHitProb
    (H : SaltedIPFEDomain Salt G ell → G)
    (pred : SaltedIPFEDomain Salt G ell → Bool)
    (prog : ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool) :
    Pr[((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
          (fun d _ => pred d)) prog).run false >>= fun res => pure res.2).run fun x => pure (H x)] =
      ProbOracleComp.predHitProb H pred prog := by
  have heval :
      ProbComp.eval (((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
          (fun d _ => pred d)) prog).run false).run fun x => pure (H x)) =
      ProbOracleComp.runWith
        (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q)) prog false := by
    rw [ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState]
    congr 2 with d s
    change (ProbComp.eval (((fun r => (r, s || pred d)) <$>
      ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G) d).run
      fun q => pure (H q))) _ =
      (PMF.map (fun r => (r, s || pred d)) (PMF.pure (H d))) _
    rw [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_map, ProbComp.eval_pure]
  let μ := ProbOracleComp.runWith
    (OracleComp.latchHandler (fun q => PMF.pure (H q)) (fun q _ => pred q)) prog false
  have hlhs : Pr[((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
          (fun d _ => pred d)) prog).run false >>= fun res => pure res.2).run fun x => pure (H x)] =
      ∑ x : Bool × Bool, (μ x).toReal * if x.2 = true then 1 else 0 := by
    rw [ProbOracleComp.run_bind, ProbComp.probability_bind, heval]
    exact Finset.sum_congr rfl fun x _ => congrArg _ (by
      cases x.2 <;> simp [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_apply])
  have hrhs : ProbOracleComp.predHitProb H pred prog =
      ∑ x : Bool × Bool, (μ x).toReal * if x.2 = true then 1 else 0 := by
    rw [ProbOracleComp.predHitProb, PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by
        by_cases hx : x.2 = true <;> simp [Set.indicator, hx, PMF.apply_ne_top])]
    exact Finset.sum_congr rfl fun x _ => by
      by_cases hx : x.2 = true <;> simp [Set.indicator, hx, μ]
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
    {g : G} (hg : Function.Injective fun k : F => k • g)
    (B : SaltedIPFEOnline F G Salt State ell) (hB : ∀ c, (B c).IsQueryBounded T)
    (H : SaltedIPFEDomain Salt G ell → G) (a : Salt) (s : Fin ell → F) :
    (Fintype.card F : ℝ)⁻¹ * ∑ r : F,
      Pr[(preHitBody g q a s r B).run fun x => pure (H x)] ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  let : Fintype G := Fintype.ofFinite G
  let mpk := saltedIPFEMpkGen g s
  let proj : SaltedIPFEDomain Salt G ell → Option G := fun (qa, (qmpk, qc0), _) =>
    if qa = a ∧ qmpk = mpk then some qc0 else none
  let f : F → G := fun r => r • g
  have hrew (r : F) :
      Pr[(preHitBody g q a s r B).run fun x => pure (H x)] =
      ProbOracleComp.predHitProb H (fun d => decide (proj d = some (f r)))
        (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B) := by
    have hp : (fun (d : SaltedIPFEDomain Salt G ell) (_ : G) => match d with
        | (qa, (qmpk, qc0), _) => decide (qa = a ∧ qmpk = mpk ∧ qc0 = r • g)) =
        fun d _ => decide (proj d = some (r • g)) := by
      funext ⟨qa, ⟨qmpk, qc0⟩, i⟩ _
      by_cases h : qa = a ∧ qmpk = mpk
      · simp [proj, h]
      · simp only [proj, h, ↓reduceIte]
        rw [decide_eq_false (fun ⟨ha, hm, _⟩ => h ⟨ha, hm⟩), decide_eq_false (by simp)]
    simpa only [preHitBody, mpk, hp, f] using
      prob_simulateState_latch_eq_predHitProb H (fun d => decide (proj d = some (r • g)))
        (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B)
  simp_rw [hrew]
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ r : F, ProbOracleComp.predHitProb H (fun d => decide (proj d = some (f r)))
        (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B)
      = ∑ c0 ∈ Finset.univ.image f,
          ProbOracleComp.predHitProb H (fun d => decide (proj d = some c0))
            (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B) := by
        rw [Finset.sum_image fun _ _ _ _ h => hg h]
    _ ≤ ∑ c0 : G, ProbOracleComp.predHitProb H (fun d => decide (proj d = some c0))
          (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    _ ≤ (((q + 2) * T : ℕ) : ℝ) :=
        ProbOracleComp.sum_predHitProb_le H proj
          (isQueryBounded_saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q hB)

omit [Fintype G] in
/-- **Pointwise Fixed-Oracle Pre-Challenge Mask-Hitting Bound.** For every fixed oracle `H` and
every `T`-query adversary `B`, the probability that `B` queries any coordinate of
`(a, (mpk, r * g), *)` before requesting `.challenge` is at most `(q + 2) * T / |F|`, proved via
`Cslib.ProbOracleComp.sum_predHitProb_le`. -/
public theorem prob_saltedIPFEPreHitExp_le [Finite G] {q T : ℕ}
    {g : G} (hg : Function.Injective fun k : F => k • g)
    (H : SaltedIPFEDomain Salt G ell → G)
    (B : SaltedIPFEOnline F G Salt State ell)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    Pr[(saltedIPFEPreHitExp g q B).run fun x => pure (H x)] ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hF : (0 : ℝ) < Fintype.card (Fin ell → F) := by
    exact_mod_cast Fintype.card_pos (α := Fin ell → F)
  change Pr[(do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let s ← ProbOracleComp.sample ($ᵗ (Fin ell → F))
      let r ← ProbOracleComp.sample ($ᵗ F)
      preHitBody g q a s r B).run fun x => pure (H x)] ≤ _
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal]
  simpa only [Finset.mul_sum] using
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
        preHitBody_fixed_le hg B hB H a s) (inv_nonneg.mpr hF.le)).trans_eq <| by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hF.ne'])
      (inv_nonneg.mpr hS.le)).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hS.ne']

/-- **Unconditional `(P, T)`-`BF-ROM` Pre-Challenge Mask-Hitting Bound.** For every bit-fixing
oracle `O` and every `T`-query adversary `B`, the probability that `B` queries any coordinate of
`(a, (mpk, r * g), *)` before requesting `.challenge` is at most `(q + 2) * T / |F|`, proved by
averaging `prob_saltedIPFEPreHitExp_le` over `O.toPMF`. -/
public theorem bfrom_saltedIPFEPreHit_le {P q T : ℕ}
    {g : G} (hg : Function.Injective fun k : F => k • g)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedIPFEPreHitExp g q) B) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  exact Probability.PMF.sum_mul_le O.toPMF _ _ fun H => prob_saltedIPFEPreHitExp_le hg H B hB

end PreHit

/-! ### Exact DDH Identities and Conditional `(P, T)`-`BF-ROM` Reduction -/

section DDHReduction

variable {F G Salt State : Type} {ell : ℕ}
  [CommRing F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

omit [Fintype F] [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
private theorem preLoop_congr_keyOf
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G) (keyOf1 keyOf2 : (Fin ell → F) → F)
    (hkey : ∀ y, dotProduct y x0 = dotProduct y x1 → keyOf1 y = keyOf2 y)
    (c0 : G) (encOf : (Fin ell → G) → SaltedIPFECiphertext G ell)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ∀ (rem : ℕ) (lastKey : Option F) (st : State),
      saltedIPFEPreLoop x0 x1 a mpk keyOf1 c0 encOf B rem lastKey st =
        saltedIPFEPreLoop x0 x1 a mpk keyOf2 c0 encOf B rem lastKey st := by
  have hpost (ct : SaltedIPFECiphertext G ell) : ∀ r lk st',
      saltedIPFEPostLoop x0 x1 a mpk keyOf1 ct B r lk st' =
        saltedIPFEPostLoop x0 x1 a mpk keyOf2 ct B r lk st' := by
    intro r
    induction r with
    | zero =>
      intro _ _
      unfold saltedIPFEPostLoop
      exact congrArg (_ >>= ·) (funext fun act => by cases act with | _ => rfl)
    | succ r ih =>
      intro _ _
      unfold saltedIPFEPostLoop
      refine congrArg (_ >>= ·) (funext fun act => ?_)
      cases act with
      | keyQuery y st'' =>
        by_cases h : dotProduct y x0 = dotProduct y x1 <;> simp [h, hkey, ih]
      | _ => rfl
  intro rem
  induction rem with
  | zero =>
    intro _ _
    unfold saltedIPFEPreLoop
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | challenge st' => exact congrArg (_ >>= ·) (funext fun pad => hpost (encOf pad) 0 none st')
    | _ => rfl
  | succ rem ih =>
    intro _ _
    unfold saltedIPFEPreLoop
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | keyQuery y st' =>
      by_cases h : dotProduct y x0 = dotProduct y x1 <;> simp [h, hkey, ih]
    | challenge st' =>
      exact congrArg (_ >>= ·) (funext fun pad => hpost (encOf pad) (rem + 1) none st')
    | _ => rfl

private noncomputable def saltedIPFEShiftedBody (g : G) (q : ℕ)
    (a : Salt) (r e : F) (s : Fin ell → F)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool := do
  match ← B ⟨a, none, none, none, none⟩ with
  | .commit x0 x1 st =>
    let mpk := saltedIPFEMpkGen g s
    let encOf (pad : Fin ell → G) : SaltedIPFECiphertext G ell :=
      ⟨r • g, fun i => r • mpk i + (x0 i + e * (x1 i - x0 i)) • g + pad i⟩
    saltedIPFEPreLoop x0 x1 a mpk (saltedIPFEKeyGen s) (r • g) encOf B q none st
  | .guess b => pure b
  | .keyQuery _ _ => pure false
  | .challenge _ => pure false

omit [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
private theorem shifted_ddh_enc_eq (g : G) (side : Bool) (alpha r e : F)
    (x0 x1 : Fin ell → F) (s' : Fin ell → F) (pad : Fin ell → G) :
    let delta (i : Fin ell) : F := if side then x0 i - x1 i else x1 i - x0 i
    let shift : Fin ell → F := fun i => s' i + alpha * delta i
    (⟨r • g, fun i => s' i • (r • g) + delta i • ((r * alpha + e) • g) +
        (if side then x1 else x0) i • g + pad i⟩ : SaltedIPFECiphertext G ell) =
      ⟨r • g, fun i => r • saltedIPFEMpkGen g shift i +
        ((if side then x1 else x0) i + e * delta i) • g + pad i⟩ := by
  intro delta shift
  refine congrArg (SaltedIPFECiphertext.mk (r • g)) (funext fun i => ?_)
  simp only [saltedIPFEMpkGen, shift, ← mul_smul, ← add_smul]
  congr 2
  ring

omit [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
private theorem eval_saltedIPFEDDHBody_reparam (g : G) (q : ℕ) (side : Bool)
    (a : Salt) (alpha r e : F) (H : SaltedIPFEDomain Salt G ell → G)
    (B : SaltedIPFEOnline F G Salt State ell) :
    (PMF.uniformOfFintype (Fin ell → F)).bind (fun s' =>
      ProbComp.eval ((saltedIPFEDDHBody g q side a (alpha • g) (r • g)
        ((r * alpha + e) • g) s' B).run fun x => pure (H x))) =
    (PMF.uniformOfFintype (Fin ell → F)).bind (fun s =>
      ProbComp.eval ((saltedIPFEShiftedBody g q a r (if side then 1 - e else e) s B).run
        fun x => pure (H x))) := by
  simp only [saltedIPFEDDHBody, saltedIPFEShiftedBody, run_bind, ProbComp.eval_bind]
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (Fin ell → F))]
  refine congrArg (PMF.bind _) (funext fun act => ?_)
  cases act with
  | commit x0 x1 st =>
    let delta (i : Fin ell) : F := if side then x0 i - x1 i else x1 i - x0 i
    let shift : (Fin ell → F) ≃ (Fin ell → F) := Equiv.addRight (fun i => alpha * delta i)
    conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv shift, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun s' => ?_)
    have hmpk : (fun i : Fin ell => s' i • g + delta i • (alpha • g)) =
        saltedIPFEMpkGen g (shift s') := funext fun i => by
      simp only [saltedIPFEMpkGen, shift, Equiv.coe_addRight, Pi.add_apply, ← mul_smul, ← add_smul]
      congr 1
      ring
    have hkey (y : Fin ell → F) (hadm : dotProduct y x0 = dotProduct y x1) :
        saltedIPFEKeyGen s' y = saltedIPFEKeyGen (shift s') y := by
      change dotProduct y s' = dotProduct y (s' + alpha • delta)
      have hdelta : dotProduct y delta = 0 := by
        cases side
        · change dotProduct y (x1 - x0) = 0
          rw [dotProduct_sub, hadm, sub_self]
        · change dotProduct y (x0 - x1) = 0
          rw [dotProduct_sub, hadm, sub_self]
      rw [dotProduct_add, dotProduct_smul, hdelta, smul_zero, add_zero]
    have hmsg (i : Fin ell) :
        (if side then x1 else x0) i + e * delta i =
          x0 i + (if side then 1 - e else e) * (x1 i - x0 i) := by
      cases side <;> simp [delta]
      ring
    have henc :
        (fun pad : Fin ell → G =>
          (⟨r • g, fun i => s' i • (r • g) + delta i • ((r * alpha + e) • g) +
            (if side then x1 else x0) i • g + pad i⟩ : SaltedIPFECiphertext G ell)) =
        fun pad => ⟨r • g, fun i => r • saltedIPFEMpkGen g (shift s') i +
          (x0 i + (if side then 1 - e else e) * (x1 i - x0 i)) • g + pad i⟩ := funext fun pad => by
      refine (shifted_ddh_enc_eq g side alpha r e x0 x1 s' pad).trans ?_
      change (⟨r • g, fun i => r • saltedIPFEMpkGen g (shift s') i +
        ((if side then x1 else x0) i + e * delta i) • g + pad i⟩ : SaltedIPFECiphertext G ell) = _
      simp only [hmsg]
    dsimp only [Function.comp_def]
    rw [hmpk, henc]
    exact congrArg (fun p : ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool =>
      ProbComp.eval (p.run fun x => pure (H x)))
      (preLoop_congr_keyOf x0 x1 a (saltedIPFEMpkGen g (shift s'))
        (saltedIPFEKeyGen s') (saltedIPFEKeyGen (shift s')) hkey (r • g) _ B q none st)
  | _ => rfl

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
    unfold saltedIPFEShiftedBody saltedIPFEBody
    refine congrArg (_ >>= ·) (funext fun act => ?_)
    cases act with
    | commit x0 x1 st =>
      cases side <;> simp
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
                  ProbComp.eval ((saltedIPFEShiftedBody g q a r e s B).run
                    fun x => pure (H x)) := by
    unfold saltedIPFEDDHRandGame saltedIPFEDDHRandExp bfromGame evalAgainstOracle
    refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    trans (PMF.uniformOfFintype F).bind fun alpha =>
      (PMF.uniformOfFintype F).bind fun r =>
        (PMF.uniformOfFintype F).bind fun e =>
          (PMF.uniformOfFintype (Fin ell → F)).bind fun s =>
            ProbComp.eval ((saltedIPFEShiftedBody g q a r e s B).run fun x => pure (H x))
    · refine congrArg (PMF.bind _) (funext fun alpha => congrArg (PMF.bind _) (funext fun r => ?_))
      let eShift : F ≃ F := Equiv.addLeft (r * alpha)
      conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv eShift, PMF.bind_map]
      dsimp only [Function.comp_def, eShift, Equiv.coe_addLeft]
      simp_rw [eval_saltedIPFEDDHBody_reparam g q side a alpha r _ H B]
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · let flip : F ≃ F := Equiv.subLeft (1 : F)
        conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv flip, PMF.bind_map]
        simp only [Function.comp_def, ↓reduceIte, flip, Equiv.subLeft_apply, sub_sub_cancel]
    · simp only [PMF.bind_const]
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
