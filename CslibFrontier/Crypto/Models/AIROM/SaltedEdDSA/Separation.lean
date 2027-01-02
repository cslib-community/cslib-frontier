/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.NonceHiding
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Reduction
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Separation, Negative Witnesses, and Non-Vacuity Examples for Salted EdDSA

Without a public salt (`Salt = Unit`), an offline preprocessing adversary with `S` bits of advice
satisfying `|F^x -> F| <= 2 ^ S` can precompute, for every nonzero secret key `sk : F^x`, the
challenge `H_chal((), 0, sk * g, m0)` on a fixed message `m0`. Online,
`unsaltedEddsaForgeAdversary` recovers `sk` from `pk = sk * g`, makes zero random-oracle queries
(`T = 0`) and zero signing queries, and outputs `.forge m0 (0, c * sk)`, succeeding with exact
probability `1` in all four unforgeability games (`eddsaEufCmaGame`, `eddsaSufCmaGame`,
`eddsaRandEufCmaGame`, `eddsaRandSufCmaGame`).

In contrast, at `F = ZMod 17`, `G = ZMod 17`, `g = 1`, `Seed = BitString 8`, `M = Bool`, `q = 1`,
`T = 0`, and `S = 80`, every `(80, 0)`-`AI-ROM` adversary against salted EdDSA with
`Salt = BitString 13` achieves `SUF-CMA` (and `EUF-CMA`) forgery probability strictly below `1 / 4`
(`salted_vs_unsalted_eddsa_separation`).

This module also provides:

* Negative witnesses for `eddsaDetDistGame` and `eddsaRandDistGame` (constant-true 0-query
  adversary achieving exact probability `1`).
* Closed `T = 1` non-vacuity examples for `BF-ROM`, `AI-ROM`, and `S = 0` pure-ROM bounds.
* Concrete `ZMod 17` nonce-reuse key-recovery example.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedEdDSA.unsaltedEddsaForgeAdversary`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.constHaltTrueAdversary`.

## Main results

* `Cslib.Crypto.AIROM.SaltedEdDSA.isQueryBounded_unsaltedEddsaForgeAdversary`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_unsaltedEddsaEufCma_eq_one`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_unsaltedEddsaSufCma_eq_one`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_unsaltedEddsaRandEufCma_eq_one`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_unsaltedEddsaRandSufCma_eq_one`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_constHaltTrue_det_eq_one`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.succProbability_constHaltTrue_rand_eq_one`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.salted_vs_unsalted_eddsa_separation`.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Preprocessing Forgery Attack and Negative Witnesses -/

section UnsaltedAttack

variable {Seed G M F State : Type}
  [AddCommGroup G] [Field F] [Fintype F] [Module F G]
  [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]

private noncomputable def recoverUnitDlog (g : G) (pk : G) : Fˣ :=
  @Function.invFun Fˣ G ⟨1⟩ (fun sk : Fˣ => (sk : F) • g) pk

omit [Fintype F] [Fintype G] [DecidableEq G] [DecidableEq F] in
private theorem recoverUnitDlog_smul {g : G} (hg : g ≠ 0) (sk : Fˣ) :
    recoverUnitDlog g ((sk : F) • g) = sk := by
  have hspec : ((recoverUnitDlog g ((sk : F) • g) : Fˣ) : F) • g = (sk : F) • g :=
    @Function.invFun_eq Fˣ G ⟨1⟩ (fun k : Fˣ => (k : F) • g) ((sk : F) • g) ⟨sk, rfl⟩
  have h0 : (((recoverUnitDlog g ((sk : F) • g) : Fˣ) : F) - (sk : F)) • g = 0 := by
    rw [sub_smul, hspec, sub_self]
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hg))

/-- Zero-RO-query preprocessing forger against unsalted (`Salt = Unit`) EdDSA: whenever
`|F^x -> F| <= 2 ^ S`, stores `fun sk => H_chal((), 0, sk * g, m0)` in `S` advice bits and outputs
`.forge m0 (0, c * sk)` online without querying the random oracle or signing oracle. -/
public noncomputable def unsaltedEddsaForgeAdversary (g : G) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) :
    EddsaAdversary Unit Seed G M F State S where
  preprocess H := Cslib.BitString.fintypeEncodingOfCardLe (Fˣ → F) hS
    (fun sk : Fˣ => eddsaChallenge H () 0 ((sk : F) • g) m₀)
  online σ c :=
    open scoped Classical in
    let tbl : Fˣ → F := Function.invFun (Cslib.BitString.fintypeEncodingOfCardLe (Fˣ → F) hS) σ
    let sk := recoverUnitDlog g c.pk
    pure (.forge m₀ ⟨0, tbl sk * (sk : F)⟩)

omit [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] [Fintype G] [DecidableEq G]
  [Fintype M] [DecidableEq M] in
/-- `unsaltedEddsaForgeAdversary` makes zero online random-oracle queries. -/
public theorem isQueryBounded_unsaltedEddsaForgeAdversary (g : G) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) :
    (unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

omit [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] [Fintype G] [DecidableEq G]
  [Fintype M] [DecidableEq M] in
private theorem unsaltedForge_verify_eq_true {g : G} (hg : g ≠ 0) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) (H : EddsaDomain Unit Seed G M → F) (sk : Fˣ) :
    let A := unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS
    let tbl : Fˣ → F :=
      Function.invFun (Cslib.BitString.fintypeEncodingOfCardLe (Fˣ → F) hS) (A.preprocess H)
    let sk' := recoverUnitDlog g ((sk : F) • g)
    ((sk : F) • g ≠ 0 ∧ (tbl sk' * (sk' : F)) • g =
      0 + H (.inr ((), 0, (sk : F) • g, m₀)) • ((sk : F) • g)) := by
  intro A tbl sk'
  have htbl : tbl = fun k : Fˣ => eddsaChallenge H () 0 ((k : F) • g) m₀ :=
    Function.leftInverse_invFun (Cslib.BitString.fintypeEncodingOfCardLe (Fˣ → F) hS).injective _
  have hsk' : sk' = sk := recoverUnitDlog_smul hg sk
  refine ⟨smul_ne_zero sk.ne_zero hg, ?_⟩
  rw [hsk', htbl, zero_add, mul_smul]
  rfl

private theorem airom_succProb_eq_one {Salt Seed G M F Challenge Resp : Type} {S : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype F] [Nonempty F]
    (exp : (Challenge → ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Resp) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool)
    (A : AIROMAdversary (EddsaDomain Salt Seed G M) F S Challenge Resp)
    (hprob : ∀ H : EddsaDomain Salt Seed G M → F,
      ProbComp.eval ((exp (A.online (A.preprocess H))).run fun d => pure (H d)) = PMF.pure true) :
    Game.succProbability (airomGame exp A) = 1 := by
  rw [Game.succProbability, airomGame]
  simp only [hprob, PMF.bind_const, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

omit [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] [Fintype G] [Fintype M] in
private theorem unsaltedForge_fin_eq_pure {g : G} (strong : Bool) (hg : g ≠ 0) (m₀ : M) {S : ℕ}
    (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) (H : EddsaDomain Unit Seed G M → F) (sk : Fˣ) :
    ProbComp.eval ((do
      let c ← ProbOracleComp.query (spec := fun _ : EddsaDomain Unit Seed G M => F)
        (.inr ((), 0, (sk : F) • g, m₀))
      let A := unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS
      let tbl : Fˣ → F := Function.invFun
        (Cslib.BitString.fintypeEncodingOfCardLe (Fˣ → F) hS) (A.preprocess H)
      let sk' := recoverUnitDlog g ((sk : F) • g)
      return checkEddsaFresh strong [] m₀ ⟨0, tbl sk' * (sk' : F)⟩ &&
        decide ((sk : F) • g ≠ 0 ∧ (tbl sk' * (sk' : F)) • g = 0 + c • ((sk : F) • g))).run
      fun d => pure (H d)) = PMF.pure true := by
  have hv := unsaltedForge_verify_eq_true (Seed := Seed) (State := State) hg m₀ hS H sk
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
    pure_bind, checkEddsaFresh]
  cases strong <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil,
    List.not_mem_nil, not_false_eq_true, decide_true, Bool.true_and]
  all_goals exact congrArg PMF.pure (decide_eq_true hv)

private theorem succProb_unsaltedDet_eq_one {q S : ℕ} {g : G} (strong : Bool) (hg : g ≠ 0)
    (m₀ : M) (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) :
    Game.succProbability (airomGame
      (if strong then eddsaSufCmaExp g q else eddsaEufCmaExp g q)
      (unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS)) = 1 :=
  airom_succProb_eq_one _
    (unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS) fun H => by
    have hloop (sk : Fˣ) (skSeed : Seed) :
        ProbComp.eval ((eddsaDetForgeLoop strong g () (sk : F) skSeed
          ((unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS).online
            ((unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS).preprocess H))
          q [] none).run fun d => pure (H d)) = PMF.pure true := by
      cases q <;> (
        rw [eddsaDetForgeLoop]
        simp only [unsaltedEddsaForgeAdversary, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
          pure_bind]
        exact unsaltedForge_fin_eq_pure (Seed := Seed) (State := State) strong hg m₀ hS H sk)
    cases strong <;> simp only [Bool.false_eq_true, ↓reduceIte, eddsaEufCmaExp, eddsaSufCmaExp,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, hloop, PMF.bind_const]

omit [Nonempty Seed] in
private theorem succProb_unsaltedRand_eq_one {q S : ℕ} {g : G} (strong : Bool) (hg : g ≠ 0)
    (m₀ : M) (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) :
    Game.succProbability (airomGame
      (if strong then eddsaRandSufCmaExp g q else eddsaRandEufCmaExp g q)
      (unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS)) = 1 :=
  airom_succProb_eq_one _
    (unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS) fun H => by
    have hloop (sk : Fˣ) :
        ProbComp.eval ((eddsaRandForgeLoop strong g () (sk : F)
          ((unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS).online
            ((unsaltedEddsaForgeAdversary (Seed := Seed) (State := State) g m₀ hS).preprocess H))
          q [] [] none).run fun d => pure (H d)) = PMF.pure true := by
      cases q <;> (
        rw [eddsaRandForgeLoop]
        simp only [unsaltedEddsaForgeAdversary, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
          pure_bind]
        exact unsaltedForge_fin_eq_pure (Seed := Seed) (State := State) strong hg m₀ hS H sk)
    cases strong <;> simp only [Bool.false_eq_true, ↓reduceIte, eddsaRandEufCmaExp,
      eddsaRandSufCmaExp, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      hloop, PMF.bind_const]

/-- Exact probability-`1` unsalted forgery against `eddsaEufCmaGame`. -/
public theorem succProbability_unsaltedEddsaEufCma_eq_one {q S : ℕ} {g : G} (hg : g ≠ 0)
    (m₀ : M) (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) :
    Game.succProbability (eddsaEufCmaGame (Seed := Seed) (State := State) g q
      (unsaltedEddsaForgeAdversary g m₀ hS)) = 1 :=
  succProb_unsaltedDet_eq_one false hg m₀ hS

/-- Exact probability-`1` unsalted forgery against `eddsaSufCmaGame`. -/
public theorem succProbability_unsaltedEddsaSufCma_eq_one {q S : ℕ} {g : G} (hg : g ≠ 0)
    (m₀ : M) (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) :
    Game.succProbability (eddsaSufCmaGame (Seed := Seed) (State := State) g q
      (unsaltedEddsaForgeAdversary g m₀ hS)) = 1 :=
  succProb_unsaltedDet_eq_one true hg m₀ hS

omit [Nonempty Seed] in
/-- Exact probability-`1` unsalted forgery against `eddsaRandEufCmaGame`. -/
public theorem succProbability_unsaltedEddsaRandEufCma_eq_one {q S : ℕ} {g : G} (hg : g ≠ 0)
    (m₀ : M) (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) :
    Game.succProbability (eddsaRandEufCmaGame (Seed := Seed) (State := State) g q
      (unsaltedEddsaForgeAdversary g m₀ hS)) = 1 :=
  succProb_unsaltedRand_eq_one false hg m₀ hS

omit [Nonempty Seed] in
/-- Exact probability-`1` unsalted forgery against `eddsaRandSufCmaGame`. -/
public theorem succProbability_unsaltedEddsaRandSufCma_eq_one {q S : ℕ} {g : G} (hg : g ≠ 0)
    (m₀ : M) (hS : Fintype.card (Fˣ → F) ≤ 2 ^ S) :
    Game.succProbability (eddsaRandSufCmaGame (Seed := Seed) (State := State) g q
      (unsaltedEddsaForgeAdversary g m₀ hS)) = 1 :=
  succProb_unsaltedRand_eq_one true hg m₀ hS

/-- Constant-`true` zero-query distinguisher serving as a negative witness for `eddsaDetDistGame`
and `eddsaRandDistGame`. -/
@[expose] public def constHaltTrueAdversary {Salt : Type} {S : ℕ} :
    EddsaDistAdversary Salt Seed G M F State S where
  preprocess _ := fun _ => false
  online _ _ := pure (.halt true)

/-- Exact probability-`1` negative witness for `eddsaDetDistGame`. -/
public theorem succProbability_constHaltTrue_det_eq_one {Salt : Type} {q S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] (g : G) :
    Game.succProbability (eddsaDetDistGame (Salt := Salt) (Seed := Seed) (G := G) (M := M) (F := F)
      (State := State) g q (constHaltTrueAdversary (S := S))) = 1 :=
  airom_succProb_eq_one _ (constHaltTrueAdversary (S := S)) fun H => by
    have hloop (a : Salt) (sk : Fˣ) (skSeed : Seed) :
        ProbComp.eval ((eddsaDetDistLoop g a (sk : F) skSeed
          ((constHaltTrueAdversary (Salt := Salt) (State := State) (S := S)).online
            (fun _ => false)) q none).run fun d => pure (H d)) = PMF.pure true := by
      cases q <;> (
        rw [eddsaDetDistLoop]
        simp [constHaltTrueAdversary])
    simp only [eddsaDetDistExp, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbComp.eval_bind, constHaltTrueAdversary] at hloop ⊢
    simp only [hloop, PMF.bind_const]

omit [Nonempty Seed] in
/-- Exact probability-`1` negative witness for `eddsaRandDistGame`. -/
public theorem succProbability_constHaltTrue_rand_eq_one {Salt : Type} {q S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] (g : G) :
    Game.succProbability (eddsaRandDistGame (Salt := Salt) (Seed := Seed) (G := G) (M := M) (F := F)
      (State := State) g q (constHaltTrueAdversary (S := S))) = 1 :=
  airom_succProb_eq_one _ (constHaltTrueAdversary (S := S)) fun H => by
    have hloop (a : Salt) (sk : Fˣ) :
        ProbComp.eval ((eddsaRandDistLoop g a (sk : F)
          ((constHaltTrueAdversary (Salt := Salt) (State := State) (S := S)).online
            (fun _ => false)) q [] none).run fun d => pure (H d)) = PMF.pure true := by
      cases q <;> (
        rw [eddsaRandDistLoop]
        simp [constHaltTrueAdversary])
    simp only [eddsaRandDistExp, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbComp.eval_bind, constHaltTrueAdversary] at hloop ⊢
    simp only [hloop, PMF.bind_const]

end UnsaltedAttack

/-! ### Concrete Unsalted-vs-Salted Separation Witness and `T = 1` Non-Vacuity Examples -/

section ConcreteExamples

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private theorem card_zmod17_units_fun_le :
    Fintype.card ((ZMod 17)ˣ → ZMod 17) ≤ 2 ^ 80 := by
  have h1 : Fintype.card (ZMod 17)ˣ = 16 := by decide
  rw [Fintype.card_fun, h1, ZMod.card]
  norm_num

/-- **Concrete unsalted vs. salted separation witness for `SUF-CMA` (and hence `EUF-CMA`) EdDSA.**
At `F = G = ZMod 17`, `g = 1`, `Seed = BitString 8`, `M = Bool`, `q = 1`, `T = 0`, and `S = 80`:
* without salt (`Salt = Unit`), `unsaltedEddsaForgeAdversary` forges with exact probability `1`,
* with `Salt = BitString 13`, every `(80, 0)`-`AI-ROM` adversary achieves `SUF-CMA` probability
  strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_eddsa_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    (∃ A : EddsaAdversary Unit (BitString 8) (ZMod 17) Bool (ZMod 17) Unit 80,
      A.IsQueryBounded 0 ∧
      Game.succProbability (eddsaSufCmaGame (1 : ZMod 17) 1 A) = 1) ∧
    (∀ A : EddsaAdversary (BitString 13) (BitString 8) (ZMod 17) Bool (ZMod 17) Unit 80,
      A.IsQueryBounded 0 →
      (Game.succProbability (eddsaSufCmaGame (1 : ZMod 17) 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  constructor
  · exact ⟨unsaltedEddsaForgeAdversary (1 : ZMod 17) false card_zmod17_units_fun_le,
      isQueryBounded_unsaltedEddsaForgeAdversary _ _ _,
      succProbability_unsaltedEddsaSufCma_eq_one one_ne_zero false
        card_zmod17_units_fun_le⟩
  · intro A hA
    have hbound := airom_eddsaSufCma_zero_le_two (P := 252) (q := 1) (slack := 4)
      one_ne_zero A hA (by norm_num) (by norm_num)
    have hsalt : Fintype.card (BitString 13) = 8192 := by simp [BitString]
    rw [hsalt, ZMod.card] at hbound
    exact hbound.trans_lt (by norm_num)

/-- Closed `T = 1` concrete non-vacuity example for `bfrom_eddsaDet_vs_rand_le` with nonempty
`O.fixed`. -/
example :
    let O : BitFixingOracle (EddsaDomain (BitString 8) (BitString 8) (ZMod 17) Bool) (ZMod 17) 1 :=
      ⟨{Sum.inl (fun _ : Fin 8 => false, fun _ : Fin 8 => false, false)}, by simp, fun _ => 0⟩
    let B : EddsaDistOnline (BitString 8) (BitString 8) (ZMod 17) Bool (ZMod 17) Unit :=
      fun c => do
        let _ ← ProbOracleComp.query (Sum.inl (c.salt, fun _ : Fin 8 => false, false))
        pure (.halt true)
    (Game.advantage (bfromGame O (eddsaDetDistExp (1 : ZMod 17) 1) B)
      (bfromGame O (eddsaRandDistExp (1 : ZMod 17) 1) B) : ℝ) ≤ 1 / 64 := by
  intro O B
  have hB : ∀ c, (B c).IsQueryBounded 1 := fun c => by
    have hq := IsQueryBounded.query (spec := fun _ : EddsaDomain (BitString 8) (BitString 8)
      (ZMod 17) Bool => ZMod 17) (Sum.inl (c.salt, fun _ : Fin 8 => false, false))
    exact hq.bind fun _ => .pure (EddsaDistQuery.halt true) 0
  have h := bfrom_eddsaDet_vs_rand_le (q := 1) (1 : ZMod 17) O B hB
  have hcard : (O.fixed.filter fun d => d.isLeft = true).card = 1 := by
    simp [O, Finset.filter_singleton]
  have hs : Fintype.card (BitString 8) = 256 := by simp [BitString]
  rw [hcard, hs] at h
  exact h.trans (by norm_num)

/-- Closed `T = 1` concrete non-vacuity example for `airom_eddsaDet_vs_rand_le` with
`P = 128 < 256 * 256`. -/
example :
    let A : EddsaDistAdversary (BitString 8) (BitString 8) (ZMod 17) Bool (ZMod 17) Unit 1 :=
      ⟨fun _ => fun _ => false, fun _ c => do
        let _ ← ProbOracleComp.query (Sum.inl (c.salt, fun _ : Fin 8 => false, false))
        pure (.halt true)⟩
    (Game.advantage (eddsaDetDistGame (1 : ZMod 17) 1 A)
      (eddsaRandDistGame (1 : ZMod 17) 1 A) : ℝ) < 1 / 2 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    have hq := IsQueryBounded.query (spec := fun _ : EddsaDomain (BitString 8) (BitString 8)
      (ZMod 17) Bool => ZMod 17) (Sum.inl (c.salt, fun _ : Fin 8 => false, false))
    exact hq.bind fun _ => .pure (EddsaDistQuery.halt true) 0
  have h := airom_eddsaDet_vs_rand_le (q := 1) (P := 128) (slack := 4) (1 : ZMod 17) A hA
    (by norm_num) (by norm_num)
  have hs : Fintype.card (BitString 8) = 256 := by simp [BitString]
  rw [hs] at h
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  exact h.trans_lt (by
    have h2 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num
    rw [h2]
    push_cast
    linarith)

/-- Closed `T = 1`, `S = 0` pure-ROM non-vacuity example for
`airom_eddsaDet_vs_rand_zero_advice_le`. -/
example :
    let A : EddsaDistAdversary (BitString 8) (BitString 8) (ZMod 17) Bool (ZMod 17) Unit 0 :=
      ⟨fun _ => Fin.elim0, fun _ c => do
        let _ ← ProbOracleComp.query (Sum.inl (c.salt, fun _ : Fin 8 => false, false))
        pure (.halt true)⟩
    (Game.advantage (eddsaDetDistGame (1 : ZMod 17) 1 A)
      (eddsaRandDistGame (1 : ZMod 17) 1 A) : ℝ) ≤ 1 / 128 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    have hq := IsQueryBounded.query (spec := fun _ : EddsaDomain (BitString 8) (BitString 8)
      (ZMod 17) Bool => ZMod 17) (Sum.inl (c.salt, fun _ : Fin 8 => false, false))
    exact hq.bind fun _ => .pure (EddsaDistQuery.halt true) 0
  have h := airom_eddsaDet_vs_rand_zero_advice_le (q := 1) (1 : ZMod 17) A hA
  have hs : Fintype.card (BitString 8) = 256 := by simp [BitString]
  rw [hs] at h
  exact h.trans (by norm_num)

/-- Concrete `ZMod 17` nonce-reuse key-recovery example: signing `false` and `true` with the same
nonce recovers the exact secret key `sk = 5`. -/
example :
    let H : EddsaDomain Unit Unit (ZMod 17) Bool → ZMod 17 := fun
      | .inl _ => 7
      | .inr (_, _, _, b) => if b then 11 else 3
    recoverSecretKey
      (eddsaSign (1 : ZMod 17) H () 5 () false).s
      (eddsaSign (1 : ZMod 17) H () 5 () true).s
      (eddsaChallenge H () (eddsaSign (1 : ZMod 17) H () 5 () false).R (5 • (1 : ZMod 17)) false)
      (eddsaChallenge H () (eddsaSign (1 : ZMod 17) H () 5 () false).R (5 • (1 : ZMod 17)) true) =
      5 := by
  intro H
  exact recoverSecretKey_of_nonce_reuse (1 : ZMod 17) H () 5 () () false true rfl (by decide)

end ConcreteExamples

end Cslib.Crypto.AIROM.SaltedEdDSA
