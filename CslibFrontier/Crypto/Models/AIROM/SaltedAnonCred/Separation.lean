/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Defs
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum

/-!
# Unsalted Preprocessing Attack and Salted Separation for Anonymous Credentials

Without a per-issuer public salt (`Salt = Unit`), an offline preprocessing adversary knowing the
random oracle `H` precomputes the attribute base `h0 = (H ((), .issue attr0)).elem` and the
Fiat-Shamir challenge `c0 = (H ((), .showChal <attr0, ctx0, h0, 0, 0, 0>)).chal`, storing the
pair `(h0, c0)` in `S` advice bits whenever `|NonZero G0| * |F| <= 2 ^ S`. Online, given any
issuer public key `(pkX, pkY)`, the `noncomputable` adversary recovers `skX` from `pkX = skX * g1`
via unbounded `Function.invFun` (without querying the issuance oracle) and outputs the valid
presentation `<h0, 0, 0, 0, c0, 0, -(c0 * skX)>` using zero issuance queries and zero online
random-oracle queries (`T = 0`), winning `anonCredForgeGame` with exact probability `1`. Thus
`salted_vs_unsalted_anonCred_separation` is a purely information-theoretic `(S, 0)`-`AI-ROM`
separation.

With a per-issuer public salt `a <- BitString 12` over `ZMod 17` at `S = 9`, `q = 1`, `T = 0`,
every `(9, 0)`-`AI-ROM` adversary wins with probability strictly below `1 / 4`, proved
unconditionally via `airom_anonCredForge_zero_ro_le_two`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAnonCred.unsaltedAnonCredForgeAdversary`: zero-RO-query unsalted
  preprocessing forger.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.isQueryBounded_unsaltedAnonCredForgeAdversary`: makes zero
  online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedAnonCred.succProbability_unsaltedAnonCredForgeAdversary_eq_one`:
  exact probability-`1` unsalted forgery break.
* `Cslib.Crypto.AIROM.SaltedAnonCred.salted_vs_unsalted_anonCred_separation`: concrete separation
  witness on `ZMod 17` (`= 1` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Unsalted Zero-RO-Query Preprocessing Attack -/

section UnsaltedAttack

variable {F G₀ G₁ Gₜ Attr Ctx State : Type} [Field F] [Fintype F]
  [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ]

private noncomputable def unsaltedAnonCredEmb {S : ℕ}
    (hS : Fintype.card (NonZero G₀) * Fintype.card F ≤ 2 ^ S) :
    (NonZero G₀ × F) ↪ BitString S :=
  Cslib.BitString.fintypeEncodingOfCardLe (NonZero G₀ × F) (by simpa [Fintype.card_prod] using hS)

/-- Zero-RO-query unsalted (`Salt = Unit`) preprocessing forger: whenever
`|NonZero G0| * |F| <= 2 ^ S`, `preprocess H` encodes `(h0, c0)` for the fixed commitment
`ShowCommit.mk attr0 ctx0 h0 0 0 0` into `S` bits, and `online` uses unbounded `Function.invFun`
discrete-log recovery on `pkX` to output a valid presentation on `attr0` with zero issuance queries
and zero online random-oracle queries (an information-theoretic `AI-ROM` attack). -/
public noncomputable def unsaltedAnonCredForgeAdversary (g₁ : G₁) (attr0 : Attr) (ctx0 : Ctx)
    {S : ℕ} (hS : Fintype.card (NonZero G₀) * Fintype.card F ≤ 2 ^ S) :
    AnonCredForgeAdversary G₁ Unit Attr Ctx G₀ Gₜ F State S where
  preprocess H :=
    let h0 := (H ((), .issue attr0)).elem
    let c0 := (H ((), .showChal ⟨attr0, ctx0, h0.val, 0, 0, 0⟩)).chal
    unsaltedAnonCredEmb hS (h0, c0)
  online σ c :=
    let pairHC := Function.invFun (unsaltedAnonCredEmb hS) σ
    let skX' := Function.invFun (fun k : F => k • g₁) c.pk.pkX
    pure (.forge attr0 ctx0 ⟨pairHC.1.val, 0, 0, 0, pairHC.2, 0, -(pairHC.2 * skX')⟩)

/-- `unsaltedAnonCredForgeAdversary` makes zero online random-oracle queries. -/
public theorem isQueryBounded_unsaltedAnonCredForgeAdversary (g₁ : G₁) (attr0 : Attr) (ctx0 : Ctx)
    {S : ℕ} (hS : Fintype.card (NonZero G₀) * Fintype.card F ≤ 2 ^ S) :
    (unsaltedAnonCredForgeAdversary (G₀ := G₀) (Gₜ := Gₜ) (State := State) g₁ attr0 ctx0
      hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Forgery Break.** Without salt (`Salt = Unit`), whenever
`|NonZero G0| * |F| <= 2 ^ S` and `k |-> k * g1` is injective, `unsaltedAnonCredForgeAdversary`
forges a valid presentation on `attr0` with exact probability `1` after zero issuance queries and
zero online random-oracle queries. -/
public theorem succProbability_unsaltedAnonCredForgeAdversary_eq_one
    [DecidableEq F] [Module F G₀] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Injective fun k : F => k • g₁)
    (q : ℕ) (attr0 : Attr) (ctx0 : Ctx) {S : ℕ}
    (hS : Fintype.card (NonZero G₀) * Fintype.card F ≤ 2 ^ S) :
    Game.succProbability (anonCredForgeGame (Salt := Unit) pair g₁ q
      (unsaltedAnonCredForgeAdversary (State := State) g₁ attr0 ctx0 hS)) = 1 := by
  have hgame : anonCredForgeGame (Salt := Unit) pair g₁ q
      (unsaltedAnonCredForgeAdversary (State := State) g₁ attr0 ctx0 hS) = PMF.pure true := by
    unfold anonCredForgeGame airomGame anonCredForgeExp unsaltedAnonCredForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun sk _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun u _ => ?_).trans (PMF.bind_const _ _)
    obtain ⟨⟩ := u
    rw [anonCredForgeLoop]
    simp only [run_bind, run_pure, run_query, pure_bind, List.not_mem_nil, ↓reduceIte,
      Function.leftInverse_invFun (unsaltedAnonCredEmb hS).injective _,
      IssuerSK.pkOf, Function.leftInverse_invFun hg₁ _, ProbComp.eval_pure]
    congr 1
    dsimp only [anonCredVerifyCheck, ShowProof.commitOf]
    apply decide_eq_true
    refine ⟨(H ((), .issue attr0)).elem.property, by simp, ?_⟩
    simp only [zero_smul, zero_add, map_zero, LinearMap.zero_apply, zero_sub, smul_neg,
      map_smul, neg_smul, mul_smul]
  rw [hgame]
  simp [Game.succProbability]

end UnsaltedAttack

/-! ### Concrete Salted vs. Unsalted Separation on `ZMod 17` -/

private theorem card_nonZero_zmod17 :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    Fintype.card (NonZero (ZMod 17)) = 16 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h := Fintype.card_subtype_compl (fun x : ZMod 17 => x = 0)
  have h0 : Fintype.card {x : ZMod 17 // x = 0} = 1 := Fintype.card_unique
  have htot : Fintype.card (ZMod 17) = 17 := ZMod.card 17
  change Fintype.card {x : ZMod 17 // ¬ x = 0} = 16
  omega

/-- **Concrete Salted vs. Unsalted Anonymous Credential Separation.** Over `ZMod 17` with
`Attr = BitString 8`, `Ctx = Unit`, `S = 9` advice bits, `q = 1` issuance query, and `T = 0`
online random-oracle queries: unsalted (`Salt = Unit`) credentials are forged with exact
probability `1` by `unsaltedAnonCredForgeAdversary`, whereas every `(9, 0)`-`AI-ROM` adversary
against salted credentials (`Salt = BitString 12`) wins with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_anonCred_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let pair := LinearMap.mul (ZMod 17) (ZMod 17)
    (∃ hS : Fintype.card (NonZero (ZMod 17)) * Fintype.card (ZMod 17) ≤ 2 ^ 9,
      (unsaltedAnonCredForgeAdversary (G₀ := ZMod 17) (Gₜ := ZMod 17) (Attr := BitString 8)
        (Ctx := Unit) (State := Unit) (1 : ZMod 17) (fun _ : Fin 8 => false) () hS).IsQueryBounded
        0 ∧
      Game.succProbability (anonCredForgeGame (Salt := Unit) pair (1 : ZMod 17) 1
        (unsaltedAnonCredForgeAdversary (State := Unit) (1 : ZMod 17)
          (fun _ : Fin 8 => false) () hS)) = 1) ∧
    (∀ {State : Type} (A : AnonCredForgeAdversary (ZMod 17) (BitString 12) (BitString 8) Unit
        (ZMod 17) (ZMod 17) (ZMod 17) State 9),
      A.IsQueryBounded 0 →
      (Game.succProbability (anonCredForgeGame pair (1 : ZMod 17) 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro pair
  have hg₁ : Function.Injective fun k : ZMod 17 => k • (1 : ZMod 17) := by
    simp [Function.Injective]
  constructor
  · have hS : Fintype.card (NonZero (ZMod 17)) * Fintype.card (ZMod 17) ≤ 2 ^ 9 := by
      rw [card_nonZero_zmod17, ZMod.card 17]
      norm_num
    exact ⟨hS,
      isQueryBounded_unsaltedAnonCredForgeAdversary (1 : ZMod 17) (fun _ : Fin 8 => false) () hS,
      succProbability_unsaltedAnonCredForgeAdversary_eq_one pair (1 : ZMod 17) hg₁ 1
        (fun _ : Fin 8 => false) () hS⟩
  · intro State A hA
    have h := airom_anonCredForge_zero_ro_le_two (q := 1) (P := 39) (slack := 4) pair
      (1 : ZMod 17) A hA (by norm_num) (by norm_num)
    rw [show Fintype.card (BitString 12) = 2 ^ 12 by simp [BitString], ZMod.card 17,
      Real.rpow_neg zero_le_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Closed `bfromGame` Satisfiability Witness for `anonCredForgeExp` -/

/-- Closed witness that `bfromGame O (anonCredForgeExp ...)` wins with exact probability `1` on
`ZMod 17` against a 2-query adversary using `pk.pkX = skX`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let pair := LinearMap.mul (ZMod 17) (ZMod 17)
    let O : BitFixingOracle (Unit × AnonCredQuery Unit (ZMod 17) (ZMod 17) Unit)
        (AnonCredOut (ZMod 17) (ZMod 17)) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => ⟨⟨1, one_ne_zero⟩, 0⟩ }
    let B : AnonCredForgeOnline (ZMod 17) Unit Unit Unit (ZMod 17) (ZMod 17) (ZMod 17) Unit :=
      fun c => do
        let hOut ← ProbOracleComp.query (c.salt, .issue ())
        let cOut ← ProbOracleComp.query (c.salt, .showChal ⟨(), (), hOut.elem.val, 0, 0, 0⟩)
        return .forge () () ⟨hOut.elem.val, 0, 0, 0, cOut.chal, 0, -(cOut.chal * c.pk.pkX)⟩
    Game.succProbability (bfromGame O (anonCredForgeExp pair (1 : ZMod 17) 1) B) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro pair O B
  have hgame : bfromGame O (anonCredForgeExp pair (1 : ZMod 17) 1) B = PMF.pure true := by
    unfold bfromGame evalAgainstOracle anonCredForgeExp B
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun sk _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun u _ => ?_).trans (PMF.bind_const _ _)
    obtain ⟨⟩ := u
    rw [anonCredForgeLoop]
    simp only [run_bind, run_query, run_pure, pure_bind, List.not_mem_nil, ↓reduceIte,
      ProbComp.eval_pure]
    congr 1
    dsimp only [anonCredVerifyCheck, ShowProof.commitOf, IssuerSK.pkOf]
    apply decide_eq_true
    refine ⟨(H ((), .issue ())).elem.property, by simp, ?_⟩
    simp only [pair, LinearMap.mul_apply', smul_eq_mul]
    ring
  rw [hgame]
  simp [Game.succProbability]

end Cslib.Crypto.AIROM.SaltedAnonCred
