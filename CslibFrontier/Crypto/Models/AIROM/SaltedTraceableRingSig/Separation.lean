/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Algebra
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Anon
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Exculp
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Forge
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.SaltEngine
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.TagLink
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted-vs-Salted Separation and Security-Game Witnesses for Salted TRS

Without a public salt (`Salt = Unit`), an offline preprocessing adversary knowing `H` can tabulate
one valid ring signature per possible `n`-member ring on a fixed `(i0, m0)` in `S` advice bits
whenever `|(Fin n -> G) -> SaltedTRSSig G q n| <= 2 ^ S`, then forge online with zero oracle
queries (`T = 0`) and exact probability `1` (`succProbability_unsaltedTrsForgeAdversary_eq_one`).

In contrast, for the concrete 2-member ring (`n = 2`, `q = 11`, `G = ZMod 11`, `g = 1`,
`Issue = Unit`, `M = Unit`, `S = 2100`, `qSign = 0`, `T = 0`), every `(2100, 0)`-`AI-ROM` adversary
against salted TRS with `Salt = BitString 20` forges with probability strictly below `1 / 4`
unconditionally (via `bfrom_saltedTrsForge_zero_le` and `airom_to_bfrom_search_two_of_le`).

This module also contains closed `private example` non-vacuity and winning/distinguishing witnesses
for every public security game and experiment in `SaltedTraceableRingSig`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Preprocessing Forger and Concrete Separation -/

private noncomputable def recoverScalar (q : ℕ) {G : Type} [SMul (ZMod q) G] (g pk : G) : ZMod q :=
  @Function.invFun (ZMod q) G ⟨0⟩ (fun w : ZMod q => w • g) pk

private theorem recoverScalar_smul (q : ℕ) {G : Type} [SMul (ZMod q) G] (g : G) (sk : ZMod q) :
    recoverScalar q g (sk • g) • g = sk • g :=
  @Function.invFun_eq (ZMod q) G ⟨0⟩ (fun w : ZMod q => w • g) (sk • g) ⟨sk, rfl⟩

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) traceable ring
signatures: whenever `|(Fin n -> G) -> SaltedTRSSig G q n| <= 2 ^ S`, `preprocess H` encodes a
valid signature on `(i0, m0)` for every possible `n`-member ring, and `online` outputs it without
making any oracle or signing queries. -/
public noncomputable def unsaltedTrsForgeAdversary {Issue M G State : Type} {q n S : ℕ}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]
    (g : G) (hn : 0 < n) (i₀ : Issue) (m₀ : M)
    (hS : Fintype.card ((Fin n → G) → SaltedTRSSig G q n) ≤ 2 ^ S) :
    SaltedTRSForgeAdversary Unit Issue M G State q n S where
  preprocess H :=
    let table : (Fin n → G) → SaltedTRSSig G q n := fun ring =>
      saltedTrsSign g H () ⟨i₀, ring⟩ m₀ ⟨0, hn⟩ (recoverScalar q g (ring ⟨0, hn⟩)) ⟨0, 0, 0⟩
    BitString.fintypeEncodingOfCardLe ((Fin n → G) → SaltedTRSSig G q n) hS table
  online σ inp :=
    let table : (Fin n → G) → SaltedTRSSig G q n :=
      @Function.invFun _ _ ⟨fun _ => ⟨0, 0, 0⟩⟩
        (BitString.fintypeEncodingOfCardLe ((Fin n → G) → SaltedTRSSig G q n) hS) σ
    pure (.forge i₀ m₀ (table inp.ring))

/-- `unsaltedTrsForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedTrsForgeAdversary {Issue M G State : Type}
    {q n S : ℕ} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]
    (g : G) (hn : 0 < n) (i₀ : Issue) (m₀ : M)
    (hS : Fintype.card ((Fin n → G) → SaltedTRSSig G q n) ≤ 2 ^ S) :
    (unsaltedTrsForgeAdversary (State := State) g hn i₀ m₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

/-- **Unsalted TRS Forgery Break.** Without salt (`Salt = Unit`), whenever `0 < n < q` and
`|(Fin n -> G) -> SaltedTRSSig G q n| <= 2 ^ S`, `unsaltedTrsForgeAdversary` wins
`saltedTrsForgeGame` with exact probability `1` using zero online RO queries and zero signing
queries (for any allowed signing budget `qSign`). -/
public theorem succProbability_unsaltedTrsForgeAdversary_eq_one {Issue M G State : Type}
    {q n S : ℕ} [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]
    (hnq : n < q) (hn : 0 < n) (g : G) (qSign : ℕ) (i₀ : Issue) (m₀ : M)
    (hS : Fintype.card ((Fin n → G) → SaltedTRSSig G q n) ≤ 2 ^ S) :
    Game.succProbability (saltedTrsForgeGame (Salt := Unit) q n g qSign
      (unsaltedTrsForgeAdversary (State := State) g hn i₀ m₀ hS)) = 1 := by
  have hgame : saltedTrsForgeGame (Salt := Unit) q n g qSign
      (unsaltedTrsForgeAdversary (State := State) g hn i₀ m₀ hS) = PMF.pure true := by
    unfold saltedTrsForgeGame airomGame saltedTrsForgeExperiment saltedTrsForgeBody
      unsaltedTrsForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv : @Function.invFun _ _ ⟨fun _ => ⟨0, 0, 0⟩⟩
        (BitString.fintypeEncodingOfCardLe ((Fin n → G) → SaltedTRSSig G q n) hS)
        (BitString.fintypeEncodingOfCardLe ((Fin n → G) → SaltedTRSSig G q n) hS
          (fun ring => saltedTrsSign g H () ⟨i₀, ring⟩ m₀ ⟨0, hn⟩
            (recoverScalar q g (ring ⟨0, hn⟩)) ⟨0, 0, 0⟩)) =
        fun ring => saltedTrsSign g H () ⟨i₀, ring⟩ m₀ ⟨0, hn⟩
          (recoverScalar q g (ring ⟨0, hn⟩)) ⟨0, 0, 0⟩ :=
      @Function.leftInverse_invFun _ _ ⟨fun _ => ⟨0, 0, 0⟩⟩ _
        (BitString.fintypeEncodingOfCardLe _ hS).injective _
    have hπ : (⟨i₀, fun j => sk j • g⟩ : SaltedTRSTag Issue G n).ring ⟨0, hn⟩ =
        recoverScalar q g (sk ⟨0, hn⟩ • g) • g := (recoverScalar_smul q g _).symm
    have hver := saltedTrsVerify_sign hnq g H () ⟨i₀, fun j => sk j • g⟩ m₀ hπ ⟨0, 0, 0⟩
    cases qSign <;> simp [saltedTrsForgeLoop, hinv, hver, run_saltedTrsVerifyComp,
      ProbComp.eval_pure]
  rw [hgame]; simp [Game.succProbability]

/-- **Concrete Unsalted-vs-Salted TRS Separation (`n = 2, q = 11, T = 0`).** Over a 2-member ring
in `ZMod 11` (`g = 1`, `Issue = Unit`, `M = Unit`, `S = 2100`, `qSign = 0`, `T = 0`), unsalted
(`Salt = Unit`) TRS is forged with exact probability `1`, whereas every `(2100, 0)`-`AI-ROM`
adversary against salted TRS (`Salt = BitString 20`) forges with probability strictly below `1 / 4`
unconditionally (no computational assumption). -/
public theorem salted_vs_unsalted_trs_separation :
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    (∃ (hS : Fintype.card ((Fin 2 → ZMod 11) → SaltedTRSSig (ZMod 11) 11 2) ≤ 2 ^ 2100),
      (unsaltedTrsForgeAdversary (Issue := Unit) (M := Unit) (State := Unit)
        (1 : ZMod 11) (by decide) () () hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedTrsForgeGame (Salt := Unit) 11 2 (1 : ZMod 11) 0
        (unsaltedTrsForgeAdversary (Issue := Unit) (M := Unit) (State := Unit)
          (1 : ZMod 11) (by decide) () () hS)) = 1) ∧
    (∀ {State : Type}
      (A : SaltedTRSForgeAdversary (BitString 20) Unit Unit (ZMod 11) State 11 2 2100),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedTrsForgeGame 11 2 (1 : ZMod 11) 0 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  constructor
  · have hsig : Fintype.card (SaltedTRSSig (ZMod 11) 11 2) = 11 ^ 5 := by
      rw [show Fintype.card (SaltedTRSSig (ZMod 11) 11 2) =
        Fintype.card (ZMod 11 × (Fin 2 → ZMod 11) × (Fin 2 → ZMod 11)) from
          Fintype.card_congr
            { toFun := fun s => (s.a1, s.chal, s.resp)
              invFun := fun ⟨a1, c, z⟩ => ⟨a1, c, z⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }]
      simp [ZMod.card]
    have hS : Fintype.card ((Fin 2 → ZMod 11) → SaltedTRSSig (ZMod 11) 11 2) ≤ 2 ^ 2100 := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, hsig]
      calc (11 ^ 5) ^ (11 ^ 2) = (11 ^ 17) ^ 35 * 11 ^ 10 := by
              rw [← pow_mul, ← pow_mul, ← pow_add]
              congr 1
        _ ≤ (2 ^ 59) ^ 35 * 2 ^ 35 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) 35) (by norm_num)
        _ = 2 ^ 2100 := by rw [← pow_mul, ← pow_add]
    exact ⟨hS, isQueryBounded_unsaltedTrsForgeAdversary (1 : ZMod 11) (by decide) () () hS,
      succProbability_unsaltedTrsForgeAdversary_eq_one (by decide) (by decide)
        (1 : ZMod 11) 0 () () hS⟩
  · intro State A hA
    have h := airom_to_bfrom_search_two_of_le (saltedTrsForgeExperiment 11 2 (1 : ZMod 11) 0)
      (fun _ hB => isQueryBounded_saltedTrsForgeExperiment (1 : ZMod 11) hB) A hA
      (P := 6318) (slack := 6) (by norm_num) (by norm_num) fun O σ => by
        rw [← Game.coe_succProbability]
        exact bfrom_saltedTrsForge_zero_le (1 : ZMod 11) O (A.online σ) (hA.online_bounded σ)
    have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
    have h2 : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by rw [Real.rpow_neg zero_le_two]; norm_num
    rw [hSalt, h2] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Closed Non-Vacuity and Negative Witnesses for Every Public Game and Experiment -/

private theorem succProb_pos_of_mem_support {g : Game} (h : true ∈ g.support) :
    0 < Game.succProbability g := by
  rw [Game.succProbability]
  exact ENNReal.toNNReal_pos (by rwa [PMF.mem_support_iff] at h) (PMF.apply_ne_top g true)

private theorem mem_support_uniformOracle {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (H : D → R) : H ∈ (uniformOracle D R).support := by
  rw [PMF.mem_support_iff, uniformOracle, PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-! #### 1. Tag-Linkability (`saltedTrsTagLinkExperiment`, `saltedTrsTagLinkGame`, `T = 1`) -/

private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let tag : SaltedTRSTag Unit (ZMod 2) 1 := ⟨(), fun _ => 0⟩
    let B : SaltedTRSTagLinkOnline Unit Unit Unit (ZMod 2) 2 1 := fun () => do
      let _ ← ProbOracleComp.query ((), .inl (.inl tag))
      pure ⟨tag, fun _ => (), fun k => if k.val = 0 then ⟨0, 0, 0⟩ else ⟨1, 0, 0⟩⟩
    let O : BitFixingOracle (SaltedTRSDomain Unit Unit Unit (ZMod 2) 1)
        (SaltedTRSOut (ZMod 2) 2) 0 := ⟨∅, le_rfl, fun _ => (0, 0)⟩
    (∀ a, (B a).IsQueryBounded 1) ∧
    0 < Game.succProbability (bfromGame O (saltedTrsTagLinkExperiment 2 1 (1 : ZMod 2)) B) ∧
    0 < Game.succProbability (saltedTrsTagLinkGame 2 1 (1 : ZMod 2)
      ⟨fun _ => Fin.elim0, fun _ => B⟩) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro tag B O
  have hB : ∀ a, (B a).IsQueryBounded 1 := fun () =>
    (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have hH0 : true ∈ (ProbComp.eval ((saltedTrsTagLinkExperiment 2 1 (1 : ZMod 2) B).run
      fun _ => pure (0, 0))).support := by
    simp only [saltedTrsTagLinkExperiment, saltedTrsTagLinkBody, B, run_bind, run_sample,
      run_query, pure_bind, run_pure, run_saltedTrsTagLinkCheck, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.mem_support_bind_iff]
    refine ⟨(), by simp, ?_⟩
    rw [PMF.mem_support_pure_iff]
    symm
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro k; fin_cases k <;> simp [saltedTrsVerify, trsChal]
    · intro k₁ k₂ hne
      fin_cases k₁ <;> fin_cases k₂ <;>
        first | exact absurd rfl hne |
          (simp [saltedTrsTrace, saltedTrsTraceOfBases, trsMsgBase]; rfl)
  have hpos : 0 < Game.succProbability (evalAgainstOracle (uniformOracle _ _)
      (saltedTrsTagLinkExperiment 2 1 (1 : ZMod 2) B)) := by
    refine succProb_pos_of_mem_support ?_
    rw [evalAgainstOracle, PMF.mem_support_bind_iff]
    exact ⟨fun _ => (0, 0), mem_support_uniformOracle _, hH0⟩
  have hbf : 0 < Game.succProbability (bfromGame O (saltedTrsTagLinkExperiment 2 1 (1 : ZMod 2))
      B) := by
    rwa [bfromGame, BitFixingOracle.toPMF_of_fixed_eq_empty O rfl]
  refine ⟨hB, hbf, ?_⟩
  rwa [saltedTrsTagLinkGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ _ (fun _ => (0, 0))
    Fin.elim0]

/-! #### 2. Unforgeability & Forking DLog (`saltedTrsForge{Experiment,Game,DLogGame}`) -/

private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let B : SaltedTRSForgeOnline Unit Unit Unit (ZMod 2) Unit 2 1 := fun inp => do
      let _ ← ProbOracleComp.query ((), .inl (.inl ⟨(), inp.ring⟩))
      pure (.forge () () ⟨0, 0, 0⟩)
    (∀ c, (B c).IsQueryBounded 1) ∧
    0 < Game.succProbability (saltedTrsForgeGame 2 1 (1 : ZMod 2) 0
      ⟨fun _ => Fin.elim0, fun _ => B⟩) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro B
  refine ⟨fun _ => (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0,
    succProb_pos_of_mem_support ?_⟩
  simp only [saltedTrsForgeGame, airomGame, saltedTrsForgeExperiment, saltedTrsForgeBody,
    saltedTrsForgeLoop, B, run_bind, run_sample, run_query, pure_bind, run_saltedTrsVerifyComp,
    run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨fun _ => (0, 0), mem_support_uniformOracle _, (), by simp, fun _ => 0, by simp,
    by simp [saltedTrsVerify, trsChal]⟩

private example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let B : SaltedTRSForgeOnline Unit Unit Unit (ZMod 5) Unit 5 1 := fun inp => do
      let sig ← saltedTrsSignComp (1 : ZMod 5) () ⟨(), inp.ring⟩ () 0 (inp.ring 0) ⟨0, 0, 0⟩
      pure (.forge () () sig)
    let O : BitFixingOracle (SaltedTRSDomain Unit Unit Unit (ZMod 5) 1)
        (SaltedTRSOut (ZMod 5) 5) 0 := ⟨∅, le_rfl, fun _ => (0, 0)⟩
    Game.succProbability (bfromGame O (saltedTrsForgeExperiment 5 1 (1 : ZMod 5) 0) B) = 1 ∧
    0 < Game.succProbability (saltedTrsForgeDLogGame 5 1 (1 : ZMod 5) 0 3 O B) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro B O
  have hB : ∀ c, (B c).IsQueryBounded 3 := fun c =>
    ((isQueryBounded_saltedTrsSignComp (1 : ZMod 5) () ⟨(), c.ring⟩ () 0 (c.ring 0)
      ⟨0, 0, 0⟩).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero 3).le
  have hwin : bfromGame O (saltedTrsForgeExperiment 5 1 (1 : ZMod 5) 0) B = PMF.pure true := by
    simp only [bfromGame, evalAgainstOracle, saltedTrsForgeExperiment, saltedTrsForgeBody,
      saltedTrsForgeLoop, B, run_bind, run_sample, run_saltedTrsSignComp, pure_bind,
      run_saltedTrsVerifyComp, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, List.not_mem_nil,
      not_false_eq_true, decide_true, Bool.and_true]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    exact congrArg PMF.pure (saltedTrsVerify_sign (by decide) (1 : ZMod 5) H ()
      ⟨(), fun j => sk j • (1 : ZMod 5)⟩ () (by simp) ⟨0, 0, 0⟩)
  have h1 : Game.succProbability (bfromGame O (saltedTrsForgeExperiment 5 1 (1 : ZMod 5) 0) B) =
      1 := by rw [hwin]; simp [Game.succProbability]
  refine ⟨h1, ?_⟩
  by_contra hle
  have h0 : (Game.succProbability (saltedTrsForgeDLogGame 5 1 (1 : ZMod 5) 0 3 O B) : ℝ) = 0 := by
    exact_mod_cast le_antisymm (not_lt.mp hle) (zero_le)
  have hbd := bfrom_saltedTrsForge_le (qSign := 0) (by decide)
    (by simp [smul_eq_mul] : Function.Bijective fun w : ZMod 5 => w • (1 : ZMod 5)) O B hB
  rw [h1, h0] at hbd
  norm_num at hbd

/-! #### 3. Exculpability & Forking DLog (`saltedTrsExculp{Experiment,Game,DLogGame}`) -/

private example :
    haveI : Fact (Nat.Prime 211) := ⟨by norm_num⟩
    let B : SaltedTRSExculpOnline Unit Unit Bool (ZMod 211) Unit 211 1 := fun inp => do
      let tag : SaltedTRSTag Unit (ZMod 211) 1 := ⟨(), fun _ => inp.pkStar⟩
      let s₁ ← saltedTrsSignComp (1 : ZMod 211) () tag false 0 inp.pkStar ⟨0, 0, 0⟩
      let s₂ ← saltedTrsSignComp (1 : ZMod 211) () tag true 0 inp.pkStar ⟨0, 0, 0⟩
      pure (.frame tag 0 false s₁ true s₂)
    let O : BitFixingOracle (SaltedTRSDomain Unit Unit Bool (ZMod 211) 1)
        (SaltedTRSOut (ZMod 211) 211) 0 := ⟨∅, le_rfl, fun _ => (0, 0)⟩
    0 < Game.succProbability (bfromGame O (saltedTrsExculpExperiment 211 1 (1 : ZMod 211) 0) B) ∧
    0 < Game.succProbability (saltedTrsExculpGame 211 1 (1 : ZMod 211) 0
      ⟨fun _ => Fin.elim0, fun _ => B⟩) ∧
    0 < Game.succProbability (saltedTrsExculpDLogGame 211 1 (1 : ZMod 211) 0 6 O B) := by
  have : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  intro B O
  have hB : ∀ c, (B c).IsQueryBounded 6 := fun c =>
    ((isQueryBounded_saltedTrsSignComp (1 : ZMod 211) () _ false 0 c.pkStar ⟨0, 0, 0⟩).bind
      (m := 3) fun _ => ((isQueryBounded_saltedTrsSignComp (1 : ZMod 211) () _ true 0 c.pkStar
        ⟨0, 0, 0⟩).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero 3).le).mono
      (by omega)
  let badEv (sk : ZMod 211) :
      Set (SaltedTRSDomain Unit Unit Bool (ZMod 211) 1 → SaltedTRSOut (ZMod 211) 211) :=
    let tag : SaltedTRSTag Unit (ZMod 211) 1 := ⟨(), fun _ => sk • (1 : ZMod 211)⟩
    {H | saltedTrsTrace H () tag false (saltedTrsSign (1 : ZMod 211) H () tag false 0 sk ⟨0, 0, 0⟩)
      true (saltedTrsSign (1 : ZMod 211) H () tag true 0 sk ⟨0, 0, 0⟩) ≠ .accused (tag.ring 0)}
  have hsk_ge (sk : ZMod 211) :
      (210 : ℝ) / 211 ≤ ∑ H : SaltedTRSDomain Unit Unit Bool (ZMod 211) 1 →
        SaltedTRSOut (ZMod 211) 211, (uniformOracle _ _ H).toReal *
        Pr[(saltedTrsExculpLoop (1 : ZMod 211) () sk B 0 [] none).run fun d => pure (H d)] := by
    have hfail := prob_saltedTrsTrace_sign_diff_msg_ne_accused_le (by decide) (1 : ZMod 211) ()
      ⟨(), fun _ => sk • (1 : ZMod 211)⟩ Bool.false_ne_true (0 : Fin 1) sk ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
    rw [ZMod.card 211] at hfail
    have hcomp : ∀ H, (uniformOracle _ _ H).toReal * (if H ∈ badEv sk then (0 : ℝ) else 1) ≤
        (uniformOracle _ _ H).toReal *
          Pr[(saltedTrsExculpLoop (1 : ZMod 211) () sk B 0 [] none).run fun d => pure (H d)] := by
      intro H; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hb : H ∈ badEv sk
      · simp [hb]
      · simp only [hb, ↓reduceIte, saltedTrsExculpLoop, B, run_bind, run_saltedTrsSignComp,
          pure_bind, run_pure]
        have hv1 := saltedTrsVerify_sign (by decide) (1 : ZMod 211) H ()
          ⟨(), fun _ => sk • (1 : ZMod 211)⟩ false (π := 0) (sk := sk) (by simp) ⟨0, 0, 0⟩
        have hv2 := saltedTrsVerify_sign (by decide) (1 : ZMod 211) H ()
          ⟨(), fun _ => sk • (1 : ZMod 211)⟩ true (π := 0) (sk := sk) (by simp) ⟨0, 0, 0⟩
        have htr : saltedTrsTrace H () ⟨(), fun _ => sk • (1 : ZMod 211)⟩ false
            (saltedTrsSign (1 : ZMod 211) H () ⟨(), fun _ => sk • (1 : ZMod 211)⟩ false 0 sk
              ⟨0, 0, 0⟩) true
            (saltedTrsSign (1 : ZMod 211) H () ⟨(), fun _ => sk • (1 : ZMod 211)⟩ true 0 sk
              ⟨0, 0, 0⟩) = .accused (sk • (1 : ZMod 211)) := by
          simpa [badEv] using not_not.mp hb
        have hinj : Function.Injective (fun _ : Fin 1 => sk • (1 : ZMod 211)) :=
          fun a b _ => Subsingleton.elim a b
        simp only [smul_eq_mul, mul_one] at hv1 hv2 htr hinj
        simp [hv1, hv2, htr, hinj]
    have hsum1 := Probability.PMF.sum_toReal
      (uniformOracle (SaltedTRSDomain Unit Unit Bool (ZMod 211) 1) (SaltedTRSOut (ZMod 211) 211))
    have hbad_eq : ∑ H, (uniformOracle _ _ H).toReal * (if H ∈ badEv sk then (1 : ℝ) else 0) =
        Pr[uniformOracle _ _, badEv sk] := by
      classical
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun H _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ H)
          (Set.indicator_le_self _ _ H))]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases hb : H ∈ badEv sk <;> simp [hb]
    have hadd : (∑ H, (uniformOracle _ _ H).toReal * (if H ∈ badEv sk then (0 : ℝ) else 1)) +
        (∑ H, (uniformOracle _ _ H).toReal * (if H ∈ badEv sk then (1 : ℝ) else 0)) = 1 := by
      rw [← Finset.sum_add_distrib]
      simpa using (Finset.sum_congr rfl fun H _ => by split_ifs <;> ring : _).trans hsum1
    have hge := Finset.sum_le_sum (s := Finset.univ) fun H _ => hcomp H
    linarith [show Pr[uniformOracle _ _, badEv sk] ≤ 1 / (211 : ℝ) by simpa [badEv] using hfail]
  have hbf_eq : (Game.succProbability
      (bfromGame O (saltedTrsExculpExperiment 211 1 (1 : ZMod 211) 0) B) : ℝ) =
      (211 : ℝ)⁻¹ * ∑ sk : ZMod 211, ∑ H, (uniformOracle _ _ H).toReal *
        Pr[(saltedTrsExculpLoop (1 : ZMod 211) () sk B 0 [] none).run fun d => pure (H d)] := by
    rw [Game.coe_succProbability, bfromGame, BitFixingOracle.toPMF_of_fixed_eq_empty O rfl,
      evalAgainstOracle, saltedTrsExculpExperiment]
    simp only [run_bind, run_sample, saltedTrsExculpBody, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [Probability.PMF.bind_apply_toReal]
    simp_rw [Probability.PMF.bind_apply_toReal, Fintype.sum_unique,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_unique,
      Nat.cast_one, inv_one, one_mul, ZMod.card 211, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sk _ => Finset.sum_congr rfl fun H _ => by ring
  have hge_all : (210 : ℝ) / 211 ≤ (Game.succProbability
      (bfromGame O (saltedTrsExculpExperiment 211 1 (1 : ZMod 211) 0) B) : ℝ) := by
    rw [hbf_eq]
    have hs : (211 : ℝ) * ((210 : ℝ) / 211) ≤ _ :=
      (by simp [Finset.sum_const, ZMod.card] : (211 : ℝ) * ((210 : ℝ) / 211) =
        ∑ _ : ZMod 211, (210 : ℝ) / 211).trans_le (Finset.sum_le_sum fun sk _ => hsk_ge sk)
    nlinarith
  have hpos1 : 0 < Game.succProbability
      (bfromGame O (saltedTrsExculpExperiment 211 1 (1 : ZMod 211) 0) B) := by
    exact_mod_cast (show (0 : ℝ) < (210 : ℝ) / 211 by norm_num).trans_le hge_all
  refine ⟨hpos1, ?_, ?_⟩
  · rwa [saltedTrsExculpGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ _ (fun _ => (0, 0))
      Fin.elim0]
  · by_contra hle
    have h0 : (Game.succProbability (saltedTrsExculpDLogGame 211 1 (1 : ZMod 211) 0 6 O B) : ℝ) =
        0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (zero_le)
    have hbd := bfrom_saltedTrsExculp_le (qSign := 0) (by decide)
      (by simp [smul_eq_mul] : Function.Bijective fun w : ZMod 211 => w • (1 : ZMod 211)) O B hB
    rw [h0] at hbd
    norm_num at hbd hge_all; linarith

/-! #### 4. Anonymity & DDH (`saltedTrsAnon{Experiment,Game,DDHGame}`) -/

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let B : SaltedTRSAnonOnline Unit Unit Unit (ZMod 17) Unit 17 2 := fun inp =>
      match inp.reply with
      | none => pure (.challenge () 0 1 () ())
      | some ((), sig) => do
        let hOut ← ProbOracleComp.query ((), .inl (.inl ⟨(), inp.ring⟩))
        let a0Out ← ProbOracleComp.query ((), .inl (.inr (⟨(), inp.ring⟩, ())))
        pure (.guess (decide (trsTagPoint 17 a0Out.1 sig.a1 (0 : Fin 2) ≠ inp.ring 0 • hOut.1)))
    let O : BitFixingOracle (SaltedTRSDomain Unit Unit Unit (ZMod 17) 2)
        (SaltedTRSOut (ZMod 17) 17) 0 := ⟨∅, le_rfl, fun _ => (0, 0)⟩
    0 < Game.advantage (bfromGame O (saltedTrsAnonExperiment 17 2 (1 : ZMod 17) false 0) B)
      (bfromGame O (saltedTrsAnonExperiment 17 2 (1 : ZMod 17) true 0) B) ∧
    0 < Game.advantage
      (saltedTrsAnonGame 17 2 (1 : ZMod 17) false 0 ⟨fun _ => Fin.elim0, fun _ => B⟩)
      (saltedTrsAnonGame 17 2 (1 : ZMod 17) true 0 ⟨fun _ => Fin.elim0, fun _ => B⟩) ∧
    ∃ side : Bool, 0 < Game.advantage (saltedTrsAnonDDHGame 17 2 (1 : ZMod 17) 0 2 true side O B)
      (saltedTrsAnonDDHGame 17 2 (1 : ZMod 17) 0 2 false side O B) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro B O
  have hB : ∀ c, (B c).IsQueryBounded 2 := fun c => by
    rcases c with ⟨a, ring, _ | ⟨⟨⟩, sig⟩⟩
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 2)
    · exact ((IsQueryBounded.query _).bind (m := 1) fun _ =>
        ((IsQueryBounded.query _).bind (m := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero 1).le).mono (by omega)
  have hfalse : bfromGame O (saltedTrsAnonExperiment 17 2 (1 : ZMod 17) false 0) B =
      PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedTrsAnonExperiment, saltedTrsAnonBody, run_bind,
      run_sample, ProbComp.eval_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun () _ => ?_)
      |>.trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun sk _ => ?_)
      |>.trans (PMF.bind_const _ _)
    rw [saltedTrsAnonPreLoop]
    simp only [B, run_bind, run_pure, pure_bind, List.not_mem_nil, ↓reduceIte,
      Bool.cond_false, saltedTrsSignRand, run_sample, run_saltedTrsSignComp, saltedTrsAnonPostLoop,
      run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun c _ => ?_)
      |>.trans (PMF.bind_const _ _)
    have hpt := trsTagPoint_signSlope_self (by decide) (trsTagBase H () ⟨(), fun j => sk j • 1⟩)
      (trsMsgBase H () ⟨(), fun j => sk j • 1⟩ ()) (0 : Fin 2) (sk 0)
    simp only [saltedTrsSign, trsFinishSig, trsTagBase, trsMsgBase, smul_eq_mul, mul_one] at hpt ⊢
    exact congrArg PMF.pure (decide_eq_false (not_not.mpr hpt))
  have htrue_ge : (16 : ℝ) / 17 ≤ Pr[bfromGame O
      (saltedTrsAnonExperiment 17 2 (1 : ZMod 17) true 0) B] := by
    rw [bfromGame, evalAgainstOracle,
      bind_resample_msg O (a := ()) (fun d hd => by simp [O] at hd),
      Probability.PMF.bind_apply_toReal]
    have hstep (H₀ : SaltedTRSDomain Unit Unit Unit (ZMod 17) 2 → SaltedTRSOut (ZMod 17) 17)
        (f₂ : SaltedTRSTag Unit (ZMod 17) 2 × Unit → ZMod 17) (sk : Fin 2 → ZMod 17) :
        (16 : ℝ) / 17 ≤ Pr[(uniformOracle (SaltedTRSTag Unit (ZMod 17) 2 × Unit) (ZMod 17)).bind
          fun f₁ => ProbComp.eval ((saltedTrsAnonPreLoop (1 : ZMod 17) true () sk B 0 [] none).run
            fun d => pure (plantMsg () H₀ f₁ f₂ d))] := by
      let tag : SaltedTRSTag Unit (ZMod 17) 2 := ⟨(), fun j => sk j • (1 : ZMod 17)⟩
      let h := (H₀ ((), .inl (.inl tag))).1
      let tgt : ZMod 17 := 2 * sk 0 * h - sk 1 * h
      have hrew (f₁ : SaltedTRSTag Unit (ZMod 17) 2 × Unit → ZMod 17) :
          ProbComp.eval ((saltedTrsAnonPreLoop (1 : ZMod 17) true () sk B 0 [] none).run
            fun d => pure (plantMsg () H₀ f₁ f₂ d)) = PMF.pure (decide (f₁ (tag, ()) ≠ tgt)) := by
        rw [saltedTrsAnonPreLoop]
        simp only [B, run_bind, run_pure, pure_bind, List.not_mem_nil, ↓reduceIte,
          Bool.cond_true, saltedTrsSignRand, run_sample, run_saltedTrsSignComp,
          saltedTrsAnonPostLoop, run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind]
        refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => _) fun _ _ => ?_).trans
          (PMF.bind_const _ _)
        refine congrArg PMF.pure (decide_eq_decide.mpr (not_iff_not.mpr ?_))
        simp only [saltedTrsSign, trsFinishSig, trsTagPoint, trsSignSlope, trsPoint, trsTagBase,
          trsMsgBase, plantMsg, ↓reduceIte, Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.cast_add,
          Nat.cast_one, smul_eq_mul, one_mul, mul_one, tag, h, tgt]
        have h2 : (1 : ZMod 17) + 1 = 2 := rfl
        have h2i : (2 : ZMod 17)⁻¹ = 9 := inv_eq_of_mul_eq_one_right rfl
        have h17 : (17 : ZMod 17) = 0 := rfl
        let tag' : SaltedTRSTag Unit (ZMod 17) 2 := ⟨(), fun j => sk j⟩
        let h' : ZMod 17 := (H₀ ((), .inl (.inl tag'))).1
        rw [h2, h2i]
        constructor <;> intro heq
        · linear_combination 2 * heq + (f₁ (tag', ()) - sk 1 * h') * h17
        · rw [heq]
          linear_combination (sk 1 * h' - sk 0 * h') * h17
      simp_rw [hrew]
      rw [show (fun f₁ : SaltedTRSTag Unit (ZMod 17) 2 × Unit → ZMod 17 =>
          PMF.pure (decide (f₁ (tag, ()) ≠ tgt))) =
        PMF.pure ∘ (fun f₁ => decide (f₁ (tag, ()) ≠ tgt)) from rfl, PMF.bind_pure_comp]
      rw [show (fun f₁ : SaltedTRSTag Unit (ZMod 17) 2 × Unit → ZMod 17 =>
          decide (f₁ (tag, ()) ≠ tgt)) =
        (fun v => decide (v ≠ tgt)) ∘ (fun f₁ => f₁ (tag, ())) from rfl, ← PMF.map_comp,
        uniformOracle, Probability.PMF.uniformOfFintype_pi_map_eval, PMF.map_apply]
      have hcard : (Finset.univ.filter fun v : ZMod 17 => true = decide (v ≠ tgt)).card = 16 := by
        rw [show Finset.univ.filter (fun v : ZMod 17 => true = decide (v ≠ tgt)) =
            Finset.univ.erase tgt from Finset.ext fun _ => by simp,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card 17]
      have hsum : (16 * (17 : ENNReal)⁻¹ : ENNReal) = ∑ b : ZMod 17,
          if true = decide (b ≠ tgt) then PMF.uniformOfFintype (ZMod 17) b else 0 := by
        simp only [PMF.uniformOfFintype_apply, ZMod.card 17, Finset.sum_ite, Finset.sum_const,
          nsmul_eq_mul, hcard, Nat.cast_ofNat, mul_zero, add_zero]
      rw [tsum_fintype, show (16 : ℝ) / 17 = (16 * (17 : ENNReal)⁻¹).toReal by simp; norm_num]
      exact le_of_eq (congrArg ENNReal.toReal
        (hsum.trans (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)))
    have havg (H₀ : SaltedTRSDomain Unit Unit Unit (ZMod 17) 2 → SaltedTRSOut (ZMod 17) 17) :
        (16 : ℝ) / 17 ≤ Pr[(uniformOracle _ _).bind fun f₁ => (uniformOracle _ _).bind fun f₂ =>
          ProbComp.eval ((saltedTrsAnonExperiment 17 2 (1 : ZMod 17) true 0 B).run
            fun d => pure (plantMsg () H₀ f₁ f₂ d))] := by
      have hbind {α : Type} [Fintype α] (μ : PMF α) (f : α → PMF Bool)
          (hf : ∀ x, (16 : ℝ) / 17 ≤ Pr[f x]) : (16 : ℝ) / 17 ≤ Pr[μ.bind f] := by
        rw [Probability.PMF.bind_apply_toReal]
        refine (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul] :
          (16 : ℝ) / 17 = ∑ x : α, (μ x).toReal * ((16 : ℝ) / 17)).trans_le ?_
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg
      simp only [saltedTrsAnonExperiment, saltedTrsAnonBody, run_bind, run_sample,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      rw [PMF.bind_comm]
      refine hbind _ _ fun f₂ => ?_
      rw [PMF.bind_comm]
      refine hbind _ _ fun () => ?_
      rw [PMF.bind_comm]
      exact hbind _ _ (hstep H₀ f₂)
    exact (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul] :
      (16 : ℝ) / 17 = ∑ H₀, (O.toPMF H₀).toReal * ((16 : ℝ) / 17)).trans_le
      (Finset.sum_le_sum fun H₀ _ => mul_le_mul_of_nonneg_left (havg H₀) ENNReal.toReal_nonneg)
  have hadv_ge : (16 : ℝ) / 17 ≤ (Game.advantage
      (bfromGame O (saltedTrsAnonExperiment 17 2 (1 : ZMod 17) false 0) B)
      (bfromGame O (saltedTrsAnonExperiment 17 2 (1 : ZMod 17) true 0) B) : ℝ) := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hfalse]
    simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, zero_sub,
      abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact htrue_ge
  have hpos1 : 0 < Game.advantage
      (bfromGame O (saltedTrsAnonExperiment 17 2 (1 : ZMod 17) false 0) B)
      (bfromGame O (saltedTrsAnonExperiment 17 2 (1 : ZMod 17) true 0) B) := by
    exact_mod_cast (show (0 : ℝ) < (16 : ℝ) / 17 by norm_num).trans_le hadv_ge
  refine ⟨hpos1, ?_, ?_⟩
  · rwa [saltedTrsAnonGame, saltedTrsAnonGame,
      airomGame_zero_advice_eq_bfromGame (P := 0) _ _ (fun _ => (0, 0)) Fin.elim0,
      airomGame_zero_advice_eq_bfromGame (P := 0) _ _ (fun _ => (0, 0)) Fin.elim0]
  · by_contra hall
    push Not at hall
    have h0 (s : Bool) : (Game.advantage (saltedTrsAnonDDHGame 17 2 (1 : ZMod 17) 0 2 true s O B)
        (saltedTrsAnonDDHGame 17 2 (1 : ZMod 17) 0 2 false s O B) : ℝ) = 0 := by
      exact_mod_cast le_antisymm (hall s) (zero_le)
    have hbd := bfrom_saltedTrsAnon_le (by decide)
      (by simp [smul_eq_mul] : Function.Bijective fun w : ZMod 17 => w • (1 : ZMod 17)) 0 O B hB
    rw [h0 false, h0 true] at hbd
    norm_num at hbd hadv_ge; linarith

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
