/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Unconditional Unsalted-vs-Salted `AI-ROM` Separations for Chou-Orlandi OT

Without a per-session public salt (`Salt = Unit`), offline preprocessing against the random oracle
`H` completely breaks both sender security notions using `T = 0` online random-oracle queries:

1. **Both-key recovery (`unsaltedCoOtBothKeysAdversary`)**: whenever
   `Fintype.card (ZMod q -> BitString mLen x BitString mLen) <= 2 ^ S`, preprocessing encodes the
   full lookup table `a |-> (H((), (a * g, 0, 0)), H((), (a * g, 0, a * (0 - a * g))))` into `S`
   advice bits. Online, on sender message `A = a * g`, the adversary recovers `a` (under injective
   `k |-> k * g`), sends `B = 0`, and outputs both exact sender keys `(k0, k1)` with probability
   `1` using `T = 0` online queries.
2. **Real-vs-simulator distinguishing (`unsaltedCoOtDistinguisher`)**: for `(mLen + 1)`-bit
   messages and `q <= S`, preprocessing stores just ONE parity bit
   `H((), (a * g, 0, 0)) 0 xor H((), (a * g, 0, a * (0 - a * g))) 0` per scalar `a : ZMod q`.
   Online, sending `B = 0` distinguishes real ciphertexts from the 1-query Ideal-OT simulator with
   exact advantage `1 / 2` using `T = 0` online queries.

In contrast, adding a 12-bit public salt (`Salt = BitString 12`) yields unconditional `< 1 / 4`
upper bounds against EVERY `(S, 0)`-`AI-ROM` adversary (since `T = 0` zeros out the Square-DH
term).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.unsaltedCoOtBothKeysAdversary`: zero-RO-query
  preprocessing adversary recovering both OT keys without salt.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.unsaltedCoOtDistinguisher`: zero-RO-query preprocessing
  distinguisher breaking real-vs-simulator sender security without salt.

## Main results

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.succProbability_unsaltedCoOtBothKeysAdversary_eq_one`:
  exact probability-`1` unsalted both-key break.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.advantage_unsaltedCoOtDistinguisher_eq_half`: exact
  advantage-`1 / 2` unsalted real-vs-simulator break.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.salted_vs_unsalted_coOt_bothKeys_separation`: concrete
  `ZMod 3` separation witness (`= 1` unsalted vs `< 1 / 4` salted at `S = 24, T = 0`).
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.salted_vs_unsalted_coOt_realSim_separation`: concrete
  `ZMod 17` separation witness (`= 1 / 2` unsalted vs `< 1 / 4` salted at `S = 17, T = 0`).

This module also closes `T = 1` genuine 1-query non-vacuity `private example` witnesses on
`ZMod 257` and an infinite prime-order family `ZMod (p n)` exercising the concrete `BF-ROM`,
`AI-ROM`, and asymptotic `Negligible` reduction steps.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Zero-Query Both-Key Recovery Attack -/

section UnsaltedBothKeys

variable {G : Type} {q mLen S : ℕ}

private noncomputable def recoverScalar (q : ℕ) [SMul (ZMod q) G] (g A : G) : ZMod q :=
  @Function.invFun (ZMod q) G ⟨0⟩ (fun k : ZMod q => k • g) A

private theorem recoverScalar_smul [SMul (ZMod q) G] (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (a : ZMod q) :
    recoverScalar q g (a • g) = a :=
  @Function.leftInverse_invFun (ZMod q) G ⟨0⟩ (fun k : ZMod q => k • g) hg a

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) Chou-Orlandi OT
both-key recovery: encodes the full key-pair table for `B = 0` into `S` advice bits. -/
public noncomputable def unsaltedCoOtBothKeysAdversary [NeZero q] [Zero G] [Sub G]
    [SMul (ZMod q) G] (g : G)
    (hS : Fintype.card (ZMod q → BitString mLen × BitString mLen) ≤ 2 ^ S) :
    SaltedCoOtBothKeysAdversary Unit G mLen S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (ZMod q → BitString mLen × BitString mLen) hS
      fun a : ZMod q =>
        (H ((), ⟨a • g, 0, 0⟩), H ((), ⟨a • g, 0, a • ((0 : G) - a • g)⟩))
  online σ c :=
    open scoped Classical in
    let tbl := Function.invFun
      (BitString.fintypeEncodingOfCardLe (ZMod q → BitString mLen × BitString mLen) hS) σ
    let (_, A) := c
    let a' := recoverScalar q g A
    let (k0, k1) := tbl a'
    pure ⟨0, k0, k1⟩

/-- `unsaltedCoOtBothKeysAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedCoOtBothKeysAdversary [NeZero q] [Zero G] [Sub G]
    [SMul (ZMod q) G] (g : G)
    (hS : Fintype.card (ZMod q → BitString mLen × BitString mLen) ≤ 2 ^ S) :
    (unsaltedCoOtBothKeysAdversary g hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Both-Key Break.** Without salt (`Salt = Unit`), under injective `k |-> k smul g`,
`unsaltedCoOtBothKeysAdversary` recovers both OT keys simultaneously with exact probability `1`
using `T = 0` online random-oracle queries. -/
public theorem succProbability_unsaltedCoOtBothKeysAdversary_eq_one [NeZero q] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G] (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g)
    (hS : Fintype.card (ZMod q → BitString mLen × BitString mLen) ≤ 2 ^ S) :
    Game.succProbability (saltedCoOtBothKeysGame (Salt := Unit) q g
      (unsaltedCoOtBothKeysAdversary g hS)) = 1 := by
  have hgame : saltedCoOtBothKeysGame (Salt := Unit) q g
      (unsaltedCoOtBothKeysAdversary g hS) = PMF.pure true := by
    unfold saltedCoOtBothKeysGame airomGame saltedCoOtBothKeysExp unsaltedCoOtBothKeysAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv : Function.invFun
        (BitString.fintypeEncodingOfCardLe (ZMod q → BitString mLen × BitString mLen) hS)
        (BitString.fintypeEncodingOfCardLe (ZMod q → BitString mLen × BitString mLen) hS
          fun x : ZMod q => (H ((), ⟨x • g, 0, 0⟩), H ((), ⟨x • g, 0, x • ((0 : G) - x • g)⟩))) =
        fun x : ZMod q => (H ((), ⟨x • g, 0, 0⟩), H ((), ⟨x • g, 0, x • ((0 : G) - x • g)⟩)) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe _ hS).injective _
    simp only [saltedCoOtBothKeysLoop, saltedCoOtSenderMsg, saltedCoOtKey0Input,
      saltedCoOtKey1Input, run_bind, run_pure, run_query, pure_bind, ProbComp.eval_pure,
      hinv, recoverScalar_smul g hg a, smul_zero, and_self, decide_true]
  rw [hgame]
  simp [Game.succProbability]

end UnsaltedBothKeys

/-! ### Unsalted Zero-Query Real-vs-Simulator Distinguisher -/

section UnsaltedRealSim

variable {G : Type} {q mLen S : ℕ}

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit`) Chou-Orlandi OT
real-vs-simulator sender security: for `(mLen + 1)`-bit messages and `q <= S`, stores 1 parity
bit per scalar `a : ZMod q` in `S` advice bits. -/
public noncomputable def unsaltedCoOtDistinguisher [NeZero q] [Zero G] [Sub G] [SMul (ZMod q) G]
    (g : G) (m0 m1 : BitString (mLen + 1)) (hqS : q ≤ S) :
    SaltedCoOtAdversary Unit G (ZMod q) (mLen + 1) S where
  preprocess H := fun i : Fin S =>
    if i.val < q then
      let a : ZMod q := (i.val : ZMod q)
      xor (H ((), ⟨a • g, 0, 0⟩) 0) (H ((), ⟨a • g, 0, a • ((0 : G) - a • g)⟩) 0)
    else false
  online σ c :=
    match c with
    | Sum.inl (_, A) => pure (Sum.inl ⟨0, recoverScalar q g A⟩)
    | Sum.inr in2 =>
      let a' := in2.state
      let idx : Fin S := ⟨a'.val, lt_of_lt_of_le a'.val_lt hqS⟩
      let ct := in2.ct
      let target := xor (xor (m0 0) (m1 0)) (σ idx)
      pure (Sum.inr (xor (ct.ct0 0) (ct.ct1 0) == target))

/-- `unsaltedCoOtDistinguisher` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedCoOtDistinguisher [NeZero q] [Zero G] [Sub G]
    [SMul (ZMod q) G] (g : G) (m0 m1 : BitString (mLen + 1)) (hqS : q ≤ S) :
    (unsaltedCoOtDistinguisher g m0 m1 hqS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    cases c with
    | inl _ => exact .pure _ 0
    | inr _ => exact .pure _ 0

private theorem bitstring_xor_bit0 {mLen : ℕ} (u v : BitString (mLen + 1)) :
    (u + v) 0 = xor (u 0) (v 0) :=
  rfl

private theorem xor_bit_assoc_comm (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  revert a b c d
  decide

private theorem xor_beq_eq_beq_xor (a b c : Bool) :
    (xor a b == c) = (a == xor b c) := by
  revert a b c
  decide

private theorem realGame_unsaltedCoOtDistinguisher_eq_pure_true [NeZero q] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G] (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (m0 m1 : BitString (mLen + 1))
    (hqS : q ≤ S) :
    saltedCoOtRealGame (Salt := Unit) q g m0 m1 (unsaltedCoOtDistinguisher g m0 m1 hqS) =
      PMF.pure true := by
  unfold saltedCoOtRealGame airomGame saltedCoOtRealExp unsaltedCoOtDistinguisher
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
    (PMF.bind_const _ _)
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
    (PMF.bind_const _ _)
  have ha : ((a.val : ℕ) : ZMod q) = a := ZMod.natCast_zmod_val a
  have hbit : xor ((m0 + H ((), ⟨a • g, 0, 0⟩)) 0)
        ((m1 + H ((), ⟨a • g, 0, a • ((0 : G) - a • g)⟩)) 0) =
      xor (xor (m0 0) (m1 0))
        (xor (H ((), ⟨a • g, 0, 0⟩) 0) (H ((), ⟨a • g, 0, a • ((0 : G) - a • g)⟩) 0)) := by
    rw [bitstring_xor_bit0, bitstring_xor_bit0]
    exact xor_bit_assoc_comm _ _ _ _
  simp only [saltedCoOtRealLoop, saltedCoOtSenderMsg, saltedCoOtKey0Input, saltedCoOtKey1Input,
    run_bind, run_pure, run_query, pure_bind, ProbComp.eval_pure, recoverScalar_smul g hg a,
    smul_zero, a.val_lt, ↓reduceIte, ha, hbit, beq_self_eq_true]

private theorem simLoop_unsaltedCoOtDistinguisher_apply_true [NeZero q] [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (g : G) (m0 m1 : BitString (mLen + 1))
    (hqS : q ≤ S) (H : SaltedCoOtDomain Unit G → BitString (mLen + 1)) (s : Unit) (a : ZMod q) :
    ProbComp.eval ((saltedCoOtSimLoop g m0 m1 s a
      ((unsaltedCoOtDistinguisher g m0 m1 hqS).online
        ((unsaltedCoOtDistinguisher g m0 m1 hqS).preprocess H))).run fun x => pure (H x)) true =
      2⁻¹ := by
  let σ := (unsaltedCoOtDistinguisher g m0 m1 hqS).preprocess H
  let a' := recoverScalar q g (saltedCoOtSenderMsg g a)
  let target : Bool := xor (xor (m0 0) (m1 0)) (σ ⟨a'.val, lt_of_lt_of_le a'.val_lt hqS⟩)
  change ProbComp.eval ((saltedCoOtSimLoop g m0 m1 s a
    ((unsaltedCoOtDistinguisher g m0 m1 hqS).online σ)).run fun x => pure (H x)) true = 2⁻¹
  simp only [saltedCoOtSimLoop, unsaltedCoOtDistinguisher, simulateState_pure, StateT.run_pure,
    List.not_mem_nil, ↓reduceIte, run_bind, run_sample, run_pure, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  have hct1 (ct1 : BitString (mLen + 1)) :
      ((PMF.uniformOfFintype (BitString (mLen + 1))).bind fun ct0 =>
        PMF.pure (xor (ct0 0) (ct1 0) == target)) true = 2⁻¹ := by
    simp_rw [xor_beq_eq_beq_xor]
    exact pmf_uniform_first_bit_beq (xor (ct1 0) target)
  rw [PMF.bind_apply]
  change (∑' ct1 : BitString (mLen + 1),
    (PMF.uniformOfFintype (BitString (mLen + 1)) ct1) *
      ((PMF.uniformOfFintype (BitString (mLen + 1))).bind fun ct0 =>
        PMF.pure (xor (ct0 0) (ct1 0) == target)) true) = 2⁻¹
  simp_rw [hct1]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem simGame_unsaltedCoOtDistinguisher_apply_true [NeZero q] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G] (g : G) (m0 m1 : BitString (mLen + 1))
    (hqS : q ≤ S) :
    (saltedCoOtSimGame (Salt := Unit) q g m0 m1 (unsaltedCoOtDistinguisher g m0 m1 hqS)) true =
      2⁻¹ := by
  unfold saltedCoOtSimGame airomGame saltedCoOtSimExp
  simp only [PMF.bind_apply, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  simp_rw [simLoop_unsaltedCoOtDistinguisher_apply_true g m0 m1 hqS,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Unsalted Real-vs-Simulator Break.** Without salt (`Salt = Unit`), under injective
`k |-> k smul g` and `q <= S`, `unsaltedCoOtDistinguisher` achieves exact distinguishing
advantage `1 / 2` using `T = 0` online random-oracle queries. -/
public theorem advantage_unsaltedCoOtDistinguisher_eq_half [NeZero q] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G] (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (m0 m1 : BitString (mLen + 1))
    (hqS : q ≤ S) :
    (Game.advantage
      (saltedCoOtRealGame (Salt := Unit) q g m0 m1 (unsaltedCoOtDistinguisher g m0 m1 hqS))
      (saltedCoOtSimGame (Salt := Unit) q g m0 m1 (unsaltedCoOtDistinguisher g m0 m1 hqS)) : ℝ) =
      1 / 2 := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    realGame_unsaltedCoOtDistinguisher_eq_pure_true g hg m0 m1 hqS,
    simGame_unsaltedCoOtDistinguisher_apply_true g m0 m1 hqS]
  simp only [PMF.pure_apply_self, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

end UnsaltedRealSim

/-! ### Concrete Unconditional Salted-vs-Unsalted Separation Witnesses -/

section ConcreteWitnesses

private theorem injective_smul_one_zmod (p : ℕ) :
    Function.Injective fun k : ZMod p => k • (1 : ZMod p) := by
  intro x y h
  simpa [smul_eq_mul] using h

/-- **Concrete Both-Key Recovery Salted-vs-Unsalted Separation.** On `ZMod 3` with `g = 1`,
`mLen = 4`, `S = 24`, and `T = 0` online queries: unsalted (`Salt = Unit`) Chou-Orlandi OT is
broken with exact probability `1`, whereas every `(24, 0)`-`AI-ROM` adversary against salted OT
with `Salt = BitString 12` succeeds with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_coOt_bothKeys_separation :
    (∃ (hS : Fintype.card (ZMod 3 → BitString 4 × BitString 4) ≤ 2 ^ 24),
      (unsaltedCoOtBothKeysAdversary (1 : ZMod 3) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedCoOtBothKeysGame (Salt := Unit) 3 (1 : ZMod 3)
        (unsaltedCoOtBothKeysAdversary (1 : ZMod 3) hS)) = 1) ∧
    (∀ (A : SaltedCoOtBothKeysAdversary (BitString 12) (ZMod 3) 4 24),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedCoOtBothKeysGame 3 (1 : ZMod 3) A) : ℝ) < 1 / 4) := by
  have hinj := injective_smul_one_zmod 3
  constructor
  · have hS : Fintype.card (ZMod 3 → BitString 4 × BitString 4) ≤ 2 ^ 24 := by
      simp [BitString, ZMod.card]
    exact ⟨hS, isQueryBounded_unsaltedCoOtBothKeysAdversary (1 : ZMod 3) hS,
      succProbability_unsaltedCoOtBothKeysAdversary_eq_one (1 : ZMod 3) hinj hS⟩
  · intro A hA
    have h := airom_saltedCoOtBothKeys_le_two_of_cdh_le (P := 56) (slack := 4) (eps_cdh := 1)
      (1 : ZMod 3) hinj A hA (by norm_num) (by norm_num) fun O σ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-- **Concrete Real-vs-Simulator Salted-vs-Unsalted Separation.** On `ZMod 17` with `g = 1`,
`1`-bit messages (`m0 = m1 = 0`), `S = 17`, and `T = 0` online queries: unsalted (`Salt = Unit`)
Chou-Orlandi OT is distinguished from the 1-query Ideal-OT simulator with exact advantage `1 / 2`,
whereas every `(17, 0)`-`AI-ROM` distinguisher against salted OT with `Salt = BitString 12` has
advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_coOt_realSim_separation :
    (∃ (hqS : 17 ≤ 17),
      (unsaltedCoOtDistinguisher (mLen := 0) (1 : ZMod 17) 0 0 hqS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedCoOtRealGame (Salt := Unit) 17 (1 : ZMod 17) 0 0
          (unsaltedCoOtDistinguisher (mLen := 0) (1 : ZMod 17) 0 0 hqS))
        (saltedCoOtSimGame (Salt := Unit) 17 (1 : ZMod 17) 0 0
          (unsaltedCoOtDistinguisher (mLen := 0) (1 : ZMod 17) 0 0 hqS)) : ℝ) = 1 / 2) ∧
    (∀ {State : Type} (A : SaltedCoOtAdversary (BitString 12) (ZMod 17) State 1 17),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedCoOtRealGame 17 (1 : ZMod 17) 0 0 A)
        (saltedCoOtSimGame 17 (1 : ZMod 17) 0 0 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hinj := injective_smul_one_zmod 17
  constructor
  · exact ⟨le_rfl, isQueryBounded_unsaltedCoOtDistinguisher (mLen := 0) (1 : ZMod 17) 0 0 le_rfl,
      advantage_unsaltedCoOtDistinguisher_eq_half (mLen := 0) (1 : ZMod 17) hinj 0 0 le_rfl⟩
  · intro State A hA
    have h := airom_saltedCoOtRealSim_le_of_cdh_le (P := 600) (slack := 6) (eps_cdh := 1)
      (1 : ZMod 17) hinj 0 0 A hA (by norm_num) (by norm_num) fun O σ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have hsq1 : sqZeroCount 17 (1 : ZMod 17) = 1 :=
      sqZeroCount_eq_one_of_prime (1 : ZMod 17) hinj
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hsq1, hSalt, h2pow] at h
    have hmul : 2 * Real.log 2 * ((17 : ℝ) + 6) * ((2 * 0 + 2 : ℕ) : ℝ) / (600 : ℝ) ≤
        92 / 600 := by
      push_cast
      linarith
    linarith

end ConcreteWitnesses

/-! ### Closed `T = 1` Genuine 1-Query Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private theorem succProbability_sqDH_zero_eq_inv_prime {Salt : Type} {p mLen P : ℕ}
    [Fact p.Prime] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (O : BitFixingOracle (SaltedCoOtDomain Salt (ZMod p)) (BitString mLen) P)
    (E : Salt × ZMod p →
      ProbOracleComp (fun _ : SaltedCoOtDomain Salt (ZMod p) => BitString mLen) (ZMod p))
    (hE : ∀ s A (H : SaltedCoOtDomain Salt (ZMod p) → BitString mLen),
      ProbComp.eval ((E (s, A)).run fun x => pure (H x)) = PMF.pure 0) :
    (Game.succProbability (bfromGame O (saltedCoOtSqDHExperiment p (1 : ZMod p)) E) : ℝ) =
      1 / (p : ℝ) := by
  rw [Game.coe_succProbability, bfromGame, saltedCoOtSqDHExperiment]
  have hrun (H : SaltedCoOtDomain Salt (ZMod p) → BitString mLen) :
      ProbComp.eval (((ProbOracleComp.sample ($ᵗ Salt) >>= fun s =>
        ProbOracleComp.sample ($ᵗ ZMod p) >>= fun a =>
          E (s, a • (1 : ZMod p)) >>= fun out =>
            pure (decide (out = (a * a) • (1 : ZMod p)))).run fun x => pure (H x))) true =
      ((p : ℝ≥0∞)⁻¹) := by
    simp only [run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, hE, PMF.pure_bind, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, ZMod.card p]
    have hinner : ∑ a : ZMod p, (p : ℝ≥0∞)⁻¹ *
        (PMF.pure (decide ((0 : ZMod p) = (a * a) • (1 : ZMod p)))) true = (p : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp
      · intro a _ hne
        have hsq : (a * a) • (1 : ZMod p) ≠ 0 := by
          intro hz
          have hmul : a * a = 0 := by simpa [smul_eq_mul] using hz
          have hdvd : p ∣ a.val * a.val := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, hmul]
          have hp : p ∣ a.val := ((Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hdvd).elim id id
          exact hne ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt hp a.val_lt))
        have hne0 : (0 : ZMod p) ≠ (a * a) • (1 : ZMod p) := hsq.symm
        rw [decide_eq_false hne0]
        simp
      · intro h
        exact absurd (Finset.mem_univ 0) h
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hSne0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hStop : (Fintype.card Salt : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.mul_inv_cancel hSne0 hStop, one_mul]
  simp only [evalAgainstOracle, PMF.bind_apply, hrun]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

private theorem eval_bothKeys_probe_eq_pure_zero {Salt : Type} {p mLen : ℕ}
    (s : Salt) (A : ZMod p) (H : SaltedCoOtDomain Salt (ZMod p) → BitString mLen) :
    let B : SaltedCoOtBothKeysOnline Salt (ZMod p) mLen :=
      fun (s, A) => ProbOracleComp.query (s, ⟨A, 0, 0⟩) >>= fun _ => pure ⟨0, 0, 0⟩
    ProbComp.eval ((coOtBothKeysToSqDH 1 B (s, A)).run fun x => pure (H x)) = PMF.pure 0 := by
  intro B
  simp only [coOtBothKeysToSqDH, B, simulateState_bind, simulateState_query, simulateState_pure,
    StateT.run_bind, StateT.run_pure, coOtTrace]
  simp only [StateT.run, OracleComp.traceHandler_apply, map_eq_pure_bind, run_bind, run_query,
    run_sample, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    List.singleton_append, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD]
  refine (congrArg (PMF.bind _) (funext fun i =>
    (congrArg (PMF.bind _) (funext fun j => ?_)).trans (PMF.bind_const _ _))).trans
      (PMF.bind_const _ _)
  fin_cases i
  fin_cases j
  simp

private theorem eval_sim_probe_eq_pure_zero {Salt : Type} {p mLen : ℕ} [DecidableEq Salt]
    (m0 m1 : BitString mLen) (B : SaltedCoOtOnline Salt (ZMod p) Unit mLen)
    (h1 : ∀ s gA, B (Sum.inl (s, gA)) =
      ProbOracleComp.query (s, ⟨gA, 0, 0⟩) >>= fun _ => pure (Sum.inl ⟨0, ()⟩))
    (h2 : ∀ in2, B (Sum.inr in2) = pure (Sum.inr false))
    (s : Salt) (A : ZMod p) (H : SaltedCoOtDomain Salt (ZMod p) → BitString mLen) :
    ProbComp.eval ((coOtSimToSqDH 1 m0 m1 B (s, A)).run fun x => pure (H x)) = PMF.pure 0 := by
  simp only [coOtSimToSqDH, h1, simulateState_bind, simulateState_query, simulateState_pure,
    StateT.run_bind, StateT.run_pure, coOtKeyLog]
  simp only [StateT.run, OracleComp.traceHandler_apply, map_eq_pure_bind, run_bind, run_query,
    run_sample, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
    List.singleton_append]
  refine (congrArg (PMF.bind _) (funext fun mode =>
    (congrArg (PMF.bind _) (funext fun i =>
      (congrArg (PMF.bind _) (funext fun j => ?_)).trans (PMF.bind_const _ _))).trans
        (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
  fin_cases i
  fin_cases j
  fin_cases mode <;>
    simp [coOtSimExtractMode, h2, coOtDomDhElem, coOtOptDhElem, simulateState_pure,
      run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_const]

/-- Positive winning witness confirming `saltedCoOtBothKeysSqDHGame` is satisfiable. -/
private example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedCoOtDomain Unit (ZMod 3)) (BitString 1) 0 :=
      ⟨∅, Nat.zero_le 0, fun _ => 0⟩
    let B : SaltedCoOtBothKeysOnline Unit (ZMod 3) 1 :=
      fun (s, A) => ProbOracleComp.query (s, ⟨A, 0, 0⟩) >>= fun _ => pure ⟨0, 0, 0⟩
    0 < (Game.succProbability (saltedCoOtBothKeysSqDHGame 3 (1 : ZMod 3) 1 O B) : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro O B
  rw [saltedCoOtBothKeysSqDHGame,
    succProbability_sqDH_zero_eq_inv_prime O (coOtBothKeysToSqDH 1 B)
      eval_bothKeys_probe_eq_pure_zero]
  norm_num

/-- Positive winning witness confirming `saltedCoOtSimSqDHGame` is satisfiable. -/
private example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedCoOtDomain Unit (ZMod 3)) (BitString 1) 0 :=
      ⟨∅, Nat.zero_le 0, fun _ => 0⟩
    let B : SaltedCoOtOnline Unit (ZMod 3) Unit 1 := fun c =>
      match c with
      | Sum.inl (s, gA) =>
        ProbOracleComp.query (s, ⟨gA, 0, 0⟩) >>= fun _ => pure (Sum.inl ⟨0, ()⟩)
      | Sum.inr _ => pure (Sum.inr false)
    0 < (Game.succProbability (saltedCoOtSimSqDHGame 3 (1 : ZMod 3) 1 0 0 O B) : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro O B
  rw [saltedCoOtSimSqDHGame,
    succProbability_sqDH_zero_eq_inv_prime O (coOtSimToSqDH 1 0 0 B)
      (eval_sim_probe_eq_pure_zero 0 0 B (fun _ _ => rfl) (fun _ => rfl))]
  norm_num

/-- Closed `T = 1` concrete `BF-ROM` both-key witness on `ZMod 257` (`P = 4`, `mLen = 16`,
`Salt = BitString 8`, genuine 1-query probe, proving `< 1 / 16`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedCoOtDomain (BitString 8) (ZMod 257)) (BitString 16) 4 :=
      ⟨∅, Nat.zero_le 4, fun _ => 0⟩
    let B : SaltedCoOtBothKeysOnline (BitString 8) (ZMod 257) 16 :=
      fun (s, A) => ProbOracleComp.query (s, ⟨A, 0, 0⟩) >>= fun _ => pure ⟨0, 0, 0⟩
    (Game.succProbability (bfromGame O (saltedCoOtBothKeysExp 257 (1 : ZMod 257)) B) : ℝ) <
      1 / 16 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O B
  have hB : ∀ c, (B c).IsQueryBounded 1 := fun (s, A) =>
    OracleComp.IsCostBounded.mono
      (OracleComp.IsCostBounded.bind
        (IsQueryBounded.query (spec := fun _ : SaltedCoOtDomain (BitString 8) (ZMod 257) =>
          BitString 16) (s, ⟨A, 0, 0⟩)) (m := 0) fun _ => .pure _ 0) (by omega)
  have h := bfrom_saltedCoOtBothKeys_le (1 : ZMod 257) (injective_smul_one_zmod 257) O B hB
  have hsq := succProbability_sqDH_zero_eq_inv_prime O (coOtBothKeysToSqDH 1 B)
    eval_bothKeys_probe_eq_pure_zero
  rw [saltedCoOtBothKeysSqDHGame, hsq] at h
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hSalt] at h
  refine lt_of_le_of_lt h ?_
  push_cast
  norm_num

/-- Closed `T = 1` concrete `AI-ROM` both-key witness on `ZMod 257` (`S = 4`, `P = 24`,
`slack = 4`, `mLen = 16`, `Salt = BitString 12`, genuine 1-query probe, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : SaltedCoOtBothKeysAdversary (BitString 12) (ZMod 257) 16 4 :=
      { preprocess := fun _ _ => false
        online := fun _ (s, gA) =>
          ProbOracleComp.query (s, ⟨gA, 0, 0⟩) >>= fun _ => pure ⟨0, 0, 0⟩ }
    (Game.succProbability (saltedCoOtBothKeysGame 257 (1 : ZMod 257) A) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ (s, gA) =>
    OracleComp.IsCostBounded.mono
      (OracleComp.IsCostBounded.bind
        (IsQueryBounded.query (spec := fun _ : SaltedCoOtDomain (BitString 12) (ZMod 257) =>
          BitString 16) (s, ⟨gA, 0, 0⟩)) (m := 0) fun _ => .pure _ 0) (by omega)
  have h := airom_saltedCoOtBothKeys_le_two_of_cdh_le (P := 24) (slack := 4) (eps_cdh := 1 / 257)
    (1 : ZMod 257) (injective_smul_one_zmod 257) A hA (by norm_num) (by norm_num) fun O _ =>
      (succProbability_sqDH_zero_eq_inv_prime O (coOtBothKeysToSqDH 1 (A.online _))
        eval_bothKeys_probe_eq_pure_zero).le
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  refine lt_of_le_of_lt h ?_
  push_cast
  norm_num

/-- Closed `T = 1` concrete `AI-ROM` real-vs-simulator witness on `ZMod 257` (`S = 2`, `P = 480`,
`slack = 4`, `mLen = 16`, `Salt = BitString 16`, genuine 1-query probe, proving `< 1 / 4`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : SaltedCoOtAdversary (BitString 16) (ZMod 257) Unit 16 2 :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          match c with
          | Sum.inl (s, gA) =>
            ProbOracleComp.query (s, ⟨gA, 0, 0⟩) >>= fun _ => pure (Sum.inl ⟨0, ()⟩)
          | Sum.inr _ => pure (Sum.inr false) }
    (Game.advantage (saltedCoOtRealGame 257 (1 : ZMod 257) 0 0 A)
      (saltedCoOtSimGame 257 (1 : ZMod 257) 0 0 A) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    cases c with
    | inl p =>
      rcases p with ⟨s, gA⟩
      exact OracleComp.IsCostBounded.mono
        (OracleComp.IsCostBounded.bind
          (IsQueryBounded.query (spec := fun _ : SaltedCoOtDomain (BitString 16) (ZMod 257) =>
            BitString 16) (s, ⟨gA, 0, 0⟩)) (m := 0) fun _ => .pure _ 0) (by omega)
    | inr _ => exact .pure _ 1
  have h := airom_saltedCoOtRealSim_le_of_cdh_le (P := 480) (slack := 4) (eps_cdh := 1 / 257)
    (1 : ZMod 257) (injective_smul_one_zmod 257) 0 0 A hA (by norm_num) (by norm_num) fun O _ =>
      (succProbability_sqDH_zero_eq_inv_prime O (coOtSimToSqDH 1 0 0 (A.online _))
        (eval_sim_probe_eq_pure_zero 0 0 (A.online _) (fun _ _ => rfl) (fun _ => rfl))).le
  have hsq1 : sqZeroCount 257 (1 : ZMod 257) = 1 :=
    sqZeroCount_eq_one_of_prime (1 : ZMod 257) (injective_smul_one_zmod 257)
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hsq1, hSalt, h2pow] at h
  refine lt_of_le_of_lt h ?_
  push_cast
  linarith

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for
`negligible_airom_saltedCoOtRealSim_of_cdh_le` on a prime-order family `ZMod (p n)` with
`2 ^ n <= p n`, `Salt n = BitString n`, `S n = n`, `T n = 1` (genuine 1-query probe). -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
    let A (n : ℕ) : SaltedCoOtAdversary (BitString n) (ZMod (p n)) Unit n n :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          match c with
          | Sum.inl (s, gA) =>
            ProbOracleComp.query (s, ⟨gA, 0, 0⟩) >>= fun _ => pure (Sum.inl ⟨0, ()⟩)
          | Sum.inr _ => pure (Sum.inr false) }
    Negligible fun n =>
      Game.advantage (saltedCoOtRealGame (p n) (1 : ZMod (p n)) 0 0 (A n))
        (saltedCoOtSimGame (p n) (1 : ZMod (p n)) 0 0 (A n)) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).1
  have hSaltS : Negligible fun n =>
      (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (p n : ℝ≥0)) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      have hp1 : 1 ≤ p n := Nat.Prime.one_le (Fact.out : Nat.Prime (p n))
      have hcard : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
      rw [hcard]
      push_cast
      exact div_le_div_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ (n : ℝ≥0)) (by positivity)
        (le_mul_of_one_le_right (zero_le : (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n) (by exact_mod_cast hp1))
    negligible using hle
  have hCdh : ∀ _d : ℕ, Negligible fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  have hinvq : Negligible fun n : ℕ => (1 : ℝ≥0) / (p n : ℝ≥0) :=
    negligible_of_eventually_le (hCdh 0) (.of_forall fun n =>
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hpGe n))
  refine negligible_airom_saltedCoOtRealSim_of_cdh_le
    (eps_cdh := fun _ n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) (PolynomiallyBounded.const 1) hSaltS
    hinvq hCdh (fun _ => (1 : ZMod _)) (fun n => injective_smul_one_zmod (p n))
    (fun _ => 0) (fun _ => 0) A
    (fun n => AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      cases c with
      | inl qx =>
        rcases qx with ⟨s, gA⟩
        exact OracleComp.IsCostBounded.mono
          (OracleComp.IsCostBounded.bind
            (IsQueryBounded.query (spec := fun _ : SaltedCoOtDomain (BitString n) (ZMod (p n)) =>
              BitString n) (s, ⟨gA, 0, 0⟩)) (m := 0) fun _ => .pure _ 0) (by omega)
      | inr _ => exact .pure _ 1)
    fun _ => .of_forall fun n O σ => by
      have hsq := succProbability_sqDH_zero_eq_inv_prime O
        (coOtSimToSqDH 1 0 0 ((A n).online σ))
        (eval_sim_probe_eq_pure_zero 0 0 ((A n).online σ) (fun _ _ => rfl) (fun _ => rfl))
      rw [saltedCoOtSimSqDHGame, hsq]
      push_cast
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hpGe n)

end NonVacuityWitnesses

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
