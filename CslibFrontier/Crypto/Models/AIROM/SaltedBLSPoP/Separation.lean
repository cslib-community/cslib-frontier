/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.ZeroQuery
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
public import Mathlib.Algebra.Field.ZMod

/-!
# Rogue-Key Attack, Unsalted Preprocessing Breaks, and Separation Witnesses

1. **Rogue-key attack without PoP (`naiveBLSMultiSigGame`):** Even with per-key salting, omitting
   cosigner PoP verification allows a zero-RO-query, zero-signing-query adversary to pick rogue
   key `-pk` (with `signers = [pk, -pk]`, `sig.elem = 0`) and win `naiveBLSMultiSigGame` with exact
   probability `1` whenever `(2 : F) != 0` and `g1 != 0`.
2. **Unsalted preprocessing breaks with PoP (`Salt = Unit`):** Without salt, storing the single
   element `H((), Sum.inl m0)` in `S` advice bits (whenever `|G0| <= 2 ^ S`) lets an
   unbounded `noncomputable` online stage using `Function.invFun` discrete-log recovery
   (`recoverDlog`, no computational bound) forge on `[pk]` with exact probability `1` using zero
   online RO queries and zero signing queries in both `saltedBLSPoPGame` and `saltedBLSPoPKoaGame`.
   Consequently, `salted_vs_unsalted_bls_pop_separation` is a purely information-theoretic
   `AI-ROM` separation.
3. **Concrete `ZMod 17` separation witnesses:**
   * `salted_vs_unsalted_bls_pop_separation`: `= 1` unsalted (`Salt = Unit`) vs `< 1 / 4` salted
     (`Salt = BitString 12`) for every `(5, 0)`-`AI-ROM` adversary (`q = 1, k = 1`).
   * `pop_vs_naive_bls_multisig_separation`: `= 1` naive without PoP (even with
     `Salt = BitString 12`) vs `< 1 / 4` with PoP (`S = 5, q = 1, k = 1, T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Rogue-Key Attack Without PoP (Even With Salting) -/

/-- Zero-RO-query rogue-key adversary against naive (no-PoP) BLS multi-signatures: outputs
`signers = [pk, -pk]` and `sig = (salt, 0)`. Succeeds with exact probability `1` even with salt
whenever `2 != 0` in `F` and `g1 != 0`. -/
public def rogueKeyAdversary {M G₁ Salt G₀ State : Type}
    [Neg G₁] [Zero G₀] (m0 : M) (S : ℕ) :
    SaltedBLSPoPAdversary M G₁ Salt G₀ State S where
  preprocess _ _ := false
  online _ c := pure (.forge m0 [c.pk, -c.pk] ⟨c.salt, 0⟩ (fun _ => 0))

/-- `rogueKeyAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_rogueKeyAdversary {M G₁ Salt G₀ State : Type}
    [Neg G₁] [Zero G₀] (m0 : M) (S : ℕ) :
    (rogueKeyAdversary (G₁ := G₁) (Salt := Salt) (G₀ := G₀) (State := State) m0 S).IsQueryBounded
      0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Exact Probability-1 Rogue-Key Break Without PoP.** Even with an arbitrary salt space `Salt`,
`rogueKeyAdversary` wins `naiveBLSMultiSigGame` with exact probability `1` for any `k >= 1`,
`(2 : F) != 0`, and `g1 != 0`. -/
public theorem succProbability_rogueKeyAdversary_eq_one
    {F G₀ G₁ Gₜ Salt M State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M]
    (h2 : (2 : F) ≠ 0) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) {g₁ : G₁}
    (hg₁_inj : Function.Injective fun c : F => c • g₁)
    {k : ℕ} (hk : 1 ≤ k) (q : ℕ) (m0 : M) (S : ℕ) :
    Game.succProbability (naiveBLSMultiSigGame (Salt := Salt) (State := State) pair g₁ k q
      (rogueKeyAdversary m0 S)) = 1 := by
  have hgame : naiveBLSMultiSigGame (Salt := Salt) (State := State) pair g₁ k q
      (rogueKeyAdversary m0 S) = PMF.pure true := by
    unfold naiveBLSMultiSigGame airomGame naiveBLSMultiSigExp rogueKeyAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_query, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    rw [blsMultiSigLoop.eq_def]
    have hne : (sk : F) • g₁ ≠ -((sk : F) • g₁) := fun heq => by
      have hsum : ((2 : F) * (sk : F)) • g₁ = 0 := by
        rw [two_mul, add_smul, add_eq_zero_iff_eq_neg.mpr heq]
      have hz : (2 : F) * (sk : F) = 0 := hg₁_inj (by simpa using hsum)
      exact mul_ne_zero h2 sk.ne_zero hz
    simp [run_query, pure_bind, ProbComp.eval_pure, hne,
      show 1 + 1 ≤ k + 1 by omega]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Unsalted (`Salt = Unit`) Preprocessing Forgeries With PoP -/

private noncomputable def recoverDlog (F : Type) {G₁ : Type} [Zero F] [SMul F G₁] (g₁ pk : G₁) :
    F :=
  @Function.invFun F G₁ ⟨0⟩ (fun c : F => c • g₁) pk

private theorem recoverDlog_smul {F G₁ : Type} [Zero F] [SMul F G₁] (g₁ : G₁) (sk : F) :
    recoverDlog F g₁ (sk • g₁) • g₁ = sk • g₁ :=
  @Function.invFun_eq F G₁ ⟨0⟩ (fun c : F => c • g₁) (sk • g₁) ⟨sk, rfl⟩

/-- Zero-RO-query adaptive `EUF-CMA` preprocessing adversary against unsalted (`Salt = Unit`)
PoP-BLS multi-signatures: stores `H((), Sum.inl m0)` in `S` advice bits whenever `|G0| <= 2 ^ S`.
This adversary is `noncomputable` and uses unbounded `Function.invFun` discrete-log recovery
(`recoverDlog`), yielding a purely information-theoretic `AI-ROM` break. -/
public noncomputable def unsaltedBLSPoPForgeAdversary {F G₀ G₁ M State : Type}
    [Zero F] [Zero G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    SaltedBLSPoPAdversary M G₁ Unit G₀ State S where
  preprocess H := BitString.fintypeEncodingOfCardLe G₀ hS (H ((), Sum.inl m0))
  online σ c :=
    open scoped Classical in
    let h0 : G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS) σ
    pure (.forge m0 [c.pk] ⟨(), recoverDlog F g₁ c.pk • h0⟩ (fun _ => 0))

/-- Zero-RO-query key-only (`EUF-KOA`) preprocessing adversary against unsalted (`Salt = Unit`)
PoP-BLS multi-signatures. This adversary is `noncomputable` and uses unbounded `Function.invFun`
discrete-log recovery (`recoverDlog`), yielding a purely information-theoretic `AI-ROM` break. -/
public noncomputable def unsaltedBLSPoPKoaForgeAdversary {F G₀ G₁ M : Type}
    [Zero F] [Zero G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    SaltedBLSPoPKoaAdversary M G₁ Unit G₀ S where
  preprocess H := BitString.fintypeEncodingOfCardLe G₀ hS (H ((), Sum.inl m0))
  online σ c :=
    open scoped Classical in
    let h0 : G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS) σ
    pure (m0, [c.pk], ⟨(), recoverDlog F g₁ c.pk • h0⟩, fun _ => 0)

/-- `unsaltedBLSPoPForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedBLSPoPForgeAdversary {F G₀ G₁ M State : Type}
    [Zero F] [Zero G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (unsaltedBLSPoPForgeAdversary (F := F) (State := State) g₁ m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedBLSPoPKoaForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedBLSPoPKoaForgeAdversary {F G₀ G₁ M : Type}
    [Zero F] [Zero G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (unsaltedBLSPoPKoaForgeAdversary (F := F) g₁ m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted PoP-BLS `EUF-CMA` Forgery Break.** Without salt (`Salt = Unit`), whenever
`|G0| <= 2 ^ S`, `unsaltedBLSPoPForgeAdversary` forges with exact probability `1`. -/
public theorem succProbability_unsaltedBLSPoPForgeAdversary_eq_one
    {F G₀ G₁ Gₜ M State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k q : ℕ) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    Game.succProbability (saltedBLSPoPGame (Salt := Unit) pair g₁ k q
      (unsaltedBLSPoPForgeAdversary (F := F) (State := State) g₁ m0 hS)) = 1 := by
  have hgame : saltedBLSPoPGame (Salt := Unit) pair g₁ k q
      (unsaltedBLSPoPForgeAdversary (F := F) (State := State) g₁ m0 hS) = PMF.pure true := by
    unfold saltedBLSPoPGame airomGame saltedBLSPoPExp unsaltedBLSPoPForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_query, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    rw [blsMultiSigLoop.eq_def]
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS)
        (BitString.fintypeEncodingOfCardLe G₀ hS (H ((), Sum.inl m0))) = H ((), Sum.inl m0) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe G₀ hS).injective _
    have hpair : recoverDlog F g₁ ((sk : F) • g₁) • pair (H ((), Sum.inl m0)) g₁ =
        (sk : F) • pair (H ((), Sum.inl m0)) g₁ := by
      rw [← map_smul, recoverDlog_smul, map_smul]
    simp [run_bind, run_query, hinv, checkPoPs, hpair]
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted PoP-BLS `EUF-KOA` Forgery Break.** Without salt (`Salt = Unit`), whenever
`|G0| <= 2 ^ S`, `unsaltedBLSPoPKoaForgeAdversary` forges with exact probability `1`. -/
public theorem succProbability_unsaltedBLSPoPKoaForgeAdversary_eq_one
    {F G₀ G₁ Gₜ M : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    Game.succProbability (saltedBLSPoPKoaGame (Salt := Unit) pair g₁ k
      (unsaltedBLSPoPKoaForgeAdversary (F := F) g₁ m0 hS)) = 1 := by
  let B' : SaltedBLSPoPAdversary M G₁ Unit G₀ Unit S :=
    unsaltedBLSPoPForgeAdversary (F := F) (State := Unit) g₁ m0 hS
  have h := succProbability_unsaltedBLSPoPForgeAdversary_eq_one (State := Unit) pair g₁ k 0 m0 hS
  change Game.succProbability (saltedBLSPoPGame (Salt := Unit) pair g₁ k 0 B') = 1 at h
  have heq : saltedBLSPoPKoaGame (Salt := Unit) pair g₁ k
      (unsaltedBLSPoPKoaForgeAdversary (F := F) g₁ m0 hS) =
      saltedBLSPoPGame (Salt := Unit) pair g₁ k 0 B' := by
    simp [airomGame, saltedBLSPoPKoaGame, saltedBLSPoPKoaExp, saltedBLSPoPGame,
      unsaltedBLSPoPKoaForgeAdversary, B', unsaltedBLSPoPForgeAdversary]
  rw [heq]
  exact h

/-! ### Concrete `ZMod 17` Separation Witnesses -/

/-- Field multiplication viewed as a bilinear pairing `K ->_l[K] K ->_l[K] K` under the in-scope
`Field K` instance. -/
@[expose] public def fieldMulPairing (K : Type) [Field K] : K →ₗ[K] K →ₗ[K] K :=
  LinearMap.mk₂ K (· * ·) add_mul (fun c x y => by simp [smul_eq_mul, mul_assoc])
    mul_add (fun c x y => by simp only [smul_eq_mul]; ring)

private theorem zmod17_salted_bound {State : Type}
    (A : SaltedBLSPoPAdversary (BitString 8) (ZMod 17) (BitString 12) (ZMod 17) State 5)
    (hA : A.IsQueryBounded 0) :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    (Game.succProbability (saltedBLSPoPGame (fieldMulPairing (ZMod 17))
      (1 : ZMod 17) 1 1 A) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hbij : Function.Bijective fun c : ZMod 17 => c • (1 : ZMod 17) := by simp [smul_eq_mul]
  have hinj : Function.Injective fun σ : ZMod 17 => fieldMulPairing (ZMod 17) σ 1 :=
    fun x y h => by simpa [fieldMulPairing] using h
  have h := airom_to_bfrom_search_of_le
    (saltedBLSPoPExp (fieldMulPairing (ZMod 17)) (1 : ZMod 17) 1 1)
    (fun _ hB => isQueryBounded_saltedBLSPoPExp (fieldMulPairing (ZMod 17)) (1 : ZMod 17) hB)
    A hA (P := 36) (by norm_num) (slack := 4) (by norm_num) fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedBLSPoP_zero_le (k := 1) (q := 1) hbij hinj O (hA.online_bounded σ)
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hexp : Real.exp (Real.log 2 * (((5 : ℕ) : ℝ) + 4) * (((1 + 1) * (0 + 1) + 1 + 1 : ℕ) : ℝ) /
      ((36 : ℕ) : ℝ)) = 2 := by
    have harg : Real.log 2 * (((5 : ℕ) : ℝ) + 4) * (((1 + 1) * (0 + 1) + 1 + 1 : ℕ) : ℝ) /
        ((36 : ℕ) : ℝ) = Real.log 2 := by
      push_cast
      ring
    rw [harg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, ZMod.card 17, hexp, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

/-- **Salted vs. Unsalted PoP-BLS Separation Witness.** On `ZMod 17` (`M = BitString 8`, `S = 5`,
`q = 1`, `k = 1`, `T = 0`): unsalted (`Salt = Unit`) PoP-BLS is forged with exact probability `1`
by the unbounded `noncomputable` `unsaltedBLSPoPForgeAdversary` (using `Function.invFun`
discrete-log recovery without signing queries), whereas every `(5, 0)`-`AI-ROM` adversary against
salted PoP-BLS (`Salt = BitString 12`) has forgery probability strictly below `1 / 4`. This is a
purely information-theoretic `AI-ROM` separation. -/
public theorem salted_vs_unsalted_bls_pop_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    (∃ (hS : Fintype.card (ZMod 17) ≤ 2 ^ 5),
      (unsaltedBLSPoPForgeAdversary (F := ZMod 17) (M := BitString 8) (State := Unit)
        (1 : ZMod 17) (fun _ => false) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedBLSPoPGame (Salt := Unit) (fieldMulPairing (ZMod 17))
        (1 : ZMod 17) 1 1
        (unsaltedBLSPoPForgeAdversary (F := ZMod 17) (M := BitString 8) (State := Unit)
          (1 : ZMod 17) (fun _ => false) hS)) = 1) ∧
    (∀ {State : Type}
      (A : SaltedBLSPoPAdversary (BitString 8) (ZMod 17) (BitString 12) (ZMod 17) State 5),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedBLSPoPGame (fieldMulPairing (ZMod 17))
        (1 : ZMod 17) 1 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  constructor
  · have hS : Fintype.card (ZMod 17) ≤ 2 ^ 5 := by
      rw [ZMod.card 17]
      norm_num
    exact ⟨hS, isQueryBounded_unsaltedBLSPoPForgeAdversary (F := ZMod 17) (1 : ZMod 17)
        (fun _ : Fin 8 => false) hS,
      succProbability_unsaltedBLSPoPForgeAdversary_eq_one (fieldMulPairing (ZMod 17))
        (1 : ZMod 17) 1 1 (fun _ : Fin 8 => false) hS⟩
  · exact fun A hA => zmod17_salted_bound A hA

/-- **PoP vs. Naive (No-PoP) BLS Multi-Signature Separation Witness.** Even with
`Salt = BitString 12` on `ZMod 17` (`M = BitString 8`, `S = 5`, `q = 1`, `k = 1`, `T = 0`),
`rogueKeyAdversary` wins `naiveBLSMultiSigGame` with exact probability `1`, whereas every
`(5, 0)`-`AI-ROM` adversary wins `saltedBLSPoPGame` with probability strictly below `1 / 4`. -/
public theorem pop_vs_naive_bls_multisig_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    ((rogueKeyAdversary (G₁ := ZMod 17) (Salt := BitString 12) (G₀ := ZMod 17) (State := Unit)
        (fun _ : Fin 8 => false) 5).IsQueryBounded 0 ∧
      Game.succProbability (naiveBLSMultiSigGame (fieldMulPairing (ZMod 17)) (1 : ZMod 17) 1 1
        (rogueKeyAdversary (G₁ := ZMod 17) (Salt := BitString 12) (G₀ := ZMod 17) (State := Unit)
          (fun _ : Fin 8 => false) 5)) = 1) ∧
    (∀ {State : Type}
      (A : SaltedBLSPoPAdversary (BitString 8) (ZMod 17) (BitString 12) (ZMod 17) State 5),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedBLSPoPGame (fieldMulPairing (ZMod 17))
        (1 : ZMod 17) 1 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h2 : (2 : ZMod 17) ≠ 0 := by
    intro h
    have hv : (2 : ZMod 17).val = 2 := by
      rw [show (2 : ZMod 17) = ((2 : ℕ) : ZMod 17) by norm_num,
        ZMod.val_natCast_of_lt (by norm_num : 2 < 17)]
    rw [h, ZMod.val_zero] at hv
    norm_num at hv
  have hinj : Function.Injective fun c : ZMod 17 => c • (1 : ZMod 17) :=
    fun x y h => by simpa using h
  exact ⟨⟨isQueryBounded_rogueKeyAdversary _ 5,
      succProbability_rogueKeyAdversary_eq_one h2 (fieldMulPairing (ZMod 17)) hinj le_rfl 1
        (fun _ : Fin 8 => false) 5⟩,
    fun A hA => zmod17_salted_bound A hA⟩

end Cslib.Crypto.AIROM.SaltedBLSPoP
