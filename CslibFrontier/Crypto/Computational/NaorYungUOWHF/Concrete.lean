/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.NaorYungUOWHF
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security of Naor–Yung universal one-way hash functions

Provides resource-indexed (`Game.SuccWithin`) transfers and quantitative sharpness refutations
over `CslibFrontier.Crypto.Computational.NaorYungUOWHF`:

1. **Concrete security transfers (`..._of_reduction`)**:
   * `Cslib.Crypto.succWithin_targetCollisionGame_naorYungStep_of_reduction`: zero-loss transfer
     from `inversionGame f` at challenge length `n + 2` to `naorYungStep f` at parameter `n`.
   * `Cslib.Crypto.succWithin_targetCollisionGame_naorYungCompression_of_reduction`:
     `dyadicSize (n + 1)`-loss transfer from `naorYungStep f` to `naorYungCompressionEval f`.
   * `Cslib.Crypto.naorYungHashInverter`, `Cslib.Crypto.isPPT_naorYungHashInverter`, and
     `Cslib.Crypto.succWithin_targetCollisionGame_naorYungHash_of_reduction`: end-to-end concrete
     `Game.SuccWithin` bound from `inversionGame f` at length `n + 2` to `(naorYungHash hf).eval`
     with combined loss `dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (n + 1)` inside the
     `< 2 ^ n` tree-capacity regime.
   * Each transfer helper takes an explicit reduction-admission premise mapping target adversaries
     into the source resource class rather than proving concrete machine runtime bounds; strict PPT
     admissibility is established via `isPPT_naorYungStepInverter`,
     `isPPT_naorYungCascadeAdversary`, and `isPPT_naorYungHashInverter`.
2. **Quantitative necessity of both `OneWayPermutation` hypotheses**:
   * `Cslib.Crypto.naorYungStepInvertBreak`: whenever `f` has an efficient right inverse `inv` on
     `(n + 2)`-bit strings, `naorYungStepInvertBreak f inv` wins `targetCollisionGame` against
     `naorYungStep f` with probability at least `1 - 1 / 2 ^ (n + 2)` (succeeding on every nonzero
     shift `δ ≠ 0^{n+2}`), refuting `Game.SuccWithin` against arbitrary `Within`
     (`not_succWithin_targetCollisionGame_naorYungStep_of_invertible`).
   * `Cslib.Crypto.naorYungStepHeadFlipFinder`: whenever `f` collides on `0^{n+2}` and
     `flipHeadBit (0^{n+2})` (such as `ignoreHeadBit g` for any one-way permutation `g`),
     `naorYungStepHeadFlipFinder` wins `targetCollisionGame` against `naorYungStep f` with
     probability `1` (`not_succWithin_targetCollisionGame_naorYungStep_of_headCollision`).

## References

* [M. Naor, M. Yung, *Universal One-Way Hash Functions and their Cryptographic
  Applications*][NaorYung1989], Section 3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 6.4.3.2.
-/

public section

namespace Cslib.Crypto

open ProbComp Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete `Game.SuccWithin` transfers (`..._of_reduction`) -/

/-- **Concrete single-step Naor–Yung transfer helper**: for any length-preserving bijection `f`,
transfers any `Game.SuccWithin` bound `(InvWithin, ε)` on `inversionGame f` to `naorYungStep f`
with loss `1`, error `0`, and challenge length shifted to `n + 2`, along any explicit resource map
embedding `naorYungStepInverter f A` into `InvWithin (n + 2)`. -/
theorem succWithin_targetCollisionGame_naorYungStep_of_reduction
    {f : List Bool → List Bool} (hf_len : ∀ w, (f w).length = w.length)
    (hf_bij : Function.Bijective f)
    {InvResource TargetResource : Type*}
    {InvWithin : ℕ → InvResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → InvResource → ℝ≥0}
    (hInv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame f I m)) InvWithin ε)
    (mapRes : ℕ → TargetResource → InvResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      InvWithin (n + 2) (mapRes n r) (naorYungStepInverter f A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) A n))
      TargetWithin (fun n r => ε (n + 2) (mapRes n r)) := by
  intro n r A hw
  refine (succProbability_targetCollisionGame_naorYungStep_le hf_len hf_bij A n).trans ?_
  exact hInv (n + 2) (mapRes n r) (naorYungStepInverter f A) (hwithin n r A hw)

/-- **Concrete Naor–Yung compression transfer helper**: transfers any `Game.SuccWithin` bound
`(StepWithin, ε)` on `naorYungStep f` to `naorYungCompressionEval f` with multiplicative loss
`dyadicSize (n + 1)` along any explicit resource map embedding `naorYungCascadeAdversary f A` into
`StepWithin`. -/
theorem succWithin_targetCollisionGame_naorYungCompression_of_reduction
    {f : List Bool → List Bool}
    {StepResource TargetResource : Type*}
    {StepWithin : ℕ → StepResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → StepResource → ℝ≥0}
    (hStep : Game.SuccWithin
      (fun S n => ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) S n))
      StepWithin ε)
    (mapRes : ℕ → TargetResource → StepResource)
    (hwithin : ∀ n r A, TargetWithin n r A →
      StepWithin n (mapRes n r) (naorYungCascadeAdversary f A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * (m + 2)) (naorYungCompressionEval f)
          (fun m x => x.length == 2 * (m + 1)) A n))
      TargetWithin (fun n r => (dyadicSize (n + 1) : ℝ≥0) * ε n (mapRes n r)) := by
  have hred := Game.SuccWithin.of_reduction hStep
    (naorYungCascadeAdversary f) mapRes (fun n _ => (dyadicSize (n + 1) : ℝ≥0)) (fun _ _ => 0)
    hwithin fun n _ A _ => by
      rw [add_zero]
      exact succProbability_targetCollisionGame_naorYungCompressionEval_le A n
  exact hred.mono fun _ _ => by simp only [add_zero, le_rfl]

/-- End-to-end inverter composing `uowhfTreeAdversary`, `naorYungCascadeAdversary`, and
`naorYungStepInverter` for `(naorYungHash hf).eval` at block cap `maxBlocks`. -/
@[expose]
noncomputable def naorYungHashInverter
    (f : List Bool → List Bool) (maxBlocks : ℕ → ℕ)
    (adversary : TargetCollisionFinder) : Inverter :=
  naorYungStepInverter f
    (naorYungCascadeAdversary f
      (uowhfTreeAdversary (naorYungCompressionEval f)
        (fun m => (m + 1) * (m + 2)) (fun m => m + 1) maxBlocks adversary))

/-- `naorYungHashInverter` is uniformly strict PPT whenever `f` and `maxBlocks` are computable in
plain polynomial time and `adversary` is strict PPT. -/
theorem isPPT_naorYungHashInverter
    {f : List Bool → List Bool} {maxBlocks : ℕ → ℕ} {adversary : TargetCollisionFinder}
    (hf : ComputableInPolyTime f encBits encBits)
    (hmaxBlocks : ComputableInPolyTime maxBlocks encUnary encUnary)
    (ha : adversary.IsPPT) :
    IsPPT encBits (naorYungHashInverter f maxBlocks adversary) := by
  have hkeyLen : ComputableInPolyTime (fun m => (m + 1) * (m + 2)) encUnary encUnary := by
    polytime
  have hblockLen : ComputableInPolyTime (fun m => m + 1) encUnary encUnary := by
    polytime
  exact isPPT_naorYungStepInverter hf
    (isPPT_naorYungCascadeAdversary hf
      (isPPT_uowhfTreeAdversary (computableInPolyTime_naorYungCompressionEval hf)
        hkeyLen hblockLen hmaxBlocks ha))

/-- **End-to-end concrete Naor–Yung UOWHF transfer helper**: for any length-preserving bijection
`f` computable in plain polynomial time `hf`, transfers any `Game.SuccWithin` bound
`(InvWithin, ε)` on `inversionGame f` directly to `(naorYungHash hf).eval` at parameter `n`
with combined multiplicative loss `dyadicSize ((n + 1) * maxBlocks n) * dyadicSize (n + 1)`
and challenge length `n + 2`, inside the `< 2 ^ n` tree-capacity regime. -/
theorem succWithin_targetCollisionGame_naorYungHash_of_reduction
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    (hf_len : ∀ w, (f w).length = w.length) (hf_bij : Function.Bijective f)
    {maxBlocks : ℕ → ℕ}
    (hmax : ∀ n, 1 ≤ n → 1 ≤ maxBlocks n ∧ maxBlocks n < 2 ^ n)
    {InvResource TargetResource : Type*}
    {InvWithin : ℕ → InvResource → Inverter → Prop}
    {TargetWithin : ℕ → TargetResource → TargetCollisionFinder → Prop}
    {ε : ℕ → InvResource → ℝ≥0}
    (hInv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame f I m)) InvWithin ε)
    (mapRes : ℕ → TargetResource → InvResource)
    (hTarget : ∀ n r A, TargetWithin n r A →
      1 ≤ n ∧
      A.WithinMsgLen (naorYungHash hf).keyLen n (maxBlocks n, 2 ^ n - 1) ∧
      InvWithin (n + 2) (mapRes n r) (naorYungHashInverter f maxBlocks A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (naorYungHash hf).keyLen (naorYungHash hf).eval
          (fun _ _ => true) A n))
      TargetWithin
      (fun n r =>
        (dyadicSize ((n + 1) * maxBlocks n) : ℝ≥0) * (dyadicSize (n + 1) : ℝ≥0) *
          ε (n + 2) (mapRes n r)) := by
  have hStep :
      Game.SuccWithin
        (fun S n => ProbComp.eval
          (targetCollisionGame (fun m => m + 2) (naorYungStep f)
            (fun m w => w.length == m + 2) S n))
        (fun n r S => InvWithin (n + 2) r (naorYungStepInverter f S))
        (fun n r => ε (n + 2) r) :=
    succWithin_targetCollisionGame_naorYungStep_of_reduction hf_len hf_bij hInv
      (fun _ r => r) (fun _ _ _ hw => hw)
  have hComp :
      Game.SuccWithin
        (fun C n => ProbComp.eval
          (targetCollisionGame (fun m => (m + 1) * (m + 2)) (naorYungCompressionEval f)
            (fun m x => x.length == 2 * (m + 1)) C n))
        (fun n r C => InvWithin (n + 2) r (naorYungStepInverter f (naorYungCascadeAdversary f C)))
        (fun n r => (dyadicSize (n + 1) : ℝ≥0) * ε (n + 2) r) :=
    succWithin_targetCollisionGame_naorYungCompression_of_reduction hStep
      (fun _ r => r) (fun _ _ _ hw => hw)
  have hTree :=
    succWithin_targetCollisionGame_uowhfTreeHash_of_reduction
      (h := naorYungCompressionEval f)
      (keyLen := fun m => (m + 1) * (m + 2)) (blockLen := fun m => m + 1)
      (maxBlocks := maxBlocks)
      (fun n k x _ _ => length_naorYungCompressionEval f n k x)
      (fun n hn => ⟨Nat.le_succ n, (hmax n hn).1, (hmax n hn).2⟩)
      hComp mapRes (fun n r A hw => hTarget n r A hw)
  refine hTree.mono fun n r => ?_
  rw [mul_assoc]

/-! ### Quantitative sharpness against non-one-way and non-injective `f` -/

/-- Explicit two-stage target-collision breaker for `naorYungStep f` using a right inverse `inv`:
Stage 1 commits to `0^{n+2}`, and Stage 2 outputs `inv (f (0^{n+2}) ⊕ δ)`. -/
@[expose]
def naorYungStepInvertBreak (f inv : List Bool → List Bool) : TargetCollisionFinder where
  choose n := pure (List.replicate (n + 2) false, [])
  find n _ δ := pure (inv (BitString.listXor (n + 2) [f (List.replicate (n + 2) false), δ]))

/-- `naorYungStepInvertBreak f inv` is uniformly strict PPT whenever `f` and `inv` are computable
in plain polynomial time. -/
theorem isPPT_naorYungStepInvertBreak
    {f inv : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hinv : ComputableInPolyTime inv encBits encBits) :
    (naorYungStepInvertBreak f inv).IsPPT where
  choose := by
    dsimp only [naorYungStepInvertBreak]
    ppt
  find := by
    let E := encProd encUnary (encProd encBits encBits)
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) E encUnary :=
      .fst _ _
    have hδ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) E encBits := by
      polytime
    have hn2 := ComputableInPolyTime.unary_add.comp (hn.prod (.const 2))
    have hz := (ComputableInPolyTime.bitsReplicate false).comp hn2
    have hxor := ComputableInPolyTime.bitsXorWithInput hn2
      (ComputableInPolyTime.cons' (hf.comp hz) (ComputableInPolyTime.cons' hδ (.const [])))
    exact (hinv.comp hxor).isPPTOn

private theorem naorYungStepInvertBreak_wins_nonzero
    {f inv : List Bool → List Bool} {n : ℕ}
    (hf0 : (f (List.replicate (n + 2) false)).length = n + 2)
    (hinv : ∀ y, y.length = n + 2 → f (inv y) = y ∧ (inv y).length = n + 2)
    {δ : List Bool} (hδ_len : δ.length = n + 2)
    (hδ_nz : δ ≠ List.replicate (n + 2) false) :
    isCollision (naorYungStep f n) (fun m w => w.length == m + 2) n δ
      (List.replicate (n + 2) false)
      (inv (BitString.listXor (n + 2) [f (List.replicate (n + 2) false), δ])) = true := by
  let w₀ := List.replicate (n + 2) false
  let y := BitString.listXor (n + 2) [f w₀, δ]
  let w₁ := inv y
  have hy_len : y.length = n + 2 := BitString.length_listXor (n + 2) [f w₀, δ]
  obtain ⟨hfw₁, hw₁_len⟩ := hinv y hy_len
  have hbit : ∃ i < n + 2, δ.getD i false = true := by
    by_contra! hall
    apply hδ_nz
    refine List.ext_getElem (hδ_len.trans List.length_replicate.symm) fun i hi₁ hi₂ => ?_
    have hnot : δ.getD i false = false := Bool.eq_false_iff.mpr (hall i (hδ_len ▸ hi₁))
    simpa only [List.getElem_replicate, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₁, Option.getD_some] using hnot
  have hp_lt : naorYungPivot (n + 2) δ < n + 2 := naorYungPivot_lt (by omega) δ
  have hp_true : δ.getD (naorYungPivot (n + 2) δ) false = true :=
    getD_naorYungPivot_of_exists hbit
  have hy_ne_fw₀ : y ≠ f w₀ := by
    intro heq
    rcases hbit with ⟨i, hi, hi_true⟩
    have hget := congrArg (fun l => l.getD i false) heq
    rw [BitString.getD_listXor_pair (n + 2) (f w₀) δ i hi, hi_true] at hget
    cases h : (f w₀).getD i false <;>
      simp only [h, Bool.false_xor, Bool.true_xor, Bool.not_true] at hget <;>
      exact Bool.noConfusion hget
  have hw_ne : w₀ ≠ w₁ := fun heq => hy_ne_fw₀ (hfw₁.symm.trans (congrArg f heq.symm))
  have hrow₀ : BitString.listRow (n + 2) 0 w₀ = w₀ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList List.length_replicate]
  have hrow₁ : BitString.listRow (n + 2) 0 w₁ = w₁ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList hw₁_len]
  have hrow_fw₀ : BitString.listRow (n + 2) 0 (f w₀) = f w₀ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList hf0]
  have hrow_y : BitString.listRow (n + 2) 0 y = y := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList hy_len]
  have hy_xor : BitString.listXor (n + 2) [y, δ] = f w₀ := by
    rw [BitString.listXor_pair_comm (n + 2) y δ]
    dsimp only [y]
    rw [BitString.listXor_pair_comm (n + 2) (f w₀) δ]
    exact BitString.listXor_pair_self_left_of_length δ hf0
  have hcanon_eq : naorYungCanon (n + 2) δ (f w₀) = naorYungCanon (n + 2) δ y := by
    have hy_bit : y.getD (naorYungPivot (n + 2) δ) false =
        !((f w₀).getD (naorYungPivot (n + 2) δ) false) := by
      rw [BitString.getD_listXor_pair (n + 2) (f w₀) δ _ hp_lt, hp_true, Bool.xor_true]
    unfold naorYungCanon
    dsimp only
    rw [hrow_fw₀, hrow_y, hy_bit]
    cases hb : (f w₀).getD (naorYungPivot (n + 2) δ) false
    · simp [y, hy_xor]
    · simp [y]
  rw [isCollision_eq_true_iff]
  refine ⟨beq_iff_eq.mpr List.length_replicate, beq_iff_eq.mpr hw₁_len, hw_ne, ?_⟩
  change naorYungStep f n δ w₀ = naorYungStep f n δ w₁
  rw [naorYungStep, naorYungStep, hrow₀, hrow₁, hfw₁]
  dsimp only [naorYungShrink]
  rw [hcanon_eq]

/-- **Quantitative failure of `naorYungStep` on invertible `f`**: whenever `f` sends `0^{n+2}` to
an `(n + 2)`-bit word and `inv` right-inverts `f` on `(n + 2)`-bit words,
`naorYungStepInvertBreak f inv` wins `targetCollisionGame` with probability at least
`1 - 1 / 2 ^ (n + 2)`. -/
theorem succProbability_targetCollisionGame_naorYungStep_invertBreak_ge
    {f inv : List Bool → List Bool} {n : ℕ}
    (hf0 : (f (List.replicate (n + 2) false)).length = n + 2)
    (hinv : ∀ y, y.length = n + 2 → f (inv y) = y ∧ (inv y).length = n + 2) :
    1 - (1 : ℝ≥0) / (2 ^ (n + 2) : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval
          (targetCollisionGame (fun m => m + 2) (naorYungStep f)
            (fun m w => w.length == m + 2) (naorYungStepInvertBreak f inv) n)) := by
  let z := List.replicate (n + 2) false
  let pred (δ : List Bool) : Bool :=
    isCollision (naorYungStep f n) (fun m w => w.length == m + 2) n δ z
      (inv (BitString.listXor (n + 2) [f z, δ]))
  have hgame :
      ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) (naorYungStepInvertBreak f inv) n) =
        (BitString.uniformList (n + 2)).map pred := by
    simp only [targetCollisionGame, naorYungStepInvertBreak, ProbComp.eval_bind, ProbComp.eval_pure,
      pure_bind, BitString.eval_sampleList, PMF.map]
    rfl
  have hone :
      ((BitString.uniformList (n + 2)).map pred) true +
        ((BitString.uniformList (n + 2)).map pred) false = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool] using
      ((BitString.uniformList (n + 2)).map pred).tsum_coe
  have hfalse_le :
      ((BitString.uniformList (n + 2)).map pred) false ≤ (1 : ℝ≥0∞) / 2 ^ (n + 2) := by
    rw [PMF.map_apply, tsum_eq_single z]
    · split_ifs
      · exact BitString.uniformList_apply_le (n + 2) z
      · exact zero_le
    · intro δ hδ
      by_cases hlen : δ.length = n + 2
      · have htrue := naorYungStepInvertBreak_wins_nonzero hf0 hinv hlen hδ
        have hpred : pred δ = true := htrue
        simp only [hpred, Bool.false_eq_true, ↓reduceIte]
      · have hz0 : BitString.uniformList (n + 2) δ = 0 := by
          by_contra hne
          exact hlen (BitString.length_of_mem_support_uniformList hne)
        simp only [hz0, ite_self]
  have hfalse_nn :
      (((BitString.uniformList (n + 2)).map pred) false).toNNReal ≤
        (1 : ℝ≥0) / (2 ^ (n + 2) : ℝ≥0) := by
    refine (ENNReal.toNNReal_mono (by finiteness) hfalse_le).trans_eq ?_
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]
  have hsum_nn :
      (((BitString.uniformList (n + 2)).map pred) true).toNNReal +
        (((BitString.uniformList (n + 2)).map pred) false).toNNReal = 1 := by
    have hadd := congrArg ENNReal.toNNReal hone
    rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toNNReal_one] at hadd
    exact hadd
  rw [hgame, Game.succProbability]
  exact tsub_le_iff_right.mpr (hsum_nn.symm.trans_le (add_le_add le_rfl hfalse_nn))

/-- **Refuting `Game.SuccWithin` over arbitrary `Within` for invertible `f`**: any resource
predicate `Within` admitting `naorYungStepInvertBreak f inv` at `(n, r)` fails `Game.SuccWithin`
against `naorYungStep f` whenever `ε n r < 1 - 1 / 2 ^ (n + 2)`. -/
theorem not_succWithin_targetCollisionGame_naorYungStep_of_invertible
    {f inv : List Bool → List Bool}
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} (r : Resource)
    (hf0 : (f (List.replicate (n + 2) false)).length = n + 2)
    (hinv : ∀ y, y.length = n + 2 → f (inv y) = y ∧ (inv y).length = n + 2)
    (hA : Within n r (naorYungStepInvertBreak f inv))
    (hε : ε n r < 1 - (1 : ℝ≥0) / (2 ^ (n + 2) : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (fun j => j + 2) (naorYungStep f)
            (fun j w => w.length == j + 2) A m))
        Within ε := by
  intro hTCR
  have hle := hTCR n r (naorYungStepInvertBreak f inv) hA
  exact not_lt_of_ge
    ((succProbability_targetCollisionGame_naorYungStep_invertBreak_ge hf0 hinv).trans hle) hε

/-- Explicit two-stage strict PPT breaker for `naorYungStep f` when `f` collapses the leading bit:
Stage 1 commits to `0^{n+2}` and Stage 2 outputs `flipHeadBit (0^{n+2})`. -/
@[expose]
def naorYungStepHeadFlipFinder : TargetCollisionFinder where
  choose n := pure (List.replicate (n + 2) false, [])
  find n _ _ := pure (flipHeadBit (List.replicate (n + 2) false))

/-- `naorYungStepHeadFlipFinder` is uniformly strict PPT in both stages. -/
theorem isPPT_naorYungStepHeadFlipFinder : naorYungStepHeadFlipFinder.IsPPT where
  choose := by
    dsimp only [naorYungStepHeadFlipFinder]
    ppt
  find := by
    let E := encProd encUnary (encProd encBits encBits)
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) E encUnary :=
      .fst _ _
    have hn2 := ComputableInPolyTime.unary_add.comp (hn.prod (.const 2))
    exact (computableInPolyTime_flipHeadBit.comp
      ((ComputableInPolyTime.bitsReplicate false).comp hn2)).isPPTOn

/-- Whenever `f` satisfies `f (flipHeadBit (0^{n+2})) = f (0^{n+2})` (for example `ignoreHeadBit g`
for a one-way permutation `g`), `naorYungStepHeadFlipFinder` wins `targetCollisionGame` against
`naorYungStep f` with probability `1` at `n`. -/
theorem succProbability_targetCollisionGame_naorYungStep_headFlip_eq_one
    {f : List Bool → List Bool} {n : ℕ}
    (hcol : f (flipHeadBit (List.replicate (n + 2) false)) =
      f (List.replicate (n + 2) false)) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) naorYungStepHeadFlipFinder n)) = 1 := by
  let w₀ := List.replicate (n + 2) false
  let w₁ := flipHeadBit w₀
  have hw₀_len : w₀.length = n + 2 := List.length_replicate
  have hw₁_len : w₁.length = n + 2 := by
    simp only [w₁, w₀, List.replicate_succ, flipHeadBit, List.length_cons, List.tail_cons,
      List.length_replicate]
  have hrow₀ : BitString.listRow (n + 2) 0 w₀ = w₀ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList hw₀_len]
  have hrow₁ : BitString.listRow (n + 2) 0 w₁ = w₁ := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList hw₁_len]
  have heval :
      ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep f)
          (fun m w => w.length == m + 2) naorYungStepHeadFlipFinder n) =
        PMF.pure true := by
    simp only [targetCollisionGame, naorYungStepHeadFlipFinder, ProbComp.eval_bind,
      ProbComp.eval_pure, pure_bind, BitString.eval_sampleList]
    trans (BitString.uniformList (n + 2)).bind fun _ => PMF.pure true
    · refine PMF.bind_congr_on_support _ _ _ fun δ _ => ?_
      congr 1
      rw [isCollision_eq_true_iff]
      refine ⟨beq_iff_eq.mpr hw₀_len, beq_iff_eq.mpr hw₁_len, (flipHeadBit_ne_self w₀).symm, ?_⟩
      change naorYungStep f n δ w₀ = naorYungStep f n δ w₁
      rw [naorYungStep, naorYungStep, hrow₀, hrow₁, hcol]
    · exact PMF.bind_const _ _
  simp [Game.succProbability, heval]

/-- **Necessity of injectivity in `naorYungStep` over arbitrary `Within`**: any `Within` admitting
`naorYungStepHeadFlipFinder` at `(n, r)` cannot achieve `ε n r < 1` when `f` collides on
`0^{n+2}` and `flipHeadBit (0^{n+2})`. -/
theorem not_succWithin_targetCollisionGame_naorYungStep_of_headCollision
    {f : List Bool → List Bool}
    {Resource : Type*} {Within : ℕ → Resource → TargetCollisionFinder → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} (r : Resource)
    (hcol : f (flipHeadBit (List.replicate (n + 2) false)) =
      f (List.replicate (n + 2) false))
    (hA : Within n r naorYungStepHeadFlipFinder) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (fun j => j + 2) (naorYungStep f)
            (fun j w => w.length == j + 2) A m))
        Within ε := by
  intro hTCR
  have hle := hTCR n r naorYungStepHeadFlipFinder hA
  rw [succProbability_targetCollisionGame_naorYungStep_headFlip_eq_one hcol] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto
