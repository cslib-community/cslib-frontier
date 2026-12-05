/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Parameter
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete Multi-Query LoR-CPA Security and Query-Scaling Tightness

This module lifts the Theorem 11.1 hybrid reduction of
`CslibFrontier/Crypto/Computational/Encryption/LoRCPA/FromSingle.lean` ([BonehShoup2023],
§11.3.2, Theorem 11.1) to concrete `Game.IndistinguishableWithin` step helpers, proves
unconditional `0`-query indistinguishability, and constructs an explicit `IsPPT` partial-leakage
cipher (`leakyBitEncrypt`) separating `1`-query semantic security (`≤ 2⁻ᵏ` against unbounded
single-challenge adversaries) from `q`-query LoR-CPA (`1 - (1 - 2⁻ᵏ)^q`).

## Model and scope (`#5285`, `#11120`)

* `lorCPA_indistinguishableWithin_of_cut_reduction_le`,
  `lorCPA_indistinguishableWithin_const_of_cut_reduction_le`,
  `lorCPA_indistinguishableWithin_dyadic_of_reduction_le`, and
  `lorCPA_twoMul_of_reduction_le` are **conditional concrete hybrid step
  helpers** (`#5285`, `#11120`): they assume an explicit single-challenge
  `Game.IndistinguishableWithin` bound `(WithinS, ε)` and a resource map from `LoRAdversaryOf`
  budgets `WithinL` into `WithinS`, making no hidden runtime or description-size claim about
  arbitrary `Within` predicates.
* `lorCPA_zeroQueries_indistinguishableWithin`,
  `leakyBitEncrypt_singleChallenge_indistinguishableWithin`,
  `advantage_lorGame_leakyBitEncrypt_eq`, and
  `not_lorCPA_leakyBitEncrypt_indistinguishableWithin` are **unconditional** mathematical results.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.3.2, Theorem 11.1 (pp. 439–440).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Unconditional zero-query and single-query identities -/

section BaseQueryIdentities

/-- At any security parameter `n` with `Q n = 0`, `lorGameOn` evaluates identically under `bit =
false` and `bit = true` for every adversary. -/
theorem eval_lorGameOn_zeroQueries {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    {Q : ℕ → ℕ} {n : ℕ} (hQ : Q n = 0)
    (adversary : LoRAdversaryOf Msg) :
    ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n) =
      ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n) := by
  simp [lorGameOn, lorDistinguisherOn, lorRunOn, hQ]

/-- Whenever `Within n r adversary` enforces `Q n = 0`, `lorGameOn` is unconditionally
`0`-indistinguishable regardless of adversary runtime. -/
theorem lorCPA_zeroQueries_indistinguishableWithin {Msg : Type} {Resource : Type*}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ) (Within : ℕ → Resource → LoRAdversaryOf Msg → Prop)
    (hQ : ∀ n r adversary, Within n r adversary → Q n = 0) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n))
      (fun adversary n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n))
      Within (fun _ _ => 0) := by
  intro n r adversary hw
  dsimp only
  rw [eval_lorGameOn_zeroQueries valid keyGen encrypt (hQ n r adversary hw) adversary]
  simp only [Game.advantage_self, le_refl]

/-- At any security parameter `n` with `Q n = 1`, the `Q`-query LoR-CPA advantage equals the exact
single-challenge advantage of `lorToSingleAt ... 0`. -/
theorem advantage_lorGameOn_oneQuery_eq {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    {Q : ℕ → ℕ} {n : ℕ} (hQ : Q n = 1)
    (adversary : LoRAdversaryOf Msg) :
    Game.advantage
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n))
      (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n)) =
      Game.advantage
        (ProbComp.eval
          (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary 0) false n))
        (ProbComp.eval
          (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary 0) true n)) := by
  have hzero : 0 < Q n := hQ ▸ Nat.one_pos
  have huni := @advantage_lorGameOn_eq_uniform Msg valid keyGen encrypt Q adversary n ⟨hzero.ne'⟩
  have hside (b : Bool) (hne : Nonempty (Fin (Q n))) :
      (@PMF.uniformOfFintype (Fin (Q n)) _ hne).bind (fun i =>
        ProbComp.eval (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary (i : ℕ))
          b n)) =
        ProbComp.eval (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary 0)
          b n) := by
    calc (@PMF.uniformOfFintype (Fin (Q n)) _ hne).bind (fun i =>
          ProbComp.eval (gameOn valid keyGen encrypt
            (lorToSingleAt valid encrypt Q adversary (i : ℕ)) b n))
        = (@PMF.uniformOfFintype (Fin (Q n)) _ hne).bind (fun _ =>
            ProbComp.eval (gameOn valid keyGen encrypt
              (lorToSingleAt valid encrypt Q adversary 0) b n)) := by
            congr 1
            funext i
            have hi0 : (i : ℕ) = 0 := Nat.lt_one_iff.mp (hQ ▸ i.isLt)
            rw [hi0]
      _ = ProbComp.eval (gameOn valid keyGen encrypt
            (lorToSingleAt valid encrypt Q adversary 0) b n) := PMF.bind_const _ _
  have hscale : (Q n : ℝ≥0) = 1 := by simp [hQ]
  calc
    Game.advantage
        (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary false n))
        (ProbComp.eval (lorGameOn valid keyGen encrypt Q adversary true n))
      = (Q n : ℝ≥0) * Game.advantage
          ((@PMF.uniformOfFintype (Fin (Q n)) _ ⟨⟨0, hzero⟩⟩).bind fun i =>
            ProbComp.eval (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary i)
              false n))
          ((@PMF.uniformOfFintype (Fin (Q n)) _ ⟨⟨0, hzero⟩⟩).bind fun i =>
            ProbComp.eval (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary i)
              true n)) := huni
    _ = Game.advantage
          (ProbComp.eval (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary 0)
            false n))
          (ProbComp.eval (gameOn valid keyGen encrypt (lorToSingleAt valid encrypt Q adversary 0)
            true n)) := by
        rw [hscale, one_mul, hside false _, hside true _]

end BaseQueryIdentities

/-! ### Conditional Theorem 11.1 hybrid and dyadic concrete step helpers -/

section ConcreteHybridReductions

/-- Conditional concrete Theorem 11.1 step helper (cut-by-cut hybrid, `#5285`, `#11120`): if
`gameOn` is concretely `(WithinS, ε)`-indistinguishable and `WithinL n r adv` embeds every hybrid
cut `lorToSingleAt valid encrypt Q adv i` (`i < Q n`) into `WithinS n (mapRes n r i)`, then
`lorGameOn` has advantage at most `∑ i ∈ Finset.range (Q n), ε n (mapRes n r i)`. -/
theorem lorCPA_indistinguishableWithin_of_cut_reduction_le
    {Msg : Type} {ResourceS ResourceL : Type*}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ)
    {WithinS : ℕ → ResourceS → AdversaryOf Msg → Prop}
    {WithinL : ℕ → ResourceL → LoRAdversaryOf Msg → Prop}
    (mapRes : ℕ → ResourceL → ℕ → ResourceS)
    {ε : ℕ → ResourceS → ℝ≥0}
    (hcut : ∀ n r adv i, i < Q n → WithinL n r adv →
      WithinS n (mapRes n r i) (lorToSingleAt valid encrypt Q adv i))
    (hsingle : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv false n))
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv true n))
      WithinS ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv false n))
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv true n))
      WithinL (fun n r => ∑ i ∈ Finset.range (Q n), ε n (mapRes n r i)) := by
  have hhyb : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adv 0 n))
      (fun adv n => ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adv (Q n) n))
      WithinL (fun n r => ∑ i ∈ Finset.range (Q n), ε n (mapRes n r i)) := by
    refine Game.IndistinguishableWithin.hybrid
      (fun i adv n => ProbComp.eval (lorHybridGameOn valid keyGen encrypt Q adv i n))
      Q (stepErr := fun n r i => ε n (mapRes n r i)) fun n r i hi adv hw => ?_
    have hgap := lorHybridGameOn_step_gap valid keyGen encrypt Q adv i n
    have hs := hsingle n (mapRes n r i) (lorToSingleAt valid encrypt Q adv i) (hcut n r adv i hi hw)
    apply NNReal.coe_le_coe.mp
    rw [Game.coe_advantage, hgap, ← Game.coe_advantage]
    exact NNReal.coe_le_coe.mpr hs
  intro n r adv hw
  simpa only [eval_lorHybridGameOn_zero,
    eval_lorHybridGameOn_of_le valid keyGen encrypt Q adv le_rfl] using hhyb n r adv hw

/-- Conditional concrete Theorem 11.1 step helper with uniform cut-resource bound (`Q n * ε`),
using `#5285`/`#11120` finite-transfer scope. -/
theorem lorCPA_indistinguishableWithin_const_of_cut_reduction_le
    {Msg : Type} {ResourceS ResourceL : Type*}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ)
    {WithinS : ℕ → ResourceS → AdversaryOf Msg → Prop}
    {WithinL : ℕ → ResourceL → LoRAdversaryOf Msg → Prop}
    (mapRes : ℕ → ResourceL → ResourceS)
    {ε : ℕ → ResourceS → ℝ≥0}
    (hcut : ∀ n r adv i, i < Q n → WithinL n r adv →
      WithinS n (mapRes n r) (lorToSingleAt valid encrypt Q adv i))
    (hsingle : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv false n))
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv true n))
      WithinS ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv false n))
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv true n))
      WithinL (fun n r => Q n * ε n (mapRes n r)) := by
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    lorCPA_indistinguishableWithin_of_cut_reduction_le valid keyGen encrypt Q
      (fun n r _ => mapRes n r) hcut hsingle

/-- Conditional concrete Theorem 11.1 step helper via the PPT-certified reduction `lorToSingle`
(`dyadicSize (Q n) * ε`, `#5285`, `#11120`). -/
theorem lorCPA_indistinguishableWithin_dyadic_of_reduction_le
    {Msg : Type} {ResourceS ResourceL : Type*}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ)
    {WithinS : ℕ → ResourceS → AdversaryOf Msg → Prop}
    {WithinL : ℕ → ResourceL → LoRAdversaryOf Msg → Prop}
    (mapRes : ℕ → ResourceL → ResourceS)
    {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ n r adv, WithinL n r adv →
      WithinS n (mapRes n r) (lorToSingle valid encrypt Q adv))
    (hsingle : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv false n))
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv true n))
      WithinS ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv false n))
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv true n))
      WithinL (fun n r => dyadicSize (Q n) * ε n (mapRes n r)) := by
  intro n r adv hw
  rw [advantage_lorGameOn_eq]
  exact mul_le_mul_of_nonneg_left
    (hsingle n (mapRes n r) (lorToSingle valid encrypt Q adv) (hred n r adv hw)) zero_le

/-- Linearized `2 * (Q n + 1) * ε` conditional step helper, derived from
`lorCPA_indistinguishableWithin_dyadic_of_reduction_le` via `dyadicSize_le`. -/
theorem lorCPA_indistinguishableWithin_twoMul_of_reduction_le
    {Msg : Type} {ResourceS ResourceL : Type*}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ)
    {WithinS : ℕ → ResourceS → AdversaryOf Msg → Prop}
    {WithinL : ℕ → ResourceL → LoRAdversaryOf Msg → Prop}
    (mapRes : ℕ → ResourceL → ResourceS)
    {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ n r adv, WithinL n r adv →
      WithinS n (mapRes n r) (lorToSingle valid encrypt Q adv))
    (hsingle : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv false n))
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv true n))
      WithinS ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv false n))
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv true n))
      WithinL (fun n r => 2 * (Q n + 1) * ε n (mapRes n r)) := by
  refine (lorCPA_indistinguishableWithin_dyadic_of_reduction_le valid keyGen encrypt Q
    mapRes hred hsingle).mono fun n r => ?_
  gcongr
  exact_mod_cast dyadicSize_le (Q n)

end ConcreteHybridReductions

/-! ### Unconditional `q`-query scaling separation via partial-leakage encryption -/

section LeakyBitSeparation

/-- Trivial public-key generator used for the unconditional partial-leakage `q`-query separation
counterexample (`pk = []`, `sk = []`). -/
@[expose] def leakyKeyGen : ℕ → ProbComp (List Bool × List Bool) :=
  fun _ => pure ([], [])

/-- Partial-leakage bit encryption: samples `k` uniform fair bits and leaks `[b]` with probability
`2⁻ᵏ` (when all `k` bits are `false`), otherwise returning `[]` (`1 - 2⁻ᵏ` mass). -/
@[expose] noncomputable def leakyBitEncrypt (k : ℕ) :
    ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ b => do
    let r ← BitString.sampleList k
    return if r == List.replicate k false then [b] else []

/-- Uniform strict PPT certificate for `leakyBitEncrypt k`. -/
theorem isPPTOn_leakyBitEncrypt (k : ℕ) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun p : ℕ × List Bool × Bool => leakyBitEncrypt k p.1 p.2.1 p.2.2) := by
  have hsample : IsPPTOn (encKeyedInput encBool) encBits
      (fun _ : ℕ × List Bool × Bool => BitString.sampleList k) :=
    Cslib.Probability.isPPTOn_sampleList.preprocess (ComputableInPolyTime.const k)
  have hcb : ComputableInPolyTime
      (fun p : (ℕ × List Bool × Bool) × List Bool =>
        if p.2 == List.replicate k false then [p.1.2.2] else [])
      (encProd (encKeyedInput encBool) encBits) encBits := by
    polytime
  simpa only [leakyBitEncrypt, bind_pure_comp, Function.comp_def] using hsample.map_with hcb

private theorem eval_leakyBitEncrypt_eq_finFun (k : ℕ) (n : ℕ) (pk : List Bool) (b : Bool)
    (next : List Bool → PMF Bool) :
    ((ProbComp.eval (leakyBitEncrypt k n pk b)).bind next) true =
      ((2 : ℝ≥0∞) ^ k)⁻¹ * (next [b]) true +
        ∑ _r ∈ Finset.univ.erase (fun _ : Fin k => false),
          ((2 : ℝ≥0∞) ^ k)⁻¹ * (next []) true := by
  let z0 : Fin k → Bool := fun _ => false
  rw [leakyBitEncrypt, ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind,
    BitString.uniformList, PMF.map]
  simp only [ProbComp.eval_pure, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply,
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, tsum_fintype]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
  have h0 : List.ofFn z0 = List.replicate k false := by simp [z0]
  simp only [h0, beq_self_eq_true, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hne : r ≠ z0 := (Finset.mem_erase.mp hr).1
  have hneList : List.ofFn r ≠ List.replicate k false := fun heq =>
    hne (List.ofFn_injective (heq.trans h0.symm))
  simp [hneList]

/-- **Unconditional single-challenge upper bound for `leakyBitEncrypt k`:** every single-challenge
adversary (regardless of runtime) has distinguishing advantage at most `2⁻ᵏ`. -/
theorem leakyBitEncrypt_singleChallenge_indistinguishableWithin (k : ℕ)
    (valid : ℕ → List Bool → Bool → Bool → Bool) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (gameOn valid leakyKeyGen (leakyBitEncrypt k) adv false n))
      (fun adv n => ProbComp.eval (gameOn valid leakyKeyGen (leakyBitEncrypt k) adv true n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => ((2 : ℝ≥0) ^ k)⁻¹) := by
  intro n _ adv _
  let eps : ℝ≥0 := ((2 : ℝ≥0) ^ k)⁻¹
  have heps : (eps : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by push_cast [eps]; rfl
  simp only [gameOn, leakyKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun c => ?_
  by_cases hv : valid n [] (ChoiceOut.msg₀ c) (ChoiceOut.msg₁ c) = true
  · simp only [hv, ↓reduceIte, Bool.false_eq_true]
    have hle_dir (b₁ b₂ : Bool) :
        ((ProbComp.eval (leakyBitEncrypt k n [] b₁)).bind
            fun ct => ProbComp.eval (adv.guess n (ChoiceOut.state c) ct)) true ≤
          (eps : ℝ≥0∞) +
            ((ProbComp.eval (leakyBitEncrypt k n [] b₂)).bind
              fun ct => ProbComp.eval (adv.guess n (ChoiceOut.state c) ct)) true := by
      rw [eval_leakyBitEncrypt_eq_finFun, eval_leakyBitEncrypt_eq_finFun, ← heps]
      have h1 : (eps : ℝ≥0∞) * (ProbComp.eval (adv.guess n (ChoiceOut.state c) [b₁])) true ≤
          eps := mul_le_of_le_one_right (zero_le : (0 : ℝ≥0∞) ≤ eps) (PMF.coe_le_one _ _)
      calc (eps : ℝ≥0∞) * _ + ∑ r ∈ _, _
          ≤ (eps : ℝ≥0∞) + ∑ r ∈ _, _ := by
              gcongr
        _ ≤ (eps : ℝ≥0∞) + ((eps : ℝ≥0∞) * _ + ∑ r ∈ _, _) := by
            gcongr
            exact le_add_self
    have hle_nn (b₁ b₂ : Bool) :
        Game.succProbability ((ProbComp.eval (leakyBitEncrypt k n [] b₁)).bind
            fun ct => ProbComp.eval (adv.guess n (ChoiceOut.state c) ct)) ≤
          ((2 : ℝ≥0) ^ k)⁻¹ + Game.succProbability ((ProbComp.eval (leakyBitEncrypt k n [] b₂)).bind
            fun ct => ProbComp.eval (adv.guess n (ChoiceOut.state c) ct)) := by
      have hfin : (eps : ℝ≥0∞) + ((ProbComp.eval (leakyBitEncrypt k n [] b₂)).bind
          fun ct => ProbComp.eval (adv.guess n (ChoiceOut.state c) ct)) true ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, PMF.apply_ne_top _ _⟩
      simpa only [Game.succProbability, ENNReal.toNNReal_add ENNReal.coe_ne_top
        (PMF.apply_ne_top _ _), ENNReal.toNNReal_coe] using
        ENNReal.toNNReal_mono hfin (hle_dir b₁ b₂)
    rw [Game.advantage, NNReal.nndist_eq]
    exact max_le
      (tsub_le_iff_right.mpr (by
        simpa only [ProbComp.eval_bind] using hle_nn (ChoiceOut.msg₀ c) (ChoiceOut.msg₁ c)))
      (tsub_le_iff_right.mpr (by
        simpa only [ProbComp.eval_bind] using hle_nn (ChoiceOut.msg₁ c) (ChoiceOut.msg₀ c)))
  · simp [hv]

/-- Explicit `q`-query OR-detector for `leakyBitEncrypt k`: always queries `(false, true)` and
outputs `true` iff `[true]` appears in the ciphertext transcript. -/
@[expose] def lorAnyLeakAdversary : LoRAdversary where
  start _ _ := pure []
  query _ _ _ := pure ((false, true), [])
  guess _ _ tr := pure (tr.contains [true])

/-- Uniform strict PPT certificate for `lorAnyLeakAdversary`. -/
theorem lorAnyLeakAdversary_isPPT : LoRAdversaryOf.IsPPT encBool lorAnyLeakAdversary where
  start := by dsimp only [lorAnyLeakAdversary]; ppt
  query := by dsimp only [lorAnyLeakAdversary]; ppt
  guess := by dsimp only [lorAnyLeakAdversary]; ppt
  state_growth := ⟨fun _ => 0, .const 0, fun _ _ _ _ h => by
    simp only [lorAnyLeakAdversary, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    subst h
    simp⟩
  msg_length_le := ⟨(encProd encBool encBool (false, true)).length, 0, fun _ _ _ _ h => by
    simp only [lorAnyLeakAdversary, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    subst h
    simp [ChoiceOut.msgs]⟩

private theorem eval_lorRun_leaky_false (k n q : ℕ) (st : List Bool) (tr : List (List Bool))
    (htr : [true] ∉ tr) :
    ∀ p ∈ (ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] false q
      (st, tr))).support, [true] ∉ p.2 := by
  induction q generalizing st tr with
  | zero =>
    intro p hp
    simp only [lorRun, lorRunOn, OracleComp.iterate_zero, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hp
    subst hp
    exact htr
  | succ q ih =>
    intro p hp
    simp only [lorRun, lorRunOn, OracleComp.iterate_succ, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hp
    obtain ⟨mid, hmid, hstep⟩ := hp
    have hmidNo : [true] ∉ mid.2 := ih st tr htr mid hmid
    simp only [lorStepOn, lorAnyLeakAdversary, ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
      ProbComp.eval_pure, leakyBitEncrypt, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hstep
    obtain ⟨c, hc, a, ⟨r, -, ha⟩, hp'⟩ := hstep
    subst hc
    subst ha
    subst hp'
    split_ifs <;> simp [hmidNo]

private theorem mem_lorRun_leaky_true_of_mem (k n m : ℕ) (st : List Bool) (tr : List (List Bool))
    (htr : [true] ∈ tr) :
    ∀ y ∈ (ProbComp.eval
      (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true m (st, tr))).support,
      [true] ∈ y.2 := by
  induction m generalizing st tr with
  | zero =>
    intro y hy
    simp only [lorRun, lorRunOn, OracleComp.iterate_zero, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hy
    subst hy
    exact htr
  | succ m ihm =>
    intro y hy
    simp only [lorRun, lorRunOn, OracleComp.iterate_succ, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hy
    obtain ⟨mid, hmid, hst⟩ := hy
    have hmt := ihm st tr htr mid hmid
    simp only [lorStepOn, lorAnyLeakAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hst
    obtain ⟨_, _, _, _, rfl⟩ := hst
    exact List.mem_cons_of_mem _ hmt

private theorem lorRun_leaky_true_hit_eq_zero (k n q : ℕ) (tr : List (List Bool)) :
    ((ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true q
      ([], [true] :: tr))).bind fun p => PMF.pure (p.2.contains [true])) false = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  obtain ⟨p, hp, hpf⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
  have hpin := mem_lorRun_leaky_true_of_mem k n q [] ([true] :: tr) List.mem_cons_self p hp
  simp only [PMF.mem_support_pure_iff] at hpf
  have hpin' : p.2.contains [true] = true := List.contains_iff_mem.mpr hpin
  rw [hpin'] at hpf
  cases hpf

private theorem nat_sub_one_mul_inv_pow_two (k : ℕ) :
    ((2 ^ k - 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k)⁻¹ =
      ((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hpos : (2 : ℝ≥0) ^ k ≠ 0 := by positivity
  have h2 : ((2 ^ k - 1 : ℕ) : ℝ≥0) + 1 = (2 : ℝ≥0) ^ k := by
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow k 2 (by decide))
  have hsub : ((2 ^ k - 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ k)⁻¹ = 1 - ((2 : ℝ≥0) ^ k)⁻¹ := by
    have hsub1 : ((2 ^ k - 1 : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ k - 1 := eq_tsub_of_add_eq h2
    rw [hsub1, tsub_mul, mul_inv_cancel₀ hpos, one_mul]
  calc (((2 ^ k - 1 : ℕ) : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ k)⁻¹
      = ((((2 ^ k - 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          push_cast
          rfl
    _ = ((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) := congrArg _ hsub

private theorem eval_lorRun_leaky_true_miss (k n q : ℕ) (st : List Bool) (tr : List (List Bool))
    (htr : [true] ∉ tr) :
    ((ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true q (st, tr))).bind
        fun p => PMF.pure (p.2.contains [true])) false =
      ((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ q := by
  induction q generalizing st tr with
  | zero =>
    simp [lorRun, lorRunOn, OracleComp.iterate_zero, htr]
  | succ q ih =>
    have hstep_eq : lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true (q + 1) (st, tr) =
        lorStepOn (fun _ _ _ _ => true) (leakyBitEncrypt k) lorAnyLeakAdversary n [] true
          (st, tr) >>=
          lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true q := by
      unfold lorRun lorRunOn
      exact OracleComp.iterate_succ_bind _ _ _
    have houter :
        (ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true (q + 1)
          (st, tr))).bind (fun p => PMF.pure (p.2.contains [true])) =
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun r =>
          (ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true q
            ([], (if List.ofFn r == List.replicate k false then [true] else []) :: tr))).bind
              fun p => PMF.pure (p.2.contains [true]) := by
      have hstep_pmf : ProbComp.eval
          (lorStepOn (fun _ _ _ _ => true) (leakyBitEncrypt k) lorAnyLeakAdversary n [] true
            (st, tr)) =
          (PMF.uniformOfFintype (Fin k → Bool)).map fun r =>
            ([], (if List.ofFn r == List.replicate k false then [true] else []) :: tr) := by
        have hq : lorAnyLeakAdversary.query n st tr = pure ((false, true), []) := rfl
        simp only [lorStepOn, hq, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          leakyBitEncrypt, BitString.eval_sampleList, BitString.uniformList, PMF.map,
          Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      rw [hstep_eq, ProbComp.eval_bind, PMF.bind_bind, hstep_pmf, PMF.map, PMF.bind_bind]
      simp only [Function.comp_def, PMF.pure_bind]
    rw [houter, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    let z0 : Fin k → Bool := fun _ => false
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
    have h0 : List.ofFn z0 = List.replicate k false := by simp [z0]
    have h0Term : ((2 : ℝ≥0∞) ^ k)⁻¹ *
        ((ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary n [] true q
          ([], (if List.ofFn z0 == List.replicate k false then [true] else []) :: tr))).bind
            fun p => PMF.pure (p.2.contains [true])) false = 0 := by
      have hbeq0 : (List.ofFn z0 == List.replicate k false) = true := beq_iff_eq.mpr h0
      simp only [hbeq0, ↓reduceIte]
      rw [lorRun_leaky_true_hit_eq_zero, mul_zero]
    have hmiss : ∀ r ∈ Finset.univ.erase z0,
        ((2 : ℝ≥0∞) ^ k)⁻¹ * ((ProbComp.eval (lorRun (leakyBitEncrypt k) lorAnyLeakAdversary
          n [] true q ([], (if List.ofFn r == List.replicate k false then [true] else []) ::
            tr))).bind fun p => PMF.pure (p.2.contains [true])) false =
          ((2 : ℝ≥0∞) ^ k)⁻¹ * ((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ q := fun r hr => by
      have hne : r ≠ z0 := (Finset.mem_erase.mp hr).1
      have hneList : List.ofFn r ≠ List.replicate k false := fun heq =>
        hne (List.ofFn_injective (heq.trans h0.symm))
      have hnot : [true] ∉ [] :: tr := by simp [htr]
      have hbeq : (List.ofFn r == List.replicate k false) = false := beq_false_of_ne hneList
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [ih [] ([] :: tr) hnot]
    rw [h0Term, zero_add, Finset.sum_congr rfl hmiss, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, ← mul_assoc, nat_sub_one_mul_inv_pow_two, ← pow_succ']

/-- Exact `q`-query LoR-CPA advantage of `lorAnyLeakAdversary` against `leakyBitEncrypt k`:
`(Q n)` independent trials each succeed with probability `2⁻ᵏ`, yielding exact advantage
`1 - (1 - 2⁻ᵏ) ^ Q n`. -/
theorem advantage_lorGame_leakyBitEncrypt_eq (k : ℕ) (Q : ℕ → ℕ) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary false n))
        (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary true n)) =
      1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ Q n := by
  let p0 : Game :=
    ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary false n)
  let p1 : Game :=
    ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary true n)
  have hp0 : p0 true = 0 := by
    change (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary
      false n)) true = 0
    rw [PMF.apply_eq_zero_iff]
    intro hmem
    simp only [lorGame, lorGameOn, leakyKeyGen, lorDistinguisherOn, lorAnyLeakAdversary,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨fin, hfin, htrue⟩ := hmem
    have hnot := eval_lorRun_leaky_false k n (Q n) [] [] (by simp) fin hfin
    exact hnot (List.contains_iff_mem.mp htrue.symm)
  have hp0_succ : p0.succProbability = 0 := by simp [Game.succProbability, hp0]
  have hp1_false : p1 false = (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) ^ Q n : ℝ≥0) : ℝ≥0∞) := by
    change (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q lorAnyLeakAdversary
      true n)) false = _
    simpa [lorGame, lorGameOn, leakyKeyGen, lorDistinguisherOn, lorAnyLeakAdversary,
      ENNReal.coe_pow] using eval_lorRun_leaky_true_miss k n (Q n) [] [] (by simp)
  have hp1_fail : p1.failProbability = (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ Q n := by
    rw [Game.failProbability, hp1_false, ENNReal.toNNReal_coe]
  have hp1_succ : p1.succProbability = 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ Q n := by
    rw [← hp1_fail]
    exact eq_tsub_of_add_eq (Game.succProbability_add_failProbability p1)
  change Game.advantage p0 p1 = _
  rw [Game.advantage, hp0_succ, hp1_succ, NNReal.nndist_eq, zero_tsub, tsub_zero]
  exact max_eq_right zero_le

/-- **Unconditional `q`-query LoR-CPA lower bound (separation witness):** no bound `ε` strictly
below `1 - (1 - 2⁻ᵏ) ^ Q n` at any `(n, r)` admitting `lorAnyLeakAdversary` can hold for
`leakyBitEncrypt k`, even though `leakyBitEncrypt k` is unconditionally `2⁻ᵏ`-indistinguishable
for all single-challenge adversaries. -/
theorem not_lorCPA_leakyBitEncrypt_indistinguishableWithin {Resource : Type*} (k : ℕ) (Q : ℕ → ℕ)
    (Within : ℕ → Resource → LoRAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hw : Within n r lorAnyLeakAdversary)
    (hlt : ε n r < 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ Q n) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q adv false m))
      (fun adv m => ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q adv true m))
      Within ε := by
  intro hind
  have hle := hind n r lorAnyLeakAdversary hw
  rw [advantage_lorGame_leakyBitEncrypt_eq] at hle
  exact not_lt_of_ge hle hlt

/-- **Unconditional PPT `q`-query LoR-CPA counterexample:** against uniform strict PPT
adversaries (`LoRAdversaryOf.IsPPT`), `leakyBitEncrypt k` breaks any bound strictly below
`1 - (1 - 2⁻ᵏ) ^ Q n`. -/
theorem not_lorCPA_leakyBitEncrypt_isPPT (k : ℕ) (Q : ℕ → ℕ) (ε : ℕ → Unit → ℝ≥0) (n : ℕ)
    (hlt : ε n () < 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ Q n) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q adv false m))
      (fun adv m => ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt k) Q adv true m))
      (fun _ (_ : Unit) adv => LoRAdversaryOf.IsPPT encBool adv) ε :=
  not_lorCPA_leakyBitEncrypt_indistinguishableWithin k Q _ ε n () lorAnyLeakAdversary_isPPT hlt

end LeakyBitSeparation

end Cslib.Crypto.Encryption
