/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import CslibFrontier.Crypto.Primitives.PRG.NC0
public import CslibFrontier.Crypto.Primitives.PuncturablePRF
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Sampling
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Probability.PMF.Expect

/-!
# Sub-exponential circuit security of GGM puncturable PRFs

Lifts the concrete single-point selective security theorem
`Cslib.Crypto.ggmPPRF_selective_privacy_of_circuit_secure`
(`CslibFrontier/Crypto/Primitives/PuncturablePRF.lean`) into the
`Cslib.Crypto.CircuitIndistinguishableAt` and `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp`
vocabulary of `CslibFrontier/Crypto/Computational/SubExp/Basic.lean`, proves concrete non-adaptive
`Q`-point circuit security of `GGM.evalBits` (`ggm_multiQuery_advantage_le`) with polynomial loss
`n * Q * ε`, and instantiates the construction directly from `Cslib.Crypto.PRG.SubExpNC0PRG`.

## Main definitions

* `Cslib.Crypto.PuncturablePRF.ggmPPRFRealWordDist`,
  `Cslib.Crypto.PuncturablePRF.ggmPPRFIdealWordDist`: word-level real and ideal selective
  single-point GGM PPRF challenge distributions on packed words of length `(n + 1) * κ`.

## Main results

* `Cslib.Crypto.PuncturablePRF.subexp_budget_absorb`: pure `ℕ`/`ℝ≥0` budget-absorption inequality
  absorbing additive circuit overhead and multiplicative advantage loss bounded by `2 ^ r` into
  `2 ^ (2 * r + 2)`.
* `Cslib.Crypto.PuncturablePRF.ggm_multiQuery_advantage_le`: concrete non-adaptive `Q`-point
  circuit security of `GGM.evalBits` with polynomial loss `n * Q * ε` and size overhead
  `Q * κ * (n * C + 1)`.
* `Cslib.Crypto.PuncturablePRF.circuitIndistinguishableAt_ggmPPRF`: concrete
  `CircuitIndistinguishableAt` selective security of the GGM PPRF.
* `Cslib.Crypto.PuncturablePRF.eventually_circuitIndistinguishableAt_ggmPPRF`,
  `Cslib.Crypto.PuncturablePRF.subExpCircuitIndistinguishableWithExp_ggmPPRF`,
  `Cslib.Crypto.PuncturablePRF.subExpCircuitIndistinguishable_ggmPPRF`: uniform-in-`xStar` and
  per-schedule sub-exponential selective circuit security from any `PRG.IsSubexponentiallySecure`
  length-doubling generator of polynomial circuit complexity.
* `Cslib.Crypto.PuncturablePRF.ofFn_ggmEvalBits_eq_eval`,
  `Cslib.Crypto.PuncturablePRF.computableInPolyTime_ggmEval_doublingWord`: word agreement and
  uniform polynomial-time evaluation of the GGM tree.
* `Cslib.Crypto.PuncturablePRF.eventually_circuitIndistinguishableAt_ggmPPRF_of_subExpNC0PRG`,
  `Cslib.Crypto.PuncturablePRF.subExpCircuitIndistinguishable_ggmPPRF_of_subExpNC0PRG`:
  sub-exponential selective circuit security of the GGM PPRF directly from `PRG.SubExpNC0PRG`.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986],
  Section 3.2.
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997], Section 4.
* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], Section 3 and Theorem 5.5.
-/

public section

namespace Cslib.Crypto.PuncturablePRF

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto
open Turing.MultiTapeTM Filter Finset Function
open scoped BigOperators NNReal

/-! ### Budget absorption and non-adaptive multi-point GGM circuit security -/

/-- Pure `ℕ`/`ℝ≥0` budget-absorption inequality: whenever `m ≤ r`, `overhead ≤ 2 ^ r`, and
`loss ≤ 2 ^ r`, the inner budget `2 ^ (2 * r + 2)` simultaneously absorbs `2 ^ m + overhead` and
reduces `loss * (2 ^ (2 * r + 2))⁻¹` to at most `(2 ^ m)⁻¹`. -/
theorem subexp_budget_absorb {m r overhead loss : ℕ}
    (hmr : m ≤ r) (hov : overhead ≤ 2 ^ r) (hloss : loss ≤ 2 ^ r) :
    2 ^ m + overhead ≤ 2 ^ (2 * r + 2) ∧
      (loss : ℝ≥0) * ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
  constructor
  · have h1 : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hmr
    calc 2 ^ m + overhead ≤ 2 ^ r + 2 ^ r := Nat.add_le_add h1 hov
      _ = 2 ^ (r + 1) := by rw [← two_mul, pow_succ']
      _ ≤ 2 ^ (2 * r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hsplit : ((2 : ℝ≥0) ^ (2 * r + 2)) =
        (2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ 2 := by
      rw [← pow_add, ← pow_add, show r + r + 2 = 2 * r + 2 by omega]
    have hloss' : (loss : ℝ≥0) ≤ (2 : ℝ≥0) ^ r := by exact_mod_cast hloss
    have hinv : ((2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ 2)⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have hmr' : (2 : ℝ≥0) ^ m ≤ (2 : ℝ≥0) ^ r := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hmr
      simpa only [mul_one] using mul_le_mul' hmr' (by norm_num : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ 2)
    calc (loss : ℝ≥0) * ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹
        ≤ (2 : ℝ≥0) ^ r * ((2 : ℝ≥0) ^ r * ((2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ 2))⁻¹ := by
          rw [hsplit, mul_assoc]
          exact mul_le_mul_left hloss' _
      _ = ((2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ 2)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := hinv

private def prefixOf {n : ℕ} (h : ℕ) (hh : h ≤ n) (x : BitString n) : BitString h :=
  fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hh⟩

private def suffixOf {n : ℕ} (h m : ℕ) (hh : h + m = n) (x : BitString n) : BitString m :=
  fun i => x ⟨h + i.val, by omega⟩

private def ggmMultiLeaves {κ n Q : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (xs : Fin Q → BitString n) (h m : ℕ) (hh : h + m = n) (labels : BitString h → BitString κ) :
    BitString (Q * κ) :=
  (BitString.blocksEquiv (m := Q) (k := κ)).symm fun i =>
    GGM.evalBits G (labels (prefixOf h (by omega) (xs i))) (suffixOf h m hh (xs i))

private noncomputable def ggmMultiHybridProb {κ n Q : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xs : Fin Q → BitString n)
    (D : BitString (Q * κ) → Bool) (h m : ℕ) (hh : h + m = n) : ℝ :=
  𝔼 labels : BitString h → BitString κ, if D (ggmMultiLeaves G xs h m hh labels) then 1 else 0

private def activeExpand {κ h : ℕ} (P : Finset (BitString h))
    (Y : {u : BitString h // u ∈ P} → BitString (2 * κ)) (q : BitString (h + 1)) : BitString κ :=
  if hp : Fin.init q ∈ P then
    BitString.block (Y ⟨Fin.init q, hp⟩) (finTwoEquiv.symm (q (Fin.last h)))
  else 0

private def nextLabelsEquiv {κ h : ℕ} :
    (BitString (h + 1) → BitString κ) ≃ (BitString h → BitString (2 * κ)) where
  toFun f u :=
    (BitString.blocksEquiv (m := 2) (k := κ)).symm fun b => f (Fin.snoc u (finTwoEquiv b))
  invFun g p := BitString.block (g (Fin.init p)) (finTwoEquiv.symm (p (Fin.last h)))
  left_inv f := funext fun p => by
    simp [BitString.block_blocksEquiv_symm, Fin.snoc_init_self]
  right_inv g := funext fun u => (BitString.blocksEquiv (m := 2) (k := κ)).injective <|
    funext fun b => by simp

private theorem expect_restrict_mem {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (P : Finset ι) (f : ({u // u ∈ P} → α) → ℝ) :
    (𝔼 x : ι → α, f fun u => x u.val) = 𝔼 x, f x :=
  (Fintype.expect_equiv (Equiv.piEquivPiSubtypeProd (· ∈ P) fun _ => α) _ _ fun _ => rfl).trans
    (Fintype.expect_comp_fst f)

private theorem complexity_ggmMulti_slice_le {κ n Q h m : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xs : Fin Q → BitString n)
    (D : BitString (Q * κ) → Bool) (hh : h + 1 + m = n) (P : Finset (BitString h))
    (c : {u : BitString h // u ∈ P} → BitString (2 * κ)) (q : {u : BitString h // u ∈ P}) :
    complexity interpretation (single fun y =>
        D (ggmMultiLeaves G xs (h + 1) m hh (activeExpand P (update c q y)))) ≤
      Q * κ * (m * complexity interpretation ⇑G + 1) + complexity interpretation (single D) := by
  refine (complexity_comp_le _ (single D)).trans <| Nat.add_le_add_right
    ((complexity_pi_le (I := interpretation) _).trans <|
      (sum_le_sum (g := fun _ => m * complexity interpretation ⇑G + 1) fun idx _ => ?_).trans_eq
        (by simp)) _
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have hbit (y : BitString (2 * κ)) :
      ggmMultiLeaves G xs (h + 1) m hh (activeExpand P (update c q y)) (finProdFinEquiv (i, l)) =
        GGM.evalBits G (activeExpand P (update c q y) (prefixOf (h + 1) (by omega) (xs i)))
          (suffixOf (h + 1) m hh (xs i)) l :=
    congrFun (congrFun (BitString.block_blocksEquiv_symm _) i) l
  simp only [hbit, activeExpand]
  split_ifs with hp
  · by_cases hq : (⟨Fin.init (prefixOf (h + 1) (by omega) (xs i)), hp⟩ :
        {u : BitString h // u ∈ P}) = q
    · simpa only [hq, update_self] using
        (GGM.complexity_evalBits_block_le G _ _ l).trans (Nat.le_succ _)
    · simpa only [update_of_ne hq] using
        (Synthesis.const _).complexity_le.trans (Nat.le_add_left _ _)
  · simpa only using (Synthesis.const _).complexity_le.trans (Nat.le_add_left _ _)

private theorem abs_ggmMultiHybridProb_step_le {κ n Q h m : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xs : Fin Q → BitString n)
    (D : BitString (Q * κ) → Bool) (hh : h + (m + 1) = n) {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ f : BitString (2 * κ) → Bool,
      complexity interpretation (single f) ≤
        Q * κ * (n * complexity interpretation ⇑G + 1) + complexity interpretation (single D) →
      |𝔼 a, (if f (G a) then (1 : ℝ) else 0) - 𝔼 b, (if f b then (1 : ℝ) else 0)| ≤ ε) :
    |ggmMultiHybridProb G xs D h (m + 1) hh - ggmMultiHybridProb G xs D (h + 1) m (by omega)| ≤
      (Q : ℝ) * ε := by
  let P : Finset (BitString h) := Finset.univ.image fun i : Fin Q => prefixOf h (by omega) (xs i)
  have hL : ggmMultiHybridProb G xs D h (m + 1) hh =
      𝔼 s : {u : BitString h // u ∈ P} → BitString κ,
        if D (ggmMultiLeaves G xs (h + 1) m (by omega) (activeExpand P fun q => G (s q)))
        then 1 else 0 := by
    rw [ggmMultiHybridProb, ← expect_restrict_mem P]
    refine expect_congr rfl fun labels _ => congrArg (if · then (1 : ℝ) else 0) <|
      congrArg D <| congrArg (BitString.blocksEquiv (m := Q) (k := κ)).symm <| funext fun i => ?_
    have hmem : prefixOf h (by omega) (xs i) ∈ P := mem_image_of_mem _ (mem_univ i)
    rw [GGM.evalBits_succ]
    refine congrArg₂ (GGM.evalBits G) ?_
      (funext fun r => congrArg (xs i) (Fin.ext (Nat.add_right_comm h r.val 1)))
    simp only [activeExpand, show Fin.init (prefixOf (h + 1) (by omega) (xs i)) =
      prefixOf h (by omega) (xs i) from rfl, hmem, ↓reduceDIte]
    rfl
  have hR : ggmMultiHybridProb G xs D (h + 1) m (by omega) =
      𝔼 Y : {u : BitString h // u ∈ P} → BitString (2 * κ),
        if D (ggmMultiLeaves G xs (h + 1) m (by omega) (activeExpand P Y)) then 1 else 0 := by
    rw [ggmMultiHybridProb,
      Fintype.expect_equiv (nextLabelsEquiv (κ := κ) (h := h)) _
        (fun g => if D (ggmMultiLeaves G xs (h + 1) m (by omega) (nextLabelsEquiv.symm g))
          then 1 else 0) (fun _ => by simp),
      ← expect_restrict_mem P]
    refine expect_congr rfl fun g _ => congrArg (if · then (1 : ℝ) else 0) <|
      congrArg D <| congrArg (BitString.blocksEquiv (m := Q) (k := κ)).symm <| funext fun i => ?_
    have hmem : Fin.init (prefixOf (h + 1) (by omega) (xs i)) ∈ P :=
      mem_image_of_mem _ (mem_univ i)
    simp [activeExpand, nextLabelsEquiv, hmem]
  have hstep := PRG.abs_expect_comp_sub_expect_le ⇑G
    (fun Y : {u : BitString h // u ∈ P} → BitString (2 * κ) =>
      if D (ggmMultiLeaves G xs (h + 1) m (by omega) (activeExpand P Y)) then (1 : ℝ) else 0)
    (ε := ε) fun c q => hG _ ((complexity_ggmMulti_slice_le G xs D (by omega) P c q).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ
        (Nat.mul_le_mul_right _ (by omega)))) _))
  rw [hL, hR]
  refine hstep.trans (mul_le_mul_of_nonneg_right ?_ hε)
  exact_mod_cast (Fintype.card_coe P).le.trans (Finset.card_image_le.trans (by simp))

/-- **Non-adaptive multi-point circuit security of `GGM.evalBits`**: for any tuple
`xs : Fin Q → BitString n` of `Q` queries, if `G` resists De Morgan circuits of size
`t + Q * κ * (n * C + 1)` with advantage `ε`, then no `t`-gate circuit on the `Q` outputs
distinguishes `GGM.evalBits G seed ∘ xs` from a uniform random function at `xs` with advantage
exceeding `n * Q * ε`. -/
theorem ggm_multiQuery_advantage_le {κ n Q t : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) {ε : ℝ≥0}
    (hG : G.Secure (PRG.IsCircuitTest
      (t + Q * κ * (n * complexity interpretation ⇑G + 1))) ε)
    (xs : Fin Q → BitString n)
    (D : BitString (Q * κ) → Bool) (hD : complexity interpretation (single D) ≤ t) :
    Game.advantage
      ((Probability.PMF.uniformOfFintype (BitString κ)).map fun seed =>
        D ((BitString.blocksEquiv (m := Q) (k := κ)).symm fun i =>
          GGM.evalBits G seed (xs i)))
      ((Probability.PMF.uniformOfFintype (BitString n → BitString κ)).map fun f =>
        D ((BitString.blocksEquiv (m := Q) (k := κ)).symm fun i => f (xs i))) ≤
      (n : ℝ≥0) * (Q : ℝ≥0) * ε := by
  have hstepG : ∀ f : BitString (2 * κ) → Bool,
      complexity interpretation (single f) ≤
        Q * κ * (n * complexity interpretation ⇑G + 1) + complexity interpretation (single D) →
      |𝔼 a, (if f (G a) then (1 : ℝ) else 0) - 𝔼 b, (if f b then (1 : ℝ) else 0)| ≤ ε := by
    intro f hf
    simpa only [PRG.Generator.advantage, PRG.Generator.toReal_realExperiment_pure,
      PRG.Generator.toReal_idealExperiment_pure, ← Fintype.expect_boole] using
      hG (fun y => PMF.pure (f y)) ⟨f, by omega, rfl⟩
  have htel : ∀ m h (hh : h + m = n),
      |ggmMultiHybridProb G xs D h m hh - ggmMultiHybridProb G xs D n 0 (add_zero n)| ≤
        (m : ℝ) * (Q : ℝ) * ε := fun m => by
    induction m with
    | zero =>
      intro h hh
      obtain rfl : h = n := by omega
      simp
    | succ m ih =>
      intro h hh
      refine (abs_sub_le _ (ggmMultiHybridProb G xs D (h + 1) m (by omega)) _).trans <|
        (add_le_add (abs_ggmMultiHybridProb_step_le G xs D hh ε.coe_nonneg hstepG)
          (ih (h + 1) (by omega))).trans_eq ?_
      push_cast
      ring
  have h0 : ggmMultiHybridProb G xs D 0 n (zero_add n) =
      ((Probability.PMF.uniformOfFintype (BitString κ)).map (fun seed =>
        D ((BitString.blocksEquiv (m := Q) (k := κ)).symm fun i =>
          GGM.evalBits G seed (xs i))) true).toReal := by
    rw [Probability.PMF.toReal_uniformOfFintype_map_apply_true, ← Fintype.expect_boole]
    refine Fintype.expect_equiv (Equiv.funUnique (BitString 0) (BitString κ)) _ _ fun L =>
      congrArg (if · then (1 : ℝ) else 0) (congrArg D (congrArg
        (BitString.blocksEquiv (m := Q) (k := κ)).symm (funext fun i => ?_)))
    exact congrArg₂ (GGM.evalBits G) (congrArg L (Subsingleton.elim _ _))
      (funext fun r => congrArg (xs i) (Fin.ext (zero_add r.val)))
  have hn : ggmMultiHybridProb G xs D n 0 (add_zero n) =
      ((Probability.PMF.uniformOfFintype (BitString n → BitString κ)).map (fun f =>
        D ((BitString.blocksEquiv (m := Q) (k := κ)).symm fun i => f (xs i))) true).toReal := by
    rw [Probability.PMF.toReal_uniformOfFintype_map_apply_true, ← Fintype.expect_boole]
    exact expect_congr rfl fun f _ => by
      simp [ggmMultiLeaves, show ∀ i, prefixOf n (by omega) (xs i) = xs i from fun _ => rfl]
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, ← h0, ← hn]
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using htel n 0 (zero_add n)

/-! ### Word-level GGM PPRF challenge distributions -/

/-- Word-level real selective single-point GGM PPRF challenge distribution at punctured point
`xStar : BitString n`, encoding `(ggmPuncture G k xStar, GGM.evalBits G k xStar)` via `packPPRF`
as a word of exact length `(n + 1) * κ`. -/
@[expose] noncomputable def ggmPPRFRealWordDist {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n) :
    PMF (List Bool) :=
  (pprfRealDist G xStar).map fun p => List.ofFn (packPPRF p.fst.copath p.snd)

/-- Word-level ideal selective single-point GGM PPRF challenge distribution at punctured point
`xStar : BitString n`, encoding `(ggmPuncture G k xStar, y_rand)` via `packPPRF` as a word of
exact length `(n + 1) * κ`. -/
@[expose] noncomputable def ggmPPRFIdealWordDist {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n) :
    PMF (List Bool) :=
  (pprfIdealDist G xStar).map fun p => List.ofFn (packPPRF p.fst.copath p.snd)

/-- Every word in the support of `ggmPPRFRealWordDist G xStar` has length `(n + 1) * κ`. -/
theorem length_of_mem_support_ggmPPRFRealWordDist {κ n : ℕ}
    {G : PRG.Generator (BitString κ) (BitString (2 * κ))} {xStar : BitString n} {bs : List Bool}
    (h : bs ∈ (ggmPPRFRealWordDist G xStar).support) :
    bs.length = (n + 1) * κ := by
  obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

/-- Every word in the support of `ggmPPRFIdealWordDist G xStar` has length `(n + 1) * κ`. -/
theorem length_of_mem_support_ggmPPRFIdealWordDist {κ n : ℕ}
    {G : PRG.Generator (BitString κ) (BitString (2 * κ))} {xStar : BitString n} {bs : List Bool}
    (h : bs ∈ (ggmPPRFIdealWordDist G xStar).support) :
    bs.length = (n + 1) * κ := by
  obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

/-! ### Fixed-width framing helper and concrete selective security -/

private def frameSub (w : ℕ) (j : Fin (2 * w + 1)) : Fin w ⊕ Bool :=
  if h : j.val < 2 * w then
    if j.val % 2 = 0 then .inr true else .inl ⟨j.val / 2, by omega⟩
  else .inr false

private theorem toFixedBitString_ofFn_eq_frameSub {w : ℕ} (z : BitString w) :
    toFixedBitString w (List.ofFn z) = substitute (frameSub w) z := by
  funext j
  simp only [substitute, frameSub]
  by_cases heven : j.val % 2 = 0
  · have hj : j = ⟨2 * (j.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj, toFixedBitString_even]
    by_cases hlt : 2 * (j.val / 2) < 2 * w
    · simp [hlt, show j.val / 2 < w by omega]
    · simp [hlt, show ¬ j.val / 2 < w by omega]
  · have hj : j = ⟨2 * (j.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hlt2 : 2 * (j.val / 2) + 1 < 2 * w := by omega
    have hdiv : (2 * (j.val / 2) + 1) / 2 = j.val / 2 := by omega
    rw [hj, toFixedBitString_odd]
    simp [hlt2, hdiv, List.getD_eq_getElem?_getD, show j.val / 2 < w by omega]

private theorem circuitIndistinguishableAt_of_bitString_advantage {w sizeBound : ℕ} {err : ℝ≥0}
    {P Q : PMF (BitString w)}
    (h : ∀ D : BitString w → Bool, complexity interpretation (single D) ≤ sizeBound + 2 →
      Game.advantage (P.bind fun z => PMF.pure (D z)) (Q.bind fun z => PMF.pure (D z)) ≤ err) :
    CircuitIndistinguishableAt w sizeBound err (P.map List.ofFn) (Q.map List.ofFn) := by
  refine ⟨?_, ?_, fun D hDsize => ?_⟩
  · intro bs hbs
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · intro bs hbs
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · let F : Circuit signature w (2 * w + 1) := substituteCircuit (frameSub w)
    have hF (z : BitString w) :
        F.eval interpretation z = toFixedBitString w (List.ofFn z) := by
      simp [F, toFixedBitString_ofFn_eq_frameSub]
    let test : BitString w → Bool := fun z => (D.comp F).eval interpretation z 0
    have htest : complexity interpretation (single test) ≤ sizeBound + 2 := by
      refine (complexity_le_of_computes (D.comp F)
        (Circuit.computes_single_iff.mpr fun _ => rfl)).trans ?_
      simp only [Circuit.size_comp, F, size_substituteCircuit]
      omega
    have hmap (R : PMF (BitString w)) :
        (R.map List.ofFn).map (fun bs => D.eval interpretation (toFixedBitString w bs) 0) =
          R.bind fun z => PMF.pure (test z) := by
      simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, test,
        Circuit.eval_comp, hF]
    simpa only [circuitDistinguishingAdvantage, hmap] using h test htest

/-- **Concrete `CircuitIndistinguishableAt` selective security of the GGM puncturable PRF**:
lifts `Cslib.Crypto.ggmPPRF_selective_privacy_of_circuit_secure` to framed word distributions of
width `(n + 1) * κ` with `+ 2` framing-gate overhead and advantage loss `2 * n`. -/
theorem circuitIndistinguishableAt_ggmPPRF {κ n sizeBound : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) {ε : ℝ≥0}
    (hG : G.Secure (PRG.IsCircuitTest
      (sizeBound + 2 + (n + 1) * κ * (n * complexity interpretation ⇑G + 1))) ε)
    (xStar : BitString n) :
    CircuitIndistinguishableAt ((n + 1) * κ) sizeBound ((2 * (n : ℝ≥0)) * ε)
      (ggmPPRFRealWordDist G xStar) (ggmPPRFIdealWordDist G xStar) := by
  have hreal : ggmPPRFRealWordDist G xStar =
      ((pprfRealDist G xStar).map fun p => packPPRF p.fst.copath p.snd).map List.ofFn := by
    rw [ggmPPRFRealWordDist, PMF.map_comp]
    rfl
  have hideal : ggmPPRFIdealWordDist G xStar =
      ((pprfIdealDist G xStar).map fun p => packPPRF p.fst.copath p.snd).map List.ofFn := by
    rw [ggmPPRFIdealWordDist, PMF.map_comp]
    rfl
  rw [hreal, hideal]
  refine circuitIndistinguishableAt_of_bitString_advantage fun D hD => ?_
  simpa only [PMF.bind_map, Function.comp_def] using
    ggmPPRF_selective_privacy_of_circuit_secure G hG xStar D hD

/-! ### Sub-exponential selective circuit security -/

/-- **Uniform-in-`xStar` sub-exponential selective circuit security of the GGM puncturable PRF**:
given a length-doubling generator family `G` that is `PRG.IsSubexponentiallySecure` at reciprocal
exponent `d` with polynomially bounded De Morgan circuit complexity, and a polynomially bounded
input-length schedule `n`, eventually for every `m` with `m ^ (d + 1) ≤ κ` and EVERY punctured
point `xStar : BitString (n κ)`, the real and ideal GGM PPRF distributions are
`(2 ^ m, (2 ^ m)⁻¹)`-indistinguishable against De Morgan circuits. -/
theorem eventually_circuitIndistinguishableAt_ggmPPRF
    {G : ∀ κ, PRG.Generator (BitString κ) (BitString (2 * κ))} {d : ℕ}
    (hG : PRG.IsSubexponentiallySecure G d)
    (hsize : PolynomiallyBounded fun κ => complexity interpretation ⇑(G κ))
    {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ (d + 1) ≤ κ → ∀ xStar : BitString (n κ),
      CircuitIndistinguishableAt ((n κ + 1) * κ) (2 ^ m) ((2 : ℝ≥0) ^ m)⁻¹
        (ggmPPRFRealWordDist (G κ) xStar) (ggmPPRFIdealWordDist (G κ) xStar) := by
  let ov (κ : ℕ) : ℕ :=
    2 + (n κ + 1) * κ * (n κ * complexity interpretation ⇑(G κ) + 1) + 2 * n κ
  have hovPoly : PolynomiallyBounded ov := by
    dsimp only [ov]
    fun_prop
  obtain ⟨C, e, hCe⟩ := polynomiallyBounded_iff_le.mp hovPoly
  have hroot : ∀ᶠ κ in atTop, ov κ ≤ 2 ^ Nat.nthRoot (d + 1) κ :=
    (Nat.eventually_mul_pow_le_two_pow_nthRoot (Nat.succ_pos d) C e).mono fun κ hκ =>
      (hCe κ).trans hκ
  have hshift := Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 2 2
  filter_upwards [hG, hroot, hshift] with κ hGκ hκov hκshift m hm xStar
  let r := max m (Nat.nthRoot (d + 1) κ)
  have hrpow : r ^ (d + 1) ≤ κ := by
    rcases le_total m (Nat.nthRoot (d + 1) κ) with hle | hle
    · simpa only [r, max_eq_right hle] using Nat.pow_nthRoot_le (Or.inl (Nat.succ_pos d).ne')
    · simpa only [r, max_eq_left hle] using hm
  have hM : (2 * r + 2) ^ d ≤ κ := hκshift r hrpow
  have hov_r : ov κ ≤ 2 ^ r :=
    hκov.trans (Nat.pow_le_pow_right (by omega) (le_max_right m _))
  obtain ⟨hsz, hadv⟩ := subexp_budget_absorb (r := r) (le_max_left m _)
    (show 2 + (n κ + 1) * κ * (n κ * complexity interpretation ⇑(G κ) + 1) ≤ 2 ^ r by
      dsimp only [ov] at hov_r
      omega)
    (show 2 * n κ ≤ 2 ^ r by
      dsimp only [ov] at hov_r
      omega)
  have hsec := (hGκ (2 * r + 2) hM).of_admissible
    (fun A (hA : PRG.IsCircuitTest _ A) =>
      let ⟨f, hf, hEq⟩ := hA
      ⟨f, hf.trans (by omega : 2 ^ m + 2 +
        (n κ + 1) * κ * (n κ * complexity interpretation ⇑(G κ) + 1) ≤ 2 ^ (2 * r + 2)), hEq⟩)
  refine (circuitIndistinguishableAt_ggmPPRF (G κ) hsec xStar).mono le_rfl ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hadv

/-- **Sub-exponential selective circuit security of the GGM puncturable PRF** at reciprocal exponent
`d + 1` for any schedule of punctured points `xStar : ∀ κ, BitString (n κ)`. -/
theorem subExpCircuitIndistinguishableWithExp_ggmPPRF
    {G : ∀ κ, PRG.Generator (BitString κ) (BitString (2 * κ))} {d : ℕ}
    (hG : PRG.IsSubexponentiallySecure G d)
    (hsize : PolynomiallyBounded fun κ => complexity interpretation ⇑(G κ))
    {n : ℕ → ℕ} (hn : PolynomiallyBounded n) (xStar : ∀ κ, BitString (n κ)) :
    SubExpCircuitIndistinguishableWithExp (d + 1) (fun κ => (n κ + 1) * κ)
      (fun κ => ggmPPRFRealWordDist (G κ) (xStar κ))
      (fun κ => ggmPPRFIdealWordDist (G κ) (xStar κ)) := by
  refine ⟨Nat.succ_pos d,
    fun κ bs hbs => (length_of_mem_support_ggmPPRFRealWordDist hbs).le,
    fun κ bs hbs => (length_of_mem_support_ggmPPRFIdealWordDist hbs).le, ?_⟩
  filter_upwards [eventually_circuitIndistinguishableAt_ggmPPRF hG hsize hn] with κ hκ m hm
  exact hκ m hm (xStar κ)

/-- Existential-exponent sub-exponential selective circuit security of the GGM puncturable PRF. -/
theorem subExpCircuitIndistinguishable_ggmPPRF
    {G : ∀ κ, PRG.Generator (BitString κ) (BitString (2 * κ))} {d : ℕ}
    (hG : PRG.IsSubexponentiallySecure G d)
    (hsize : PolynomiallyBounded fun κ => complexity interpretation ⇑(G κ))
    {n : ℕ → ℕ} (hn : PolynomiallyBounded n) (xStar : ∀ κ, BitString (n κ)) :
    SubExpCircuitIndistinguishable (fun κ => (n κ + 1) * κ)
      (fun κ => ggmPPRFRealWordDist (G κ) (xStar κ))
      (fun κ => ggmPPRFIdealWordDist (G κ) (xStar κ)) :=
  (subExpCircuitIndistinguishableWithExp_ggmPPRF hG hsize hn xStar).subExp

/-! ### Instantiation from `PRG.SubExpNC0PRG` -/

/-- Word-level agreement between `GGM.evalBits G` and `GGM.eval gen` whenever `gen` agrees with
`G` on `κ`-bit seeds. -/
theorem ofFn_ggmEvalBits_eq_eval {κ n : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) {gen : List Bool → List Bool}
    (hgen : ∀ s : BitString κ, gen (List.ofFn s) = List.ofFn (G s))
    (seed : BitString κ) (x : BitString n) :
    List.ofFn (GGM.evalBits G seed x) = GGM.eval gen (List.ofFn seed) (List.ofFn x) := by
  induction n generalizing seed with
  | zero => rfl
  | succ n ih =>
    have hchild : List.ofFn (BitString.block (G seed) (finTwoEquiv.symm (x 0))) =
        GGM.child gen (List.ofFn seed) (x 0) := by
      have h1 := GGM.ofFn_evalBits G seed (fun _ : Fin 1 => x 0)
      have hseed : (fun i : Fin κ => (List.ofFn seed).getD i.val false) = seed :=
        BitString.ofList_ofFn seed
      simpa [GGM.evalBits_succ, GGM.child, GGM.listGenerator, hseed, hgen seed] using h1
    rw [GGM.evalBits_succ, List.ofFn_succ, GGM.eval_cons, ← hchild]
    exact ih (BitString.block (G seed) (finTwoEquiv.symm (x 0))) (Fin.tail x)

/-- Uniform polynomial-time evaluation of the GGM tree built from `G.doublingWord`. -/
theorem computableInPolyTime_ggmEval_doublingWord (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun p : List Bool × List Bool => GGM.eval G.doublingWord p.1 p.2)
      (encProd encBits encBits) encBits :=
  GGM.computableInPolyTime_eval G.computableInPolyTime_doublingWord

/-- **Uniform-in-`xStar` sub-exponential GGM puncturable PRF from `PRG.SubExpNC0PRG`**:
every `PRG.SubExpNC0PRG` yields a reciprocal exponent `d > 0` at which the GGM PPRF over
`G.doublingGen` is uniformly selectively circuit-indistinguishable across all punctured points
`xStar : BitString (n κ)` for any polynomially bounded `n`. -/
theorem eventually_circuitIndistinguishableAt_ggmPPRF_of_subExpNC0PRG {G : PRG.NC0PRGFamily}
    (hG : PRG.SubExpNC0PRG G) {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    ∃ d : ℕ, 0 < d ∧
      ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ → ∀ xStar : BitString (n κ),
        CircuitIndistinguishableAt ((n κ + 1) * κ) (2 ^ m) ((2 : ℝ≥0) ^ m)⁻¹
          (ggmPPRFRealWordDist (G.doublingGen κ) xStar)
          (ggmPPRFIdealWordDist (G.doublingGen κ) xStar) := by
  obtain ⟨d, _, hsec⟩ := hG.exists_isSubexponentiallySecure_doublingGen
  exact ⟨d + 1, Nat.succ_pos d,
    eventually_circuitIndistinguishableAt_ggmPPRF hsec
      G.polynomiallyBounded_complexity_doublingGen hn⟩

/-- **Sub-exponential selective circuit security of the GGM puncturable PRF from
`PRG.SubExpNC0PRG`**: for any polynomially bounded input-length schedule `n` and punctured point
family `xStar`, the GGM PPRF instantiated with `G.doublingGen` is
`SubExpCircuitIndistinguishable`. -/
theorem subExpCircuitIndistinguishable_ggmPPRF_of_subExpNC0PRG {G : PRG.NC0PRGFamily}
    (hG : PRG.SubExpNC0PRG G) {n : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (xStar : ∀ κ, BitString (n κ)) :
    SubExpCircuitIndistinguishable (fun κ => (n κ + 1) * κ)
      (fun κ => ggmPPRFRealWordDist (G.doublingGen κ) (xStar κ))
      (fun κ => ggmPPRFIdealWordDist (G.doublingGen κ) (xStar κ)) := by
  obtain ⟨_, _, hsec⟩ := hG.exists_isSubexponentiallySecure_doublingGen
  exact subExpCircuitIndistinguishable_ggmPPRF hsec
    G.polynomiallyBounded_complexity_doublingGen hn xStar

end Cslib.Crypto.PuncturablePRF
