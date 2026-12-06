/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost
public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit.OfCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import CslibFrontier.Computability.MCSP.Restrictions
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Circuit.Boolean.MajorityNonlinear
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonlinear and full-`B₂` circuit lower bounds for sparse functions and MCSP

We prove two unconditional lower bounds for any sufficiently sparse Boolean function `f` on `n`
bits with `(acceptingTables f).card ≤ 2 ^ B`:

1. **Nonlinear / multiplicative complexity bound (`n - 1 - B`)**: Over any Boolean basis of fan-in
   at most two (including the full binary basis `B₂` and the Zhegalkin basis `{⊕, ∧, 1}`), every
   circuit computing `f` with `∃ x, f x = true` has at least `n - 1 - B` nonaffine gates
   (`le_nonlinearCost_add_one_add_of_sparse`, `le_multiplicativeComplexity_add_one_add_of_sparse`).
   This applies `Circuit.exists_fourierCoeff_signVal_eval_eq_intCast_div_two_pow_nonlinearCost` to
   the degree-zero Fourier coefficient `𝔼 x, signVal (f x) = 1 - 2 * |acceptingTables f| / 2 ^ n`,
   whose 2-adic denominator must divide `2 ^ nonlinearCost`.

2. **Full-`B₂` binary-gate bound (`(4 / 3) n - (4 / 3) B - 1`)**: Over `fullSignature 2 Bool`,
   charging `1` per genuinely two-variable gate (`SemiCircuit.binaryB2Cost`: all `8` AND-type
   gates, XOR, and XNOR; constants and unary operations/negations free), any circuit accepting
   both constant truth tables `(fun _ => false)` and `(fun _ => true)` satisfies
   `a + 3 * ℓ + 1 + 2 * B ≥ 2 * n`, where `a` counts nonaffine gates and `ℓ` counts affine
   binary (`XOR`/`XNOR`) gates. Combining `2 * a + (a + 3 * ℓ) ≥ 4 * n - 4 * B - 3` gives
   `4 * n ≤ 3 * C.program.cost SemiCircuit.binaryB2Cost + 3 + 4 * B`
   (`four_mul_le_three_mul_binaryB2Cost_of_sparse_corners`,
   `four_mul_le_three_mul_size_of_sparse_corners`).

Specializing to `n = 2 ^ m` yields unconditional `N - 1 - B` multiplicative-complexity and
`(4 / 3) N - (4 / 3) B - 1` full-`B₂` lower bounds for `mcspSquare m` (`1 ≤ m`) and for every
separator of `Gap-MCSP[s₁, s₂]` with `1 ≤ s₁ m` (in particular every exact `MCSP[s]` slice).

## Main results

* `Cslib.MCSP.FullBinaryLowerBound.le_nonlinearCost_add_one_add_of_sparse`: `n - 1 - B` nonaffine
  gates for any nonempty sparse Boolean function over any fan-in-≤2 basis.
* `Cslib.MCSP.FullBinaryLowerBound.le_multiplicativeComplexity_add_one_add_of_sparse`: `n - 1 - B`
  conjunction gates over `{⊕, ∧, 1}`.
* `Cslib.MCSP.FullBinaryLowerBound.four_mul_le_three_mul_binaryB2Cost_of_sparse_corners`:
  `(4 / 3) n - (4 / 3) B - 1` binary `B₂` gates for sparse functions accepting both corners.
* `Cslib.MCSP.FullBinaryLowerBound.four_mul_le_three_mul_size_of_sparse_corners`: total-size
  variant over `fullSignature 2 Bool`.
* `Cslib.MCSP.FullBinaryLowerBound.gapMCSP_separator_nonlinearCost_ge`,
  `Cslib.MCSP.FullBinaryLowerBound.gapMCSP_separator_b2_binaryCost_ge`: unconditional `N - 1 - B`
  nonlinear and `(4 / 3) N - (4 / 3) B - 1` full-`B₂` lower bounds for `Gap-MCSP` separators.
* `Cslib.MCSP.FullBinaryLowerBound.mcspSquare_nonlinearCost_ge`,
  `Cslib.MCSP.FullBinaryLowerBound.mcspSquare_multiplicativeComplexity_ge`,
  `Cslib.MCSP.FullBinaryLowerBound.mcspSquare_b2_binaryCost_ge`,
  `Cslib.MCSP.FullBinaryLowerBound.mcspSquare_b2_size_ge`: specializations to `mcspSquare m`.
-/

public section

namespace Cslib.MCSP.FullBinaryLowerBound

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP.Restrictions Cslib.BitString Finset

universe u

section FourierNonlinear

private theorem expect_signVal_eq {n : ℕ} (f : BitString n → Bool) :
    Finset.univ.expect (fun x => signVal (f x)) =
      ((2 ^ n : ℝ) - 2 * ((acceptingTables f).card : ℝ)) / (2 : ℝ) ^ n := by
  have hcard : (Finset.univ : Finset (BitString n)).card = 2 ^ n := by simp
  have hf : acceptingTables f = Finset.univ.filter fun x => f x = true := by
    ext x; simp [mem_acceptingTables]
  have hsum : ∑ x : BitString n, signVal (f x) =
      (2 ^ n : ℝ) - 2 * ((acceptingTables f).card : ℝ) := by
    have hsplit : ∑ x : BitString n, signVal (f x) =
        ∑ x : BitString n, ((1 : ℝ) - 2 * (if f x then (1 : ℝ) else 0)) := by
      refine sum_congr rfl fun x _ => ?_
      cases f x <;> norm_num [signVal]
    rw [hsplit, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one, ← mul_sum,
      hf, Finset.card_filter]
    push_cast
    ring
  rw [Finset.expect_eq_sum_div_card, hcard, Nat.cast_pow, Nat.cast_ofNat, hsum]

/-- A nonempty sparse Boolean function on `n` bits with at most `2 ^ B` accepted inputs requires at
least `n - 1 - B` nonaffine gates over any Boolean basis of fan-in at most two. All affine gates
and arbitrary wire reuse are free. -/
theorem le_nonlinearCost_add_one_add_of_sparse
    {σ : Signature.{u}} {n m B : ℕ} (c : Circuit σ n m) (I : Interpretation σ Bool)
    (hArity : ∀ op, σ.Arity op ≤ 2) (j : Fin m) (f : BitString n → Bool)
    (hEval : ∀ x, c.eval I x j = f x)
    (hNonempty : ∃ x, f x = true) (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    n ≤ c.program.cost (Boolean.nonlinearCost I) + 1 + B := by
  obtain ⟨z, hz⟩ := c.exists_fourierCoeff_signVal_eval_eq_intCast_div_two_pow_nonlinearCost
    I hArity j ∅
  have hfun : (fun x => signVal (c.eval I x j)) = fun x => signVal (f x) := by
    funext x; rw [hEval x]
  rw [hfun, fourierCoeff_empty] at hz
  change Finset.univ.expect (fun x => signVal (f x)) = _ at hz
  rw [expect_signVal_eq] at hz
  set k := c.program.cost (Boolean.nonlinearCost I)
  set card := (acceptingTables f).card
  have hmulR : (((2 ^ n : ℤ) - 2 * (card : ℤ) : ℤ) : ℝ) * ((2 ^ k : ℤ) : ℝ) =
      (z : ℝ) * ((2 ^ n : ℤ) : ℝ) := by
    have hdiv := (div_eq_div_iff (by positivity : (2 : ℝ) ^ n ≠ 0)
      (by positivity : (2 : ℝ) ^ k ≠ 0)).mp hz
    cast_linarith
  have hmulZ : ((2 ^ n : ℤ) - 2 * (card : ℤ)) * 2 ^ k = z * 2 ^ n := by exact_mod_cast hmulR
  have hdvdZ : (2 : ℤ) ^ n ∣ 2 * (card : ℤ) * 2 ^ k := ⟨2 ^ k - z, by linarith⟩
  have hdvd : 2 ^ n ∣ card * 2 ^ (k + 1) := by
    have hz' : (2 ^ n : ℤ) ∣ ((card * 2 ^ (k + 1) : ℕ) : ℤ) := by
      push_cast
      have hre : (card : ℤ) * (2 ^ k * 2) = 2 * (card : ℤ) * 2 ^ k := by ring
      simpa only [pow_succ, hre] using hdvdZ
    exact_mod_cast hz'
  obtain ⟨x0, hx0⟩ := hNonempty
  have hpos : 0 < card := Finset.card_pos.mpr ⟨x0, mem_acceptingTables.mpr hx0⟩
  have hval := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero hpos.ne' (pow_ne_zero (k + 1) (by decide)))).mp hdvd
  rw [Nat.factorization_mul hpos.ne' (pow_ne_zero (k + 1) (by decide)),
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two] at hval
  have hle_B : card.factorization 2 ≤ B := by
    have hord : 2 ^ (card.factorization 2) ≤ 2 ^ B :=
      (Nat.le_of_dvd hpos (Nat.ordProj_dvd card 2)).trans hSparse
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hord
  omega

/-- Over the Zhegalkin basis `{⊕, ∧, 1}`, any nonempty sparse Boolean function on `n` bits with at
most `2 ^ B` accepted inputs has multiplicative complexity at least `n - 1 - B`. -/
theorem le_multiplicativeComplexity_add_one_add_of_sparse {n B : ℕ} (f : BitString n → Bool)
    (hNonempty : ∃ x, f x = true) (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    n ≤ Zhegalkin.multiplicativeComplexity (single f) + 1 + B := by
  obtain ⟨c, hc, hcost⟩ := Zhegalkin.exists_computes_cost_eq_multiplicativeComplexity (single f)
  have h := le_nonlinearCost_add_one_add_of_sparse c Zhegalkin.interpretation
    (fun op => by cases op <;> decide) 0 f (fun x => congrFun (hc x) 0) hNonempty hSparse
  rwa [Zhegalkin.nonlinearCost_eq_andCost, hcost] at h

end FourierNonlinear

section FullBinaryAccounting

private theorem isAffine_of_fin2_xor {f : (Fin 2 → Bool) → Bool}
    (hxor : (f ![false, false] ^^ f ![false, true] ^^ f ![true, false] ^^ f ![true, true]) =
      false) : IsAffine f := by
  intro x y z
  have hvec (w : Fin 2 → Bool) : w = ![w 0, w 1] := funext fun i => by fin_cases i <;> rfl
  conv_lhs => rw [hvec (x + y + z)]
  rw [hvec x, hvec y, hvec z]
  clear hvec
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    cases hz0 : z 0 <;> cases hz1 : z 1 <;>
    cases h00 : f ![false, false] <;> cases h01 : f ![false, true] <;>
    cases h10 : f ![true, false] <;> cases h11 : f ![true, true] <;>
    simp_all [Pi.add_apply, Bool.add_eq_xor]

private theorem isAffine_of_binaryB2Cost_eq_zero {f : (Fin 2 → Bool) → Bool}
    (hzero : SemiCircuit.binaryB2Cost (.fn f) = 0) : IsAffine f := by
  dsimp only [SemiCircuit.binaryB2Cost] at hzero
  split_ifs at hzero with hdep
  refine isAffine_of_fin2_xor ?_
  rcases hdep with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [← h0, ← h1]; cases f ![false, false] <;> cases f ![true, false] <;> rfl
  · rw [← h0, ← h1]; cases f ![false, false] <;> cases f ![false, true] <;> rfl

private def xorB2Cost (op : (fullSignature 2 Bool).Op) : ℕ :=
  SemiCircuit.binaryB2Cost op - Boolean.nonlinearCost fullInterpretation op

private theorem nonlinearCost_le_binaryB2Cost (op : (fullSignature 2 Bool).Op) :
    Boolean.nonlinearCost fullInterpretation op ≤ SemiCircuit.binaryB2Cost op := by
  cases op with
  | con b =>
    have haff : IsAffine (fullInterpretation (k := 2) (.con b)) :=
      isAffine_const (by decide) b
    simp [Boolean.nonlinearCost, haff]
  | fn f =>
    by_cases hb : SemiCircuit.binaryB2Cost (.fn f) = 0
    · have haff : IsAffine (fullInterpretation (k := 2) (.fn f)) :=
        isAffine_of_binaryB2Cost_eq_zero hb
      simp [Boolean.nonlinearCost, haff]
    · have hb1 : SemiCircuit.binaryB2Cost (.fn f) = 1 := by
        have hle := SemiCircuit.binaryB2Cost_le_one (.fn f)
        omega
      rw [hb1]
      dsimp only [Boolean.nonlinearCost]
      split_ifs <;> omega

private theorem program_cost_nonlinear_add_xor {n g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) :
    p.cost (Boolean.nonlinearCost fullInterpretation) + p.cost xorB2Cost =
      p.cost SemiCircuit.binaryB2Cost := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [Program.cost_gate]
    have hop := nonlinearCost_le_binaryB2Cost line.op
    dsimp only [xorB2Cost]
    omega

private noncomputable def selectedPinsFin2 (f : (Fin 2 → Bool) → Bool) (x : Fin 2 → Bool) :
    Finset (Fin 2) :=
  open scoped Classical in
  if ∀ y, f y = f x then ∅
  else if ∀ b, f ![x 0, b] = f x then {0}
  else if ∀ a, f ![a, x 1] = f x then {1}
  else Finset.univ

private noncomputable def selectedPinsB2 :
    (op : (fullSignature 2 Bool).Op) →
      (Fin ((fullSignature 2 Bool).Arity op) → Bool) →
      Finset (Fin ((fullSignature 2 Bool).Arity op))
  | .con _, _ => ∅
  | .fn f, x => selectedPinsFin2 f x

private theorem agrees_of_selectedPinsFin2 (f : (Fin 2 → Bool) → Bool)
    (x y : Fin 2 → Bool) (h : ∀ a ∈ selectedPinsFin2 f x, y a = x a) : f y = f x := by
  classical
  dsimp only [selectedPinsFin2] at h
  split_ifs at h with hc h0 h1
  · exact hc y
  · have hy0 : y 0 = x 0 := h 0 (Finset.mem_singleton_self 0)
    have hy : y = ![x 0, y 1] := funext fun i => by fin_cases i <;> [exact hy0; rfl]
    rw [hy]; exact h0 (y 1)
  · have hy1 : y 1 = x 1 := h 1 (Finset.mem_singleton_self 1)
    have hy : y = ![y 0, x 1] := funext fun i => by fin_cases i <;> [rfl; exact hy1]
    rw [hy]; exact h1 (y 0)
  · have hy : y = x := funext fun a => h a (Finset.mem_univ a)
    rw [hy]

private theorem agrees_of_selectedPinsB2 (op : (fullSignature 2 Bool).Op)
    (x y : Fin ((fullSignature 2 Bool).Arity op) → Bool)
    (h : ∀ a ∈ selectedPinsB2 op x, y a = x a) :
    fullInterpretation op y = fullInterpretation op x := by
  cases op with
  | con _ => rfl
  | fn f => exact agrees_of_selectedPinsFin2 f x y h

private noncomputable def argumentStatesB2 {W : Type*} [DecidableEq W]
    (op : (fullSignature 2 Bool).Op) (sources : Fin ((fullSignature 2 Bool).Arity op) → W)
    (x : Fin ((fullSignature 2 Bool).Arity op) → Bool) : Finset (W × Bool) :=
  (selectedPinsB2 op x).image fun a => (sources a, x a)

private theorem card_argumentStatesB2_le {W : Type*} [DecidableEq W]
    (op : (fullSignature 2 Bool).Op) (sources : Fin ((fullSignature 2 Bool).Arity op) → W)
    (x : Fin ((fullSignature 2 Bool).Arity op) → Bool) :
    (argumentStatesB2 op sources x).card ≤ 2 := by
  cases op with
  | con _ =>
    exact Finset.card_image_le.trans ((Finset.card_le_univ (∅ : Finset (Fin 0))).trans (by simp))
  | fn f =>
    exact Finset.card_image_le.trans ((Finset.card_le_univ (selectedPinsFin2 f x)).trans (by simp))

private theorem exists_majority_corner_of_nonaffine {f : (Fin 2 → Bool) → Bool} (h : ¬ IsAffine f) :
    ∃ (b : Bool) (z₀ : Fin 2 → Bool), ∀ z, f z = b ↔ z ≠ z₀ := by
  have hxor : (f ![false, false] ^^ f ![false, true] ^^ f ![true, false] ^^ f ![true, true]) =
      true := by
    cases hb : f ![false, false] ^^ f ![false, true] ^^ f ![true, false] ^^ f ![true, true]
    · exact False.elim (h (isAffine_of_fin2_xor hb))
    · rfl
  let maj := if f ![false, false] = f ![false, true] then f ![false, false] else f ![true, false]
  let z₀ : Fin 2 → Bool := ![decide (f ![false, false] = f ![false, true]),
    decide (if f ![false, false] = f ![false, true] then f ![true, false] = maj
      else f ![false, false] = maj)]
  refine ⟨maj, z₀, fun z => ?_⟩
  have hvec : z = ![z 0, z 1] := funext fun i => by fin_cases i <;> rfl
  rw [hvec]
  cases hz0 : z 0 <;> cases hz1 : z 1 <;>
    cases h00 : f ![false, false] <;> cases h01 : f ![false, true] <;>
    cases h10 : f ![true, false] <;> cases h11 : f ![true, true] <;>
    simp_all [maj, z₀, funext_iff, Fin.forall_fin_two]

private theorem card_selectedPinsFin2_le_one_of_eq_maj {f : (Fin 2 → Bool) → Bool}
    (b : Bool) (z₀ : Fin 2 → Bool) (hmaj : ∀ z, f z = b ↔ z ≠ z₀)
    {z : Fin 2 → Bool} (hz : f z = b) : (selectedPinsFin2 f z).card ≤ 1 := by
  classical
  have hne : z ≠ z₀ := (hmaj z).mp hz
  dsimp only [selectedPinsFin2]
  split_ifs with hc h0 h1
  · simp
  · simp
  · simp
  · exfalso
    have hdiff : z 0 ≠ z₀ 0 ∨ z 1 ≠ z₀ 1 := by
      by_contra hboth
      push Not at hboth
      exact hne (funext fun i => by fin_cases i <;> [exact hboth.1; exact hboth.2])
    rcases hdiff with hd0 | hd1
    · exact h0 fun c => ((hmaj ![z 0, c]).mpr fun heq =>
        hd0 (congrFun heq 0)).trans hz.symm
    · exact h1 fun a => ((hmaj ![a, z 1]).mpr fun heq =>
        hd1 (congrFun heq 1)).trans hz.symm

private theorem card_argumentStatesB2_union_le_of_nonaffine {W : Type*} [DecidableEq W]
    {f : (Fin 2 → Bool) → Bool} (hna : ¬ IsAffine f) (sources : Fin 2 → W)
    (x y : Fin 2 → Bool) :
    (argumentStatesB2 (.fn f) sources x ∪ argumentStatesB2 (.fn f) sources y).card ≤
      if f x = f y then 2 else 3 := by
  obtain ⟨b, z₀, hmaj⟩ := exists_majority_corner_of_nonaffine hna
  have hone (z : Fin 2 → Bool) (hz : f z = b) : (argumentStatesB2 (.fn f) sources z).card ≤ 1 :=
    Finset.card_image_le.trans (card_selectedPinsFin2_le_one_of_eq_maj b z₀ hmaj hz)
  have hx := card_argumentStatesB2_le (.fn f) sources x
  have hy := card_argumentStatesB2_le (.fn f) sources y
  have hu := Finset.card_union_le (argumentStatesB2 (.fn f) sources x)
    (argumentStatesB2 (.fn f) sources y)
  by_cases hfx : f x = b <;> by_cases hfy : f y = b
  · have heq : f x = f y := hfx.trans hfy.symm
    have := hone x hfx; have := hone y hfy; simp only [heq, ↓reduceIte]; omega
  · have hne : f x ≠ f y := fun h => hfy (h ▸ hfx)
    have := hone x hfx; simp only [hne, ↓reduceIte]; omega
  · have hne : f x ≠ f y := fun h => hfx (h.trans hfy)
    have := hone y hfy; simp only [hne, ↓reduceIte]; omega
  · have hxz : x = z₀ := Classical.not_not.mp ((not_iff_not.mpr (hmaj x)).mp hfx)
    have hyz : y = z₀ := Classical.not_not.mp ((not_iff_not.mpr (hmaj y)).mp hfy)
    subst hxz hyz
    simp only [↓reduceIte, Finset.union_self]
    omega

private theorem coord_eq_of_proj_eq_of_not_const {f : (Fin 2 → Bool) → Bool} {g : Bool → Bool}
    {i : Fin 2} (hproj : ∀ w, f w = g (w i)) (hconst : ¬ ∃ c : Bool, ∀ w, f w = c)
    {x y : Fin 2 → Bool} (hxy : f x = f y) : x i = y i := by
  by_contra hne
  apply hconst
  refine ⟨f x, fun w => ?_⟩
  rw [hproj w]
  by_cases hwx : w i = x i
  · rw [hwx, ← hproj x]
  · have hwy : w i = y i := by
      cases hw : w i <;> cases hx : x i <;> cases hy : y i <;> simp_all
    rw [hwy, ← hproj y, ← hxy]

private theorem unary_selectedPinsFin2 {f : (Fin 2 → Bool) → Bool}
    (hzero : SemiCircuit.binaryB2Cost (.fn f) = 0) :
    ∀ x : Fin 2 → Bool, (selectedPinsFin2 f x).card ≤ 1 ∧
      ∀ y, f x = f y → selectedPinsFin2 f x = selectedPinsFin2 f y ∧
        ∀ a ∈ selectedPinsFin2 f x, x a = y a := by
  classical
  dsimp only [SemiCircuit.binaryB2Cost] at hzero
  split_ifs at hzero with hdep
  intro x
  by_cases hconst : ∃ c : Bool, ∀ w, f w = c
  · obtain ⟨c, hc⟩ := hconst
    have hsel (z : Fin 2 → Bool) : selectedPinsFin2 f z = ∅ := by
      have hz : ∀ w, f w = f z := fun w => (hc w).trans (hc z).symm
      dsimp only [selectedPinsFin2]; simp only [hz, forall_const, ↓reduceIte]
    simp [hsel]
  · have hnot : ∀ z : Fin 2 → Bool, ¬ ∀ w, f w = f z := fun z h => hconst ⟨f z, h⟩
    rcases hdep with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hrow : ∀ w b, f ![w 0, b] = f w := fun w b => by
        have hvec : w = ![w 0, w 1] := funext fun i => by fin_cases i <;> rfl
        conv_rhs => rw [hvec]
        cases hw0 : w 0 <;> cases hw1 : w 1 <;> cases b <;> simp only [h0, h1]
      have hsel (z : Fin 2 → Bool) : selectedPinsFin2 f z = {0} := by
        dsimp only [selectedPinsFin2]; simp only [hnot z, hrow z, forall_const, ↓reduceIte]
      refine ⟨by simp [hsel x], fun y hxy => ⟨(hsel x).trans (hsel y).symm, fun a ha => ?_⟩⟩
      rw [hsel x, Finset.mem_singleton] at ha; subst ha
      exact coord_eq_of_proj_eq_of_not_const (g := fun b => f ![b, false]) (i := 0)
        (fun w => (hrow w false).symm) hconst hxy
    · have hcol : ∀ w a, f ![a, w 1] = f w := fun w a => by
        have hvec : w = ![w 0, w 1] := funext fun i => by fin_cases i <;> rfl
        conv_rhs => rw [hvec]
        cases hw0 : w 0 <;> cases hw1 : w 1 <;> cases a <;> simp only [h0, h1]
      have hnorow : ∀ z, ¬ ∀ b, f ![z 0, b] = f z := fun z hz =>
        hconst ⟨f z, fun w => (hcol w (z 0)).symm.trans (hz (w 1))⟩
      have hsel (z : Fin 2 → Bool) : selectedPinsFin2 f z = {1} := by
        dsimp only [selectedPinsFin2]
        simp only [hnot z, hnorow z, hcol z, forall_const, ↓reduceIte]
      refine ⟨by simp [hsel x], fun y hxy => ⟨(hsel x).trans (hsel y).symm, fun a ha => ?_⟩⟩
      rw [hsel x, Finset.mem_singleton] at ha; subst ha
      exact coord_eq_of_proj_eq_of_not_const (g := fun b => f ![false, b]) (i := 1)
        (fun w => (hcol w false).symm) hconst hxy

private theorem card_argumentStatesB2_union_le_of_unary {W : Type*} [DecidableEq W]
    {f : (Fin 2 → Bool) → Bool} (hzero : SemiCircuit.binaryB2Cost (.fn f) = 0)
    (sources : Fin 2 → W) (x y : Fin 2 → Bool) :
    (argumentStatesB2 (.fn f) sources x ∪ argumentStatesB2 (.fn f) sources y).card ≤
      if f x = f y then 1 else 2 := by
  obtain ⟨hx1, hxeq⟩ := unary_selectedPinsFin2 hzero x
  obtain ⟨hy1, _⟩ := unary_selectedPinsFin2 hzero y
  have hcx : (argumentStatesB2 (.fn f) sources x).card ≤ 1 := Finset.card_image_le.trans hx1
  have hcy : (argumentStatesB2 (.fn f) sources y).card ≤ 1 := Finset.card_image_le.trans hy1
  by_cases hxy : f x = f y
  · obtain ⟨hsp, hag⟩ := hxeq y hxy
    have hsame : argumentStatesB2 (.fn f) sources x = argumentStatesB2 (.fn f) sources y := by
      change (selectedPinsFin2 f x).image (fun a => (sources a, x a)) =
        (selectedPinsFin2 f y).image (fun a => (sources a, y a))
      ext ⟨w, b⟩
      simp only [Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨a, ha, rfl, rfl⟩
        exact ⟨a, hsp ▸ ha, rfl, (hag a ha).symm⟩
      · rintro ⟨a, ha, rfl, rfl⟩
        have ha' : a ∈ selectedPinsFin2 f x := hsp.symm ▸ ha
        exact ⟨a, ha', rfl, hag a ha'⟩
    simp only [hxy, ↓reduceIte, hsame, Finset.union_self]
    exact hcy
  · simp only [hxy, ↓reduceIte]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hcx hcy)

private theorem card_argumentStatesB2_union_le {W : Type*} [DecidableEq W]
    (op : (fullSignature 2 Bool).Op) (sources : Fin ((fullSignature 2 Bool).Arity op) → W)
    (x y : Fin ((fullSignature 2 Bool).Arity op) → Bool) :
    (argumentStatesB2 op sources x ∪ argumentStatesB2 op sources y).card ≤
      (if fullInterpretation op x = fullInterpretation op y then 1 else 2) +
        Boolean.nonlinearCost fullInterpretation op + 3 * xorB2Cost op := by
  cases op with
  | con b => simp [argumentStatesB2, selectedPinsB2]
  | fn f =>
    by_cases haff : IsAffine f
    · have hnl : Boolean.nonlinearCost fullInterpretation (.fn f) = 0 := by
        have h' : IsAffine (fullInterpretation (k := 2) (.fn f)) := haff
        simp [Boolean.nonlinearCost, h']
      by_cases hzero : SemiCircuit.binaryB2Cost (.fn f) = 0
      · have hle := card_argumentStatesB2_union_le_of_unary hzero sources x y
        change (argumentStatesB2 (.fn f) sources x ∪ argumentStatesB2 (.fn f) sources y).card ≤
          (if f x = f y then 1 else 2) + Boolean.nonlinearCost fullInterpretation (.fn f) +
            3 * xorB2Cost (.fn f)
        omega
      · have hb1 : SemiCircuit.binaryB2Cost (.fn f) = 1 := by
          have := SemiCircuit.binaryB2Cost_le_one (.fn f); omega
        have hxor : xorB2Cost (.fn f) = 1 := by simp [xorB2Cost, hb1, hnl]
        have hu := Finset.card_union_le (argumentStatesB2 (.fn f) sources x)
          (argumentStatesB2 (.fn f) sources y)
        have hx := card_argumentStatesB2_le (.fn f) sources x
        have hy := card_argumentStatesB2_le (.fn f) sources y
        rw [hnl, hxor]
        split_ifs <;> omega
    · have hb1 : SemiCircuit.binaryB2Cost (.fn f) = 1 := by
        by_contra hb0
        have hb0' : SemiCircuit.binaryB2Cost (.fn f) = 0 := by
          have := SemiCircuit.binaryB2Cost_le_one (.fn f); omega
        exact haff (isAffine_of_binaryB2Cost_eq_zero hb0')
      have hnl : Boolean.nonlinearCost fullInterpretation (.fn f) = 1 := by
        have h' : ¬ IsAffine (fullInterpretation (k := 2) (.fn f)) := haff
        simp [Boolean.nonlinearCost, h']
      have hxor : xorB2Cost (.fn f) = 0 := by simp [xorB2Cost, hb1, hnl]
      have hle := card_argumentStatesB2_union_le_of_nonaffine haff sources x y
      change (argumentStatesB2 (.fn f) sources x ∪ argumentStatesB2 (.fn f) sources y).card ≤
        (if f x = f y then 1 else 2) + Boolean.nonlinearCost fullInterpretation (.fn f) +
          3 * xorB2Cost (.fn f)
      rw [hnl, hxor]
      split_ifs at hle ⊢ <;> omega

private def cornerValueB2 {n g : ℕ} (p : Program (fullSignature 2 Bool) n g) (b : Bool)
    (w : Wire n g) : Bool :=
  p.trace fullInterpretation (fun _ => b) w

private theorem cornerValueB2_gate {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (b : Bool) (k : Fin g) :
    cornerValueB2 p b (.gate k) = fullInterpretation (p.lines k).op
      (fun a => cornerValueB2 p b ((p.lines k).wires a)) :=
  Program.trace_gate p fullInterpretation (fun _ => b) k

private noncomputable def cornerArgumentsB2 {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (k : Fin g) (b : Bool) : Finset (Wire n g × Bool) :=
  argumentStatesB2 (p.lines k).op (p.lines k).wires
    (fun a => cornerValueB2 p b ((p.lines k).wires a))

private inductive NeededB2 {n g : ℕ} (p : Program (fullSignature 2 Bool) n g) (root : Wire n g) :
    Wire n g × Bool → Prop
  | output : NeededB2 p root (root, true)
  | argument {k : Fin g} {b : Bool} :
      NeededB2 p root (.gate k, cornerValueB2 p b (.gate k)) →
      ∀ a ∈ selectedPinsB2 (p.lines k).op (fun a => cornerValueB2 p b ((p.lines k).wires a)),
        NeededB2 p root ((p.lines k).wires a, cornerValueB2 p b ((p.lines k).wires a))

private noncomputable def neededStatesB2 {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (root : Wire n g) : Finset (Wire n g × Bool) :=
  open scoped Classical in Finset.univ.filter (NeededB2 p root)

private noncomputable def neededValuesB2 {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (root w : Wire n g) : Finset Bool :=
  open scoped Classical in Finset.univ.filter fun b => NeededB2 p root (w, b)

private noncomputable def cornerInputsB2 {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (root : Wire n g) (b : Bool) : Finset (Fin n) :=
  open scoped Classical in Finset.univ.filter fun i => NeededB2 p root (.input i, b)

private noncomputable def requestedArgumentsB2 {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (root : Wire n g) (k : Fin g) : Finset (Wire n g × Bool) :=
  open scoped Classical in
  (if NeededB2 p root (.gate k, cornerValueB2 p false (.gate k)) then
    cornerArgumentsB2 p k false else ∅) ∪
  (if NeededB2 p root (.gate k, cornerValueB2 p true (.gate k)) then
    cornerArgumentsB2 p k true else ∅)

private theorem card_requestedArgumentsB2_le {n g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) (root : Wire n g) (k : Fin g) :
    (requestedArgumentsB2 p root k).card ≤
      (neededValuesB2 p root (.gate k)).card +
        Boolean.nonlinearCost fullInterpretation (p.lines k).op +
        3 * xorB2Cost (p.lines k).op := by
  classical
  let v₀ := cornerValueB2 p false (.gate k)
  let v₁ := cornerValueB2 p true (.gate k)
  let S := neededValuesB2 p root (.gate k)
  have hv (b : Bool) : b ∈ S ↔ NeededB2 p root (.gate k, b) := by simp [S, neededValuesB2]
  have hUnion : (cornerArgumentsB2 p k false ∪ cornerArgumentsB2 p k true).card ≤
      (if v₀ = v₁ then 1 else 2) + Boolean.nonlinearCost fullInterpretation (p.lines k).op +
        3 * xorB2Cost (p.lines k).op := by
    simpa only [v₀, v₁, cornerArgumentsB2, cornerValueB2_gate] using
      card_argumentStatesB2_union_le (p.lines k).op (p.lines k).wires
        (fun a => cornerValueB2 p false ((p.lines k).wires a))
        (fun a => cornerValueB2 p true ((p.lines k).wires a))
  have hOne (b : Bool) : (cornerArgumentsB2 p k b).card ≤ 1 +
      Boolean.nonlinearCost fullInterpretation (p.lines k).op +
        3 * xorB2Cost (p.lines k).op := by
    have hself := card_argumentStatesB2_union_le (p.lines k).op (p.lines k).wires
      (fun a => cornerValueB2 p b ((p.lines k).wires a))
      (fun a => cornerValueB2 p b ((p.lines k).wires a))
    simp only [Finset.union_self, ↓reduceIte] at hself
    exact hself
  change ((if NeededB2 p root (.gate k, v₀) then cornerArgumentsB2 p k false else ∅) ∪
    (if NeededB2 p root (.gate k, v₁) then cornerArgumentsB2 p k true else ∅)).card ≤
    S.card + Boolean.nonlinearCost fullInterpretation (p.lines k).op +
      3 * xorB2Cost (p.lines k).op
  by_cases h0 : NeededB2 p root (.gate k, v₀) <;>
    by_cases h1 : NeededB2 p root (.gate k, v₁) <;>
    simp only [h0, h1, ↓reduceIte, Finset.union_empty, Finset.empty_union,
      Finset.card_empty, Nat.zero_le]
  · by_cases heq : v₀ = v₁
    · have hcard := Finset.card_pos.mpr ⟨v₀, (hv _).mpr h0⟩
      simp only [heq, ↓reduceIte] at hUnion; omega
    · have hset : ({v₀, v₁} : Finset Bool) ⊆ S := fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hv _).mpr h0
        · rw [Finset.mem_singleton.mp hb']; exact (hv _).mpr h1
      have hcard := Finset.card_le_card hset
      simp only [heq, ↓reduceIte] at hUnion
      rw [Finset.card_pair heq] at hcard
      omega
  · have hcard := Finset.card_pos.mpr ⟨v₀, (hv _).mpr h0⟩
    have := hOne false; omega
  · have hcard := Finset.card_pos.mpr ⟨v₁, (hv _).mpr h1⟩
    have := hOne true; omega

private theorem sum_program_cost_eq {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (w : (fullSignature 2 Bool).Op → ℕ) :
    ∑ k : Fin g, w (p.lines k).op = p.cost w := by
  induction p with
  | empty => simp
  | gate p line ih =>
    rw [Fin.sum_univ_castSucc, Program.cost_gate, ← ih]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Program.lines_gate_castSucc]
    · simp [Program.lines_gate_last]

private theorem card_cornerInputsB2_le {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (root : Wire n g) :
    (cornerInputsB2 p root false).card + (cornerInputsB2 p root true).card ≤
      p.cost (Boolean.nonlinearCost fullInterpretation) + 3 * p.cost xorB2Cost + 1 := by
  classical
  let allArgs := (Finset.univ : Finset (Fin g)).biUnion (requestedArgumentsB2 p root)
  have hSub : neededStatesB2 p root ⊆ insert (root, true) allArgs := by
    intro key hKey
    have hKey' : NeededB2 p root key := (Finset.mem_filter.mp hKey).2
    induction hKey' with
    | output => exact Finset.mem_insert_self ..
    | @argument k b h a ha =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨k, Finset.mem_univ _, ?_⟩
      have hArg : ((p.lines k).wires a, cornerValueB2 p b ((p.lines k).wires a)) ∈
          cornerArgumentsB2 p k b := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      cases b
      · simpa [requestedArgumentsB2, h] using Finset.mem_union_left _ hArg
      · simpa [requestedArgumentsB2, h] using Finset.mem_union_right _ hArg
  have hSize := Finset.card_le_card hSub
  have hDistinct : allArgs.card ≤ ∑ k : Fin g, (requestedArgumentsB2 p root k).card :=
    Finset.card_biUnion_le
  have hSum : (∑ k : Fin g, (requestedArgumentsB2 p root k).card) ≤
      (∑ k : Fin g, (neededValuesB2 p root (.gate k)).card) +
        p.cost (Boolean.nonlinearCost fullInterpretation) + 3 * p.cost xorB2Cost := by
    calc (∑ k : Fin g, (requestedArgumentsB2 p root k).card)
        ≤ ∑ k : Fin g, ((neededValuesB2 p root (.gate k)).card +
            Boolean.nonlinearCost fullInterpretation (p.lines k).op +
            3 * xorB2Cost (p.lines k).op) :=
          Finset.sum_le_sum fun k _ => card_requestedArgumentsB2_le p root k
      _ = (∑ k : Fin g, (neededValuesB2 p root (.gate k)).card) +
            ∑ k : Fin g, Boolean.nonlinearCost fullInterpretation (p.lines k).op +
            3 * ∑ k : Fin g, xorB2Cost (p.lines k).op := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [sum_program_cost_eq, sum_program_cost_eq]
  have hInsert := Finset.card_insert_le (root, true) allArgs
  have hCard := CornerCertificates.card_stateSet (NeededB2 p root)
  change (neededStatesB2 p root).card = (cornerInputsB2 p root false).card +
    (cornerInputsB2 p root true).card +
    ∑ k : Fin g, (neededValuesB2 p root (.gate k)).card at hCard
  omega

private theorem agrees_on_cornerInputsB2 {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (root : Wire n g) (b : Bool) (hRoot : cornerValueB2 p b root = true) (x : BitString n)
    (agree : ∀ i ∈ cornerInputsB2 p root b, x i = b) :
    p.trace fullInterpretation x root = true := by
  classical
  have hTrace : ∀ w, NeededB2 p root (w, cornerValueB2 p b w) →
      p.trace fullInterpretation x w = cornerValueB2 p b w := by
    intro w
    refine p.wire_induction (P := fun w => NeededB2 p root (w, cornerValueB2 p b w) →
      p.trace fullInterpretation x w = cornerValueB2 p b w) ?_ ?_ w
    · intro i hi
      exact agree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · intro k ih hNeed
      rw [Program.trace_gate, cornerValueB2_gate]
      exact agrees_of_selectedPinsB2 (p.lines k).op
        (fun a => cornerValueB2 p b ((p.lines k).wires a))
        (fun a => p.trace fullInterpretation x ((p.lines k).wires a))
        fun a ha => ih a (NeededB2.argument hNeed a ha)
  simpa [hRoot] using hTrace root (by simpa only [hRoot] using NeededB2.output)

private theorem two_mul_le_weighted_b2_of_sparse_corners {n B : ℕ} {f : BitString n → Bool}
    (C : Circuit (fullSignature 2 Bool) n 1) (hC : C.Computes fullInterpretation (single f))
    (hZero : f (fun _ => false) = true) (hOne : f (fun _ => true) = true)
    (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    2 * n ≤ C.program.cost (Boolean.nonlinearCost fullInterpretation) +
      3 * C.program.cost xorB2Cost + 1 + 2 * B := by
  have hBranch (b : Bool) (hb : f (fun _ => b) = true) :
      n ≤ (cornerInputsB2 C.program (C.outputs 0) b).card + B := by
    have hRoot : cornerValueB2 C.program b (C.outputs 0) = true := by
      change C.eval fullInterpretation (fun _ => b) 0 = true
      rw [congrFun (hC _) 0]; exact hb
    have hFree := card_univ_sdiff_le_of_accepts_agreeing hSparse (fun _ => b)
      (cornerInputsB2 C.program (C.outputs 0) b) fun x hx => by
      have ht := agrees_on_cornerInputsB2 C.program (C.outputs 0) b hRoot x hx
      change C.eval fullInterpretation x 0 = true at ht
      rwa [congrFun (hC x) 0] at ht
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin] at hFree
    omega
  have hFalse := hBranch false hZero
  have hTrue := hBranch true hOne
  have hInputs := card_cornerInputsB2_le C.program (C.outputs 0)
  omega

/-- Every circuit over the full binary basis `B₂` computing a sparse `n`-bit function that accepts
both constant inputs requires at least `(4 / 3) n - (4 / 3) B - 1` genuinely binary `B₂` gates
(`SemiCircuit.binaryB2Cost`: constants and unary operations/negations are free). -/
theorem four_mul_le_three_mul_binaryB2Cost_of_sparse_corners {n B : ℕ} {f : BitString n → Bool}
    (C : Circuit (fullSignature 2 Bool) n 1) (hC : C.Computes fullInterpretation (single f))
    (hZero : f (fun _ => false) = true) (hOne : f (fun _ => true) = true)
    (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    4 * n ≤ 3 * C.program.cost SemiCircuit.binaryB2Cost + 3 + 4 * B := by
  have hnl := le_nonlinearCost_add_one_add_of_sparse C fullInterpretation
    (fun op => by cases op <;> simp [fullSignature]) 0 f (fun x => congrFun (hC x) 0)
    ⟨fun _ => false, hZero⟩ hSparse
  have h2 := two_mul_le_weighted_b2_of_sparse_corners C hC hZero hOne hSparse
  have hsum := program_cost_nonlinear_add_xor C.program
  omega

/-- Every circuit over the full binary basis `B₂` computing a sparse `n`-bit function that accepts
both constant inputs has total size at least `(4 / 3) n - (4 / 3) B - 1`. -/
theorem four_mul_le_three_mul_size_of_sparse_corners {n B : ℕ} {f : BitString n → Bool}
    (C : Circuit (fullSignature 2 Bool) n 1) (hC : C.Computes fullInterpretation (single f))
    (hZero : f (fun _ => false) = true) (hOne : f (fun _ => true) = true)
    (hSparse : (acceptingTables f).card ≤ 2 ^ B) :
    4 * n ≤ 3 * C.size + 3 + 4 * B :=
  (four_mul_le_three_mul_binaryB2Cost_of_sparse_corners C hC hZero hOne hSparse).trans
    (by have := SemiCircuit.cost_binaryB2Cost_le_size C; omega)

end FullBinaryAccounting

section MCSP

private theorem card_accepting_le_of_rejects_noSet {s₂ : ℕ → ℕ} {m : ℕ}
    {F : BitString (2 ^ m) → Bool}
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false) :
    (acceptingTables F).card ≤ 2 ^ computableFunctionsLogBound m (s₂ m) := by
  have hsub : (↑(acceptingTables F) : Set (BitString (2 ^ m))) ⊆
      {T | (⟨m, T, s₂ m⟩ : Cslib.MCSP.Instance) ∈ Cslib.MCSP} := by
    intro T hT
    have hFT : F T = true := mem_acceptingTables.mp (Finset.mem_coe.mp hT)
    change complexity interpretation (single ((Cslib.MCSP.truthTable m).symm T)) ≤ s₂ m
    by_contra hlt
    have hno := hNo T (GapMCSP.ofFn_mem_noSet_iff.mpr (Nat.lt_of_not_ge hlt))
    rw [hno] at hFT
    cases hFT
  calc (acceptingTables F).card
      = (↑(acceptingTables F) : Set (BitString (2 ^ m))).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ ({T : BitString (2 ^ m) | (⟨m, T, s₂ m⟩ : Cslib.MCSP.Instance) ∈ Cslib.MCSP}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (computableFunctions m (s₂ m)).ncard := Cslib.MCSP.ncard_setOf_mem m (s₂ m)
    _ ≤ 2 ^ computableFunctionsLogBound m (s₂ m) := card_computableFunctions_le_two_pow m (s₂ m)

private theorem accepts_const_of_accepts_yesSet {s₁ : ℕ → ℕ} {m : ℕ} (hs₁ : 1 ≤ s₁ m)
    {F : BitString (2 ^ m) → Bool}
    (hYes : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.yesSet s₁ → F T = true)
    (b : Bool) : F (fun _ => b) = true := by
  apply hYes
  rw [GapMCSP.ofFn_mem_yesSet_iff]
  change complexity interpretation (single (fun _ : BitString m => b)) ≤ s₁ m
  rw [complexity_const]
  exact hs₁

/-- **Unconditional `N - B - 1` nonlinear-gate bound for `Gap-MCSP` separators**: over any
fan-in-≤2 Boolean basis (including full `B₂`), every circuit separating `Gap-MCSP[s₁, s₂]` at
input arity `m` with `1 ≤ s₁ m` has at least `2 ^ m - 1 - computableFunctionsLogBound m (s₂ m)`
nonaffine gates. Affine gates and wire reuse are free. -/
theorem gapMCSP_separator_nonlinearCost_ge {σ : Signature.{u}} {k : ℕ}
    {s₁ s₂ : ℕ → ℕ} {m : ℕ} (hs₁ : 1 ≤ s₁ m)
    (F : BitString (2 ^ m) → Bool)
    (hYes : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.yesSet s₁ → F T = true)
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false)
    (C : Circuit σ (2 ^ m) k) (I : Interpretation σ Bool) (hArity : ∀ op, σ.Arity op ≤ 2)
    (j : Fin k) (hEval : ∀ x, C.eval I x j = F x) :
    2 ^ m ≤ C.program.cost (Boolean.nonlinearCost I) + 1 +
      computableFunctionsLogBound m (s₂ m) :=
  le_nonlinearCost_add_one_add_of_sparse C I hArity j F hEval
    ⟨fun _ => false, accepts_const_of_accepts_yesSet hs₁ hYes false⟩
    (card_accepting_le_of_rejects_noSet hNo)

/-- **Unconditional `(4 / 3) N - (4 / 3) B - 1` full-`B₂` binary-gate bound for `Gap-MCSP`
separators**: over `fullSignature 2 Bool`, any circuit separating `Gap-MCSP[s₁, s₂]` at arity `m`
with `1 ≤ s₁ m` requires at least `(4 * 2 ^ m - 3 - 4 * B) / 3` genuinely binary `B₂` gates. -/
theorem gapMCSP_separator_b2_binaryCost_ge {s₁ s₂ : ℕ → ℕ} {m : ℕ} (hs₁ : 1 ≤ s₁ m)
    (F : BitString (2 ^ m) → Bool)
    (hYes : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.yesSet s₁ → F T = true)
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false)
    (C : Circuit (fullSignature 2 Bool) (2 ^ m) 1)
    (hC : C.Computes fullInterpretation (single F)) :
    4 * 2 ^ m ≤ 3 * C.program.cost SemiCircuit.binaryB2Cost + 3 +
      4 * computableFunctionsLogBound m (s₂ m) :=
  four_mul_le_three_mul_binaryB2Cost_of_sparse_corners C hC
    (accepts_const_of_accepts_yesSet hs₁ hYes false)
    (accepts_const_of_accepts_yesSet hs₁ hYes true)
    (card_accepting_le_of_rejects_noSet hNo)

/-- **Unconditional `N - 1 - B(m)` nonlinear-gate bound for `mcspSquare m`** over any Boolean
basis of fan-in at most two. -/
theorem mcspSquare_nonlinearCost_ge {σ : Signature.{u}} {k : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (C : Circuit σ (2 ^ m) k) (I : Interpretation σ Bool) (hArity : ∀ op, σ.Arity op ≤ 2)
    (j : Fin k) (hEval : ∀ x, C.eval I x j = mcspSquare m x) :
    2 ^ m ≤ C.program.cost (Boolean.nonlinearCost I) + 1 + descriptionBitBound m :=
  le_nonlinearCost_add_one_add_of_sparse C I hArity j (mcspSquare m) hEval
    ⟨fun _ => false, mcspSquare_constant_table m hm false⟩ (card_accepting_mcspSquare_le m)

/-- **Unconditional `N - 1 - B(m)` multiplicative-complexity bound for `mcspSquare m`** over the
Zhegalkin basis `{⊕, ∧, 1}`. -/
theorem mcspSquare_multiplicativeComplexity_ge {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m ≤ Zhegalkin.multiplicativeComplexity (single (mcspSquare m)) + 1 +
      descriptionBitBound m :=
  le_multiplicativeComplexity_add_one_add_of_sparse (mcspSquare m)
    ⟨fun _ => false, mcspSquare_constant_table m hm false⟩ (card_accepting_mcspSquare_le m)

/-- **Unconditional `(4 / 3) N - (4 / 3) B(m) - 1` full-`B₂` binary-gate bound for
`mcspSquare m`**, with constants and unary operations free. -/
theorem mcspSquare_b2_binaryCost_ge {m : ℕ} (hm : 1 ≤ m)
    (C : Circuit (fullSignature 2 Bool) (2 ^ m) 1)
    (hC : C.Computes fullInterpretation (single (mcspSquare m))) :
    4 * 2 ^ m ≤ 3 * C.program.cost SemiCircuit.binaryB2Cost + 3 + 4 * descriptionBitBound m :=
  four_mul_le_three_mul_binaryB2Cost_of_sparse_corners C hC
    (mcspSquare_constant_table m hm false) (mcspSquare_constant_table m hm true)
    (card_accepting_mcspSquare_le m)

/-- **Unconditional `(4 / 3) N - (4 / 3) B(m) - 1` full-`B₂` total-size bound for `mcspSquare m`**.
-/
theorem mcspSquare_b2_size_ge {m : ℕ} (hm : 1 ≤ m)
    (C : Circuit (fullSignature 2 Bool) (2 ^ m) 1)
    (hC : C.Computes fullInterpretation (single (mcspSquare m))) :
    4 * 2 ^ m ≤ 3 * C.size + 3 + 4 * descriptionBitBound m :=
  four_mul_le_three_mul_size_of_sparse_corners C hC
    (mcspSquare_constant_table m hm false) (mcspSquare_constant_table m hm true)
    (card_accepting_mcspSquare_le m)

end MCSP

end Cslib.MCSP.FullBinaryLowerBound
