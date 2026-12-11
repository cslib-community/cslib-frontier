/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.MajorityInnerProduct
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sign-rank exponential lower bounds for `THR_∞ ∘ THR_{poly}` and `THR_∞ ∘ SYM`

This module gives a self-contained formalization of the sign-rank lower-bound pipeline for
depth-two Boolean circuits whose top gate is an unrestricted real-weight linear threshold gate
(`THR_∞`), combining elementary `0/1` communication-matrix rank bounds proved here with Forster's
Hadamard sign-rank lower bound imported from `CslibFrontier.Computability.Communication.Forster`
(`Communication.card_le_signRank_sq_of_isHadamard` and
`Communication.two_pow_card_le_signRank_dotProduct_sq`, following [Forster2002] via
[SherstovWu2019, Section A.2]). The sign-rank-sum approach to depth-two threshold circuits is due
to Forster and Forster–Krause–Lokam–Mubarakzjanov–Schmitt–Simon (FST TCS 2001); the primary
circuit-complexity texts were not consulted for theorem-level locators, so the circuit statements
below are presented as self-contained formalizations in this library's exact models:

* **Conventions:** Linear threshold gates (`ltfEval` and `intLtfEval`) read `{0, 1}` Boolean
  inputs and accept ties (`θ ≤ ∑ j, w j * (g j).toNat`). Communication matrices
  `Communication.communicationMatrix ℝ g` have `{0, 1}` entries, whereas sign matrices
  `Communication.signMatrix ℝ f` have `{-1, +1}` entries (`-1` on `true`, `+1` on `false`, so
  `SignRepresents A f` requires `A x y < 0` on `true` and `0 < A x y` on `false`). Inner product
  modulo 2 is evaluated on `m + m` bits (`x ⬝ᵥ y`) and on every input length `n` via `ip2Slice n`
  (ignoring the last bit when `n` is odd). Bottom symmetric gates (`SymLitGate`) act on arbitrary
  signed literal multisets (`fanIn`, `wire`, `negated`, `symFn`), covering both bounded wire
  multiplicities (`maxBottomFanIn`) and simple signed-literal gates
  (`Function.Injective fun i => (g.wire i, g.negated i)`).

1. **General sign-rank bound for real threshold tops (`signRank_le_of_realThreshold`):**
   If `f : X → Y → Bool` on finite domains is computed by a real-weight linear threshold gate
   `decide (θ ≤ ∑ j, w j * (g j x y).toNat)` with arbitrary real weights `w : Fin s → ℝ` and
   threshold `θ : ℝ`, shifting `θ` downward by half the smallest positive deficit
   `min_{S < θ} (θ - S)` produces a real matrix strictly sign-representing `f` of rank at most
   `1 + ∑ j, (communicationMatrix ℝ (g j)).rank`. When each bottom gate `g j` is computed by a
   deterministic two-party protocol `p j` (`Communication.Protocol`), combining with
   `Protocol.rank_communicationMatrix_le_two_pow` yields
   `signRank f ≤ 1 + ∑ j, 2 ^ (p j).depth` (`signRank_le_of_realThreshold_protocol`).
2. **Communication-matrix rank bounds for bottom gates:**
   - Every symmetric Boolean gate on `k = k_L + k_R` signed input literals (`SymLitGate`) has
     communication-matrix rank at most `min k_L k_R + 1` (`rank_communicationMatrix_symLitGate_le`),
     and at most `min m₁ m₂ + 1` whenever no signed literal `(wire, polarity)` is repeated
     (`rank_communicationMatrix_symLitGate_le_of_injective`).
   - Every integer-weight linear threshold gate `intLtfEval w θ` with left/right `ℓ₁`-weights
     `W_L, W_R` reduces faithfully to a `SymLitGate` of fan-in `W_L + W_R` and therefore has
     communication-matrix rank at most `min W_L W_R + 1` (`rank_communicationMatrix_intLtfEval_le`).
3. **Exponential lower bounds on Hadamard matrices and `IP₂`:**
   Combining with `Forster.lean`'s Hadamard sign-rank bound gives
   `Fintype.card X ≤ (1 + ∑ j, (communicationMatrix ℝ (g j)).rank) ^ 2` for every Hadamard
   function (`card_le_realThreshold_rank_sum_sq_of_isHadamard`). For inner product modulo 2 on
   `m + m` bits:
   - Every `ThrOfSymGate (m + m)` computing `x ⬝ᵥ y` obeys
     `2 ^ m ≤ (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2`
     (`two_pow_le_thrOfSym_dotProduct_sq`), and when bottom gates have no repeated signed literals,
     `2 ^ ((m : ℝ) / 2) ≤ 1 + C.gateCount * (m + 1)`
     (`two_pow_half_le_thrOfSym_dotProduct_of_injective_lit`).
   - Every `ThrOfPolyThrGate (m + m)` computing `x ⬝ᵥ y` obeys
     `2 ^ ((m : ℝ) / 2) ≤ 1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1)`
     (`two_pow_half_le_thrOfPolyThr_dotProduct`), completing the depth-two threshold classification
     beside `MajorityInnerProduct.lean` (`MAJ ∘ THR`, `MAJ ∘ MAJ`, `THR_∞ ∘ AND`) and isolating
     dual-layer exponential weights (`THR_∞ ∘ THR_∞`) as the sole remaining open depth-two regime.
4. **Unconditional complexity-class separations:**
   `ip2Lang` is computed by a depth-2 `MOD_2 ∘ AND_2` circuit of size `n / 2 + 1`, placing it in
   `AC0Mod 2` (`ip2Lang_mem_AC0Mod_two`, hence in `TC0` by `AC0Mod_subset_TC0 2`), alongside
   `ip2Lang_mem_P`. Since `ip2Lang ∉ ThrOfSymClass` (`ip2Lang_notMem_thrOfSymClass`) and
   `MajOfMajClass, ThrOfAndClass ⊆ ThrOfPolyThrClass ⊆ ThrOfSymClass`, we obtain unconditional
   separations `P ⊄ THR_∞ ∘ SYM`, `AC⁰[2] ⊄ THR_∞ ∘ SYM`, and `TC⁰ ⊄ THR_∞ ∘ SYM` (and by
   `thrOfPolyThrClass_subset_thrOfSymClass`, the same against `THR_∞ ∘ THR_{poly}`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.SymLitGate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.SymLitGate.eval`: symmetric Boolean gate on signed
  input literals.
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfPolyThrGate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfPolyThrGate.eval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfPolyThrGate.maxBottomWeightL1`: depth-two
  unrestricted-real-weight threshold top over integer-weight LTF bottom gates (`THR_∞ ∘ THR_W`).
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfSymGate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfSymGate.eval`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfSymGate.maxBottomFanIn`: depth-two
  unrestricted-real-weight threshold top over symmetric literal bottom gates (`THR_∞ ∘ SYM`).
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfPolyThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfSymClass`: non-uniform polynomial-size language
  classes for `THR_∞ ∘ THR_{poly}` and `THR_∞ ∘ SYM`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.signRank_le_of_realThreshold`,
  `Cslib.Circuits.Boolean.WeightedThreshold.signRank_le_of_realThreshold_protocol`: general
  sign-rank upper bounds for unrestricted real-weight threshold tops.
* `Cslib.Circuits.Boolean.WeightedThreshold.rank_communicationMatrix_le_of_left_factor`,
  `Cslib.Circuits.Boolean.WeightedThreshold.rank_communicationMatrix_symLitGate_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.rank_communicationMatrix_symLitGate_le_of_injective`,
  `Cslib.Circuits.Boolean.WeightedThreshold.rank_communicationMatrix_intLtfEval_le`: sharp
  communication-matrix rank bounds for symmetric and integer-LTF bottom gates.
* `Cslib.Circuits.Boolean.WeightedThreshold.card_le_realThreshold_rank_sum_sq_of_isHadamard`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_thrOfSym_dotProduct_sq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_half_le_thrOfSym_dotProduct_of_injective_lit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_half_le_thrOfPolyThr_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_div_two_le_thrOfSym_ip2Slice_sq`:
  sign-rank exponential lower bounds on Hadamard matrices and `IP₂`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_thrOfPolyThrGate_of_depthTwo`: bridge from
  native `WeightedThreshold.depthTwo` with integer-weight bottom gates to `ThrOfPolyThrGate`.
* `Cslib.Circuits.Boolean.WeightedThreshold.majOfMajClass_subset_thrOfPolyThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thrOfAndClass_subset_thrOfPolyThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thrOfPolyThrClass_subset_thrOfSymClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.firstBitLang_mem_thrOfPolyThrClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.firstBitLang_mem_thrOfSymClass`:
  class inclusions and checked positive input-reading membership witnesses among depth-two
  threshold classes.
* `Cslib.Circuits.Boolean.WeightedThreshold.ip2Lang_mem_AC0Mod_two`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ip2Lang_notMem_thrOfSymClass`: membership of `ip2Lang`
  in `AC⁰[2]` and non-membership in `THR_∞ ∘ SYM`.
* `Cslib.Circuits.Boolean.WeightedThreshold.P_not_subset_thrOfSymClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.AC0Mod_two_not_subset_thrOfSymClass`,
  `Cslib.Circuits.Boolean.WeightedThreshold.TC0_not_subset_thrOfSymClass`: unconditional
  complexity-class separations.

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002] (imported Hadamard sign-rank bound via `Forster.lean`)
* [A. A. Sherstov and P. Wu, *Near-optimal lower bounds on the threshold degree and sign-rank of
  AC⁰*][SherstovWu2019] (Section A.2, source of `Forster.lean`'s Hadamard sign-rank bound)
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Matrix Filter Turing.MultiTapeTM

/-! ### 1. General sign-rank upper bound for unrestricted real threshold tops -/

/-- **General rank-sum sign-rank bound for unrestricted real threshold tops**: if
`f(x, y) = decide (θ ≤ ∑ j, w j * (g j x y).toNat)` for arbitrary real weights `w : Fin s → ℝ`
and threshold `θ : ℝ`, then shifting `θ` by half the smallest positive deficit gives a real matrix
strictly sign-representing `f` of rank at most `1 + ∑ j, (communicationMatrix ℝ (g j)).rank`. -/
theorem signRank_le_of_realThreshold {X Y : Type*} [Finite X] [Finite Y]
    {s : ℕ} (w : Fin s → ℝ) (θ : ℝ) (g : Fin s → X → Y → Bool) :
    Communication.signRank (fun x y => ltfEval w θ fun j => g j x y) ≤
      1 + ∑ j : Fin s, (Communication.communicationMatrix ℝ (g j)).rank := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let S (x : X) (y : Y) : ℝ := ∑ j : Fin s, w j * ((g j x y).toNat : ℝ)
  let negSet : Finset (X × Y) := univ.filter fun p => S p.1 p.2 < θ
  let δ : ℝ :=
    if hne : negSet.Nonempty then
      (negSet.image fun p => θ - S p.1 p.2).min' (hne.image _) / 2
    else 1
  have hδ_pos : 0 < δ := by
    simp only [δ]
    split_ifs with hne
    · have hmem := Finset.min'_mem (negSet.image fun p => θ - S p.1 p.2) (hne.image _)
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
      have hsp : S p.1 p.2 < θ := (mem_filter.mp hp).2
      linarith
    · norm_num
  have hδ_neg (x : X) (y : Y) (hneg : S x y < θ) : 2 * δ ≤ θ - S x y := by
    have hmem : (x, y) ∈ negSet := mem_filter.mpr ⟨mem_univ _, hneg⟩
    have hne : negSet.Nonempty := ⟨(x, y), hmem⟩
    simp only [δ, hne, dite_true]
    have hmin := Finset.min'_le (negSet.image fun p => θ - S p.1 p.2) (θ - S x y)
      (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩)
    linarith
  let C : Matrix X Y ℝ := Matrix.of fun _ _ => θ - δ
  let A : Matrix X Y ℝ := C - ∑ j : Fin s, w j • Communication.communicationMatrix ℝ (g j)
  have hA (x : X) (y : Y) : A x y = (θ - δ) - S x y := by
    simp only [A, C, S, Matrix.sub_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Communication.communicationMatrix_apply]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    cases g j x y <;> norm_num
  have hrep : Communication.SignRepresents A (fun x y => ltfEval w θ fun j => g j x y) := by
    rw [Communication.SignRepresents.iff_lt]
    intro x y
    rw [hA x y, ltfEval]
    change if decide (θ ≤ S x y) then (θ - δ) - S x y < 0 else 0 < (θ - δ) - S x y
    by_cases hle : θ ≤ S x y
    · simp only [hle, decide_true, ite_true]
      linarith
    · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
      have := hδ_neg x y (not_le.mp hle)
      linarith
  have hC : C.rank ≤ 1 := by
    have hCeq : C = Matrix.vecMulVec (fun _ : X => θ - δ) (fun _ : Y => (1 : ℝ)) := by
      ext x y
      simp only [C, Matrix.of_apply, Matrix.vecMulVec_apply, mul_one]
    exact hCeq ▸ Matrix.rank_vecMulVec_le _ _
  have hsum : (∑ j : Fin s, w j • Communication.communicationMatrix ℝ (g j)).rank ≤
      ∑ j : Fin s, (Communication.communicationMatrix ℝ (g j)).rank :=
    (Matrix.rank_finset_sum_le univ _).trans (sum_le_sum fun j _ => Matrix.rank_smul_le _ _)
  exact (Communication.signRank_le_rank hrep).trans
    ((Matrix.rank_sub_le _ _).trans (Nat.add_le_add hC hsum))

/-- **Sign-rank bound for real thresholds over deterministic communication protocols**: an
unrestricted real-weight threshold gate over `s` deterministic two-party protocols `p j` has
sign-rank at most `1 + ∑ j, 2 ^ (p j).depth`. -/
theorem signRank_le_of_realThreshold_protocol {X Y : Type*} [Finite X] [Finite Y]
    {s : ℕ} (w : Fin s → ℝ) (θ : ℝ) (p : Fin s → Communication.Protocol X Y Bool) :
    Communication.signRank (fun x y => ltfEval w θ fun j => (p j).run x y) ≤
      1 + ∑ j : Fin s, 2 ^ (p j).depth := by
  classical
  have := Fintype.ofFinite Y
  exact (signRank_le_of_realThreshold w θ fun j => (p j).run).trans
    (Nat.add_le_add_left
      (sum_le_sum fun _j _ => Communication.Protocol.rank_communicationMatrix_le_two_pow rfl) 1)

/-! ### 2. Depth-two circuit models (`THR_∞ ∘ SYM` and `THR_∞ ∘ THR_W`) -/

/-- A symmetric Boolean gate on `fanIn` signed input literals of `BitString n`: each literal wire
reads coordinate `wire i`, optionally negated when `negated i = true`, and `symFn` is applied to
the count of satisfied literals. -/
structure SymLitGate (n : ℕ) where
  /-- Number of literal inputs (wire fan-in) fed into the symmetric gate. -/
  fanIn : ℕ
  /-- Input coordinate read by each literal wire. -/
  wire : Fin fanIn → Fin n
  /-- Polarity of each literal wire (`true` negates the input bit). -/
  negated : Fin fanIn → Bool
  /-- Symmetric Boolean predicate evaluated on the number of satisfied literals. -/
  symFn : ℕ → Bool

/-- Evaluate a `SymLitGate` on a `BitString n`. -/
@[expose]
def SymLitGate.eval {n : ℕ} (g : SymLitGate n) (z : BitString n) : Bool :=
  g.symFn (∑ i : Fin g.fanIn, (if g.negated i then !z (g.wire i) else z (g.wire i)).toNat)

/-- A depth-two circuit with an unrestricted real-weight top threshold gate over integer-weight
linear threshold bottom gates (`THR_∞ ∘ THR_W`) on `n` input bits. -/
structure ThrOfPolyThrGate (n : ℕ) where
  /-- Number of bottom integer-weight linear threshold gates. -/
  gateCount : ℕ
  /-- Arbitrary real weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℝ
  /-- Arbitrary real threshold of the top gate (ties accepted). -/
  topThreshold : ℝ
  /-- Integer weights of each bottom threshold gate. -/
  bottomWeight : Fin gateCount → Fin n → ℤ
  /-- Integer threshold of each bottom gate (ties accepted). -/
  bottomThreshold : Fin gateCount → ℤ

/-- Evaluate a `ThrOfPolyThrGate` on a `BitString n`. -/
@[expose]
noncomputable def ThrOfPolyThrGate.eval {n : ℕ} (C : ThrOfPolyThrGate n) (z : BitString n) : Bool :=
  ltfEval C.topWeight C.topThreshold fun j =>
    intLtfEval (C.bottomWeight j) (C.bottomThreshold j) z

/-- Maximum `ℓ₁`-weight across bottom integer-weight threshold gates. -/
@[expose]
def ThrOfPolyThrGate.maxBottomWeightL1 {n : ℕ} (C : ThrOfPolyThrGate n) : ℕ :=
  univ.sup fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs

/-- A depth-two circuit with an unrestricted real-weight top threshold gate over symmetric Boolean
gates on signed input literals (`THR_∞ ∘ SYM`) on `n` input bits. -/
structure ThrOfSymGate (n : ℕ) where
  /-- Number of bottom symmetric gates. -/
  gateCount : ℕ
  /-- Arbitrary real weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℝ
  /-- Arbitrary real threshold of the top gate (ties accepted). -/
  topThreshold : ℝ
  /-- Bottom symmetric Boolean gates on signed input literals. -/
  bottomGate : Fin gateCount → SymLitGate n

/-- Evaluate a `ThrOfSymGate` on a `BitString n`. -/
@[expose]
noncomputable def ThrOfSymGate.eval {n : ℕ} (C : ThrOfSymGate n) (z : BitString n) : Bool :=
  ltfEval C.topWeight C.topThreshold fun j => (C.bottomGate j).eval z

/-- Maximum literal fan-in across bottom symmetric gates. -/
@[expose]
def ThrOfSymGate.maxBottomFanIn {n : ℕ} (C : ThrOfSymGate n) : ℕ :=
  univ.sup fun j : Fin C.gateCount => (C.bottomGate j).fanIn

/-- Non-uniform `THR_∞ ∘ THR_{poly}` language class: languages decided by `ThrOfPolyThrGate`
families with polynomially many bottom gates and polynomially bounded bottom `ℓ₁`-weights, and
completely unrestricted real top weights and threshold. -/
@[expose]
def ThrOfPolyThrClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : ThrOfPolyThrGate n, C.gateCount ≤ s n ∧ C.maxBottomWeightL1 ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-- Non-uniform `THR_∞ ∘ SYM` language class: languages decided by `ThrOfSymGate` families with
polynomially many bottom symmetric gates of polynomially bounded literal fan-in (subsuming both
simple literal subsets and polynomial wire multiplicities), and completely unrestricted real top
weights and threshold. -/
@[expose]
def ThrOfSymClass : Set (Set (List Bool)) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : ThrOfSymGate n, C.gateCount ≤ s n ∧ C.maxBottomFanIn ≤ s n ∧
      ∀ x : BitString n, List.ofFn x ∈ L ↔ C.eval x = true}

/-! ### 3. Communication-matrix rank bounds for symmetric and integer-LTF gates -/

/-- Fiber-factorization rank bound on Alice's side: if `g x y = h (τ x) y` with `τ x ∈ R`, then
`(communicationMatrix ℝ g).rank ≤ R.card`. -/
theorem rank_communicationMatrix_le_of_left_factor {X Y ι : Type*} [Finite Y]
    (R : Finset ι) (τ : X → ι) (hτ : ∀ x, τ x ∈ R)
    (h : ι → Y → Bool) (g : X → Y → Bool) (hg : ∀ x y, g x y = h (τ x) y) :
    (Communication.communicationMatrix ℝ g).rank ≤ R.card := by
  classical
  let U : Matrix X R ℝ := Matrix.of fun x r => if τ x = r.val then 1 else 0
  let V : Matrix R Y ℝ := Matrix.of fun r y => if h r.val y then 1 else 0
  have hUV : Communication.communicationMatrix ℝ g = U * V := by
    ext x y
    simp only [Communication.communicationMatrix_apply, Matrix.mul_apply, U, V, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, hg x y]
    rw [Finset.sum_eq_single (⟨τ x, hτ x⟩ : R)
      (fun r _ hr => by
        have hne : τ x ≠ r.val := fun heq => hr (Subtype.ext heq.symm)
        simp only [hne, ite_false])
      (fun hmem => absurd (mem_univ _) hmem)]
    simp only [ite_true]
  rw [hUV]
  exact (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_coe R))

/-- Alice-side literal sum of a `SymLitGate (m₁ + m₂)`. -/
private def symLitLeftSum {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) (x : BitString m₁) : ℕ :=
  ∑ i : Fin g.fanIn with (g.wire i).val < m₁,
    if hi : (g.wire i).val < m₁ then
      (if g.negated i then !x ⟨(g.wire i).val, hi⟩ else x ⟨(g.wire i).val, hi⟩).toNat
    else 0

/-- Bob-side literal sum of a `SymLitGate (m₁ + m₂)`. -/
private def symLitRightSum {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) (y : BitString m₂) : ℕ :=
  ∑ i : Fin g.fanIn with m₁ ≤ (g.wire i).val,
    if hi : m₁ ≤ (g.wire i).val then
      (if g.negated i then !y ⟨(g.wire i).val - m₁, by omega⟩
        else y ⟨(g.wire i).val - m₁, by omega⟩).toNat
    else 0

/-- Split `g.eval (Fin.append x y)` into `g.symFn (symLitLeftSum g x + symLitRightSum g y)`. -/
private theorem symLitGate_eval_append {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂))
    (x : BitString m₁) (y : BitString m₂) :
    g.eval (Fin.append x y) = g.symFn (symLitLeftSum g x + symLitRightSum g y) := by
  simp only [SymLitGate.eval, symLitLeftSum, symLitRightSum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin g.fanIn))
    (fun i => (g.wire i).val < m₁)]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hlt : (g.wire i).val < m₁ := (mem_filter.mp hi).2
    have hwi : g.wire i = Fin.castAdd m₂ ⟨(g.wire i).val, hlt⟩ := Fin.ext rfl
    have happ : Fin.append x y (g.wire i) = x ⟨(g.wire i).val, hlt⟩ :=
      (congrArg (Fin.append x y) hwi).trans (Fin.append_left x y _)
    simp only [hlt, dite_true, happ]
  · refine sum_congr (by ext i; simp only [mem_filter, mem_univ, true_and, not_lt]) fun i hi => ?_
    have hge : m₁ ≤ (g.wire i).val := (mem_filter.mp hi).2
    have hwi : g.wire i = Fin.natAdd m₁ ⟨(g.wire i).val - m₁, by omega⟩ := by
      ext; dsimp; omega
    have happ : Fin.append x y (g.wire i) = y ⟨(g.wire i).val - m₁, by omega⟩ :=
      (congrArg (Fin.append x y) hwi).trans (Fin.append_right x y _)
    simp only [hge, dite_true, happ]

/-- Swap the left `m₁` and right `m₂` coordinate halves of a `SymLitGate (m₁ + m₂)`. -/
private def symLitGateSwap {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) : SymLitGate (m₂ + m₁) where
  fanIn := g.fanIn
  wire i :=
    if h : (g.wire i).val < m₁ then
      Fin.natAdd m₂ ⟨(g.wire i).val, h⟩
    else
      Fin.castAdd m₁ ⟨(g.wire i).val - m₁, by omega⟩
  negated := g.negated
  symFn := g.symFn

private theorem eval_symLitGateSwap {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂))
    (x : BitString m₁) (y : BitString m₂) :
    (symLitGateSwap g).eval (Fin.append y x) = g.eval (Fin.append x y) := by
  simp only [SymLitGate.eval, symLitGateSwap]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have happ : Fin.append y x
      (if h : (g.wire i).val < m₁ then Fin.natAdd m₂ ⟨(g.wire i).val, h⟩
        else Fin.castAdd m₁ ⟨(g.wire i).val - m₁, by omega⟩) =
      Fin.append x y (g.wire i) := by
    split_ifs with h
    · have hwi : g.wire i = Fin.castAdd m₂ ⟨(g.wire i).val, h⟩ := Fin.ext rfl
      rw [Fin.append_right, (congrArg (Fin.append x y) hwi).trans (Fin.append_left x y _)]
    · have hwi : g.wire i = Fin.natAdd m₁ ⟨(g.wire i).val - m₁, by omega⟩ := by
        ext; dsimp; omega
      rw [Fin.append_left, (congrArg (Fin.append x y) hwi).trans (Fin.append_right x y _)]
  rw [happ]
  rfl

private theorem rank_communicationMatrix_symLitGateSwap {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) :
    (Communication.communicationMatrix ℝ
        (fun (y : BitString m₂) (x : BitString m₁) =>
          (symLitGateSwap g).eval (Fin.append y x))).rank =
      (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank := by
  have hT : (Communication.communicationMatrix ℝ
      (fun (y : BitString m₂) (x : BitString m₁) =>
        (symLitGateSwap g).eval (Fin.append y x))) =
      (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y)))ᵀ := by
    ext y x
    simp only [Communication.communicationMatrix_apply, Matrix.transpose_apply,
      eval_symLitGateSwap]
  rw [hT, Matrix.rank_transpose]

private theorem card_left_symLitGateSwap {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) :
    #{i : Fin (symLitGateSwap g).fanIn | ((symLitGateSwap g).wire i).val < m₂} =
      #{i : Fin g.fanIn | m₁ ≤ (g.wire i).val} := by
  rw [Finset.card_filter, Finset.card_filter]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [symLitGateSwap]
  by_cases h : (g.wire i).val < m₁
  · have h1 : ¬ (Fin.natAdd m₂ ⟨(g.wire i).val, h⟩).val < m₂ := by
      simp only [Fin.val_natAdd]; omega
    have h2 : ¬ m₁ ≤ (g.wire i).val := not_le.mpr h
    simp only [h, dite_true, h1, h2, ite_false]
  · have h1 : (g.wire i).val - m₁ < m₂ := by omega
    have h2 : m₁ ≤ (g.wire i).val := not_lt.mp h
    simp only [h, dite_false, Fin.val_castAdd, h1, h2, ite_true]

private theorem injective_symLitGateSwap {m₁ m₂ : ℕ} {g : SymLitGate (m₁ + m₂)}
    (hinj : Function.Injective fun i => (g.wire i, g.negated i)) :
    Function.Injective fun i => ((symLitGateSwap g).wire i, (symLitGateSwap g).negated i) := by
  intro i j hij
  have hwire : (symLitGateSwap g).wire i = (symLitGateSwap g).wire j := congrArg Prod.fst hij
  have hneg : g.negated i = g.negated j := congrArg Prod.snd hij
  have heq : g.wire i = g.wire j := by fin_index [symLitGateSwap]
  exact hinj (Prod.ext heq hneg)

private theorem rank_communicationMatrix_symLitGate_le_left {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) :
    (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank ≤
      #{i : Fin g.fanIn | (g.wire i).val < m₁} + 1 := by
  let kL := #{i : Fin g.fanIn | (g.wire i).val < m₁}
  have hsL (x : BitString m₁) : symLitLeftSum g x ∈ Finset.Icc 0 kL := by
    rw [Finset.mem_Icc]
    refine ⟨Nat.zero_le _, ?_⟩
    calc symLitLeftSum g x
        ≤ ∑ i : Fin g.fanIn with (g.wire i).val < m₁, 1 := sum_le_sum fun i _ => by
          split_ifs
          · exact Bool.toNat_le _
          · exact Bool.toNat_le _
          · exact Nat.zero_le _
      _ = kL := by simp only [sum_const, smul_eq_mul, mul_one, kL]
  have hb := rank_communicationMatrix_le_of_left_factor (Finset.Icc 0 kL) (symLitLeftSum g) hsL
    (fun v y => g.symFn (v + symLitRightSum g y)) (fun x y => g.eval (Fin.append x y))
    (symLitGate_eval_append g)
  simpa only [Nat.card_Icc, Nat.sub_zero] using hb

/-- **Communication-matrix rank bound for symmetric literal gates**: a `SymLitGate (m₁ + m₂)` with
`k_L` left wires and `k_R` right wires has communication-matrix rank at most `min k_L k_R + 1`. -/
theorem rank_communicationMatrix_symLitGate_le {m₁ m₂ : ℕ} (g : SymLitGate (m₁ + m₂)) :
    (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank ≤
      min #{i : Fin g.fanIn | (g.wire i).val < m₁}
        #{i : Fin g.fanIn | m₁ ≤ (g.wire i).val} + 1 := by
  rw [show min #{i : Fin g.fanIn | (g.wire i).val < m₁}
      #{i : Fin g.fanIn | m₁ ≤ (g.wire i).val} + 1 =
      min (#{i : Fin g.fanIn | (g.wire i).val < m₁} + 1)
        (#{i : Fin g.fanIn | m₁ ≤ (g.wire i).val} + 1) by omega]
  refine le_min (rank_communicationMatrix_symLitGate_le_left g) ?_
  rw [← rank_communicationMatrix_symLitGateSwap g, ← card_left_symLitGateSwap g]
  exact rank_communicationMatrix_symLitGate_le_left (symLitGateSwap g)

/-- Helper: if `(wire, negated)` is injective on a `Finset` of wires all pointing to the same bit
`b : Bool`, the sum of satisfied literals is `0` (card `0`), in `{0, 1}` (card `1`), or `1`
(card `2`). -/
private theorem fiber_lit_sum_bounds {k : ℕ} (F : Finset (Fin k)) (neg : Fin k → Bool)
    (hinj : ∀ i ∈ F, ∀ j ∈ F, neg i = neg j → i = j) (b : Bool) :
    (if F.card = 2 then 1 else 0) ≤
      (∑ i ∈ F, (if neg i then !b else b).toNat) ∧
    (∑ i ∈ F, (if neg i then !b else b).toNat) ≤ (if F.card = 0 then 0 else 1) := by
  have hcard_le : F.card ≤ 2 := by
    have h1 : F.card ≤ (univ : Finset Bool).card :=
      Finset.card_le_card_of_injOn neg (fun _ _ => mem_univ _) hinj
    simpa only [card_univ, Fintype.card_bool] using h1
  have hcases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
  rcases hcases with h | h | h
  · rw [h, Finset.card_eq_zero.mp h]
    simp only [sum_empty, OfNat.zero_ne_ofNat, ite_false, ite_true, le_rfl, and_self]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    simp only [card_singleton, sum_singleton, OfNat.one_ne_ofNat, Nat.one_ne_zero, ite_false,
      Nat.zero_le, true_and]
    exact Bool.toNat_le _
  · have hbij : (F.image neg) = (univ : Finset Bool) :=
      Finset.eq_of_subset_of_card_le (subset_univ _) (by
        rw [Finset.card_image_of_injOn hinj, h, card_univ, Fintype.card_bool])
    have hsum : (∑ i ∈ F, (if neg i then !b else b).toNat) =
        ∑ c : Bool, (if c then !b else b).toNat := by
      rw [← hbij, Finset.sum_image hinj]
    rw [h, hsum, Fintype.sum_bool]
    cases b <;> decide

private theorem rank_communicationMatrix_symLitGate_le_left_of_injective {m₁ m₂ : ℕ}
    (g : SymLitGate (m₁ + m₂))
    (hinj : Function.Injective fun i => (g.wire i, g.negated i)) :
    (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank ≤ m₁ + 1 := by
  let FL (a : Fin m₁) : Finset (Fin g.fanIn) :=
    univ.filter fun i => g.wire i = Fin.castAdd m₂ a
  let loL : ℕ := ∑ a : Fin m₁, if (FL a).card = 2 then 1 else 0
  let hiL : ℕ := ∑ a : Fin m₁, if (FL a).card = 0 then 0 else 1
  have hfib_inj (a : Fin m₁) : ∀ i ∈ FL a, ∀ j ∈ FL a, g.negated i = g.negated j → i = j :=
    fun _ hi _ hj hneg =>
      hinj (Prod.ext (((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm) hneg)
  have hmemL (x : BitString m₁) : symLitLeftSum g x ∈ Finset.Icc loL hiL := by
    have hfib : symLitLeftSum g x = ∑ a : Fin m₁,
        ∑ i ∈ FL a, (if g.negated i then !x a else x a).toNat := by
      rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
      · simp only [symLitLeftSum, Nat.not_lt_zero, filter_false, sum_empty, univ_eq_empty]
      · let proj (i : Fin g.fanIn) : Fin m₁ := ⟨(g.wire i).val % m₁, Nat.mod_lt _ hm₁⟩
        rw [show symLitLeftSum g x = ∑ a : Fin m₁,
            ∑ i ∈ (univ.filter fun i : Fin g.fanIn => (g.wire i).val < m₁).filter
                (fun i => proj i = a),
              if hi : (g.wire i).val < m₁ then
                (if g.negated i then !x ⟨(g.wire i).val, hi⟩ else x ⟨(g.wire i).val, hi⟩).toNat
              else 0 from
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm]
        refine sum_congr rfl fun a _ => ?_
        have hfeq :
            (univ.filter fun i : Fin g.fanIn => (g.wire i).val < m₁).filter (fun i => proj i = a) =
              FL a := by
          ext i
          simp only [mem_filter, mem_univ, true_and, FL, proj, Fin.ext_iff, Fin.val_castAdd]
          refine ⟨fun ⟨hlt, hmod⟩ => by rwa [Nat.mod_eq_of_lt hlt] at hmod,
            fun heq => ⟨by omega, by rw [heq, Nat.mod_eq_of_lt a.isLt]⟩⟩
        rw [hfeq]
        refine sum_congr rfl fun i hi => ?_
        have hwi : g.wire i = Fin.castAdd m₂ a := (mem_filter.mp hi).2
        have hlt : (g.wire i).val < m₁ := hwi ▸ a.isLt
        have hfin : (⟨(g.wire i).val, hlt⟩ : Fin m₁) = a :=
          Fin.ext (by simpa only [Fin.val_castAdd] using congrArg Fin.val hwi)
        simp only [hlt, dite_true, hfin]
    rw [Finset.mem_Icc, hfib]
    exact ⟨sum_le_sum fun a _ => (fiber_lit_sum_bounds (FL a) g.negated (hfib_inj a) (x a)).1,
      sum_le_sum fun a _ => (fiber_lit_sum_bounds (FL a) g.negated (hfib_inj a) (x a)).2⟩
  have hcardL : (Finset.Icc loL hiL).card ≤ m₁ + 1 := by
    have hspan : hiL ≤ loL + m₁ := by
      calc hiL ≤ ∑ a : Fin m₁, ((if (FL a).card = 2 then 1 else 0) + 1) :=
            sum_le_sum fun a _ => by split_ifs <;> omega
        _ = loL + m₁ := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [Nat.card_Icc]
    omega
  exact (rank_communicationMatrix_le_of_left_factor (Finset.Icc loL hiL) (symLitLeftSum g) hmemL
    (fun v y => g.symFn (v + symLitRightSum g y)) (fun x y => g.eval (Fin.append x y))
    (symLitGate_eval_append g)).trans hcardL

/-- **Sharp rank bound for simple-literal symmetric gates**: if each signed literal
`(g.wire i, g.negated i)` occurs at most once (in particular whenever `g.wire` is injective), then
`(communicationMatrix ℝ (fun x y => g.eval (Fin.append x y))).rank ≤ min m₁ m₂ + 1`. -/
theorem rank_communicationMatrix_symLitGate_le_of_injective {m₁ m₂ : ℕ}
    (g : SymLitGate (m₁ + m₂))
    (hinj : Function.Injective fun i => (g.wire i, g.negated i)) :
    (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => g.eval (Fin.append x y))).rank ≤
      min m₁ m₂ + 1 := by
  rw [show min m₁ m₂ + 1 = min (m₁ + 1) (m₂ + 1) by omega]
  refine le_min (rank_communicationMatrix_symLitGate_le_left_of_injective g hinj) ?_
  rw [← rank_communicationMatrix_symLitGateSwap g]
  exact rank_communicationMatrix_symLitGate_le_left_of_injective
    (symLitGateSwap g) (injective_symLitGateSwap hinj)

/-- Translate an integer-weight linear threshold function `intLtfEval w θ` into an equivalent
`SymLitGate` of fan-in `∑ a, (w a).natAbs`, replacing negative weights with negated literal copies
and shifting the threshold. -/
private noncomputable def intLtfToSymLitGate {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) : SymLitGate n :=
  let W : ℕ := ∑ a : Fin n, (w a).natAbs
  let e : ((a : Fin n) × Fin (w a).natAbs) ≃ Fin W :=
    (Fintype.equivFin _).trans (finCongr (by simp only [W, Fintype.card_sigma, Fintype.card_fin]))
  let shift : ℤ := ∑ a : Fin n, if w a < 0 then ((w a).natAbs : ℤ) else 0
  { fanIn := W
    wire := fun i => (e.symm i).1
    negated := fun i => decide (w (e.symm i).1 < 0)
    symFn := fun c => decide (θ + shift ≤ (c : ℤ)) }

private theorem eval_intLtfToSymLitGate {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (z : BitString n) :
    (intLtfToSymLitGate w θ).eval z = intLtfEval w θ z := by
  let W : ℕ := ∑ a : Fin n, (w a).natAbs
  let e : ((a : Fin n) × Fin (w a).natAbs) ≃ Fin W :=
    (Fintype.equivFin _).trans (finCongr (by simp only [W, Fintype.card_sigma, Fintype.card_fin]))
  have hcnt :
      (∑ i : Fin W, (if decide (w (e.symm i).1 < 0) then !z (e.symm i).1
        else z (e.symm i).1).toNat) =
      ∑ a : Fin n, (w a).natAbs * (if w a < 0 then !z a else z a).toNat := by
    simpa only [decide_eq_true_eq, smul_eq_mul] using
      Cslib.sum_replicated (fun a => (w a).natAbs) e
        (fun a => (if decide (w a < 0) then !z a else z a).toNat)
  have hsumZ := Cslib.sum_int_mul_toNat_add_negWeightShift w z
  change decide (θ + _ ≤ ((∑ i : Fin W, (if decide (w (e.symm i).1 < 0) then !z (e.symm i).1
    else z (e.symm i).1).toNat : ℕ) : ℤ)) = intLtfEval w θ z
  rw [hcnt, ← hsumZ, intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

/-- **Sharp communication-matrix rank bound for integer-weight LTFs**: an integer-weight linear
threshold function on `m₁ + m₂` bits with left `ℓ₁`-weight `W_L` and right `ℓ₁`-weight `W_R` has
communication-matrix rank at most `min W_L W_R + 1`. -/
theorem rank_communicationMatrix_intLtfEval_le {m₁ m₂ : ℕ} (w : Fin (m₁ + m₂) → ℤ) (θ : ℤ) :
    (Communication.communicationMatrix ℝ
        (fun (x : BitString m₁) (y : BitString m₂) => intLtfEval w θ (Fin.append x y))).rank ≤
      min (∑ a : Fin m₁, (w (Fin.castAdd m₂ a)).natAbs)
        (∑ b : Fin m₂, (w (Fin.natAdd m₁ b)).natAbs) + 1 := by
  let g := intLtfToSymLitGate w θ
  have hgeval : (fun (x : BitString m₁) (y : BitString m₂) => intLtfEval w θ (Fin.append x y)) =
      fun x y => g.eval (Fin.append x y) :=
    funext fun x => funext fun y => (eval_intLtfToSymLitGate w θ (Fin.append x y)).symm
  rw [hgeval]
  refine (rank_communicationMatrix_symLitGate_le g).trans ?_
  let W : ℕ := ∑ a : Fin (m₁ + m₂), (w a).natAbs
  let e : ((a : Fin (m₁ + m₂)) × Fin (w a).natAbs) ≃ Fin W :=
    (Fintype.equivFin _).trans (finCongr (by simp only [W, Fintype.card_sigma, Fintype.card_fin]))
  have hcount (P : Fin (m₁ + m₂) → Prop) [DecidablePred P] :
      #{i : Fin g.fanIn | P (g.wire i)} = ∑ a : Fin (m₁ + m₂) with P a, (w a).natAbs := by
    change #{i : Fin W | P (e.symm i).1} = _
    rw [Finset.card_filter, Cslib.sum_replicated (fun a => (w a).natAbs) e
      (fun a => if P a then 1 else 0), Finset.sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp only [smul_eq_mul, mul_one, mul_zero]
  have hL : #{i : Fin g.fanIn | (g.wire i).val < m₁} =
      ∑ a : Fin m₁, (w (Fin.castAdd m₂ a)).natAbs := by
    rw [hcount (fun a : Fin (m₁ + m₂) => a.val < m₁), Finset.sum_filter, Fin.sum_univ_add]
    have h1 : (∑ a : Fin m₁, if (Fin.castAdd m₂ a).val < m₁ then (w (Fin.castAdd m₂ a)).natAbs
        else 0) = ∑ a : Fin m₁, (w (Fin.castAdd m₂ a)).natAbs :=
      sum_congr rfl fun a _ => by simp only [Fin.val_castAdd, a.isLt, ite_true]
    have h2 : (∑ b : Fin m₂, if (Fin.natAdd m₁ b).val < m₁ then (w (Fin.natAdd m₁ b)).natAbs
        else 0) = 0 :=
      sum_eq_zero fun b _ => by simp only [Fin.val_natAdd, not_lt.mpr (Nat.le_add_right m₁ b.val),
        ite_false]
    rw [h1, h2, add_zero]
  have hR : #{i : Fin g.fanIn | m₁ ≤ (g.wire i).val} =
      ∑ b : Fin m₂, (w (Fin.natAdd m₁ b)).natAbs := by
    rw [hcount (fun a : Fin (m₁ + m₂) => m₁ ≤ a.val), Finset.sum_filter, Fin.sum_univ_add]
    have h1 : (∑ a : Fin m₁, if m₁ ≤ (Fin.castAdd m₂ a).val then (w (Fin.castAdd m₂ a)).natAbs
        else 0) = 0 :=
      sum_eq_zero fun a _ => by simp only [Fin.val_castAdd, not_le.mpr a.isLt, ite_false]
    have h2 : (∑ b : Fin m₂, if m₁ ≤ (Fin.natAdd m₁ b).val then (w (Fin.natAdd m₁ b)).natAbs
        else 0) = ∑ b : Fin m₂, (w (Fin.natAdd m₁ b)).natAbs :=
      sum_congr rfl fun b _ => by simp only [Fin.val_natAdd, Nat.le_add_right m₁ b.val, ite_true]
    rw [h1, h2, zero_add]
  rw [hL, hR]

/-- Convert a `ThrOfPolyThrGate n` into an equivalent `ThrOfSymGate n` with the same `gateCount`,
same top weights/threshold, and `maxBottomFanIn = maxBottomWeightL1`. -/
private noncomputable def toThrOfSymGate {n : ℕ} (C : ThrOfPolyThrGate n) :
    ThrOfSymGate n where
  gateCount := C.gateCount
  topWeight := C.topWeight
  topThreshold := C.topThreshold
  bottomGate j := intLtfToSymLitGate (C.bottomWeight j) (C.bottomThreshold j)

private theorem gateCount_toThrOfSymGate {n : ℕ} (C : ThrOfPolyThrGate n) :
    (toThrOfSymGate C).gateCount = C.gateCount :=
  rfl

private theorem eval_toThrOfSymGate {n : ℕ} (C : ThrOfPolyThrGate n) (z : BitString n) :
    (toThrOfSymGate C).eval z = C.eval z := by
  rw [ThrOfSymGate.eval, ThrOfPolyThrGate.eval]
  congr 1
  funext j
  exact eval_intLtfToSymLitGate (C.bottomWeight j) (C.bottomThreshold j) z

private theorem maxBottomFanIn_toThrOfSymGate {n : ℕ} (C : ThrOfPolyThrGate n) :
    (toThrOfSymGate C).maxBottomFanIn = C.maxBottomWeightL1 :=
  rfl

/-- **Generic sign-rank upper bound for `THR_∞ ∘ SYM`**: for any bipartite split `m₁ + m₂`, every
`C : ThrOfSymGate (m₁ + m₂)` has sign-rank at most `1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)`.
-/
theorem signRank_le_one_add_mul_thrOfSym {m₁ m₂ : ℕ} (C : ThrOfSymGate (m₁ + m₂)) :
    Communication.signRank (fun (x : BitString m₁) (y : BitString m₂) =>
        C.eval (Fin.append x y)) ≤
      1 + C.gateCount * (C.maxBottomFanIn / 2 + 1) := by
  refine (signRank_le_of_realThreshold C.topWeight C.topThreshold
    fun j x y => (C.bottomGate j).eval (Fin.append x y)).trans (Nat.add_le_add_left ?_ 1)
  have hrank (j : Fin C.gateCount) :
      (Communication.communicationMatrix ℝ fun (x : BitString m₁) (y : BitString m₂) =>
        (C.bottomGate j).eval (Fin.append x y)).rank ≤ C.maxBottomFanIn / 2 + 1 := by
    refine (rank_communicationMatrix_symLitGate_le (C.bottomGate j)).trans ?_
    have hsum_card :
        #{i : Fin (C.bottomGate j).fanIn | ((C.bottomGate j).wire i).val < m₁} +
        #{i : Fin (C.bottomGate j).fanIn | m₁ ≤ ((C.bottomGate j).wire i).val} =
          (C.bottomGate j).fanIn := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin (C.bottomGate j).fanIn)))
        (fun i => ((C.bottomGate j).wire i).val < m₁)
      simpa only [not_lt, card_univ, Fintype.card_fin] using hpart
    have hle_fan : (C.bottomGate j).fanIn ≤ C.maxBottomFanIn :=
      Finset.le_sup (f := fun j' : Fin C.gateCount => (C.bottomGate j').fanIn) (mem_univ j)
    omega
  calc
    (∑ j : Fin C.gateCount,
        (Communication.communicationMatrix ℝ fun (x : BitString m₁) (y : BitString m₂) =>
          (C.bottomGate j).eval (Fin.append x y)).rank)
      ≤ ∑ _j : Fin C.gateCount, (C.maxBottomFanIn / 2 + 1) := sum_le_sum fun j _ => hrank j
    _ = C.gateCount * (C.maxBottomFanIn / 2 + 1) := by
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Generic sign-rank upper bound for `THR_∞ ∘ THR_W`**: for any bipartite split `m₁ + m₂`, every
`C : ThrOfPolyThrGate (m₁ + m₂)` has sign-rank at most
`1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1)`, obtained via `toThrOfSymGate`. -/
theorem signRank_le_one_add_mul_thrOfPolyThr {m₁ m₂ : ℕ} (C : ThrOfPolyThrGate (m₁ + m₂)) :
    Communication.signRank (fun (x : BitString m₁) (y : BitString m₂) =>
        C.eval (Fin.append x y)) ≤
      1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1) := by
  have heq : (fun (x : BitString m₁) (y : BitString m₂) => C.eval (Fin.append x y)) =
      fun x y => (toThrOfSymGate C).eval (Fin.append x y) :=
    funext fun x => funext fun y => (eval_toThrOfSymGate C (Fin.append x y)).symm
  rw [heq]
  simpa only [gateCount_toThrOfSymGate, maxBottomFanIn_toThrOfSymGate] using
    signRank_le_one_add_mul_thrOfSym (toThrOfSymGate C)

/-! ### 4. Sign-rank exponential lower bounds on Hadamard matrices and `IP₂` -/

/-- **General threshold-top lower bound on Hadamard functions**: combining
`signRank_le_of_realThreshold` with `Forster.lean`'s Hadamard sign-rank bound
(`Communication.card_le_signRank_sq_of_isHadamard`, after [Forster2002] /
[SherstovWu2019, Section A.2]), if `f(x, y) = decide (θ ≤ ∑ j, w j * (g j x y).toNat)` has a
Hadamard sign matrix on `X × X`, then
`|X| ≤ (1 + ∑ j, rank (communicationMatrix ℝ (g j))) ^ 2`. -/
theorem card_le_realThreshold_rank_sum_sq_of_isHadamard {X : Type*} [Fintype X] [DecidableEq X]
    {s : ℕ} (w : Fin s → ℝ) (θ : ℝ) (g : Fin s → X → X → Bool)
    (hH : (Communication.signMatrix ℝ fun x y => ltfEval w θ fun j => g j x y).IsHadamard) :
    Fintype.card X ≤
      (1 + ∑ j : Fin s, (Communication.communicationMatrix ℝ (g j)).rank) ^ 2 :=
  (Communication.card_le_signRank_sq_of_isHadamard hH).trans
    (Nat.pow_le_pow_left (signRank_le_of_realThreshold w θ g) 2)

private theorem two_rpow_half_le_of_two_pow_le_sq {m k : ℕ} (h : 2 ^ m ≤ k ^ 2) :
    (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (k : ℝ) := by
  have hsq : ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : ((m : ℝ) / 2) * (2 : ℕ) = (m : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
    exact_mod_cast h
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg k)

private theorem two_pow_le_thrOfSym_dotProduct_sq_of_rank_le {m r : ℕ}
    (C : ThrOfSymGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y)
    (hrank : ∀ j : Fin C.gateCount,
      (Communication.communicationMatrix ℝ fun x y : BitString m =>
        (C.bottomGate j).eval (Fin.append x y)).rank ≤ r) :
    2 ^ m ≤ (1 + C.gateCount * r) ^ 2 := by
  have hsr : Communication.signRank (fun x y : BitString m => x ⬝ᵥ y) ≤ 1 + C.gateCount * r := by
    have heq : (fun x y : BitString m => x ⬝ᵥ y) =
        fun x y => ltfEval C.topWeight C.topThreshold
          fun j => (C.bottomGate j).eval (Fin.append x y) :=
      funext fun x => funext fun y => (h x y).symm
    rw [heq]
    refine (signRank_le_of_realThreshold C.topWeight C.topThreshold
      fun j x y => (C.bottomGate j).eval (Fin.append x y)).trans ?_
    refine Nat.add_le_add_left ?_ 1
    calc
      (∑ j : Fin C.gateCount,
          (Communication.communicationMatrix ℝ fun x y =>
            (C.bottomGate j).eval (Fin.append x y)).rank)
        ≤ ∑ _j : Fin C.gateCount, r := sum_le_sum fun j _ => hrank j
      _ = C.gateCount * r := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hforster := Communication.two_pow_card_le_signRank_dotProduct_sq (ι := Fin m)
  rw [Fintype.card_fin] at hforster
  exact hforster.trans (Nat.pow_le_pow_left hsr 2)

/-- **Exponential lower bound for `THR_∞ ∘ SYM` on `IP₂(m + m)`**: combining
`signRank_le_one_add_mul_thrOfSym` with `Forster.lean`'s inner-product sign-rank bound, every
`ThrOfSymGate (m + m)` computing `x ⬝ᵥ y` obeys
`2 ^ m ≤ (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2`. -/
theorem two_pow_le_thrOfSym_dotProduct_sq {m : ℕ} (C : ThrOfSymGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    2 ^ m ≤ (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2 := by
  have heq : (fun x y : BitString m => x ⬝ᵥ y) = fun x y => C.eval (Fin.append x y) :=
    funext fun x => funext fun y => (h x y).symm
  have hforster := Communication.two_pow_card_le_signRank_dotProduct_sq (ι := Fin m)
  rw [Fintype.card_fin, heq] at hforster
  exact hforster.trans (Nat.pow_le_pow_left (signRank_le_one_add_mul_thrOfSym C) 2)

/-- **Exponential lower bound for simple-literal `THR_∞ ∘ SYM` on `IP₂(m + m)`**: when no bottom
symmetric gate repeats a signed literal `(wire, polarity)`, combining
`rank_communicationMatrix_symLitGate_le_of_injective` with `Forster.lean`'s inner-product bound
gives `2 ^ ((m : ℝ) / 2) ≤ 1 + C.gateCount * (m + 1)`. -/
theorem two_pow_half_le_thrOfSym_dotProduct_of_injective_lit {m : ℕ} (C : ThrOfSymGate (m + m))
    (hinj : ∀ j : Fin C.gateCount,
      Function.Injective fun i => ((C.bottomGate j).wire i, (C.bottomGate j).negated i))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    (2 : ℝ) ^ ((m : ℝ) / 2) ≤ 1 + (C.gateCount : ℝ) * ((m : ℝ) + 1) := by
  have hnat := two_pow_le_thrOfSym_dotProduct_sq_of_rank_le C h fun j => by
    simpa only [min_self] using
      rank_communicationMatrix_symLitGate_le_of_injective (C.bottomGate j) (hinj j)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using two_rpow_half_le_of_two_pow_le_sq hnat

/-- **Exponential lower bound for `THR_∞ ∘ THR_W` on `IP₂(m + m)`**: reducing each integer-weight
bottom LTF to a `SymLitGate` of fan-in equal to its `ℓ₁`-weight and applying
`two_pow_le_thrOfSym_dotProduct_sq` gives
`2 ^ ((m : ℝ) / 2) ≤ 1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1)`. -/
theorem two_pow_half_le_thrOfPolyThr_dotProduct {m : ℕ} (C : ThrOfPolyThrGate (m + m))
    (h : ∀ x y : BitString m, C.eval (Fin.append x y) = x ⬝ᵥ y) :
    (2 : ℝ) ^ ((m : ℝ) / 2) ≤ 1 + (C.gateCount : ℝ) * ((C.maxBottomWeightL1 : ℝ) / 2 + 1) := by
  have hnat := two_pow_le_thrOfSym_dotProduct_sq (toThrOfSymGate C) fun x y => by
    rw [eval_toThrOfSymGate, h x y]
  rw [gateCount_toThrOfSymGate, maxBottomFanIn_toThrOfSymGate] at hnat
  have hreal := two_rpow_half_le_of_two_pow_le_sq hnat
  have hdiv : 2 * (C.maxBottomWeightL1 / 2) ≤ C.maxBottomWeightL1 := Nat.mul_div_le _ 2
  have hmono :
      ((1 + C.gateCount * (C.maxBottomWeightL1 / 2 + 1) : ℕ) : ℝ) ≤
        1 + (C.gateCount : ℝ) * ((C.maxBottomWeightL1 : ℝ) / 2 + 1) := by
    cast_nlinarith [hdiv]
  exact hreal.trans hmono

/-- Hardwire trailing bits `i ≥ m + m` of a `SymLitGate n` to `false`, dropping trailing wires and
absorbing satisfied negated trailing wires into `symFn`. -/
private noncomputable def restrictSymLitGate {n : ℕ} (m : ℕ) (g : SymLitGate n) :
    SymLitGate (m + m) :=
  let kept : Finset (Fin g.fanIn) := univ.filter fun i => (g.wire i).val < m + m
  let e : Fin kept.card ≃ kept := (Fintype.equivFinOfCardEq (Fintype.card_coe kept)).symm
  let shift : ℕ := #{i : Fin g.fanIn | m + m ≤ (g.wire i).val ∧ g.negated i = true}
  { fanIn := kept.card
    wire := fun k => ⟨(g.wire (e k).val).val, (mem_filter.mp (e k).property).2⟩
    negated := fun k => g.negated (e k).val
    symFn := fun c => g.symFn (c + shift) }

private theorem eval_restrictSymLitGate {n : ℕ} (m : ℕ) (g : SymLitGate n)
    (w : BitString (m + m)) :
    (restrictSymLitGate m g).eval w =
      g.eval (fun i : Fin n => if hi : i.val < m + m then w ⟨i.val, hi⟩ else false) := by
  let emb (i : Fin n) : Bool := if hi : i.val < m + m then w ⟨i.val, hi⟩ else false
  let kept : Finset (Fin g.fanIn) := univ.filter fun i => (g.wire i).val < m + m
  let e : Fin kept.card ≃ kept := (Fintype.equivFinOfCardEq (Fintype.card_coe kept)).symm
  let shift : ℕ := #{i : Fin g.fanIn | m + m ≤ (g.wire i).val ∧ g.negated i = true}
  have hkept :
      (∑ k : Fin kept.card, (if g.negated (e k).val then !w ⟨(g.wire (e k).val).val,
          (mem_filter.mp (e k).property).2⟩ else w ⟨(g.wire (e k).val).val,
          (mem_filter.mp (e k).property).2⟩).toNat) =
        ∑ i ∈ kept, (if g.negated i then !emb (g.wire i) else emb (g.wire i)).toNat := by
    rw [e.sum_comp (fun p : kept =>
      (if g.negated p.val then !w ⟨(g.wire p.val).val, (mem_filter.mp p.property).2⟩
        else w ⟨(g.wire p.val).val, (mem_filter.mp p.property).2⟩).toNat)]
    rw [← Finset.sum_coe_sort kept]
    refine sum_congr rfl fun p _ => ?_
    have hlt : (g.wire p.val).val < m + m := (mem_filter.mp p.property).2
    simp only [emb, hlt, dite_true]
  have htail :
      shift = ∑ i ∈ univ.filter (fun i : Fin g.fanIn => ¬(g.wire i).val < m + m),
        (if g.negated i then !emb (g.wire i) else emb (g.wire i)).toNat := by
    simp only [shift, Finset.card_filter, Finset.sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hlt : (g.wire i).val < m + m
    · have hnot : ¬(m + m ≤ (g.wire i).val) := not_le.mpr hlt
      simp only [hlt, not_true_eq_false, hnot, false_and, ite_false]
    · have hge : m + m ≤ (g.wire i).val := not_lt.mp hlt
      simp only [hlt, not_false_eq_true, hge, true_and, ite_true, emb, dite_false]
      cases g.negated i <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false,
        Bool.toNat_true, Bool.toNat_false]
  change g.symFn ((∑ k : Fin kept.card, (if g.negated (e k).val then !w ⟨(g.wire (e k).val).val,
      (mem_filter.mp (e k).property).2⟩ else w ⟨(g.wire (e k).val).val,
      (mem_filter.mp (e k).property).2⟩).toNat) + shift) = g.eval emb
  rw [hkept, htail,
    Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun i => (g.wire i).val < m + m)]
  rfl

/-- **All-`n` exponential lower bound for `THR_∞ ∘ SYM` on `ip2Slice n`**: hardwiring any
trailing odd bit to `false` yields
`2 ^ (n / 2) ≤ (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2` for every `n : ℕ`. -/
theorem two_pow_div_two_le_thrOfSym_ip2Slice_sq {n : ℕ} (C : ThrOfSymGate n)
    (h : ∀ z : BitString n, C.eval z = ip2Slice n z) :
    2 ^ (n / 2) ≤ (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2 := by
  set m : ℕ := n / 2
  let C' : ThrOfSymGate (m + m) := {
    gateCount := C.gateCount
    topWeight := C.topWeight
    topThreshold := C.topThreshold
    bottomGate := fun j => restrictSymLitGate m (C.bottomGate j)
  }
  have hfan : C'.maxBottomFanIn ≤ C.maxBottomFanIn := by
    refine Finset.sup_le fun j _ => ?_
    have hcard : (restrictSymLitGate m (C.bottomGate j)).fanIn ≤ (C.bottomGate j).fanIn := by
      change (univ.filter fun i : Fin (C.bottomGate j).fanIn =>
        ((C.bottomGate j).wire i).val < m + m).card ≤ (C.bottomGate j).fanIn
      exact (card_filter_le _ _).trans_eq (by simp only [card_univ, Fintype.card_fin])
    exact hcard.trans
      (Finset.le_sup (f := fun j : Fin C.gateCount => (C.bottomGate j).fanIn) (mem_univ j))
  have hcomp : ∀ x y : BitString m, C'.eval (Fin.append x y) = x ⬝ᵥ y := by
    intro x y
    let z : BitString n := fun i => if hi : i.val < m + m then Fin.append x y ⟨i.val, hi⟩ else false
    have heval : C'.eval (Fin.append x y) = C.eval z := by
      simp only [C', ThrOfSymGate.eval]
      congr 1
      funext j
      exact eval_restrictSymLitGate m (C.bottomGate j) (Fin.append x y)
    rw [heval, h z]
    simp only [ip2Slice]
    congr 1
    · funext i
      have hlt : i.val < m + m := by omega
      change (if hi : i.val < m + m then Fin.append x y ⟨i.val, hi⟩ else false) = x i
      rw [dite_eq_left hlt]
      exact Fin.append_left x y i
    · funext i
      have hlt : m + i.val < m + m := by omega
      change (if hi : m + i.val < m + m then Fin.append x y ⟨m + i.val, hi⟩ else false) = y i
      rw [dite_eq_left hlt]
      exact Fin.append_right x y i
  refine (two_pow_le_thrOfSym_dotProduct_sq C' hcomp).trans ?_
  refine Nat.pow_le_pow_left ?_ 2
  have hdiv : C'.maxBottomFanIn / 2 ≤ C.maxBottomFanIn / 2 := Nat.div_le_div_right hfan
  exact Nat.add_le_add_left (Nat.mul_le_mul_left C.gateCount (Nat.add_le_add_right hdiv 1)) 1

/-! ### 5. Bridges, class inclusions, `ip2Lang ∈ AC⁰[2] ⊆ TC⁰`, and separations -/

/-- Bridge from native `WeightedThreshold.depthTwo`: any `depthTwo top bottom args` whose bottom
gates have integer weights and thresholds evaluates identically to a `ThrOfPolyThrGate n` with
`gateCount = top.arity` and `maxBottomWeightL1 ≤ sup_j ∑ b, |w j b|`. -/
theorem exists_thrOfPolyThrGate_of_depthTwo {n : ℕ} (top : Op) (bottom : Fin top.arity → Op)
    (args : ∀ j, Fin (bottom j).arity → Fin n)
    (w : ∀ j, Fin (bottom j).arity → ℤ) (θ : Fin top.arity → ℤ)
    (hw : ∀ j, (bottom j).weight = fun b => (w j b : ℝ))
    (hθ : ∀ j, (bottom j).threshold = (θ j : ℝ)) :
    ∃ C : ThrOfPolyThrGate n,
      C.gateCount = top.arity ∧
      C.maxBottomWeightL1 ≤ (univ.sup fun j : Fin top.arity => ∑ b, (w j b).natAbs) ∧
      ∀ z : BitString n, (depthTwo top bottom args).eval interpretation z 0 = C.eval z := by
  refine ⟨{
    gateCount := top.arity
    topWeight := top.weight
    topThreshold := top.threshold
    bottomWeight := fun j a => ∑ b : Fin (bottom j).arity with args j b = a, w j b
    bottomThreshold := θ
  }, rfl, ?_, fun z => ?_⟩
  · refine Finset.sup_le fun j _ => ?_
    have htri :
        (∑ a : Fin n, (∑ b : Fin (bottom j).arity with args j b = a, w j b).natAbs) ≤
          ∑ b : Fin (bottom j).arity, (w j b).natAbs := by
      calc
        (∑ a : Fin n, (∑ b : Fin (bottom j).arity with args j b = a, w j b).natAbs)
          ≤ ∑ a : Fin n, ∑ b : Fin (bottom j).arity with args j b = a, (w j b).natAbs :=
            sum_le_sum fun a _ => Int.natAbs_sum_le _ _
        _ = ∑ b : Fin (bottom j).arity, (w j b).natAbs :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    exact htri.trans
      (Finset.le_sup (f := fun j : Fin top.arity => ∑ b, (w j b).natAbs) (mem_univ j))
  · rw [eval_depthTwo, interpretation_eq_ltfEval, ThrOfPolyThrGate.eval]
    congr 1
    funext j
    rw [interpretation_eq_ltfEval, hw j, hθ j, ltfEval_intCast, intLtfEval, intLtfEval]
    congr 1
    have hsum :
        (∑ b : Fin (bottom j).arity, w j b * ((z (args j b)).toNat : ℤ)) =
          ∑ a : Fin n,
            (∑ b : Fin (bottom j).arity with args j b = a, w j b) * ((z a).toNat : ℤ) := by
      calc
        (∑ b : Fin (bottom j).arity, w j b * ((z (args j b)).toNat : ℤ))
          = ∑ a : Fin n, ∑ b : Fin (bottom j).arity with args j b = a,
              w j b * ((z (args j b)).toNat : ℤ) :=
              (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
        _ = ∑ a : Fin n, ∑ b : Fin (bottom j).arity with args j b = a,
              w j b * ((z a).toNat : ℤ) :=
              sum_congr rfl fun a _ => sum_congr rfl fun b hb => by
                rw [(mem_filter.mp hb).2]
        _ = _ := sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    rw [hsum]

/-- **`MAJ ∘ MAJ ⊆ THR_∞ ∘ THR_{poly}`**: dropping zero-weight top gates keeps
`gateCount ≤ topWeightL1` and preserves `maxBottomWeightL1`. -/
theorem majOfMajClass_subset_thrOfPolyThrClass : MajOfMajClass ⊆ ThrOfPolyThrClass := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨C, htop, hbot, heval⟩ := hL n
  let supp : Finset (Fin C.gateCount) := univ.filter fun j => C.topWeight j ≠ 0
  let e : Fin supp.card ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  let C' : ThrOfPolyThrGate n := {
    gateCount := supp.card
    topWeight := fun k => (C.topWeight (e k).val : ℝ)
    topThreshold := (C.topThreshold : ℝ)
    bottomWeight := fun k => C.bottomWeight (e k).val
    bottomThreshold := fun k => C.bottomThreshold (e k).val
  }
  refine ⟨C', ?_, ?_, fun x => ?_⟩
  · have hcard : supp.card ≤ C.topWeightL1 := by
      calc supp.card = ∑ _j ∈ supp, 1 := by simp only [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ j ∈ supp, (C.topWeight j).natAbs := sum_le_sum fun j hj =>
            Int.natAbs_pos.mpr (mem_filter.mp hj).2
        _ ≤ C.topWeightL1 := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact hcard.trans htop
  · refine (Finset.sup_le fun k _ => ?_).trans hbot
    exact Finset.le_sup (f := fun j : Fin C.gateCount => ∑ a : Fin n, (C.bottomWeight j a).natAbs)
      (mem_univ (e k).val)
  · rw [heval x]
    suffices h : C.eval x = C'.eval x by rw [h]
    rw [ThrOfPolyThrGate.eval, MajOfMajGate.eval, ← ltfEval_intCast, ltfEval, ltfEval]
    congr 2
    calc
      (∑ j : Fin C.gateCount, (C.topWeight j : ℝ) *
          ((intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x).toNat : ℝ))
        = ∑ j ∈ supp, (C.topWeight j : ℝ) *
            ((intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x).toNat : ℝ) := by
            symm
            refine Finset.sum_subset (subset_univ supp) fun j _ hj => ?_
            have h0 : C.topWeight j = 0 := by
              simpa only [supp, mem_filter, mem_univ, true_and, not_not] using hj
            simp only [h0, Int.cast_zero, zero_mul]
      _ = ∑ p : supp, (C.topWeight p.val : ℝ) *
            ((intLtfEval (C.bottomWeight p.val) (C.bottomThreshold p.val) x).toNat : ℝ) :=
            (Finset.sum_coe_sort supp _).symm
      _ = ∑ k : Fin supp.card, (C.topWeight (e k).val : ℝ) *
            ((intLtfEval (C.bottomWeight (e k).val) (C.bottomThreshold (e k).val) x).toNat : ℝ) :=
            (e.sum_comp _).symm

/-- **`THR_∞ ∘ AND ⊆ THR_∞ ∘ THR_{poly}`**: every literal conjunction is an integer LTF of
`ℓ₁`-weight at most `n`. -/
theorem thrOfAndClass_subset_thrOfPolyThrClass : ThrOfAndClass ⊆ ThrOfPolyThrClass := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨fun n => s n + n, by fun_prop, fun n => ?_⟩
  obtain ⟨C, ht, heval⟩ := hL n
  let wBot (r : Fin C.termCount) (a : Fin n) : ℤ :=
    if Disjoint (C.posLits r) (C.negLits r) then
      if a ∈ C.posLits r then 1 else if a ∈ C.negLits r then -1 else 0
    else 0
  let θBot (r : Fin C.termCount) : ℤ :=
    if Disjoint (C.posLits r) (C.negLits r) then ((C.posLits r).card : ℤ) else 1
  let C' : ThrOfPolyThrGate n := {
    gateCount := C.termCount
    topWeight := C.weight
    topThreshold := C.threshold
    bottomWeight := wBot
    bottomThreshold := θBot
  }
  have hterm (r : Fin C.termCount) (x : BitString n) :
      intLtfEval (wBot r) (θBot r) x = literalTermEval (C.posLits r) (C.negLits r) x := by
    rw [intLtfEval, literalTermEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    by_cases hdisj : Disjoint (C.posLits r) (C.negLits r)
    · simp only [wBot, θBot, hdisj, ite_true]
      have hsplit :
          (∑ a : Fin n, (if a ∈ C.posLits r then (1 : ℤ) else if a ∈ C.negLits r then -1 else 0) *
              ((x a).toNat : ℤ)) =
            (∑ a ∈ C.posLits r, ((x a).toNat : ℤ)) - ∑ a ∈ C.negLits r, ((x a).toNat : ℤ) := by
        have hdisj' : ∀ a, a ∈ C.posLits r → a ∉ C.negLits r :=
          fun a ha => Finset.disjoint_left.mp hdisj ha
        have hpoint (a : Fin n) :
            (if a ∈ C.posLits r then (1 : ℤ) else if a ∈ C.negLits r then -1 else 0) *
              ((x a).toNat : ℤ) =
            (if a ∈ C.posLits r then ((x a).toNat : ℤ) else 0) -
              (if a ∈ C.negLits r then ((x a).toNat : ℤ) else 0) := by
          by_cases haP : a ∈ C.posLits r
          · simp only [haP, hdisj' a haP, ite_true, ite_false, one_mul, sub_zero]
          · by_cases haN : a ∈ C.negLits r
            · simp only [haP, haN, ite_false, ite_true, zero_sub, neg_one_mul]
            · simp only [haP, haN, ite_false, zero_mul, sub_zero]
        simp only [hpoint, sum_sub_distrib, ← Finset.sum_filter, filter_mem_eq_inter, univ_inter]
      rw [hsplit]
      have hP_le : (∑ a ∈ C.posLits r, ((x a).toNat : ℤ)) ≤ ((C.posLits r).card : ℤ) := by
        calc (∑ a ∈ C.posLits r, ((x a).toNat : ℤ))
            ≤ ∑ _a ∈ C.posLits r, (1 : ℤ) := sum_le_sum fun a _ => by
              cases x a <;> norm_num
          _ = ((C.posLits r).card : ℤ) := by simp only [sum_const, nsmul_eq_mul, mul_one]
      have hN_nonneg : (0 : ℤ) ≤ ∑ a ∈ C.negLits r, ((x a).toNat : ℤ) :=
        sum_nonneg fun a _ => Nat.cast_nonneg _
      constructor
      · intro hge
        have hPeq : (∑ a ∈ C.posLits r, ((x a).toNat : ℤ)) = ((C.posLits r).card : ℤ) := by omega
        have hNeq : (∑ a ∈ C.negLits r, ((x a).toNat : ℤ)) = 0 := by omega
        constructor
        · intro a ha
          cases hxa : x a
          · exfalso
            have hlt : (∑ b ∈ C.posLits r, ((x b).toNat : ℤ)) < ((C.posLits r).card : ℤ) := by
              have := Finset.sum_lt_sum (s := C.posLits r)
                (f := fun b => ((x b).toNat : ℤ)) (g := fun _ => (1 : ℤ))
                (fun b _ => by cases x b <;> norm_num)
                ⟨a, ha, by simp only [hxa, Bool.toNat_false, Nat.cast_zero, zero_lt_one]⟩
              simpa only [sum_const, nsmul_eq_mul, mul_one] using this
            omega
          · rfl
        · intro a ha
          cases hxa : x a
          · rfl
          · exfalso
            have hpos : (0 : ℤ) < ∑ b ∈ C.negLits r, ((x b).toNat : ℤ) := by
              have := Finset.sum_lt_sum (s := C.negLits r)
                (f := fun _ => (0 : ℤ)) (g := fun b => ((x b).toNat : ℤ))
                (fun b _ => Nat.cast_nonneg _)
                ⟨a, ha, by simp only [hxa, Bool.toNat_true, Nat.cast_one, zero_lt_one]⟩
              simpa only [sum_const_zero] using this
            omega
      · rintro ⟨hP, hN⟩
        have hPeq : (∑ a ∈ C.posLits r, ((x a).toNat : ℤ)) = ((C.posLits r).card : ℤ) := by
          calc (∑ a ∈ C.posLits r, ((x a).toNat : ℤ))
              = ∑ _a ∈ C.posLits r, (1 : ℤ) := sum_congr rfl fun a ha => by
                  simp only [hP a ha, Bool.toNat_true, Nat.cast_one]
            _ = ((C.posLits r).card : ℤ) := by simp only [sum_const, nsmul_eq_mul, mul_one]
        have hNeq : (∑ a ∈ C.negLits r, ((x a).toNat : ℤ)) = 0 :=
          sum_eq_zero fun a ha => by simp only [hN a ha, Bool.toNat_false, Nat.cast_zero]
        omega
    · simp only [wBot, θBot, hdisj, ite_false, zero_mul, sum_const_zero]
      constructor
      · intro h1; omega
      · rintro ⟨hP, hN⟩
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨a, haP, haN⟩ := hdisj
        have := (hP a haP).symm.trans (hN a haN)
        exact absurd this Bool.true_eq_false.mp
  refine ⟨C', ht.trans (Nat.le_add_right _ _), ?_, fun x => ?_⟩
  · refine (Finset.sup_le fun r _ => ?_).trans (Nat.le_add_left n (s n))
    calc (∑ a : Fin n, (wBot r a).natAbs)
        ≤ ∑ _a : Fin n, 1 := sum_le_sum fun a _ => by
          simp only [wBot]
          split_ifs <;> decide
      _ = n := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · rw [heval x]
    simp only [C', ThrOfPolyThrGate.eval, ThrOfAndGate.eval, hterm]

/-- **`THR_∞ ∘ THR_{poly} ⊆ THR_∞ ∘ SYM`**. -/
theorem thrOfPolyThrClass_subset_thrOfSymClass : ThrOfPolyThrClass ⊆ ThrOfSymClass := by
  rintro L ⟨s, hs, hL⟩
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨C, hg, hw, heval⟩ := hL n
  exact ⟨toThrOfSymGate C, by simpa only [gateCount_toThrOfSymGate] using hg,
    by simpa only [maxBottomFanIn_toThrOfSymGate] using hw,
    fun x => by simpa only [eval_toThrOfSymGate] using heval x⟩

/-- `firstBitLang ∈ THR_∞ ∘ THR_{poly}`: checked non-vacuity witness for `ThrOfPolyThrClass`. -/
theorem firstBitLang_mem_thrOfPolyThrClass : firstBitLang ∈ ThrOfPolyThrClass :=
  majOfMajClass_subset_thrOfPolyThrClass firstBitLang_mem_majOfMajClass

/-- `firstBitLang ∈ THR_∞ ∘ SYM`: checked non-vacuity witness for `ThrOfSymClass`. -/
theorem firstBitLang_mem_thrOfSymClass : firstBitLang ∈ ThrOfSymClass :=
  thrOfPolyThrClass_subset_thrOfSymClass firstBitLang_mem_thrOfPolyThrClass

/-- **`ip2Lang ∈ AC⁰[2]`**: `ip2Slice n` is computed by a depth-2 `MOD_2 ∘ AND_2` circuit of
size `n / 2 + 1`. -/
theorem ip2Lang_mem_AC0Mod_two : (ip2Lang : Language Bool) ∈ AC0Mod 2 := by
  refine ConstDepth.mem_iff.2 ⟨2, fun n => n / 2 + 1, by fun_prop, fun n => ?_⟩
  let andGate (i : Fin (n / 2)) : Circuit Unbounded.extSignature n 1 :=
    Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 2))
      ![⟨i.val, by omega⟩, ⟨n / 2 + i.val, by omega⟩]
  let C : Circuit Unbounded.extSignature n 1 :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (n / 2)) id).comp (Circuit.pi andGate)
  refine ⟨C, fun x => ?_, ?_, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, single_apply]
    change C.eval (Unbounded.extInterpretation (modGate 2)) x 0 =
      (Language.ofSlices ip2Slice).slice n x
    rw [Language.slice_ofSlices]
    simp only [C, andGate, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi, id_eq,
      Unbounded.extInterpretation_gate, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, modGate_two_eq_parity, parity, parityOn_eq_sum,
      ip2Slice, dotProduct]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Bool.mul_eq_and]
    cases x ⟨i.val, by omega⟩ <;> cases x ⟨n / 2 + i.val, by omega⟩ <;> decide
  · refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_oneGate]
    have hpi : (Circuit.pi andGate).depth ≤ 1 :=
      Circuit.depth_pi_le andGate fun i => (Circuit.depth_oneGate _ _).le
    omega
  · simp only [C, andGate, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi,
      Unbounded.ExtOp.arity, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

private theorem eventually_lt_two_pow_div_two {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∀ᶠ n in atTop, s n < 2 ^ (n / 2) := by
  obtain ⟨d, hd⟩ := hs
  have hg : PolynomiallyBounded (fun k : ℕ => (2 * k + 2) ^ d) := by fun_prop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hd
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hg.eventually_lt_two_pow
  rw [eventually_atTop]
  refine ⟨max N₁ (2 * N₂), fun n hn => ?_⟩
  have h1 : s n ≤ n ^ d := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : n ≤ 2 * (n / 2) + 2 := by omega
  have h3 : N₂ ≤ n / 2 := by
    have : 2 * N₂ ≤ n := le_trans (le_max_right _ _) hn
    omega
  exact lt_of_le_of_lt (h1.trans (Nat.pow_le_pow_left h2 d)) (hN₂ (n / 2) h3)

/-- **`ip2Lang ∉ THR_∞ ∘ SYM`**: no polynomial-size, polynomial-fan-in `THR_∞ ∘ SYM` family
(even with completely unrestricted real top weights and threshold) decides `ip2Lang`. -/
theorem ip2Lang_notMem_thrOfSymClass : ip2Lang ∉ ThrOfSymClass := by
  rintro ⟨s, hs, hC⟩
  have hpoly : PolynomiallyBounded (fun n => (1 + s n * (s n / 2 + 1)) ^ 2) := by
    have hdiv : PolynomiallyBounded (fun n => s n / 2) :=
      hs.mono (Eventually.of_forall fun n => Nat.div_le_self (s n) 2)
    fun_prop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_two_pow_div_two hpoly)
  obtain ⟨C, hg, hfan, heval⟩ := hC N
  have hslice (z : BitString N) : C.eval z = ip2Slice N z := by
    refine Bool.eq_iff_iff.mpr ((heval z).symm.trans ?_)
    have hmem : List.ofFn z ∈ Language.ofSlices ip2Slice ↔ ip2Slice N z = true := by
      rw [Language.mem_ofSlices]
      have hcong : ∀ {k : ℕ} (hk : k = N) (u : BitString k),
          (∀ i : Fin k, u i = z (Fin.cast hk i)) → ip2Slice k u = ip2Slice N z := by
        rintro _ rfl u hu
        congr 1
        funext i
        exact hu i
      rw [hcong List.length_ofFn (fun i => (List.ofFn z)[i]) fun i => by
        change (List.ofFn z)[i.val] = z ⟨i.val, _⟩
        exact List.getElem_ofFn i.isLt]
    exact hmem
  have hlb := two_pow_div_two_le_thrOfSym_ip2Slice_sq C hslice
  have hub := hN N le_rfl
  have hdiv : C.maxBottomFanIn / 2 ≤ s N / 2 := Nat.div_le_div_right hfan
  have hmono : (1 + C.gateCount * (C.maxBottomFanIn / 2 + 1)) ^ 2 ≤
      (1 + s N * (s N / 2 + 1)) ^ 2 :=
    Nat.pow_le_pow_left
      (Nat.add_le_add_left (Nat.mul_le_mul hg (Nat.add_le_add_right hdiv 1)) 1) 2
  omega

/-- **`P ⊄ THR_∞ ∘ SYM`** (unconditional; implies `P ⊄ THR_∞ ∘ THR_{poly}` via
`thrOfPolyThrClass_subset_thrOfSymClass`). -/
theorem P_not_subset_thrOfSymClass : ¬ Complexity.P encBits ⊆ ThrOfSymClass :=
  fun h => ip2Lang_notMem_thrOfSymClass (h ip2Lang_mem_P)

/-- **`AC⁰[2] ⊄ THR_∞ ∘ SYM`** (unconditional; implies `AC⁰[2] ⊄ THR_∞ ∘ THR_{poly}` via
`thrOfPolyThrClass_subset_thrOfSymClass`). -/
theorem AC0Mod_two_not_subset_thrOfSymClass :
    ¬ (AC0Mod 2 : Set (Set (List Bool))) ⊆ ThrOfSymClass :=
  fun h => ip2Lang_notMem_thrOfSymClass (h ip2Lang_mem_AC0Mod_two)

/-- **`TC⁰ ⊄ THR_∞ ∘ SYM`** (unconditional; follows from `ip2Lang ∈ AC⁰[2] ⊆ TC⁰` and
`ip2Lang ∉ THR_∞ ∘ SYM`). -/
theorem TC0_not_subset_thrOfSymClass : ¬ (TC0 : Set (Set (List Bool))) ⊆ ThrOfSymClass :=
  fun h => ip2Lang_notMem_thrOfSymClass (h (AC0Mod_subset_TC0 2 ip2Lang_mem_AC0Mod_two))

end Cslib.Circuits.Boolean.WeightedThreshold
