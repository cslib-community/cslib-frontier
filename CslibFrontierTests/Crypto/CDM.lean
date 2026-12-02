/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.CDM
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Multiplicative linear secret sharing: checked instances

An ordinary `module` client of `CslibFrontier.Crypto.Protocols.MPC.CDM`, over `ZMod 5`.

* `replicated3` is replicated 2-out-of-3 sharing: the secret is `x₁ + x₂ + x₃` and each party
  holds two of the three summands. It is multiplicative (`replicated3_isMultiplicative`, checked
  through the matrix form), so it is `Q2`, and a concrete gate evaluation on shares of `2` and `4`
  returns shares of `3 = 2 * 4`. It is not strongly multiplicative, because its three singletons
  are rejected and cover the parties (`replicated3_not_isStronglyMultiplicative`).
* Hypotheses of the gate theorems are probed on `replicated3`. With the entrywise recombination
  the local products of the same shares sum to `1`, not `3`. With the zero recombination every
  execution on shares of `1` and `1` reconstructs `0` (`zeroRecombination_reconstructs_zero`), so
  correctness needs multiplicativity. For the accepted coalition `{0, 1}` the views depend on the
  input of party `2` (`accepted_coalition_views_depend_on_honest_input`), so privacy needs the
  coalition to be rejected.
* `additive2` is additive 2-out-of-2 sharing. Its two singletons are rejected and cover the
  parties, so no recombination is multiplicative (`additive2_not_isMultiplicative`); two explicit
  sharings of `1` have vanishing local products under every recombination.
* The threshold structure on three parties is `Q2` at threshold `2` and not at threshold `3`.
-/

public section

namespace CslibFrontierTests.Crypto.CDM

open Cslib.Circuits Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.CDM

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Replicated 2-out-of-3 sharing -/

/-- Replicated 2-out-of-3 sharing over `ZMod 5`. On the vector `(s, r₁, r₂)` the summands are
`x₁ = r₁`, `x₂ = r₂` and `x₃ = s - r₁ - r₂`; party `0` holds `(x₂, x₃)`, party `1` holds
`(x₃, x₁)` and party `2` holds `(x₁, x₂)`. -/
def replicated3 : MonotoneSpanProgram (ZMod 5) (Fin 3) where
  tailDim := 2
  rowDim := fun _ => 2
  matrix
    | 0 => !![0, 0, 1; 1, -1, -1]
    | 1 => !![1, -1, -1; 0, 1, 0]
    | 2 => !![0, 1, 0; 0, 0, 1]

/-- The recombination of `replicated3`: a party holding `(y, z)` and `(y', z')` computes
`y * y' + y * z' + z * y'`, so that every product `xᵢ * xⱼ'` is counted by exactly one party. -/
def replicated3Rho : ProductRecombination replicated3 := fun _ => !![1, 1; 1, 0]

/-- The entrywise recombination `y * y' + z * z'`, which misses the cross terms. -/
def entrywiseRho : ProductRecombination replicated3 := fun _ => !![1, 0; 0, 1]

theorem replicated3_isMultiplicative : IsMultiplicative replicated3 replicated3Rho :=
  (isMultiplicative_iff_sum_transpose_mul _ _).mpr (by decide)

/-- The matrix form detects a wrong recombination. -/
theorem entrywiseRho_not_isMultiplicative : ¬ IsMultiplicative replicated3 entrywiseRho := by
  rw [isMultiplicative_iff_sum_transpose_mul]
  decide

theorem replicated3_not_accepts_singleton (i : Fin 3) : ¬ replicated3.Accepts {i} := by
  fin_cases i
  · refine MonotoneSpanProgram.not_accepts_of_exists_nullVector replicated3 ![1, 1, 0] rfl ?_
    intro j hj
    fin_cases j <;> first | exact absurd hj (by decide) | decide
  · refine MonotoneSpanProgram.not_accepts_of_exists_nullVector replicated3 ![1, 0, 1] rfl ?_
    intro j hj
    fin_cases j <;> first | exact absurd hj (by decide) | decide
  · refine MonotoneSpanProgram.not_accepts_of_exists_nullVector replicated3 ![1, 0, 0] rfl ?_
    intro j hj
    fin_cases j <;> first | exact absurd hj (by decide) | decide

theorem replicated3_accepts_01 : replicated3.Accepts {0, 1} := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  let w : (i : ({0, 1} : Finset (Fin 3))) → Fin (replicated3.rowDim i.val) → ZMod 5 :=
    fun i => match i with
      | ⟨0, _⟩ => ![1, 1]
      | ⟨1, _⟩ => ![0, 1]
  refine ⟨w, ?_⟩
  ext j
  fin_cases j <;> decide

/-- A multiplicative span program is `Q2`; here the witness outside `{0}` and `{1}` is party
`2`. -/
example : ∃ i : Fin 3, i ∉ ({0} : Finset (Fin 3)) ∧ i ∉ ({1} : Finset (Fin 3)) :=
  replicated3_isMultiplicative.isQ2 {0} {1}
    (replicated3_not_accepts_singleton 0) (replicated3_not_accepts_singleton 1)

/-- `replicated3` is multiplicative but not strongly multiplicative: the three singletons are
rejected and cover the parties, so the access structure is not `Q3`. -/
theorem replicated3_not_isStronglyMultiplicative : ¬ IsStronglyMultiplicative replicated3 := by
  intro h
  obtain ⟨i, h0, h1, h2⟩ := h.isQ3 {0} {1} {2} (replicated3_not_accepts_singleton 0)
    (replicated3_not_accepts_singleton 1) (replicated3_not_accepts_singleton 2)
  fin_cases i
  · exact h0 (by decide)
  · exact h1 (by decide)
  · exact h2 (by decide)

/-! ### A concrete gate evaluation: `2 * 4 = 3` in `ZMod 5` -/

/-- The local products of the shares of `2` under key `(1, 3)` and of `4` under key `(2, 2)`
sum to `3`. -/
example :
    ∑ i, localProduct replicated3 replicated3Rho i
      (linearShare replicated3 ![1, 3] 2 i) (linearShare replicated3 ![2, 2] 4 i) = 3 := by
  decide

/-- On the same shares the entrywise recombination gives `1`, which is not the product. -/
example :
    ∑ i, localProduct replicated3 entrywiseRho i
      (linearShare replicated3 ![1, 3] 2 i) (linearShare replicated3 ![2, 2] 4 i) = 1 := by
  decide

/-- Fresh resharing keys of the three parties for the concrete evaluation. -/
def freshKeys : Fin 3 → LinearKey replicated3 := ![![1, 1], ![0, 2], ![4, 3]]

/-- After resharing under `freshKeys` and adding the sub-shares, every party holds its share of
`3` under the key `(0, 1)`, the sum of the fresh keys. -/
example (j : Fin 3) :
    ∑ s, subShare replicated3 replicated3Rho s
        (linearShare replicated3 ![1, 3] 2 s, linearShare replicated3 ![2, 2] 4 s)
        (freshKeys s) j =
      linearShare replicated3 ![0, 1] 3 j := by
  fin_cases j <;> decide

/-! ### Correctness needs multiplicativity -/

/-- With the zero recombination, every execution of the gate on shares of `1` and `1` outputs
shares from which `{0, 1}` reconstructs `0`, not `1 * 1`. -/
theorem zeroRecombination_reconstructs_zero (k₁ k₂ : LinearKey replicated3)
    {res : ((i : Fin 3) → PartyView (MulInput replicated3) (fun _ => LinearKey replicated3)
        (allToAllSchedule 3 (spec := noOracleSpec) (SubShares replicated3)) i) ×
      ((i : Fin 3) → LinearShare replicated3 i)}
    (hres : res ∈ ((mulProtocol replicated3 0).evalWith noOracleWorld
        (fun i => (linearShare replicated3 k₁ 1 i, linearShare replicated3 k₂ 1 i))).support) :
    linearReconstruct replicated3 {0, 1} (fun i => res.snd i.val) = 0 ∧ (0 : ZMod 5) ≠ 1 * 1 := by
  refine ⟨?_, by decide⟩
  rw [output_mulProtocol replicated3 0 _ hres,
    Finset.sum_eq_zero fun s _ => localProduct_eq_zero_of_eq_zero replicated3 rfl _ _]
  exact linearReconstruct_linearShare replicated3 _ 0 replicated3_accepts_01

/-! ### Privacy needs a rejected coalition -/

/-- Inputs in which every party holds zero shares. -/
def zeroInputs : (i : Fin 3) → MulInput replicated3 i := fun _ => (0, 0)

/-- Inputs that differ from `zeroInputs` only at party `2`, whose local product becomes `1`. -/
def oneAtTwo : (i : Fin 3) → MulInput replicated3 i
  | 0 => (0, 0)
  | 1 => (0, 0)
  | 2 => (![1, 0], ![1, 0])

/-- What the coalition `{0, 1}` reconstructs from the outputs it computes from its views. -/
noncomputable def coalitionProduct
    (views : (i : ({0, 1} : Finset (Fin 3))) →
      PartyView (MulInput replicated3) (fun _ => LinearKey replicated3)
        (allToAllSchedule 3 (spec := noOracleSpec) (SubShares replicated3)) i) : ZMod 5 :=
  linearReconstruct replicated3 {0, 1} fun i =>
    (mulProtocol replicated3 replicated3Rho).outputOfView i.val (views i)

/-- From its views, the accepted coalition `{0, 1}` always reconstructs the sum of all local
products. -/
theorem map_coalitionProduct (uv : (i : Fin 3) → MulInput replicated3 i) :
    (((mulProtocol replicated3 replicated3Rho).evalWith noOracleWorld uv).map
        (fun r => Finset.restrict {0, 1} r.fst)).map coalitionProduct =
      PMF.pure (∑ s, localProduct replicated3 replicated3Rho s (uv s).fst (uv s).snd) := by
  rw [evalWith_mulProtocol, PMF.map_comp, PMF.map_comp]
  refine (congrArg (PMF.map · _) (funext fun κ => ?_)).trans (PMF.map_const _ _)
  simp only [Function.comp_def, coalitionProduct, Finset.restrict, outputOfView_mulViewOf,
    subShare, sum_linearShare]
  exact linearReconstruct_linearShare replicated3 _ _ replicated3_accepts_01

/-- `map_restrict_evalWith_mulProtocol_eq_of_restrict_eq` fails for the accepted coalition
`{0, 1}`: `zeroInputs` and `oneAtTwo` agree on `{0, 1}`, yet the coalition's views differ in
distribution, because it reconstructs `0` in one case and `1` in the other. -/
theorem accepted_coalition_views_depend_on_honest_input :
    Finset.restrict ({0, 1} : Finset (Fin 3)) zeroInputs = Finset.restrict {0, 1} oneAtTwo ∧
      ((mulProtocol replicated3 replicated3Rho).evalWith noOracleWorld zeroInputs).map
          (fun r => Finset.restrict {0, 1} r.fst) ≠
        ((mulProtocol replicated3 replicated3Rho).evalWith noOracleWorld oneAtTwo).map
          (fun r => Finset.restrict {0, 1} r.fst) := by
  refine ⟨?_, fun h => ?_⟩
  · funext ⟨i, hi⟩
    fin_cases i
    · rfl
    · rfl
    · exact absurd hi (by decide)
  · have hmap := congrArg (PMF.map coalitionProduct) h
    rw [map_coalitionProduct, map_coalitionProduct] at hmap
    have hne :
        (∑ s, localProduct replicated3 replicated3Rho s (zeroInputs s).fst (zeroInputs s).snd) ≠
          ∑ s, localProduct replicated3 replicated3Rho s (oneAtTwo s).fst (oneAtTwo s).snd := by
      decide
    have hsupp := congrArg PMF.support hmap
    rw [PMF.support_pure, PMF.support_pure] at hsupp
    exact hne (Set.singleton_eq_singleton_iff.mp hsupp)

/-- For the rejected coalition `{0}` the same two input tuples give the same views. -/
example :
    ((mulProtocol replicated3 replicated3Rho).evalWith noOracleWorld zeroInputs).map
        (fun r => Finset.restrict {0} r.fst) =
      ((mulProtocol replicated3 replicated3Rho).evalWith noOracleWorld oneAtTwo).map
        (fun r => Finset.restrict {0} r.fst) := by
  refine map_restrict_evalWith_mulProtocol_eq_of_restrict_eq replicated3 replicated3Rho
    (replicated3_not_accepts_singleton 0) (funext fun ⟨i, hi⟩ => ?_)
  fin_cases i
  · rfl
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

/-! ### Additive 2-out-of-2 sharing is not multiplicative -/

/-- Additive 2-out-of-2 sharing over `ZMod 5`: party `0` holds `r` and party `1` holds `s - r`. -/
def additive2 : MonotoneSpanProgram (ZMod 5) (Fin 2) where
  tailDim := 1
  rowDim := fun _ => 1
  matrix
    | 0 => !![0, 1]
    | 1 => !![1, -1]

theorem additive2_not_accepts_zero : ¬ additive2.Accepts {0} := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector additive2 ![1, 0] rfl ?_
  intro j hj
  fin_cases j <;> first | exact absurd hj (by decide) | decide

theorem additive2_not_accepts_one : ¬ additive2.Accepts {1} := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector additive2 ![1, 1] rfl ?_
  intro j hj
  fin_cases j <;> first | exact absurd hj (by decide) | decide

/-- No recombination makes `additive2` multiplicative: `{0}` and `{1}` are rejected and cover the
parties. -/
theorem additive2_not_isMultiplicative (ρ : ProductRecombination additive2) :
    ¬ IsMultiplicative additive2 ρ := by
  intro h
  obtain ⟨i, h0, h1⟩ := h.isQ2 {0} {1} additive2_not_accepts_zero additive2_not_accepts_one
  fin_cases i
  · exact h0 (by decide)
  · exact h1 (by decide)

/-- The explicit obstruction: the sharings `(0, 1)` and `(1, 0)` of `1` have local products that
sum to `0` under every recombination, while the product of the secrets is `1`. -/
example (ρ : ProductRecombination additive2) :
    ∑ i, localProduct additive2 ρ i
      (linearShare additive2 ![0] 1 i) (linearShare additive2 ![1] 1 i) = 0 := by
  have h0 : linearShare additive2 ![0] 1 0 = 0 := by decide
  have h1 : linearShare additive2 ![1] 1 1 = 0 := by decide
  rw [Fin.sum_univ_two, h0, h1, localProduct_zero_left, localProduct_zero_right, add_zero]

/-! ### The `Q2` boundary for threshold structures -/

/-- On three parties, threshold `2` is `Q2` (two single parties do not cover) and threshold `3`
is not (two pairs do). -/
example :
    (AccessStructure.threshold (Fin 3) 2).IsQ2 ∧ ¬ (AccessStructure.threshold (Fin 3) 3).IsQ2 := by
  simp [AccessStructure.threshold_isQ2_iff]

end CslibFrontierTests.Crypto.CDM
