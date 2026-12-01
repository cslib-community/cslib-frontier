/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate
public import Mathlib.Algebra.Field.ZMod

/-!
# Symmetric Bivariate Polynomial Secret Sharing: Checked Instances

Concrete witnesses and boundary tests for
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate`:

* Over `ZMod 7` (`n = 4, t = 1`, evaluation points `1, 2, 3, 4`): symmetric sharing `P4` of secret
  `5`, row/column equality and pairwise consistency, unique global consistency reconstruction from
  `H4 = {0, 2}` of size `t + 1 = 2`, Lagrange recovery of missing party `3`'s entire sub-share
  polynomial and Shamir share, and exact `t = 1` privacy equality for `T4 = {2}`.
* Over `ZMod 11` (`n = 5, t = 2`, evaluation points `1, 2, 3, 4, 5`): symmetric sharing `P5` of
  secret `4`, unique global consistency reconstruction from `H5 = {0, 1, 3}` of size `t + 1 = 3`,
  Lagrange recovery of missing party `4`'s sub-share polynomial and Shamir share, and exact `t = 2`
  privacy equality for `T5 = {1, 4}`.
* Negative boundaries: a pairwise inconsistency `(g 0).eval (α 1) ≠ (g 1).eval (α 0)` blocks any
  symmetric bivariate lifting, and exceeding the threshold (`|T| = t + 1 = 2`) breaks distribution
  equality because `Shamir.reconstruct` recovers `s = 5 ≠ 1`.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.ShamirBivariate

open Finset
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Four-party Shamir parameters over `ZMod 7` with threshold `1` and points `1, 2, 3, 4`. -/
def params4 : Params (ZMod 7) (Fin 4) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

/-- Five-party Shamir parameters over `ZMod 11` with threshold `2` and points `1, 2, 3, 4, 5`. -/
def params5 : Params (ZMod 11) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 11)
  point_injective := by decide
  point_nonzero := by decide

/-! ### 1. `ZMod 7` (`n = 4, t = 1`) sharing, global consistency, recovery, and privacy -/

/-- Symmetric degree-`(1, 1)` polynomial `5 + 2 X + 2 Y + 3 X Y` over `ZMod 7`. -/
def coeff4 : Fin 2 → Fin 2 → ZMod 7
  | 0, 0 => 5
  | 0, 1 => 2
  | 1, 0 => 2
  | 1, 1 => 3

/-- Concrete symmetric bivariate polynomial `P4` over `ZMod 7` sharing secret `5`. -/
def P4 : SymBivarPoly (ZMod 7) 1 where
  coeff := coeff4
  symm i j := by fin_cases i <;> fin_cases j <;> rfl

theorem P4_secret : P4.secret = 5 := rfl

theorem P4_rowPoly_eq_colPoly (x : ZMod 7) : P4.rowPoly x = P4.colPoly x :=
  P4.rowPoly_eq_colPoly x

theorem P4_pairwise_consistent (i j : Fin 4) :
    (P4.rowPoly (params4.point i)).eval (params4.point j) =
      (P4.rowPoly (params4.point j)).eval (params4.point i) :=
  P4.pairwise_consistent (params4.point i) (params4.point j)

theorem P4_rowPoly_0_eval_zero :
    (P4.rowPoly (params4.point 0)).eval 0 = 0 := by
  let P4' : SymBivarPoly (ZMod 7) params4.threshold := P4
  rw [show P4.rowPoly (params4.point 0) = P4'.rowPoly (params4.point 0) from rfl,
    P4'.rowPoly_eval_zero_eq_share params4]
  have hdeg : (Polynomial.tailPolynomial params4.threshold
      (fun j => P4'.coeff 0 j.succ)).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp (Polynomial.tailPolynomial_degree_lt 1 _)
  have hc : (Polynomial.tailPolynomial params4.threshold
      (fun j => P4'.coeff 0 j.succ)).coeff 0 = 2 :=
    Polynomial.tailPolynomial_coeff 1 (fun j => P4'.coeff 0 j.succ) 0
  rw [share, Polynomial.sharingPolynomial_eval, _root_.Polynomial.eq_C_of_degree_le_zero hdeg, hc,
    _root_.Polynomial.eval_C]
  decide

/-- Honest sub-share polynomials for `P4` restricted to `H4 = {0, 2}` (size `t + 1 = 2`). -/
noncomputable def shares4 (i : Fin 4) : _root_.Polynomial (ZMod 7) :=
  P4.rowPoly (params4.point i)

theorem shares4_consistent (i j : Fin 4) :
    (shares4 i).eval (params4.point j) = (shares4 j).eval (params4.point i) :=
  P4_pairwise_consistent i j

/-- Global consistency over `ZMod 7`: `H4 = {0, 2}` uniquely reconstructs `P4`. -/
theorem P4_unique_from_H4 :
    ∀ Q : SymBivarPoly (ZMod 7) 1,
      (∀ i ∈ ({0, 2} : Finset (Fin 4)), Q.rowPoly (params4.point i) = shares4 i) →
        Q = P4 := by
  have hunique := existsUnique_of_pairwiseConsistent (F := ZMod 7) 1
    (H := ({0, 2} : Finset (Fin 4)))
    (params4.point_injective.injOn) (by decide) shares4
    (fun i _ => P4.natDegree_rowPoly_le (params4.point i))
    (fun i _ j _ => shares4_consistent i j)
  intro Q hQ
  exact (hunique.unique hQ fun i _ => rfl)

/-- Missing-party sub-share recovery over `ZMod 7`: party `3 ∉ {0, 2}` gets `P4.rowPoly 4`. -/
theorem P4_recover_party3_poly :
    P4.rowPoly (params4.point 3) =
      _root_.Lagrange.interpolate ({0, 2} : Finset (Fin 4)) params4.point
        (fun i => (shares4 i).eval (params4.point 3)) :=
  P4.rowPoly_eq_lagrange_interpolate (params4.point_injective.injOn) (by decide) shares4
    (fun _ _ => rfl) 3

/-- Missing-party Shamir share recovery over `ZMod 7` without the dealer. -/
theorem P4_recover_party3_share :
    P4.eval 0 (params4.point 3) =
      reconstruct params4 ({0, 2} : Finset (Fin 4))
        (fun i => (shares4 i).eval (params4.point 3)) :=
  P4.eval_zero_eq_reconstruct params4 (by unfold authorized; decide) shares4 (fun _ _ => rfl) 3

/-- Exact `t = 1` privacy witness over `ZMod 7` for `T = {2}`. -/
theorem zmod7_privacy_singleton :
    (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness (ZMod 7) 1)).map
        (fun r (i : ({2} : Finset (Fin 4))) => (ofSecret 5 r).rowPoly (params4.point i)) =
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness (ZMod 7) 1)).map
        (fun r (i : ({2} : Finset (Fin 4))) => (ofSecret 1 r).rowPoly (params4.point i)) :=
  uniformOfFintype_map_rowPoly_eq params4 {2} (by decide) 5 1

/-! ### 2. `ZMod 11` (`n = 5, t = 2`) sharing, global consistency, recovery, and privacy -/

/-- Symmetric degree-`(2, 2)` coefficient matrix over `ZMod 11` with secret `4`. -/
def coeff5 : Fin 3 → Fin 3 → ZMod 11
  | 0, 0 => 4
  | 0, 1 => 1
  | 1, 0 => 1
  | 0, 2 => 2
  | 2, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 6
  | 2, 1 => 6
  | 2, 2 => 5

/-- Concrete symmetric degree-`(2, 2)` bivariate polynomial `P5` over `ZMod 11`. -/
def P5 : SymBivarPoly (ZMod 11) 2 where
  coeff := coeff5
  symm i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Honest sub-share polynomials for `P5`. -/
noncomputable def shares5 (i : Fin 5) : _root_.Polynomial (ZMod 11) :=
  P5.rowPoly (params5.point i)

/-- Global consistency over `ZMod 11`: `H5 = {0, 1, 3}` (size `t + 1 = 3`) uniquely determines
`P5`. -/
theorem P5_unique_from_H5 :
    ∀ Q : SymBivarPoly (ZMod 11) 2,
      (∀ i ∈ ({0, 1, 3} : Finset (Fin 5)), Q.rowPoly (params5.point i) = shares5 i) →
        Q = P5 := by
  have hunique := existsUnique_of_pairwiseConsistent (F := ZMod 11) 2
    (H := ({0, 1, 3} : Finset (Fin 5)))
    (params5.point_injective.injOn) (by decide) shares5
    (fun i _ => P5.natDegree_rowPoly_le (params5.point i))
    (fun i _ j _ => P5.pairwise_consistent (params5.point i) (params5.point j))
  intro Q hQ
  exact hunique.unique hQ fun i _ => rfl

/-- Missing-party sub-share recovery over `ZMod 11`: party `4 ∉ {0, 1, 3}` gets `P5.rowPoly 5`. -/
theorem P5_recover_party4_poly :
    P5.rowPoly (params5.point 4) =
      _root_.Lagrange.interpolate ({0, 1, 3} : Finset (Fin 5)) params5.point
        (fun i => (shares5 i).eval (params5.point 4)) :=
  P5.rowPoly_eq_lagrange_interpolate (params5.point_injective.injOn) (by decide) shares5
    (fun _ _ => rfl) 4

/-- Missing-party Shamir share recovery over `ZMod 11` without the dealer. -/
theorem P5_recover_party4_share :
    P5.eval 0 (params5.point 4) =
      reconstruct params5 ({0, 1, 3} : Finset (Fin 5))
        (fun i => (shares5 i).eval (params5.point 4)) :=
  P5.eval_zero_eq_reconstruct params5 (by unfold authorized; decide) shares5 (fun _ _ => rfl) 4

/-- Exact `t = 2` privacy witness over `ZMod 11` for `T = {1, 4}` (`|T| = 2`). -/
theorem zmod11_privacy_pair :
    (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness (ZMod 11) 2)).map
        (fun r (i : ({1, 4} : Finset (Fin 5))) => (ofSecret 4 r).rowPoly (params5.point i)) =
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarPoly (ZMod 11) 2)).map
        (fun P (i : ({1, 4} : Finset (Fin 5))) => P.rowPoly (params5.point i)) :=
  uniformOfFintype_map_rowPoly_eq_unconditioned params5 {1, 4} (by decide) 4

/-! ### 3. Negative boundary witnesses -/

/-- Pairwise inconsistency witness: `g 0 = 1` and `g 1 = 2` satisfy `(g 0)(α_1) ≠ (g 1)(α_0)`,
so no symmetric bivariate polynomial can match both row polynomials. -/
theorem inconsistent_pair_no_lift :
    let g : Fin 4 → _root_.Polynomial (ZMod 7) := fun i =>
      if i = 0 then _root_.Polynomial.C 1 else _root_.Polynomial.C 2
    ¬ ∃ P : SymBivarPoly (ZMod 7) 1,
        ∀ i ∈ ({0, 1} : Finset (Fin 4)), P.rowPoly (params4.point i) = g i := by
  intro g ⟨P, hP⟩
  have h01 : (P.rowPoly (params4.point 0)).eval (params4.point 1) =
      (P.rowPoly (params4.point 1)).eval (params4.point 0) :=
    P.pairwise_consistent (params4.point 0) (params4.point 1)
  rw [hP 0 (by decide), hP 1 (by decide)] at h01
  have hneq : ((1 : ZMod 7) = (2 : ZMod 7)) := by
    simpa only [g, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, _root_.Polynomial.eval_C] using h01
  exact absurd hneq (by decide)

/-- Exceeding the threshold (`|{0, 1}| = 2 = t + 1`) breaks distribution equality because
reconstructing the Shamir shares at `0` recovers `s = 5 ≠ 1`. -/
theorem authorized_coalition_breaks_privacy :
    (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness (ZMod 7) 1)).map
        (fun r (i : ({0, 1} : Finset (Fin 4))) => (ofSecret 5 r).rowPoly (params4.point i)) ≠
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness (ZMod 7) 1)).map
        (fun r (i : ({0, 1} : Finset (Fin 4))) => (ofSecret 1 r).rowPoly (params4.point i)) := by
  intro heq
  let dec : (({0, 1} : Finset (Fin 4)) → _root_.Polynomial (ZMod 7)) → ZMod 7 :=
    fun v => reconstruct params4 {0, 1} (fun i => (v i).eval 0)
  have hpush : ∀ s : ZMod 7,
      ((Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness (ZMod 7) 1)).map
          (fun r (i : ({0, 1} : Finset (Fin 4))) => (ofSecret s r).rowPoly (params4.point i))).map
          dec = PMF.pure s := by
    intro s
    have hconst :
        (fun (r : SymBivarRandomness (ZMod 7) 1) =>
          dec (fun i => (ofSecret s r).rowPoly (params4.point i))) = Function.const _ s := by
      funext r
      dsimp only [dec]
      have hshare :
          (fun i : ({0, 1} : Finset (Fin 4)) =>
            ((ofSecret s r).rowPoly (params4.point i)).eval 0) =
            fun (i : ({0, 1} : Finset (Fin 4))) =>
              share params4 (fun j => (ofSecret s r).coeff 0 j.succ) s i := by
        funext i
        erw [rowPoly_eval_zero_eq_share params4, secret_ofSecret]
        rfl
      rw [hshare]
      exact reconstruct_share_eq_secret params4 (s := ({0, 1} : Finset (Fin 4))) _ s
        (by unfold authorized; decide)
    rw [PMF.map_comp]
    change PMF.map (fun r => dec (fun i => (ofSecret s r).rowPoly (params4.point i))) _ = _
    rw [hconst, PMF.map_const]
  have hpure := congrArg (fun d => (d.map dec) (5 : ZMod 7)) heq
  rw [hpush 5, hpush 1] at hpure
  simp only [PMF.pure_apply, show (5 : ZMod 7) ≠ 1 by decide, ↓reduceIte] at hpure
  exact one_ne_zero hpure

end CslibFrontierTests.Crypto.ShamirBivariate
