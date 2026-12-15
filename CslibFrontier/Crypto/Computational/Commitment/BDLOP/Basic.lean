/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Hermite
public import CslibFrontier.Foundations.Algebra.Negacyclic.Map

/-!
# BDLOP Lattice Commitments: Core Definitions, Systematic Keys, and Deterministic Binding

Defines the BDLOP (Baum–Damgård–Lyubashevsky–Oechsner–Peikert) commitment scheme over the
negacyclic ring `R_q = ℤ_q[X] / (X^d + 1)` (`Negacyclic (ZMod q) d`):

* keys `BDLOPKey` (`A₁ ∈ R_q^{n_b × k}`, `A₂ ∈ R_q^{l × k}`),
* commitments `BDLOPCommitment` (`⟨A₁ · r, A₂ · r + m⟩`),
* relaxed openings `BDLOPRelaxedOpening` and the `Prop`-valued structure `IsBDLOPRelaxedOpening`,
* systematic Hermite-normal-form keys `bdlopSystematicKey` and their uniform distribution
  `bdlopSystematicKeyLaw`,
* deterministic kernel extraction `bdlop_binding_of_moduleSIS` turning two distinct-message relaxed
  openings into a `ModuleSIS.IsSolution`,
* canonical prefix-free encodings `encodeBDLOPCom` and `encodeBDLOPKey`.

## Main definitions

* `Cslib.Crypto.BDLOPKey`, `Cslib.Crypto.BDLOPCommitment`, `Cslib.Crypto.BDLOPRelaxedOpening`:
  keys, commitments, and relaxed openings.
* `Cslib.Crypto.bdlopCommit`, `Cslib.Crypto.IsBDLOPRelaxedOpening`: commitment evaluation and
  relaxed-opening verification predicate.
* `Cslib.Crypto.bdlopSystematicKey`, `Cslib.Crypto.bdlopSystematicKeyLaw`: systematic HNF key form
  and its uniform key distribution shared across binding and hiding.
* `Cslib.Crypto.encodeBDLOPCom`, `Cslib.Crypto.encodeBDLOPKey`: injective prefix-free encodings.

## Main results

* `Cslib.Crypto.bdlopCommit_isBDLOPRelaxedOpening`: honest short-randomness commitments admit a
  relaxed opening with unit factor `1`.
* `Cslib.Crypto.bdlop_binding_of_moduleSIS`: any commitment admitting two relaxed openings to
  distinct messages yields a short `ModuleSIS.IsSolution` for `key.A₁`.
* `Cslib.Crypto.encodeBDLOPCom_injective`, `Cslib.Crypto.encodeBDLOPKey_injective`: injectivity
  of commitment and key encodings.

## Implementation notes

* `IsBDLOPRelaxedOpening` is a `Prop`-valued `structure` with named fields (`isUnit_fBar`,
  `fBar_bound`, `r_bound`, `binding_eq`, `message_eq`) so downstream proofs avoid positional
  conjunction projections.
* Shared negacyclic polynomial-vector cast and scaling helpers (`BDLOP.castPoly`,
  `BDLOP.castPolyVec`, `BDLOP.polyScale`) live under `Cslib.Crypto.BDLOP` to keep `Cslib.Crypto`
  clean while giving `BDLOP.Basic` and `BDLOP.SigmaProofs` a common algebraic normal form for
  `moduleSISMap` linearity (`BDLOP.moduleSISMap_polyScale`).

## References

Background construction (primary PDF was not locally opened for internal locators):

* [C. Baum, I. Damgård, V. Lyubashevsky, S. Oechsner, and C. Peikert, *More Efficient
  Commitments from Structured Lattice Assumptions*][BaumDLOP2018], SCN 2018.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped _root_.Matrix

/-! ### Negacyclic Vector Scaling and Cast Normal Forms -/

namespace BDLOP

section PolyHelpers

variable {k d q : ℕ} {R : Type*}

/-- Cast an integer coefficient vector `Fin d → ℤ` to `Negacyclic (ZMod q) d`. -/
abbrev castPoly (f : Fin d → ℤ) : Negacyclic (ZMod q) d :=
  Negacyclic.castPoly (Negacyclic.ofCoeffs f)

/-- Cast a vector of integer polynomials `Fin k → Fin d → ℤ` coefficientwise to `ZMod q`. -/
abbrev castPolyVec (r : Fin k → Fin d → ℤ) : Fin k → Fin d → ZMod q :=
  fun j i => (r j i : ZMod q)

/-- Scale a vector of polynomials coordinatewise by `f` using `negacyclicMul`. -/
@[expose] def polyScale [Ring R] (f : Fin d → R) (r : Fin k → Fin d → R) :
    Fin k → Fin d → R :=
  fun j => negacyclicMul f (r j)

@[simp] private theorem castPolyVec_zero :
    castPolyVec (k := k) (d := d) (q := q) 0 = 0 := by
  funext j i
  simp [castPolyVec]

@[simp] theorem castPolyVec_sub (a b : Fin k → Fin d → ℤ) :
    castPolyVec (q := q) (a - b) = castPolyVec a - castPolyVec b := by
  funext j i
  simp [castPolyVec]

@[simp] theorem castPolyVec_polyScale (f : Fin d → ℤ) (r : Fin k → Fin d → ℤ) :
    castPolyVec (q := q) (polyScale f r) =
      polyScale (castPoly (q := q) f).coeffs (castPolyVec r) := by
  funext j i
  exact congrFun (map_negacyclicMul (Int.castRingHom (ZMod q)) f (r j)) i

theorem polyScale_add_right [Ring R] (f : Fin d → R) (r s : Fin k → Fin d → R) :
    polyScale f (r + s) = polyScale f r + polyScale f s := by
  funext j
  exact negacyclicMul_add f (r j) (s j)

private theorem polyScale_comm_apply [CommRing R] (a b : Fin d → R) (r : Fin k → Fin d → R) :
    polyScale a (polyScale b r) = polyScale b (polyScale a r) := by
  funext j
  simp only [polyScale, ← negacyclicMul_assoc, negacyclicMul_comm a b]

@[simp] theorem moduleSISMap_polyScale {n_b : ℕ}
    (A : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (f : Fin d → ZMod q) (r : Fin k → Fin d → ZMod q) :
    moduleSISMap A (polyScale f r) = polyScale f (moduleSISMap A r) :=
  moduleSISMap_negacyclicMul A f r

private theorem eq_of_polyScale_eq_of_isUnit {f : Fin d → ZMod q}
    (hf : IsUnit (Negacyclic.ofCoeffs f)) {u v : Fin k → Fin d → ZMod q}
    (h : polyScale f u = polyScale f v) : u = v := by
  funext j
  have hj : Negacyclic.ofCoeffs f * Negacyclic.ofCoeffs (u j) =
      Negacyclic.ofCoeffs f * Negacyclic.ofCoeffs (v j) := by
    simpa only [polyScale, Negacyclic.ofCoeffs_negacyclicMul] using
      congrArg Negacyclic.ofCoeffs (congrFun h j)
  simpa only [Negacyclic.coeffs_ofCoeffs] using congrArg Negacyclic.coeffs (hf.mul_left_cancel hj)

end PolyHelpers

end BDLOP

/-! ### BDLOP Key, Commitment, and Relaxed Opening -/

/-- A BDLOP commitment key over `ℤ_q[X] / (X^d + 1)` consists of a binding matrix
`A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q)` and a message-hiding matrix
`A₂ : Matrix (Fin l) (Fin k) (Fin d → ZMod q)`. -/
@[ext]
structure BDLOPKey (d q n_b l k : ℕ) where
  /-- Binding matrix `A₁ ∈ R_q^{n_b × k}`. -/
  A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q)
  /-- Message matrix `A₂ ∈ R_q^{l × k}`. -/
  A₂ : Matrix (Fin l) (Fin k) (Fin d → ZMod q)

/-- A BDLOP commitment `(t₁, t₂) ∈ R_q^{n_b} × R_q^l`. -/
@[ext]
structure BDLOPCommitment (d q n_b l : ℕ) where
  /-- Binding component `t₁ = A₁ · r`. -/
  t₁ : Fin n_b → Fin d → ZMod q
  /-- Message-hiding component `t₂ = A₂ · r + m`. -/
  t₂ : Fin l → Fin d → ZMod q

instance {d q n_b l : ℕ} [NeZero q] : Fintype (BDLOPCommitment d q n_b l) :=
  Fintype.ofEquiv ((Fin n_b → Fin d → ZMod q) × (Fin l → Fin d → ZMod q))
    { toFun := fun ⟨t₁, t₂⟩ => ⟨t₁, t₂⟩
      invFun := fun ⟨t₁, t₂⟩ => (t₁, t₂)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance {d q n_b l : ℕ} : Nonempty (BDLOPCommitment d q n_b l) :=
  ⟨⟨0, 0⟩⟩

/-- A relaxed BDLOP opening `(fBar, r, m)` of a commitment with relaxation factor `fBar`,
integer randomness `r`, and message `m`. -/
@[ext]
structure BDLOPRelaxedOpening (d q n_b l k : ℕ) where
  /-- Integer relaxation polynomial `fBar`. -/
  fBar : Fin d → ℤ
  /-- Opening integer randomness vector `r`. -/
  r : Fin k → Fin d → ℤ
  /-- Committed message vector `m`. -/
  m : Fin l → Fin d → ZMod q

section Core

variable {d q n_b l k : ℕ}

/-- Compute the BDLOP commitment `⟨A₁ · r, A₂ · r + m⟩` over `ℤ_q[X] / (X^d + 1)`. -/
@[expose] def bdlopCommit (key : BDLOPKey d q n_b l k)
    (r : Fin k → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q) : BDLOPCommitment d q n_b l where
  t₁ := moduleSISMap key.A₁ r
  t₂ := moduleSISMap key.A₂ r + m

/-- A relaxed (weak) BDLOP opening `op = ⟨fBar, r, m⟩` of commitment `com` with bounds
`(B_f, B_open)`: `Negacyclic.castPoly (Negacyclic.ofCoeffs fBar)` is a unit in
`Negacyclic (ZMod q) d`, `‖fBar‖_∞ ≤ B_f`, `‖r‖_∞ ≤ B_open`, `A₁ · r = fBar · com.t₁`, and
`A₂ · r + fBar · m = fBar · com.t₂`. -/
structure IsBDLOPRelaxedOpening (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (op : BDLOPRelaxedOpening d q n_b l k) (B_f B_open : ℕ) : Prop where
  /-- The relaxation polynomial `op.fBar` reduces to a unit in `R_q`. -/
  isUnit_fBar : IsUnit (Negacyclic.castPoly (q := q) (Negacyclic.ofCoeffs op.fBar))
  /-- Coefficient infinity-norm bound `‖op.fBar‖_∞ ≤ B_f`. -/
  fBar_bound : ∀ i, |op.fBar i| ≤ B_f
  /-- Coefficient infinity-norm bound `‖op.r‖_∞ ≤ B_open`. -/
  r_bound : ∀ j i, |op.r j i| ≤ B_open
  /-- Relaxed binding equation `A₁ · r = fBar · com.t₁`. -/
  binding_eq : moduleSISMap key.A₁ (fun j i => (op.r j i : ZMod q)) =
    (fun i => negacyclicMul (fun t => (op.fBar t : ZMod q)) (com.t₁ i))
  /-- Relaxed message equation `A₂ · r + fBar · m = fBar · com.t₂`. -/
  message_eq : moduleSISMap key.A₂ (fun j i => (op.r j i : ZMod q)) +
      (fun i => negacyclicMul (fun t => (op.fBar t : ZMod q)) (op.m i)) =
    (fun i => negacyclicMul (fun t => (op.fBar t : ZMod q)) (com.t₂ i))

/-- Every honest BDLOP commitment with short integer randomness `‖r‖_∞ ≤ B_open` admits a relaxed
opening with unit relaxation factor `fBar = 1`. -/
theorem bdlopCommit_isBDLOPRelaxedOpening {B_f B_open : ℕ}
    (key : BDLOPKey d q n_b l k) (r : Fin k → Fin d → ℤ) (m : Fin l → Fin d → ZMod q)
    (hBf : 1 ≤ B_f) (hr : ∀ j i, |r j i| ≤ B_open) :
    IsBDLOPRelaxedOpening key (bdlopCommit key (fun j i => (r j i : ZMod q)) m)
      ⟨(1 : Negacyclic ℤ d).coeffs, r, m⟩ B_f B_open := by
  have h1 : (fun t : Fin d => ((1 : Negacyclic ℤ d).coeffs t : ZMod q)) =
      (1 : Negacyclic (ZMod q) d).coeffs := by
    funext t
    simp only [Negacyclic.coeffs_one]
    split_ifs <;> simp
  refine
    { isUnit_fBar := by
        change IsUnit (Negacyclic.castPoly (q := q) (1 : Negacyclic ℤ d))
        rw [map_one]
        exact isUnit_one
      fBar_bound := fun i => by
        simp only [Negacyclic.coeffs_one]
        split_ifs
        · simpa using Int.ofNat_le.mpr hBf
        · simp
      r_bound := hr
      binding_eq := by
        simp only [bdlopCommit, h1, Negacyclic.one_negacyclicMul]
      message_eq := by
        simp only [bdlopCommit, h1, Negacyclic.one_negacyclicMul] }

/-- **BDLOP Relaxed-Opening Binding from `ModuleSIS.IsSolution`**: any commitment `com` admitting
two valid relaxed openings `op₁, op₂` with `op₁.m ≠ op₂.m` produces a non-zero `ModuleSIS` kernel
solution `z = f₂ · r₁ - f₁ · r₂` for `key.A₁` of infinity norm at most `2 * d * B_f * B_open`. -/
theorem bdlop_binding_of_moduleSIS {B_f B_open : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {op₁ op₂ : BDLOPRelaxedOpening d q n_b l k}
    (ho₁ : IsBDLOPRelaxedOpening key com op₁ B_f B_open)
    (ho₂ : IsBDLOPRelaxedOpening key com op₂ B_f B_open)
    (hm : op₁.m ≠ op₂.m) :
    ModuleSIS.IsSolution key.A₁ (2 * d * B_f * B_open)
      (fun j => negacyclicMul op₂.fBar (op₁.r j) - negacyclicMul op₁.fBar (op₂.r j)) := by
  let f₁ := (BDLOP.castPoly (q := q) op₁.fBar).coeffs
  let f₂ := (BDLOP.castPoly (q := q) op₂.fBar).coeffs
  have hA1₁ : moduleSISMap key.A₁ (BDLOP.castPolyVec op₁.r) = BDLOP.polyScale f₁ com.t₁ :=
    ho₁.binding_eq
  have hA1₂ : moduleSISMap key.A₁ (BDLOP.castPolyVec op₂.r) = BDLOP.polyScale f₂ com.t₁ :=
    ho₂.binding_eq
  have hA2₁ : moduleSISMap key.A₂ (BDLOP.castPolyVec op₁.r) + BDLOP.polyScale f₁ op₁.m =
      BDLOP.polyScale f₁ com.t₂ := ho₁.message_eq
  have hA2₂ : moduleSISMap key.A₂ (BDLOP.castPolyVec op₂.r) + BDLOP.polyScale f₂ op₂.m =
      BDLOP.polyScale f₂ com.t₂ := ho₂.message_eq
  refine ⟨?_, ?_, ?_⟩
  -- Phase 1: nonzero witness — if `f₂ · r₁ = f₁ · r₂`, then `f₁ · f₂ · m₁ = f₁ · f₂ · m₂`,
  -- contradicting `op₁.m ≠ op₂.m` since `f₁, f₂` are units.
  · intro hz
    have hz' : BDLOP.polyScale op₂.fBar op₁.r - BDLOP.polyScale op₁.fBar op₂.r = 0 := hz
    have hcast : BDLOP.polyScale f₂ (BDLOP.castPolyVec op₁.r) =
        BDLOP.polyScale f₁ (BDLOP.castPolyVec op₂.r) := by
      have h0 : BDLOP.castPolyVec (q := q)
          (BDLOP.polyScale op₂.fBar op₁.r - BDLOP.polyScale op₁.fBar op₂.r) = 0 := by
        rw [hz', BDLOP.castPolyVec_zero]
      rw [BDLOP.castPolyVec_sub, BDLOP.castPolyVec_polyScale, BDLOP.castPolyVec_polyScale] at h0
      exact sub_eq_zero.mp h0
    have hmap : BDLOP.polyScale f₂ (moduleSISMap key.A₂ (BDLOP.castPolyVec op₁.r)) =
        BDLOP.polyScale f₁ (moduleSISMap key.A₂ (BDLOP.castPolyVec op₂.r)) := by
      rw [← BDLOP.moduleSISMap_polyScale, ← BDLOP.moduleSISMap_polyScale, hcast]
    have h1 := congrArg (BDLOP.polyScale f₂) hA2₁
    have h2 := congrArg (BDLOP.polyScale f₁) hA2₂
    simp only [BDLOP.polyScale_add_right] at h1 h2
    rw [BDLOP.polyScale_comm_apply f₂ f₁ com.t₂, ← h2, hmap] at h1
    have hprod : BDLOP.polyScale f₂ (BDLOP.polyScale f₁ op₁.m) =
        BDLOP.polyScale f₂ (BDLOP.polyScale f₁ op₂.m) := by
      rw [BDLOP.polyScale_comm_apply f₂ f₁ op₂.m]
      exact add_left_cancel h1
    exact hm (BDLOP.eq_of_polyScale_eq_of_isUnit (by simpa [f₁] using ho₁.isUnit_fBar)
      (BDLOP.eq_of_polyScale_eq_of_isUnit (by simpa [f₂] using ho₂.isUnit_fBar) hprod))
  -- Phase 2: coefficient infinity-norm bound via triangle inequality and `abs_negacyclicMul_le`.
  · intro j i
    calc |negacyclicMul op₂.fBar (op₁.r j) i - negacyclicMul op₁.fBar (op₂.r j) i|
        ≤ |negacyclicMul op₂.fBar (op₁.r j) i| + |negacyclicMul op₁.fBar (op₂.r j) i| :=
          abs_sub _ _
      _ ≤ (d : ℤ) * B_f * B_open + (d : ℤ) * B_f * B_open :=
          add_le_add (abs_negacyclicMul_le ho₂.fBar_bound (ho₁.r_bound j) i)
            (abs_negacyclicMul_le ho₁.fBar_bound (ho₂.r_bound j) i)
      _ = ((2 * d * B_f * B_open : ℕ) : ℤ) := by
          push_cast
          ring
  -- Phase 3: kernel check `A₁ · (f₂ · r₁ - f₁ · r₂) = 0`.
  · change moduleSISMap key.A₁
      (BDLOP.castPolyVec (BDLOP.polyScale op₂.fBar op₁.r - BDLOP.polyScale op₁.fBar op₂.r)) = 0
    rw [BDLOP.castPolyVec_sub, BDLOP.castPolyVec_polyScale, BDLOP.castPolyVec_polyScale,
      moduleSISMap_sub, BDLOP.moduleSISMap_polyScale, BDLOP.moduleSISMap_polyScale,
      hA1₁, hA1₂, BDLOP.polyScale_comm_apply, sub_self]

/-! ### Systematic Keys and Canonical Encodings -/

/-- Systematic BDLOP key with `n_b` binding rows, `l` message rows, and `k = n_b + (l + k_s)`
columns: `A₁ = [I_{n_b} | A₁_right] = ModuleSIS.hermiteMatrix A₁_right` and
`A₂ = [0_{l × n_b} | I_l | A₂_right]`. Both binding and hiding use this key form. -/
@[expose] def bdlopSystematicKey {k_s : ℕ}
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    BDLOPKey d q n_b l (n_b + (l + k_s)) where
  A₁ := ModuleSIS.hermiteMatrix A₁_right
  A₂ := fun i => Fin.append 0 (Fin.append
    (fun j => if j = i then (1 : Negacyclic (ZMod q) d).coeffs else 0) (A₂_right i))

/-- Uniform systematic key distribution sampling `A₁_right` and `A₂_right` independently and
uniformly. -/
@[expose] noncomputable def bdlopSystematicKeyLaw (n_b l k_s d q : ℕ) [NeZero q] :
    PMF (BDLOPKey d q n_b l (n_b + (l + k_s))) :=
  (PMF.uniformOfFintype (Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))).bind fun A₁_right =>
    (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).map fun A₂_right =>
      bdlopSystematicKey A₁_right A₂_right

/-- Canonical prefix-free encoding of a BDLOP commitment `⟨t₁, t₂⟩`. -/
@[expose] def encodeBDLOPCom (com : BDLOPCommitment d q n_b l) : List Bool :=
  encProd (encList (encList encNat)) (encList (encList encNat))
    (List.ofFn fun j => List.ofFn fun i => (com.t₁ j i).val,
     List.ofFn fun j => List.ofFn fun i => (com.t₂ j i).val)

private theorem polyVecOfFn_injective {m : ℕ} [NeZero q] :
    Function.Injective (fun v : Fin m → Fin d → ZMod q =>
      List.ofFn fun j => List.ofFn fun i => (v j i).val) := by
  intro u v huv
  funext j i
  have hj := congrFun (List.ofFn_injective huv) j
  exact ZMod.val_injective q (congrFun (List.ofFn_injective hj) i)

theorem encodeBDLOPCom_injective [NeZero q] :
    Function.Injective (encodeBDLOPCom (d := d) (q := q) (n_b := n_b) (l := l)) := by
  rintro ⟨t₁, t₂⟩ ⟨t₁', t₂'⟩ h
  simp only [encodeBDLOPCom, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  rw [polyVecOfFn_injective h.1, polyVecOfFn_injective h.2]

/-- Canonical prefix-free encoding of a BDLOP key `⟨A₁, A₂⟩`. -/
@[expose] def encodeBDLOPKey (key : BDLOPKey d q n_b l k) : List Bool :=
  encProd encBits encBits (ModuleSIS.encodeMatrix key.A₁, ModuleSIS.encodeMatrix key.A₂)

theorem encodeBDLOPKey_injective [NeZero q] :
    Function.Injective (encodeBDLOPKey (d := d) (q := q) (n_b := n_b) (l := l) (k := k)) := by
  rintro ⟨A₁, A₂⟩ ⟨A₁', A₂'⟩ h
  simp only [encodeBDLOPKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  rw [ModuleSIS.encodeMatrix_injective h.1, ModuleSIS.encodeMatrix_injective h.2]

namespace BDLOP

/-- Word encoding for polynomial-vector residue lists `List (List ℕ)`. -/
abbrev encPolyVecRes : List (List ℕ) ↪ List Bool := encList (encList encNat)

/-- Word encoding for polynomial-matrix residue lists `List (List (List ℕ))`. -/
abbrev encPolyMatrixRes : List (List (List ℕ)) ↪ List Bool := encList encPolyVecRes

end BDLOP

end Core

end Cslib.Crypto
