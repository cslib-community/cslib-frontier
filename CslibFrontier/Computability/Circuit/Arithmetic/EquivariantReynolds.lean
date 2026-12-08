/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Logics.Propositional.Algebraic.IPS
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Finite-group Reynolds averaging and equivariant `IPS` / `IPS_LIN` symmetry reduction

For a finite group `G` acting linearly on an `R`-module `M` over a commutative ring `R` in which
`|G|` is a unit (`IsUnit (Fintype.card G : R)`), the **Reynolds averaging operator**
`reynoldsLinearMap G hG x = |G|⁻¹ • ∑ g : G, g • x` projects `M` onto the fixed submodule
`fixedSubmodule G R M` ([DerksenKemper2015]).

This module develops:

1. **General Reynolds projection theory:** orbit invariance (`reynoldsLinearMap_smul_left`,
   `reynoldsLinearMap_smul_right`), fixed-point retraction (`reynoldsLinearMap_eq_self_of_fixed`),
   idempotence and `LinearMap.IsProj` (`isProj_reynoldsLinearMap`, from which Mathlib's
   `LinearMap.IsProj.isCompl` gives direct-sum complementation `M = M^G ⊕ ker R_G`), commutation
   with equivariant linear maps (`map_reynoldsLinearMap`), the `FixedPoints.subalgebra`-module
   Reynolds identity for `MulSemiringAction G A` (`reynoldsLinearMap_mul_left_of_fixed`,
   `reynoldsLinearMap_mul_right_of_fixed`), and Hilbert's ideal-contraction property
   (`ideal_comap_map_fixedSubalgebra_eq_self`, [DerksenKemper2015]).
2. **Coordinate-permutation averaging on `MvPolynomial V R`:** averaging along a homomorphism
   `act : G →* Equiv.Perm V` (`renameReynolds`), preserving `totalDegree ≤ d`
   (`totalDegree_renameReynolds_le`), homogeneity (`IsHomogeneous.renameReynolds`), and arithmetic
   circuit size up to a `|G|` factor (`ComputedWithin.renameReynolds`, at most
   `|G| * (s + 1) + 3` nodes).
3. **Equivariant `IPS`, `IPS_LIN`, and Nullstellensatz symmetry reduction:** for a polynomial system
   `F : List (MvPolynomial V R)` equipped with an `AxiomSymmetry G F` (a variable action
   `varAct : G →* Equiv.Perm V` and an axiom-index permutation
   `axAct : G →* Equiv.Perm (Fin F.length)` satisfying
   `rename (varAct g) (F.get i) = F.get (axAct g i)`), `substZero` and `substAxioms` are
   `G`-equivariant. Averaging any `IPS` (resp. `IPS_LIN`) proof of a `G`-invariant target `q`—and
   in particular any refutation (`q = 1`)—produces a `G`-invariant `IPS` (resp. `IPS_LIN`) proof of
   no higher formal degree and with explicit circuit-size bound
   (`AxiomSymmetry.exists_invariant_ips_proof`, `AxiomSymmetry.exists_invariant_ips_refutation`,
   `AxiomSymmetry.exists_invariant_ips_linearRefutation`,
   `AxiomSymmetry.exists_equivariant_ns_proof`; see [GrochowPitassi2018], [Grochow2015],
   [DawarGradelKullmannPago2025]). A general `Nodup` constructor (`AxiomSymmetry.ofNodup`) builds
   `axAct` automatically from setwise closure of `F`.
4. **Canonical `S_m × S_n` symmetry witness on `algFPHP m n R`:** over every commutative ring `R`
   and all `m, n : ℕ`, `algFPHPSymmetry m n R` equips the functional pigeonhole system
   `algFPHP m n R` [ImpagliazzoPudlakSgall1999] with its `Perm (Fin m) × Perm (Fin n)` symmetry
   (`algFPHPSymmetry_varAct_apply`), yielding `S_m × S_n`-invariant `IPS` and `IPS_LIN` refutations
   whenever `(m! * n! : R)` is a unit (`exists_symm_invariant_ips_refutation_algFPHP`,
   `exists_symm_invariant_ips_linearRefutation_algFPHP`).

## Main definitions

* `Cslib.Circuits.Arithmetic.fixedSubmodule`: submodule of `G`-fixed vectors.
* `Cslib.Circuits.Arithmetic.reynoldsLinearMap`: finite-group Reynolds averaging projection.
* `Cslib.Circuits.Arithmetic.renameReynolds`: coordinate-permutation Reynolds average on
  `MvPolynomial V R`.
* `Cslib.Logic.PL.IPS.AxiomSymmetry`: compatible variable and axiom-index permutations of a
  polynomial system `F`, with `AxiomSymmetry.ofNodup` and `AxiomSymmetry.certAct`.
* `Cslib.Logic.PL.IPS.algFPHPSymmetry`: the canonical `S_m × S_n` symmetry of `algFPHP m n R`.

## Main results

* `Cslib.Circuits.Arithmetic.isProj_reynoldsLinearMap`: Reynolds projection onto
  `fixedSubmodule G R M`.
* `Cslib.Circuits.Arithmetic.reynoldsLinearMap_mul_left_of_fixed`,
  `Cslib.Circuits.Arithmetic.ideal_comap_map_fixedSubalgebra_eq_self`: the Reynolds `A^G`-module
  identity and ideal contraction for invariant subalgebras.
* `Cslib.Circuits.Arithmetic.totalDegree_renameReynolds_le`,
  `Cslib.Circuits.Arithmetic.IsHomogeneous.renameReynolds`,
  `Cslib.Circuits.Arithmetic.ComputedWithin.renameReynolds`: degree, homogeneity, and circuit-size
  preservation under variable-permutation Reynolds averaging.
* `Cslib.Logic.PL.IPS.AxiomSymmetry.exists_invariant_ips_refutation`,
  `Cslib.Logic.PL.IPS.AxiomSymmetry.exists_invariant_ips_linearRefutation`,
  `Cslib.Logic.PL.IPS.AxiomSymmetry.exists_equivariant_ns_proof`: equivariant symmetry reduction for
  `IPS`, `IPS_LIN`, and Nullstellensatz certificates.
* `Cslib.Logic.PL.IPS.exists_symm_invariant_ips_refutation_algFPHP`,
  `Cslib.Logic.PL.IPS.exists_symm_invariant_ips_linearRefutation_algFPHP`: `S_m × S_n`-invariant
  refutations of `algFPHP m n R`.

## References

* [A. Dawar, E. Grädel, L. Kullmann, B. Pago, *Symmetric Proofs in the Ideal Proof
  System*][DawarGradelKullmannPago2025]
* [H. Derksen, G. Kemper, *Computational Invariant Theory*][DerksenKemper2015]
* [J. A. Grochow, *Unifying and Generalizing Known Lower Bounds via Geometric Complexity
  Theory*][Grochow2015]
* [J. A. Grochow, T. Pitassi, *Circuit Complexity, Proof Complexity, and Polynomial Identity
  Testing: The Ideal Proof System*][GrochowPitassi2018]
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower Bounds for the Polynomial Calculus and the Gröbner
  Basis Algorithm*][ImpagliazzoPudlakSgall1999]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

/-! ### General finite-group Reynolds averaging operator -/

private theorem inv_unit_mul_self {R : Type*} [CommRing R] {a : R} (ha : IsUnit a) :
    ((ha.unit⁻¹ : Rˣ) : R) * a = 1 := by
  simpa only [ha.unit_spec] using ha.unit.inv_mul

private theorem sum_orbit_left {G M : Type*} [Group G] [Fintype G] [AddCommMonoid M]
    (act : G → M → M) (hmul : ∀ g h x, act g (act h x) = act (g * h) x) (g : G) (x : M) :
    (∑ h : G, act g (act h x)) = ∑ h : G, act h x :=
  (Finset.sum_congr rfl fun h _ => hmul g h x).trans
    (Function.Bijective.sum_comp (Group.mulLeft_bijective g) fun k : G => act k x)

private theorem sum_orbit_right {G M : Type*} [Group G] [Fintype G] [AddCommMonoid M]
    (act : G → M → M) (hmul : ∀ g h x, act g (act h x) = act (g * h) x) (g : G) (x : M) :
    (∑ h : G, act h (act g x)) = ∑ h : G, act h x :=
  (Finset.sum_congr rfl fun h _ => hmul h g x).trans
    (Function.Bijective.sum_comp (Group.mulRight_bijective g) fun k : G => act k x)

private theorem sum_fixed_eq_card_smul {G R M : Type*} [Fintype G] [CommRing R] [AddCommGroup M]
    [Module R M] {f : G → M} {x : M} (hf : ∀ g : G, f g = x) :
    (∑ g : G, f g) = (Fintype.card G : R) • x := by
  calc
    (∑ g : G, f g) = ∑ _ : G, x := Finset.sum_congr rfl fun g _ => hf g
    _ = Fintype.card G • x := by rw [Finset.sum_const, Finset.card_univ]
    _ = (Fintype.card G : R) • x := (Nat.cast_smul_eq_nsmul R (Fintype.card G) x).symm

section ModuleReynolds

variable (G : Type*) [Group G] (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- The `R`-submodule of vectors in `M` fixed by every element of `G`. -/
def fixedSubmodule : Submodule R M where
  carrier := {x | ∀ g : G, g • x = x}
  zero_mem' g := smul_zero g
  add_mem' hx hy g := by rw [smul_add, hx g, hy g]
  smul_mem' r x hx g := by rw [smul_comm, hx g]

variable {G R M}

@[simp]
theorem mem_fixedSubmodule {x : M} : x ∈ fixedSubmodule G R M ↔ ∀ g : G, g • x = x := by
  rfl

variable (G) [Fintype G]

/-- The finite-group **Reynolds averaging operator** `x ↦ |G|⁻¹ • ∑ g : G, g • x` on an `R`-module
`M` with a commuting `G`-action, valid whenever `(|G| : R)` is a unit (in particular over every
field of characteristic zero or prime characteristic not dividing `|G|`). -/
noncomputable def reynoldsLinearMap (hG : IsUnit (Fintype.card G : R)) : M →ₗ[R] M where
  toFun x := ((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, g • x
  map_add' x y := by simp only [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    calc
      ((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, g • (r • x)
          = ((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, r • (g • x) :=
              congrArg _ (Finset.sum_congr rfl fun g _ => smul_comm g r x)
      _ = ((hG.unit⁻¹ : Rˣ) : R) • (r • ∑ g : G, g • x) := by rw [← Finset.smul_sum]
      _ = r • (((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, g • x) := smul_comm _ _ _

variable {G}

theorem reynoldsLinearMap_apply (hG : IsUnit (Fintype.card G : R)) (x : M) :
    reynoldsLinearMap G hG x = ((hG.unit⁻¹ : Rˣ) : R) • ∑ g : G, g • x := by
  rfl

/-- Every output of the Reynolds operator is fixed by `G`. -/
@[simp]
theorem reynoldsLinearMap_smul_left (hG : IsUnit (Fintype.card G : R)) (g : G) (x : M) :
    g • reynoldsLinearMap G hG x = reynoldsLinearMap G hG x := by
  rw [reynoldsLinearMap_apply, smul_comm, Finset.smul_sum]
  exact congrArg _ (sum_orbit_left (· • ·) (fun a b y => (mul_smul a b y).symm) g x)

/-- The Reynolds operator is constant on `G`-orbits. -/
@[simp]
theorem reynoldsLinearMap_smul_right (hG : IsUnit (Fintype.card G : R)) (g : G) (x : M) :
    reynoldsLinearMap G hG (g • x) = reynoldsLinearMap G hG x := by
  rw [reynoldsLinearMap_apply, reynoldsLinearMap_apply]
  exact congrArg _ (sum_orbit_right (· • ·) (fun a b y => (mul_smul a b y).symm) g x)

/-- The Reynolds operator lands in `fixedSubmodule G R M`. -/
theorem reynoldsLinearMap_mem_fixedSubmodule (hG : IsUnit (Fintype.card G : R)) (x : M) :
    reynoldsLinearMap G hG x ∈ fixedSubmodule G R M :=
  fun g => reynoldsLinearMap_smul_left hG g x

/-- The Reynolds operator acts as the identity on `G`-fixed vectors. -/
theorem reynoldsLinearMap_eq_self_of_fixed (hG : IsUnit (Fintype.card G : R)) {x : M}
    (hx : ∀ g : G, g • x = x) : reynoldsLinearMap G hG x = x := by
  rw [reynoldsLinearMap_apply, sum_fixed_eq_card_smul (R := R) hx, smul_smul, inv_unit_mul_self hG,
    one_smul]

/-- The Reynolds operator is idempotent. -/
@[simp]
theorem reynoldsLinearMap_idempotent (hG : IsUnit (Fintype.card G : R)) (x : M) :
    reynoldsLinearMap G hG (reynoldsLinearMap G hG x) = reynoldsLinearMap G hG x :=
  reynoldsLinearMap_eq_self_of_fixed hG (reynoldsLinearMap_mem_fixedSubmodule hG x)

/-- The Reynolds operator is a linear projection onto `fixedSubmodule G R M`. -/
theorem isProj_reynoldsLinearMap (hG : IsUnit (Fintype.card G : R)) :
    LinearMap.IsProj (fixedSubmodule G R M) (reynoldsLinearMap G hG) :=
  ⟨reynoldsLinearMap_mem_fixedSubmodule hG, fun _ hx => reynoldsLinearMap_eq_self_of_fixed hG hx⟩

/-- The Reynolds operator commutes with every `G`-equivariant `R`-linear map. -/
theorem map_reynoldsLinearMap {N : Type*} [AddCommGroup N] [Module R N] [DistribMulAction G N]
    [SMulCommClass G R N] (hG : IsUnit (Fintype.card G : R)) (φ : M →ₗ[R] N)
    (hφ : ∀ (g : G) (x : M), φ (g • x) = g • φ x) (x : M) :
    φ (reynoldsLinearMap G hG x) = reynoldsLinearMap G hG (φ x) := by
  rw [reynoldsLinearMap_apply, reynoldsLinearMap_apply, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => hφ g x)

end ModuleReynolds

section AlgebraReynolds

variable {G R A : Type*} [Group G] [Fintype G] [CommRing R] [CommRing A] [Algebra R A]
  [MulSemiringAction G A] [SMulCommClass G R A]

/-- **Left Reynolds `A^G`-module identity**: `G`-invariant factors pull out of the Reynolds
operator on the left. -/
theorem reynoldsLinearMap_mul_left_of_fixed (hG : IsUnit (Fintype.card G : R)) {a : A}
    (ha : ∀ g : G, g • a = a) (b : A) :
    reynoldsLinearMap G hG (a * b) = a * reynoldsLinearMap G hG b := by
  rw [reynoldsLinearMap_apply, reynoldsLinearMap_apply, Algebra.mul_smul_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  rw [smul_mul', ha g]

/-- **Right Reynolds `A^G`-module identity**: `G`-invariant factors pull out of the Reynolds
operator on the right. -/
theorem reynoldsLinearMap_mul_right_of_fixed (hG : IsUnit (Fintype.card G : R)) (a : A) {b : A}
    (hb : ∀ g : G, g • b = b) :
    reynoldsLinearMap G hG (a * b) = reynoldsLinearMap G hG a * b := by
  rw [mul_comm, reynoldsLinearMap_mul_left_of_fixed hG hb, mul_comm]

/-- **Hilbert's ideal-contraction property** for finite-group invariant rings when `(|G| : R)` is a
unit: extending an ideal `I` of `FixedPoints.subalgebra R A G` to `A` and contracting back recovers
`I` exactly ([DerksenKemper2015]). -/
theorem ideal_comap_map_fixedSubalgebra_eq_self (hG : IsUnit (Fintype.card G : R))
    (I : Ideal (FixedPoints.subalgebra R A G)) :
    (I.map (FixedPoints.subalgebra R A G).val.toRingHom).comap
        (FixedPoints.subalgebra R A G).val.toRingHom = I := by
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  have hspan : (x : A) ∈ Submodule.span A ((FixedPoints.subalgebra R A G).val.toRingHom '' I) := hx
  obtain ⟨l, hl, hlin⟩ := (Finsupp.mem_span_image_iff_linearCombination A).1 hspan
  have hsum : ∑ a ∈ l.support, l a * (a : A) = (x : A) := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] using hlin
  have hrey : ∑ a ∈ l.support, reynoldsLinearMap G hG (l a) * (a : A) = (x : A) := by
    calc
      ∑ a ∈ l.support, reynoldsLinearMap G hG (l a) * (a : A)
          = ∑ a ∈ l.support, reynoldsLinearMap G hG (l a * (a : A)) :=
              Finset.sum_congr rfl fun a _ =>
                (reynoldsLinearMap_mul_right_of_fixed hG (l a) a.property).symm
      _ = reynoldsLinearMap G hG (∑ a ∈ l.support, l a * (a : A)) := (map_sum _ _ _).symm
      _ = reynoldsLinearMap G hG (x : A) := by rw [hsum]
      _ = (x : A) := reynoldsLinearMap_eq_self_of_fixed hG x.property
  have hx_eq : x = ∑ a ∈ l.support,
      (⟨reynoldsLinearMap G hG (l a), reynoldsLinearMap_mem_fixedSubmodule hG (l a)⟩ :
        FixedPoints.subalgebra R A G) * a := by
    apply Subtype.ext
    rw [← Subalgebra.coe_val, map_sum]
    simpa only [Subalgebra.coe_val, MulMemClass.coe_mul] using hrey.symm
  rw [hx_eq]
  exact I.sum_mem fun a ha => I.mul_mem_left _ (hl (Finset.mem_coe.2 ha))

end AlgebraReynolds

/-! ### Coordinate-permutation Reynolds averaging on `MvPolynomial` -/

section RenameReynolds

variable {G V R : Type*} [Group G] [Fintype G] [CommRing R]

/-- Coordinate-permutation Reynolds average of a multivariate polynomial `P : MvPolynomial V R`
along a group homomorphism `act : G →* Equiv.Perm V`, when `(|G| : R)` is invertible. -/
noncomputable def renameReynolds (act : G →* Equiv.Perm V) (hG : IsUnit (Fintype.card G : R))
    (P : MvPolynomial V R) : MvPolynomial V R :=
  C ((hG.unit⁻¹ : Rˣ) : R) * ∑ g : G, rename (act g) P

theorem renameReynolds_apply (act : G →* Equiv.Perm V) (hG : IsUnit (Fintype.card G : R))
    (P : MvPolynomial V R) :
    renameReynolds act hG P = C ((hG.unit⁻¹ : Rˣ) : R) * ∑ g : G, rename (act g) P := by
  rfl

omit [Fintype G] in
private theorem rename_comp_act (act : G →* Equiv.Perm V) (g h : G) (P : MvPolynomial V R) :
    rename (act g) (rename (act h) P) = rename (act (g * h)) P := by
  rw [rename_rename, map_mul]
  rfl

/-- Every polynomial produced by `renameReynolds` is fixed under every `act g`. -/
@[simp]
theorem rename_renameReynolds (act : G →* Equiv.Perm V) (hG : IsUnit (Fintype.card G : R))
    (g : G) (P : MvPolynomial V R) :
    rename (act g) (renameReynolds act hG P) = renameReynolds act hG P := by
  rw [renameReynolds_apply, map_mul, rename_C, map_sum]
  exact congrArg _ (sum_orbit_left (fun k => rename (act k)) (rename_comp_act act) g P)

/-- `renameReynolds` is constant on `G`-orbits. -/
@[simp]
theorem renameReynolds_rename (act : G →* Equiv.Perm V) (hG : IsUnit (Fintype.card G : R))
    (g : G) (P : MvPolynomial V R) :
    renameReynolds act hG (rename (act g) P) = renameReynolds act hG P := by
  rw [renameReynolds_apply, renameReynolds_apply]
  exact congrArg _ (sum_orbit_right (fun k => rename (act k)) (rename_comp_act act) g P)

/-- `renameReynolds` fixes every `G`-invariant polynomial. -/
theorem renameReynolds_eq_self_of_fixed (act : G →* Equiv.Perm V)
    (hG : IsUnit (Fintype.card G : R)) {P : MvPolynomial V R}
    (hP : ∀ g : G, rename (act g) P = P) : renameReynolds act hG P = P := by
  rw [renameReynolds_apply, sum_fixed_eq_card_smul (R := R) hP, smul_eq_C_mul, ← mul_assoc,
    ← map_mul, inv_unit_mul_self hG, map_one, one_mul]

/-- `renameReynolds` does not increase `totalDegree`. -/
theorem totalDegree_renameReynolds_le (act : G →* Equiv.Perm V)
    (hG : IsUnit (Fintype.card G : R)) (P : MvPolynomial V R) :
    (renameReynolds act hG P).totalDegree ≤ P.totalDegree := by
  rw [renameReynolds_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun g _ => totalDegree_rename_le (act g) P

/-- `renameReynolds` preserves homogeneity of any degree `d`. -/
theorem IsHomogeneous.renameReynolds (act : G →* Equiv.Perm V)
    (hG : IsUnit (Fintype.card G : R)) {P : MvPolynomial V R} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    (Cslib.Circuits.Arithmetic.renameReynolds act hG P).IsHomogeneous d := by
  rw [renameReynolds_apply]
  have hsum : (∑ g : G, MvPolynomial.rename (act g) P).IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ fun g _ =>
      MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := act g) hP
  simpa only [zero_add] using (isHomogeneous_C V ((hG.unit⁻¹ : Rˣ) : R)).mul hsum

/-- **Circuit-size bound for Reynolds averaging**: if `P` is computed within `s` arithmetic
circuit nodes, its `G`-average `renameReynolds act hG P` is computed within
`|G| * (s + 1) + 3` nodes. -/
theorem ComputedWithin.renameReynolds (act : G →* Equiv.Perm V)
    (hG : IsUnit (Fintype.card G : R)) {P : MvPolynomial V R} {s : ℕ}
    (hP : ComputedWithin P s) :
    ComputedWithin (Cslib.Circuits.Arithmetic.renameReynolds act hG P)
      (Fintype.card G * (s + 1) + 3) := by
  rw [renameReynolds_apply]
  have hsum :
      ComputedWithin (∑ g : G, MvPolynomial.rename (act g) P) (Fintype.card G * (s + 1) + 1) := by
    simpa only [Finset.card_univ] using
      ComputedWithin.sum (Finset.univ : Finset G) (fun g _ => hP.rename (act g))
  exact ((computedWithin_C ((hG.unit⁻¹ : Rˣ) : R)).mul hsum).mono (by omega)

end RenameReynolds

end Cslib.Circuits.Arithmetic

/-! ### Equivariant `IPS`, `IPS_LIN`, and Nullstellensatz symmetry reduction -/

namespace Cslib.Logic.PL.IPS

open Finset MvPolynomial Cslib.Circuits.Arithmetic Cslib.Logic.PL.Algebraic

section AxiomSymmetry

variable {G V R : Type*} [Group G] [CommRing R]

/-- A **symmetry action** of a group `G` on an axiom polynomial list `F : List (MvPolynomial V R)`:
variable permutations `varAct g : Equiv.Perm V` and compatible axiom-index permutations
`axAct g : Equiv.Perm (Fin F.length)` satisfying
`rename (varAct g) (F.get i) = F.get (axAct g i)`. -/
structure AxiomSymmetry (G : Type*) [Group G] {V R : Type*} [CommSemiring R]
    (F : List (MvPolynomial V R)) where
  /-- Permutation action on the input variables `V`. -/
  varAct : G →* Equiv.Perm V
  /-- Compatible permutation action on axiom indices `Fin F.length`. -/
  axAct : G →* Equiv.Perm (Fin F.length)
  /-- Compatibility: renaming the `i`-th axiom by `varAct g` yields the `(axAct g i)`-th axiom. -/
  rename_get : ∀ (g : G) (i : Fin F.length), rename (varAct g) (F.get i) = F.get (axAct g i)

/-- Induced group action of `G` on the certificate variables `V ⊕ Fin F.length`. -/
def AxiomSymmetry.certAct {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F) :
    G →* Equiv.Perm (V ⊕ Fin F.length) where
  toFun g := Equiv.sumCongr (S.varAct g) (S.axAct g)
  map_one' := by
    ext u
    cases u <;> simp
  map_mul' g h := by
    ext u
    cases u <;> simp

@[simp]
theorem AxiomSymmetry.certAct_inl {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (g : G) (v : V) : S.certAct g (Sum.inl v) = Sum.inl (S.varAct g v) := by
  rfl

@[simp]
theorem AxiomSymmetry.certAct_inr {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (g : G) (i : Fin F.length) : S.certAct g (Sum.inr i) = Sum.inr (S.axAct g i) := by
  rfl

private noncomputable def ofNodupFun {F : List (MvPolynomial V R)} (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F)
    (g : G) (i : Fin F.length) : Fin F.length :=
  (List.mem_iff_get.1 (hclosed g (F.get i) (List.get_mem F i))).choose

private theorem ofNodupFun_spec {F : List (MvPolynomial V R)} (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F)
    (g : G) (i : Fin F.length) :
    F.get (ofNodupFun varAct hclosed g i) = rename (varAct g) (F.get i) :=
  (List.mem_iff_get.1 (hclosed g (F.get i) (List.get_mem F i))).choose_spec

private theorem ofNodupFun_comp {F : List (MvPolynomial V R)} (hF : F.Nodup)
    (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F)
    (g h : G) (i : Fin F.length) :
    ofNodupFun varAct hclosed g (ofNodupFun varAct hclosed h i) =
      ofNodupFun varAct hclosed (g * h) i :=
  (List.Nodup.get_inj_iff hF).1 <| by
    rw [ofNodupFun_spec, ofNodupFun_spec, ofNodupFun_spec, rename_rename, map_mul]
    rfl

private theorem ofNodupFun_one {F : List (MvPolynomial V R)} (hF : F.Nodup)
    (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F)
    (i : Fin F.length) : ofNodupFun varAct hclosed 1 i = i :=
  (List.Nodup.get_inj_iff hF).1 <| by
    rw [ofNodupFun_spec, map_one]
    exact AlgHom.congr_fun rename_id (F.get i)

/-- Automatic `AxiomSymmetry` constructor for any duplicate-free (`F.Nodup`) list of polynomials
closed setwise under `rename (varAct g)`. -/
noncomputable def AxiomSymmetry.ofNodup {F : List (MvPolynomial V R)} (hF : F.Nodup)
    (varAct : G →* Equiv.Perm V)
    (hclosed : ∀ (g : G) (p : MvPolynomial V R), p ∈ F → rename (varAct g) p ∈ F) :
    AxiomSymmetry G F where
  varAct := varAct
  axAct :=
    { toFun := fun g =>
        { toFun := ofNodupFun varAct hclosed g
          invFun := ofNodupFun varAct hclosed g⁻¹
          left_inv := fun i => by
            rw [ofNodupFun_comp hF, inv_mul_cancel, ofNodupFun_one hF]
          right_inv := fun i => by
            rw [ofNodupFun_comp hF, mul_inv_cancel, ofNodupFun_one hF] }
      map_one' := Equiv.ext fun i => ofNodupFun_one hF varAct hclosed i
      map_mul' := fun g h => Equiv.ext fun i => (ofNodupFun_comp hF varAct hclosed g h i).symm }
  rename_get := fun g i => (ofNodupFun_spec varAct hclosed g i).symm

/-- `substZero` is `G`-equivariant with respect to any `AxiomSymmetry G F`. -/
theorem AxiomSymmetry.substZero_rename {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (g : G) (P : MvPolynomial (V ⊕ Fin F.length) R) :
    substZero (rename (S.certAct g) P) = rename (S.varAct g) (substZero P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substZero]
  | add p q ihp ihq =>
    simp only [substZero, map_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p u ih =>
    simp only [substZero, map_mul, rename_X, aeval_X] at ih ⊢
    rw [ih]
    cases u <;> simp

/-- `substAxioms F` is `G`-equivariant with respect to any `AxiomSymmetry G F`. -/
theorem AxiomSymmetry.substAxioms_rename {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (g : G) (P : MvPolynomial (V ⊕ Fin F.length) R) :
    substAxioms F (rename (S.certAct g) P) = rename (S.varAct g) (substAxioms F P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substAxioms]
  | add p q ihp ihq =>
    simp only [substAxioms, map_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p u ih =>
    simp only [substAxioms, map_mul, rename_X, aeval_X] at ih ⊢
    rw [ih]
    cases u with
    | inl v => simp
    | inr i => simp only [AxiomSymmetry.certAct_inr, Sum.elim_inr, S.rename_get g i]

/-- Permuting certificate variables along `S.certAct g` preserves `IsLinearInAxioms`. -/
theorem AxiomSymmetry.isLinearInAxioms_rename {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (g : G) {P : MvPolynomial (V ⊕ Fin F.length) R}
    (hP : IsLinearInAxioms P) : IsLinearInAxioms (rename (S.certAct g) P) := by
  classical
  intro d hd
  have hcoeff : (rename (S.certAct g) P).coeff d ≠ 0 := mem_support_iff.1 hd
  rw [P.as_sum, map_sum, coeff_sum] at hcoeff
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [rename_monomial, coeff_monomial] at hne
  split_ifs at hne with hed
  · subst hed
    have hsum : (∑ i : Fin F.length, Finsupp.mapDomain (S.certAct g) e (Sum.inr i)) =
        ∑ i : Fin F.length, e (Sum.inr ((S.axAct g).symm i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have harg : (Sum.inr i : V ⊕ Fin F.length) = S.certAct g (Sum.inr ((S.axAct g).symm i)) := by
        simp
      rw [harg]
      exact Finsupp.mapDomain_apply_of_injective (S.certAct g).injective e
        (Sum.inr ((S.axAct g).symm i))
    rw [hsum, Function.Bijective.sum_comp (S.axAct g).symm.bijective
      (fun j : Fin F.length => e (Sum.inr j))]
    exact hP e he
  · exact absurd rfl hne

section FiniteSymmetry

variable [Fintype G]

/-- `substZero` commutes with `renameReynolds S.certAct hG`. -/
theorem AxiomSymmetry.substZero_renameReynolds {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    (P : MvPolynomial (V ⊕ Fin F.length) R) :
    substZero (renameReynolds S.certAct hG P) = renameReynolds S.varAct hG (substZero P) := by
  rw [renameReynolds_apply, renameReynolds_apply, substZero, map_mul, aeval_C, algebraMap_eq,
    map_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ => S.substZero_rename g P

/-- `substAxioms F` commutes with `renameReynolds S.certAct hG`. -/
theorem AxiomSymmetry.substAxioms_renameReynolds {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    (P : MvPolynomial (V ⊕ Fin F.length) R) :
    substAxioms F (renameReynolds S.certAct hG P) =
      renameReynolds S.varAct hG (substAxioms F P) := by
  rw [renameReynolds_apply, renameReynolds_apply, substAxioms, map_mul, aeval_C, algebraMap_eq,
    map_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ => S.substAxioms_rename g P

/-- Reynolds averaging along `S.certAct` preserves `IsLinearInAxioms` (`IPS_LIN`). -/
theorem AxiomSymmetry.isLinearInAxioms_renameReynolds {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {P : MvPolynomial (V ⊕ Fin F.length) R} (hP : IsLinearInAxioms P) :
    IsLinearInAxioms (renameReynolds S.certAct hG P) := by
  rw [renameReynolds_apply]
  refine IsLinearInAxioms.C_mul _ ?_
  exact Finset.sum_induction _ IsLinearInAxioms (fun _ _ => IsLinearInAxioms.add)
    isLinearInAxioms_zero fun g _ => S.isLinearInAxioms_rename g hP

/-- **Equivariant `IPS` proof reduction**: if `C` is an `IPS` proof of a `G`-invariant target `q`
from `F` and `(|G| : R)` is invertible, there exists a `G`-invariant `IPS` proof `C'` of `q` from
`F` with `C'.degree ≤ C.degree` and `C'.size ≤ |G| * (C.size + 1) + 3`. -/
theorem AxiomSymmetry.exists_invariant_ips_proof {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {C : Certificate V R F.length} {q : MvPolynomial V R}
    (hC : IsProof F C q) (hq : ∀ g : G, rename (S.varAct g) q = q) :
    ∃ C' : Certificate V R F.length,
      IsProof F C' q ∧
      C'.poly = renameReynolds S.certAct hG C.poly ∧
      (∀ g : G, rename (S.certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ Fintype.card G * (C.size + 1) + 3 := by
  have hcw : ComputedWithin C.poly C.size :=
    (exists_certificate_iff_computedWithin C.poly C.size).1 ⟨C, rfl, le_rfl⟩
  obtain ⟨C', hC'poly, hC'size⟩ :=
    (exists_certificate_iff_computedWithin (renameReynolds S.certAct hG C.poly)
      (Fintype.card G * (C.size + 1) + 3)).2 (hcw.renameReynolds S.certAct hG)
  refine ⟨C', ⟨?_, ?_⟩, hC'poly, fun g => ?_, ?_, hC'size⟩
  · rw [hC'poly, S.substZero_renameReynolds hG, hC.1,
      renameReynolds_eq_self_of_fixed S.varAct hG (fun g => map_zero _)]
  · rw [hC'poly, S.substAxioms_renameReynolds hG, hC.2,
      renameReynolds_eq_self_of_fixed S.varAct hG hq]
  · rw [hC'poly, rename_renameReynolds]
  · change C'.poly.totalDegree ≤ C.poly.totalDegree
    rw [hC'poly]
    exact totalDegree_renameReynolds_le S.certAct hG C.poly

/-- **Equivariant `IPS` refutation reduction**: every `IPS` refutation `C` of a `G`-symmetric
system `F` averages (when `(|G| : R)` is invertible) to a `G`-invariant `IPS` refutation `C'` of
degree at most `C.degree` and size at most `|G| * (C.size + 1) + 3`. -/
theorem AxiomSymmetry.exists_invariant_ips_refutation {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {C : Certificate V R F.length} (hC : IsRefutation F C) :
    ∃ C' : Certificate V R F.length,
      IsRefutation F C' ∧
      C'.poly = renameReynolds S.certAct hG C.poly ∧
      (∀ g : G, rename (S.certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ Fintype.card G * (C.size + 1) + 3 :=
  S.exists_invariant_ips_proof hG hC (fun _ => map_one _)

/-- **Equivariant `IPS_LIN` refutation reduction**: every linear-in-axioms `IPS` refutation `C` of
a `G`-symmetric system `F` averages (when `(|G| : R)` is invertible) to a `G`-invariant `IPS_LIN`
refutation `C'` of degree at most `C.degree` and size at most `|G| * (C.size + 1) + 3`. -/
theorem AxiomSymmetry.exists_invariant_ips_linearRefutation {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {C : Certificate V R F.length} (hC : IsLinearRefutation F C) :
    ∃ C' : Certificate V R F.length,
      IsLinearRefutation F C' ∧
      C'.poly = renameReynolds S.certAct hG C.poly ∧
      (∀ g : G, rename (S.certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ Fintype.card G * (C.size + 1) + 3 := by
  obtain ⟨C', href, hpoly, hinv, hdeg, hsize⟩ := S.exists_invariant_ips_refutation hG hC.1
  refine ⟨C', ⟨href, ?_⟩, hpoly, hinv, hdeg, hsize⟩
  rw [hpoly]
  exact S.isLinearInAxioms_renameReynolds hG hC.2

private noncomputable def nsAvg {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (hG : IsUnit (Fintype.card G : R)) (P : Fin F.length → MvPolynomial V R) (i : Fin F.length) :
    MvPolynomial V R :=
  C ((hG.unit⁻¹ : Rˣ) : R) * ∑ g : G, rename (S.varAct g) (P ((S.axAct g).symm i))

private theorem isProof_nsAvg {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (hG : IsUnit (Fintype.card G : R)) {P : Fin F.length → MvPolynomial V R}
    {q : MvPolynomial V R} (hP : NS.IsProof F P q) (hq : ∀ g : G, rename (S.varAct g) q = q) :
    NS.IsProof F (nsAvg S hG P) q := by
  change (∑ i : Fin F.length, F.get i * nsAvg S hG P i) = q
  have hstep :
      (∑ i : Fin F.length, F.get i * nsAvg S hG P i) =
        C ((hG.unit⁻¹ : Rˣ) : R) *
          ∑ g : G, ∑ i : Fin F.length,
            F.get i * rename (S.varAct g) (P ((S.axAct g).symm i)) := by
    simp only [nsAvg, mul_left_comm (F.get _), ← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hinner : ∀ g : G,
      (∑ i : Fin F.length, F.get i * rename (S.varAct g) (P ((S.axAct g).symm i))) = q := by
    intro g
    rw [← Function.Bijective.sum_comp (S.axAct g).bijective
      (fun i => F.get i * rename (S.varAct g) (P ((S.axAct g).symm i)))]
    have hterm :
        (∑ j : Fin F.length, F.get (S.axAct g j) * rename (S.varAct g) (P j)) =
          rename (S.varAct g) (∑ j : Fin F.length, F.get j * P j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, S.rename_get g j]
    simp only [Equiv.symm_apply_apply]
    rw [hterm, hP, hq g]
  have hsum :
      (∑ g : G, ∑ i : Fin F.length, F.get i * rename (S.varAct g) (P ((S.axAct g).symm i))) =
        C (Fintype.card G : R) * q := by
    calc
      _ = ∑ _ : G, q := Finset.sum_congr rfl fun g _ => hinner g
      _ = Fintype.card G • q := by rw [Finset.sum_const, Finset.card_univ]
      _ = (Fintype.card G : R) • q := (Nat.cast_smul_eq_nsmul R (Fintype.card G) q).symm
      _ = C (Fintype.card G : R) * q := smul_eq_C_mul q _
  have hinv : ((hG.unit⁻¹ : Rˣ) : R) * (Fintype.card G : R) = 1 := by
    simpa only [hG.unit_spec] using hG.unit.inv_mul
  rw [hstep, hsum, ← mul_assoc, ← map_mul, hinv, map_one, one_mul]

private theorem nsAvg_equivariant {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (hG : IsUnit (Fintype.card G : R)) (P : Fin F.length → MvPolynomial V R) (g : G)
    (i : Fin F.length) :
    nsAvg S hG P (S.axAct g i) = rename (S.varAct g) (nsAvg S hG P i) := by
  simp only [nsAvg, map_mul, rename_C, map_sum]
  congr 1
  symm
  have hrew :
      (∑ h : G, rename (S.varAct g) (rename (S.varAct h) (P ((S.axAct h).symm i)))) =
        ∑ h : G, rename (S.varAct (g * h)) (P ((S.axAct (g * h)).symm (S.axAct g i))) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [rename_rename, map_mul, map_mul]
    have hidx : (S.axAct g * S.axAct h).symm (S.axAct g i) = (S.axAct h).symm i := by
      rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hidx]
    rfl
  rw [hrew]
  exact Function.Bijective.sum_comp (Group.mulLeft_bijective g)
    (fun k : G => rename (S.varAct k) (P ((S.axAct k).symm (S.axAct g i))))

private theorem degree_nsAvg_le {F : List (MvPolynomial V R)} (S : AxiomSymmetry G F)
    (hG : IsUnit (Fintype.card G : R)) (P : Fin F.length → MvPolynomial V R) :
    NS.degree F (nsAvg S hG P) ≤ NS.degree F P := by
  rw [NS.degree_le_iff]
  intro i hi
  have hdeg_i : (nsAvg S hG P i).totalDegree ≤
      Finset.univ.sup fun g : G => (P ((S.axAct g).symm i)).totalDegree := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_finsetSum_le fun g _ =>
      (totalDegree_rename_le _ _).trans
        (Finset.le_sup (f := fun g : G => (P ((S.axAct g).symm i)).totalDegree) (Finset.mem_univ g))
  have hne : ∃ g : G, P ((S.axAct g).symm i) ≠ 0 := by
    by_contra! hall
    exact hi (by simp only [nsAvg, hall, map_zero, Finset.sum_const_zero, mul_zero])
  have hdeg_term : ∀ g : G, P ((S.axAct g).symm i) ≠ 0 →
      (F.get i).totalDegree + (P ((S.axAct g).symm i)).totalDegree ≤ NS.degree F P := by
    intro g hg
    have hFdeg : (F.get i).totalDegree ≤ (F.get ((S.axAct g).symm i)).totalDegree := by
      have heq : F.get i = rename (S.varAct g) (F.get ((S.axAct g).symm i)) := by
        rw [S.rename_get, Equiv.apply_symm_apply]
      rw [heq]
      exact totalDegree_rename_le _ _
    exact (Nat.add_le_add_right hFdeg _).trans
      (NS.degree_le_iff.1 le_rfl ((S.axAct g).symm i) hg)
  have hbound : (Finset.univ.sup fun g : G => (P ((S.axAct g).symm i)).totalDegree) ≤
      NS.degree F P - (F.get i).totalDegree := by
    refine Finset.sup_le fun g _ => ?_
    by_cases hg : P ((S.axAct g).symm i) = 0
    · simp [hg]
    · have h := hdeg_term g hg
      omega
  obtain ⟨g₀, hg₀⟩ := hne
  have hle := hdeg_term g₀ hg₀
  have hsum_le : (F.get i).totalDegree + (nsAvg S hG P i).totalDegree ≤
      (F.get i).totalDegree + (NS.degree F P - (F.get i).totalDegree) :=
    Nat.add_le_add_left (hdeg_i.trans hbound) _
  omega

/-- **Equivariant Nullstellensatz multiplier reduction**: any Nullstellensatz proof
`∑ i, F.get i * P i = q` of a `G`-invariant target `q` averages (when `(|G| : R)` is invertible)
to an equivariant multiplier family `P' (S.axAct g i) = rename (S.varAct g) (P' i)` of no higher
Nullstellensatz degree (`NS.degree F P' ≤ NS.degree F P`). -/
theorem AxiomSymmetry.exists_equivariant_ns_proof {F : List (MvPolynomial V R)}
    (S : AxiomSymmetry G F) (hG : IsUnit (Fintype.card G : R))
    {P : Fin F.length → MvPolynomial V R} {q : MvPolynomial V R}
    (hP : NS.IsProof F P q) (hq : ∀ g : G, rename (S.varAct g) q = q) :
    ∃ P' : Fin F.length → MvPolynomial V R,
      NS.IsProof F P' q ∧
      (∀ (g : G) (i : Fin F.length), P' (S.axAct g i) = rename (S.varAct g) (P' i)) ∧
      NS.degree F P' ≤ NS.degree F P :=
  ⟨nsAvg S hG P, isProof_nsAvg S hG hP hq, nsAvg_equivariant S hG P, degree_nsAvg_le S hG P⟩

end FiniteSymmetry

end AxiomSymmetry

/-! ### Canonical `S_m × S_n` symmetry of `algFPHP m n R` -/

section AlgFPHPSymmetry

variable {m n : ℕ} {R : Type*} [CommRing R]

private def algFPHPVarAct (m n : ℕ) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin m × Fin n) where
  toFun g := Equiv.prodCongr g.1 g.2
  map_one' := by ext p <;> rfl
  map_mul' g h := by ext p <;> rfl

private theorem rename_algPHPPigeonPoly (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (i : Fin m) :
    rename (Equiv.prodCongr σ τ) (algPHPPigeonPoly (R := R) i) =
      algPHPPigeonPoly (R := R) (σ i) := by
  simp only [algPHPPigeonPoly, sumEqOnePoly, map_sub, map_one, map_sum, rename_X,
    Equiv.prodCongr_apply]
  congr 1
  exact Function.Bijective.sum_comp τ.bijective (fun j : Fin n => X (σ i, j))

private theorem algFPHP_closed_under_symm (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n))
    {p : MvPolynomial (Fin m × Fin n) R} (hp : p ∈ algFPHP m n R) :
    rename (algFPHPVarAct m n g) p ∈ algFPHP m n R := by
  rcases mem_algFPHP.1 hp with h | ⟨v, rfl⟩
  · rcases mem_algFPHPConstraints.1 h with ⟨i, rfl⟩ | ⟨i, j, j', hjj', rfl⟩ |
        ⟨i, i', j, hii', rfl⟩
    · rw [algFPHPVarAct, MonoidHom.coe_mk, OneHom.coe_mk, rename_algPHPPigeonPoly]
      exact algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP (g.1 i))
    · simp only [algFPHPVarAct, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, rename_X,
        Equiv.prodCongr_apply]
      exact algPHPFunctionalityAxiom_mem_algFPHP (g.1 i) (g.2.injective.ne hjj'.ne)
    · simp only [algFPHPVarAct, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, rename_X,
        Equiv.prodCongr_apply]
      exact algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP (g.1.injective.ne hii'.ne)
        (g.2 j))
  · simp only [boolAxiom, algFPHPVarAct, MonoidHom.coe_mk, OneHom.coe_mk, map_sub, map_pow,
      rename_X, Equiv.prodCongr_apply]
    exact algPHP_sublist_algFPHP.subset (boolAxiom_mem_algPHP (g.1 v.1, g.2 v.2))

/-- Canonical `S_m × S_n` symmetry of `algFPHP m n R` over every commutative ring `R` and all
`m, n : ℕ`. -/
noncomputable def algFPHPSymmetry (m n : ℕ) (R : Type*) [CommRing R] :
    AxiomSymmetry (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (algFPHP m n R) :=
  open scoped Classical in
  if hR : Nontrivial R then
    if hn : 0 < n then
      AxiomSymmetry.ofNodup (@nodup_algFPHP m n R _ hR hn) (algFPHPVarAct m n)
        (fun g _ hp => algFPHP_closed_under_symm g hp)
    else
      { varAct := algFPHPVarAct m n
        axAct := 1
        rename_get := fun _ i => by
          have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
          subst hn0
          have hmem : (algFPHP m 0 R).get i ∈ algFPHP m 0 R := List.get_mem _ i
          rcases mem_algFPHP.1 hmem with hc | ⟨v, _⟩
          · rcases mem_algFPHPConstraints.1 hc with ⟨k, hk⟩ | ⟨_, j, _, _, _⟩ | ⟨_, _, j, _, _⟩
            · have heq : (algFPHP m 0 R).get i = 1 := hk.symm.trans (algPHPPigeonPoly_zero k)
              rw [MonoidHom.one_apply, Equiv.Perm.one_apply, heq, map_one]
            · exact j.elim0
            · exact j.elim0
          · exact v.2.elim0 }
  else
    { varAct := algFPHPVarAct m n
      axAct := 1
      rename_get := fun _ _ =>
        haveI : Subsingleton R := not_nontrivial_iff_subsingleton.1 hR
        Subsingleton.elim _ _ }

/-- `algFPHPSymmetry m n R` acts on coordinates by permuting pigeons and holes independently. -/
@[simp]
theorem algFPHPSymmetry_varAct_apply (m n : ℕ) (R : Type*) [CommRing R]
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) (p : Fin m × Fin n) :
    (algFPHPSymmetry m n R).varAct g p = (g.1 p.1, g.2 p.2) := by
  classical
  unfold algFPHPSymmetry
  split_ifs <;> rfl

private theorem card_perm_prod (m n : ℕ) :
    Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) = m.factorial * n.factorial := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- **`S_m × S_n`-invariant `IPS` refutation reduction for `algFPHP m n R`**: whenever
`((m.factorial * n.factorial : ℕ) : R)` is invertible (e.g., over any field of characteristic `0`
or prime characteristic `> max m n`), any `IPS` refutation `C` of `algFPHP m n R` averages to an
`S_m × S_n`-invariant `IPS` refutation `C'` of no higher formal degree. -/
theorem exists_symm_invariant_ips_refutation_algFPHP
    (hunit : IsUnit ((m.factorial * n.factorial : ℕ) : R))
    {C : Certificate (Fin m × Fin n) R (algFPHP m n R).length}
    (hC : IsRefutation (algFPHP m n R) C) :
    ∃ C' : Certificate (Fin m × Fin n) R (algFPHP m n R).length,
      IsRefutation (algFPHP m n R) C' ∧
      (∀ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
        rename ((algFPHPSymmetry m n R).certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ m.factorial * n.factorial * (C.size + 1) + 3 := by
  have hcard := card_perm_prod m n
  obtain ⟨C', href, _, hinv, hdeg, hsize⟩ :=
    (algFPHPSymmetry m n R).exists_invariant_ips_refutation (hcard ▸ hunit) hC
  exact ⟨C', href, hinv, hdeg, hcard ▸ hsize⟩

/-- **`S_m × S_n`-invariant `IPS_LIN` refutation reduction for `algFPHP m n R`**: linear-in-axioms
variant of `exists_symm_invariant_ips_refutation_algFPHP`. -/
theorem exists_symm_invariant_ips_linearRefutation_algFPHP
    (hunit : IsUnit ((m.factorial * n.factorial : ℕ) : R))
    {C : Certificate (Fin m × Fin n) R (algFPHP m n R).length}
    (hC : IsLinearRefutation (algFPHP m n R) C) :
    ∃ C' : Certificate (Fin m × Fin n) R (algFPHP m n R).length,
      IsLinearRefutation (algFPHP m n R) C' ∧
      (∀ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
        rename ((algFPHPSymmetry m n R).certAct g) C'.poly = C'.poly) ∧
      C'.degree ≤ C.degree ∧
      C'.size ≤ m.factorial * n.factorial * (C.size + 1) + 3 := by
  have hcard := card_perm_prod m n
  obtain ⟨C', href, _, hinv, hdeg, hsize⟩ :=
    (algFPHPSymmetry m n R).exists_invariant_ips_linearRefutation (hcard ▸ hunit) hC
  exact ⟨C', href, hinv, hdeg, hcard ▸ hsize⟩

end AlgFPHPSymmetry

end Cslib.Logic.PL.IPS
