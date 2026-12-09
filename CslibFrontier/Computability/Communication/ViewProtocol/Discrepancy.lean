/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.ViewProtocol
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# View cylinders, unified discrepancy, partition advantage, and corruption lower bounds

For any view-indexed communication model (`ViewProtocol` with observation map
`view : ∀ i : ι, Ω → V i`), the inputs consistent with a protocol transcript form a *view cylinder*
(`IsViewCylinder`, `viewCylinder`): the set of inputs `ω` whose player views `view i ω` pass a
per-player predicate `φ i` for every `i : ι`. In two-party communication these are combinatorial
rectangles; in number-in-hand (NIH) communication these are `k`-dimensional rectangles; in
number-on-forehead (NOF) communication these are cylinder intersections.

This module proves the model-independent discrepancy and corruption lower-bound machinery once:

* **View cylinders and discrepancy:** `IsViewCylinder`, `viewCylinder`, `isViewCylinder_iff`,
  `isViewCylinder_leaf`, `discrepancy`, `discrepancy_eq_of_cylinder_equiv`, and
  `discrepancy_equiv`.
* **Unified discrepancy bound:** `abs_sum_mul_signVal_le_leafCount` (sharper leaf-count form),
  `abs_sum_mul_signVal_le` (depth form `2 ^ depth`), `sum_mul_signVal_eq`,
  `two_mul_le_two_pow_mul_discrepancy`, `one_le_two_pow_mul_discrepancy`, and
  `PublicCoin.two_mul_le_two_pow_mul_discrepancy`.
* **Partition distinguishing advantage:** `discrepancy_method`, bounding the distinguishing
  advantage between two input distributions by half the sum of leaf imbalances.
* **Unified corruption bound:** `Corrupted` for view cylinders, together with
  `Corrupted.mul_sub_distributionalError_le`,
  `Corrupted.mul_sub_le_of_distributionalComplexity_le`, and
  `Corrupted.mul_sub_le_of_ecomplexityFun_le` (generalizing Razborov's two-party corruption method
  [Razborov1992] to arbitrary view-indexed models).

## Main definitions

* `Cslib.Communication.ViewProtocol.IsViewCylinder`,
  `Cslib.Communication.ViewProtocol.viewCylinder`: view cylinders and test-defined view cylinders.
* `Cslib.Communication.ViewProtocol.discrepancy`: discrepancy of a Boolean function over view
  cylinders under an input distribution.
* `Cslib.Communication.ViewProtocol.Corrupted`: `(α, δ)`-corruption of a function on a value over
  view cylinders.

## Main results

* `Cslib.Communication.ViewProtocol.isViewCylinder_leaf`: every leaf fiber of a `ViewProtocol` is
  a view cylinder.
* `Cslib.Communication.ViewProtocol.discrepancy_equiv`: view-system equivalences preserve
  discrepancy.
* `Cslib.Communication.ViewProtocol.two_mul_le_two_pow_mul_discrepancy`,
  `Cslib.Communication.ViewProtocol.PublicCoin.two_mul_le_two_pow_mul_discrepancy`,
  `Cslib.Communication.ViewProtocol.generalized_discrepancy_bound`,
  `Cslib.Communication.ViewProtocol.PublicCoin.generalized_discrepancy_bound`: unified discrepancy
  and generalized discrepancy lower bounds.
* `Cslib.Communication.ViewProtocol.discrepancy_method`: leaf partition distinguishing-advantage
  bound.
* `Cslib.Communication.ViewProtocol.Corrupted.mul_sub_distributionalError_le`,
  `Cslib.Communication.ViewProtocol.Corrupted.mul_sub_le_of_ecomplexityFun_le`: unified corruption
  lower bound.

## References

* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992]
-/

public section

namespace Cslib.Communication.ViewProtocol

open Finset BitString Probability

universe u u' v v' w r r'

/-! ### View cylinders -/

section Cylinders

variable {ι : Type u} {V : ι → Type v} {Ω : Type r}

/-- A set `C : Set Ω` is a *view cylinder* for `view` when membership is the intersection of
per-player conditions on each player's view `view i ω`. -/
@[expose] def IsViewCylinder (view : ∀ i : ι, Ω → V i) (C : Set Ω) : Prop :=
  ∃ S : ∀ i, Set (V i), C = {ω | ∀ i, view i ω ∈ S i}

/-- The view cylinder defined by per-player Boolean tests `φ i : V i → Bool`. -/
@[expose] def viewCylinder (view : ∀ i : ι, Ω → V i) (φ : ∀ i, V i → Bool) : Set Ω :=
  {ω | ∀ i, φ i (view i ω) = true}

@[simp] theorem mem_viewCylinder {view : ∀ i, Ω → V i} {φ : ∀ i, V i → Bool} {ω : Ω} :
    ω ∈ viewCylinder view φ ↔ ∀ i, φ i (view i ω) = true :=
  Iff.rfl

instance decidableMemViewCylinder [Fintype ι] (view : ∀ i, Ω → V i) (φ : ∀ i, V i → Bool) :
    DecidablePred (· ∈ viewCylinder view φ) :=
  fun ω => Fintype.decidableForallFintype (α := ι) (p := fun i => φ i (view i ω) = true)

@[simp] theorem viewCylinder_true (view : ∀ i, Ω → V i) :
    viewCylinder view (fun _ _ => true : ∀ i, V i → Bool) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ => rfl

theorem viewCylinder_false [Nonempty ι] (view : ∀ i, Ω → V i) :
    viewCylinder view (fun _ _ => false : ∀ i, V i → Bool) = ∅ := by
  ext ω
  simp only [mem_viewCylinder, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨Classical.arbitrary ι, by decide⟩

/-- View cylinders are equivalently the sets `viewCylinder view φ` cut out by per-player Boolean
tests. -/
theorem isViewCylinder_iff {view : ∀ i, Ω → V i} {C : Set Ω} :
    IsViewCylinder view C ↔ ∃ φ : ∀ i, V i → Bool, C = viewCylinder view φ := by
  classical
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨fun i v => decide (v ∈ S i), Set.ext fun ω => by
      simp only [Set.mem_ofPred_eq, mem_viewCylinder, decide_eq_true_eq]⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨fun i => {v | φ i v = true}, rfl⟩

/-- **Leaves are view cylinders**: the set of inputs reaching any leaf of a `ViewProtocol` is a
view cylinder. -/
theorem isViewCylinder_leaf {Z : Type w} (view : ∀ i, Ω → V i) (p : ViewProtocol V Z)
    (ℓ : Fin p.leafCount) : IsViewCylinder view {ω | p.leaf view ω = ℓ} := by
  classical
  exact ⟨p.leafSide ℓ, Set.ext fun _ => p.leaf_eq_iff⟩

end Cylinders

/-! ### Discrepancy -/

section Discrepancy

variable {ι : Type u} {V : ι → Type v} {Ω : Type r}

/-- The signed sum of `f` under `ν` over any finite set of inputs has absolute value at most `1`. -/
private theorem abs_sum_mul_signVal_le_one {α : Type*} [Finite α] (ν : PMF α) (f : α → Bool)
    (s : Finset α) : |∑ x ∈ s, (ν x).toReal * signVal (f x)| ≤ 1 := by
  have := Fintype.ofFinite α
  calc |∑ x ∈ s, (ν x).toReal * signVal (f x)|
      ≤ ∑ x ∈ s, |(ν x).toReal * signVal (f x)| := abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ s, (ν x).toReal := sum_congr rfl fun x _ => by
        rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x, (ν x).toReal := sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    _ = 1 := PMF.sum_toReal ν

variable [Fintype ι] [Fintype Ω]

/-- The *discrepancy* of `f : Ω → Bool` under `ν : PMF Ω` with respect to `view`: the supremum
signed imbalance `|∑_{ω ∈ C} ν(ω) (-1)^{f ω}|` over all view cylinders `C = viewCylinder view φ`. -/
@[expose] noncomputable def discrepancy (view : ∀ i : ι, Ω → V i) (ν : PMF Ω) (f : Ω → Bool) :
    ℝ :=
  ⨆ φ : ∀ i, V i → Bool,
    |∑ ω with ω ∈ viewCylinder view φ, (ν ω).toReal * signVal (f ω)|

variable {view : ∀ i, Ω → V i} {ν : PMF Ω} {f : Ω → Bool}

theorem abs_sum_le_discrepancy (view : ∀ i, Ω → V i) (ν : PMF Ω) (f : Ω → Bool)
    (φ : ∀ i, V i → Bool) :
    |∑ ω with ω ∈ viewCylinder view φ, (ν ω).toReal * signVal (f ω)| ≤ discrepancy view ν f :=
  le_ciSup (f := fun φ : ∀ i, V i → Bool =>
      |∑ ω with ω ∈ viewCylinder view φ, (ν ω).toReal * signVal (f ω)|)
    ⟨1, Set.forall_mem_range.mpr fun _ => abs_sum_mul_signVal_le_one ν f _⟩ φ

theorem discrepancy_nonneg : 0 ≤ discrepancy view ν f :=
  (abs_nonneg _).trans (abs_sum_le_discrepancy view ν f fun _ _ => true)

theorem discrepancy_le_one : discrepancy view ν f ≤ 1 :=
  ciSup_le fun _ => abs_sum_mul_signVal_le_one ν f _

/-- The discrepancy is attained on some view cylinder. -/
theorem exists_abs_sum_eq_discrepancy (view : ∀ i, Ω → V i) (ν : PMF Ω) (f : Ω → Bool) :
    ∃ φ : ∀ i, V i → Bool,
      |∑ ω with ω ∈ viewCylinder view φ, (ν ω).toReal * signVal (f ω)| = discrepancy view ν f := by
  let F (φ : ∀ i, V i → Bool) : ℝ :=
    |∑ ω with ω ∈ viewCylinder view φ, (ν ω).toReal * signVal (f ω)|
  have hfin : (Set.range F).Finite :=
    (Set.finite_range fun s : Finset Ω => |∑ ω ∈ s, (ν ω).toReal * signVal (f ω)|).subset <| by
      rintro _ ⟨φ, rfl⟩
      exact ⟨univ.filter (· ∈ viewCylinder view φ), rfl⟩
  have hne : hfin.toFinset.Nonempty :=
    ⟨F (fun _ _ => true), hfin.mem_toFinset.mpr ⟨fun _ _ => true, rfl⟩⟩
  obtain ⟨m, hm, hmax⟩ := hfin.toFinset.exists_max_image id hne
  obtain ⟨φ, rfl⟩ := hfin.mem_toFinset.mp hm
  refine ⟨φ, le_antisymm (abs_sum_le_discrepancy view ν f φ) ?_⟩
  exact ciSup_le fun ψ => hmax (F ψ) (hfin.mem_toFinset.mpr ⟨ψ, rfl⟩)

/-- Two view systems related by an input equivalence that induces the same family of view cylinders
have equal discrepancy. -/
theorem discrepancy_eq_of_cylinder_equiv {ι₁ : Type u} {V₁ : ι₁ → Type v} {Ω₁ : Type r}
    {ι₂ : Type u'} {V₂ : ι₂ → Type v'} {Ω₂ : Type r'}
    [Fintype ι₁] [Fintype Ω₁] [Fintype ι₂] [Fintype Ω₂]
    (view₁ : ∀ i, Ω₁ → V₁ i) (view₂ : ∀ i, Ω₂ → V₂ i)
    (eΩ : Ω₁ ≃ Ω₂) (ν₁ : PMF Ω₁) (ν₂ : PMF Ω₂) (f₁ : Ω₁ → Bool) (f₂ : Ω₂ → Bool)
    (hν : ∀ ω, ν₂ (eΩ ω) = ν₁ ω) (hf : ∀ ω, f₂ (eΩ ω) = f₁ ω)
    (h₁₂ : ∀ φ₁ : ∀ i, V₁ i → Bool, ∃ φ₂ : ∀ i, V₂ i → Bool,
      ∀ ω, ω ∈ viewCylinder view₁ φ₁ ↔ eΩ ω ∈ viewCylinder view₂ φ₂)
    (h₂₁ : ∀ φ₂ : ∀ i, V₂ i → Bool, ∃ φ₁ : ∀ i, V₁ i → Bool,
      ∀ ω, eΩ ω ∈ viewCylinder view₂ φ₂ ↔ ω ∈ viewCylinder view₁ φ₁) :
    discrepancy view₁ ν₁ f₁ = discrepancy view₂ ν₂ f₂ := by
  have hsum_eq (φ₁ : ∀ i, V₁ i → Bool) (φ₂ : ∀ i, V₂ i → Bool)
      (hφ : ∀ ω, ω ∈ viewCylinder view₁ φ₁ ↔ eΩ ω ∈ viewCylinder view₂ φ₂) :
      ∑ ω with ω ∈ viewCylinder view₁ φ₁, (ν₁ ω).toReal * signVal (f₁ ω) =
        ∑ ω' with ω' ∈ viewCylinder view₂ φ₂, (ν₂ ω').toReal * signVal (f₂ ω') :=
    sum_equiv eΩ (fun ω => by simp only [mem_filter, mem_univ, true_and]; exact hφ ω)
      fun ω _ => by rw [hν ω, hf ω]
  refine le_antisymm ?_ ?_
  · obtain ⟨φ₁, hφ₁⟩ := exists_abs_sum_eq_discrepancy view₁ ν₁ f₁
    obtain ⟨φ₂, hφ⟩ := h₁₂ φ₁
    rw [← hφ₁, hsum_eq φ₁ φ₂ hφ]
    exact abs_sum_le_discrepancy view₂ ν₂ f₂ φ₂
  · obtain ⟨φ₂, hφ₂⟩ := exists_abs_sum_eq_discrepancy view₂ ν₂ f₂
    obtain ⟨φ₁, hφ⟩ := h₂₁ φ₂
    rw [← hφ₂, ← hsum_eq φ₁ φ₂ fun ω => (hφ ω).symm]
    exact abs_sum_le_discrepancy view₁ ν₁ f₁ φ₁

/-- An isomorphism of view systems `(eι, eΩ, eV)` commuting with the observation maps preserves
discrepancy. -/
theorem discrepancy_equiv {ι₁ : Type u} {V₁ : ι₁ → Type v} {Ω₁ : Type r}
    {ι₂ : Type u'} {V₂ : ι₂ → Type v'} {Ω₂ : Type r'}
    [Fintype ι₁] [Fintype Ω₁] [Fintype ι₂] [Fintype Ω₂]
    (view₁ : ∀ i, Ω₁ → V₁ i) (view₂ : ∀ i, Ω₂ → V₂ i)
    (eι : ι₁ ≃ ι₂) (eΩ : Ω₁ ≃ Ω₂) (eV : ∀ i, V₁ i ≃ V₂ (eι i))
    (hview : ∀ i ω, view₂ (eι i) (eΩ ω) = eV i (view₁ i ω))
    (ν : PMF Ω₁) (f : Ω₁ → Bool) :
    discrepancy view₁ ν f =
      discrepancy view₂ (ν.map eΩ) (fun ω₂ => f (eΩ.symm ω₂)) := by
  refine discrepancy_eq_of_cylinder_equiv view₁ view₂ eΩ ν (ν.map eΩ) f (fun ω₂ => f (eΩ.symm ω₂))
    (fun ω => by rw [PMF.map_equiv_apply, Equiv.symm_apply_apply])
    (fun ω => by rw [Equiv.symm_apply_apply])
    (fun φ₁ => ?_) (fun φ₂ => ?_)
  · refine ⟨fun j v =>
      φ₁ (eι.symm j) ((eV (eι.symm j)).symm ((eι.apply_symm_apply j).symm ▸ v)), fun ω => ?_⟩
    simp only [mem_viewCylinder]
    refine eι.forall_congr fun i => ?_
    rw [hview i ω]
    have hcast : ∀ (i' : ι₁) (h : i' = i) (w : V₁ i),
        φ₁ i' ((eV i').symm ((congrArg eι h).symm ▸ eV i w)) = φ₁ i w := by
      rintro _ rfl w; simp
    exact Iff.of_eq <|
      congrArg (· = true) (hcast (eι.symm (eι i)) (eι.symm_apply_apply i) (view₁ i ω)).symm
  · refine ⟨fun i v => φ₂ (eι i) (eV i v), fun ω => ?_⟩
    simp only [mem_viewCylinder]
    exact (eι.forall_congr fun i => by rw [hview i ω]).symm

/-! ### Unified discrepancy lower bound -/

/-- **Correlation with a protocol on a view cylinder (leaf-count form)**: on the view cylinder of
the tests `φ`, the correlation under `ν` of `f` with `p.run view` is at most `p.leafCount` times
the discrepancy of `f` under `ν`. -/
theorem abs_sum_mul_signVal_le_leafCount (view : ∀ i, Ω → V i) (p : ViewProtocol V Bool)
    (ν : PMF Ω) (f : Ω → Bool) (φ : ∀ i, V i → Bool) :
    |∑ ω with ω ∈ viewCylinder view φ,
        (ν ω).toReal * signVal (f ω) * signVal (p.run view ω)| ≤
      p.leafCount * discrepancy view ν f := by
  classical
  induction p generalizing φ with
  | output z =>
    simp only [run_output, leafCount_output, Nat.cast_one, one_mul]
    rw [← sum_mul, abs_mul, abs_signVal, mul_one]
    exact abs_sum_le_discrepancy view ν f φ
  | speak i send p₀ p₁ ih₀ ih₁ =>
    let ψ (b : Bool) : ∀ j, V j → Bool :=
      Function.update φ i fun v => φ i v && (send v == b)
    have hψ (b : Bool) (ω : Ω) :
        ω ∈ viewCylinder view (ψ b) ↔
          ω ∈ viewCylinder view φ ∧ send (view i ω) = b := by
      simp only [mem_viewCylinder, ψ,
        Function.forall_update_iff φ (p := fun j (g : V j → Bool) => g (view j ω) = true),
        Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨⟨hi, hb⟩, hne⟩ => ⟨fun j => if hj : j = i then hj ▸ hi else hne j hj, hb⟩,
        fun ⟨h, hb⟩ => ⟨⟨h i, hb⟩, fun j _ => h j⟩⟩
    have hsplit : ∑ ω with ω ∈ viewCylinder view φ,
          (ν ω).toReal * signVal (f ω) * signVal ((speak i send p₀ p₁).run view ω) =
        ∑ ω with ω ∈ viewCylinder view (ψ false),
            (ν ω).toReal * signVal (f ω) * signVal (p₀.run view ω) +
          ∑ ω with ω ∈ viewCylinder view (ψ true),
            (ν ω).toReal * signVal (f ω) * signVal (p₁.run view ω) := by
      simp only [sum_filter, hψ, ← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hω : ω ∈ viewCylinder view φ <;> cases hs : send (view i ω) <;> simp [hω, hs]
    rw [hsplit]
    calc _ ≤ |∑ ω with ω ∈ viewCylinder view (ψ false),
            (ν ω).toReal * signVal (f ω) * signVal (p₀.run view ω)| +
          |∑ ω with ω ∈ viewCylinder view (ψ true),
            (ν ω).toReal * signVal (f ω) * signVal (p₁.run view ω)| := abs_add_le _ _
      _ ≤ p₀.leafCount * discrepancy view ν f + p₁.leafCount * discrepancy view ν f :=
          add_le_add (ih₀ (ψ false)) (ih₁ (ψ true))
      _ = (speak i send p₀ p₁).leafCount * discrepancy view ν f := by
          rw [leafCount_speak, Nat.cast_add, add_mul]

/-- **Correlation with a protocol on a view cylinder (depth form)**: at most `2 ^ p.depth` times
the discrepancy of `f` under `ν`. -/
theorem abs_sum_mul_signVal_le (view : ∀ i, Ω → V i) (p : ViewProtocol V Bool)
    (ν : PMF Ω) (f : Ω → Bool) (φ : ∀ i, V i → Bool) :
    |∑ ω with ω ∈ viewCylinder view φ,
        (ν ω).toReal * signVal (f ω) * signVal (p.run view ω)| ≤
      2 ^ p.depth * discrepancy view ν f :=
  (p.abs_sum_mul_signVal_le_leafCount view ν f φ).trans
    (mul_le_mul_of_nonneg_right (mod_cast p.leafCount_le_two_pow_depth) discrepancy_nonneg)

omit [Fintype ι] in
/-- The correlation under `ν` of `f` with `p.run view` equals `1 - 2 ε`, where `ε` is the
distributional error of `p` under `ν`. -/
theorem sum_mul_signVal_eq (view : ∀ i, Ω → V i) (p : ViewProtocol V Bool) (ν : PMF Ω)
    (f : Ω → Bool) :
    ∑ ω, (ν ω).toReal * signVal (f ω) * signVal (p.run view ω) =
      1 - 2 * p.distributionalError view ν (fun ω b => f ω = b) := by
  classical
  rw [distributionalError_eq, PMF.errorProb_eq_sum, ← PMF.sum_toReal ν, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_assoc, signVal_mul_signVal]
  by_cases h : f ω = p.run view ω <;> simp only [h, ite_true, ite_false] <;> ring

/-- **Unified discrepancy bound for deterministic protocols**: a protocol erring with probability
at most `1 / 2 - γ` on inputs drawn from `ν` satisfies `2 γ ≤ 2 ^ depth · disc_ν(f)`. -/
theorem two_mul_le_two_pow_mul_discrepancy {view : ∀ i, Ω → V i} (p : ViewProtocol V Bool)
    {ν : PMF Ω} {f : Ω → Bool} {γ : ℝ}
    (hp : p.distributionalError view ν (fun ω b => f ω = b) ≤ 1 / 2 - γ) :
    2 * γ ≤ 2 ^ p.depth * discrepancy view ν f := by
  have h := p.abs_sum_mul_signVal_le view ν f fun _ _ => true
  simp only [viewCylinder_true, Set.mem_univ, filter_true, p.sum_mul_signVal_eq view] at h
  calc 2 * γ ≤ |1 - 2 * p.distributionalError view ν (fun ω b => f ω = b)| :=
        le_trans (by linarith) (le_abs_self _)
    _ ≤ 2 ^ p.depth * discrepancy view ν f := h

/-- **Unified discrepancy bound for exact protocols**: a protocol computing `f` satisfies
`1 ≤ 2 ^ depth · disc_ν(f)`. -/
theorem one_le_two_pow_mul_discrepancy {view : ∀ i, Ω → V i} {p : ViewProtocol V Bool}
    {f : Ω → Bool} (hp : p.run view = f) (ν : PMF Ω) :
    1 ≤ 2 ^ p.depth * discrepancy view ν f := by
  have := p.two_mul_le_two_pow_mul_discrepancy (view := view) (ν := ν) (f := f) (γ := 1 / 2)
    (by simp [distributionalError_eq, PMF.errorProb, hp])
  linarith

theorem one_le_two_pow_mul_discrepancy_of_ecomplexityFun_le {view : ∀ i, Ω → V i}
    {f : Ω → Bool} {c : ℕ} (h : ecomplexityFun view f ≤ c) (ν : PMF Ω) :
    1 ≤ 2 ^ c * discrepancy view ν f := by
  obtain ⟨p, hp, hc⟩ := ecomplexityFun_le_iff.mp h
  exact (one_le_two_pow_mul_discrepancy hp ν).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hc) discrepancy_nonneg)

namespace PublicCoin

/-- **Unified discrepancy bound for public-coin protocols**: a public-coin protocol of support
depth at most `c` computing `f` with error at most `1 / 2 - γ` on every input satisfies
`2 γ ≤ 2 ^ c · disc_ν(f)` for every distribution `ν`. -/
theorem Solves.two_mul_le_two_pow_mul_discrepancy {view : ∀ i, Ω → V i} {μ : PublicCoin V Bool}
    {f : Ω → Bool} {γ : ℝ} {c : ℕ}
    (hμ : μ.Solves view (1 / 2 - γ) (fun ω b => f ω = b) Set.univ) (hc : μ.depth ≤ c)
    (ν : PMF Ω) : 2 * γ ≤ 2 ^ c * discrepancy view ν f := by
  obtain ⟨p, hp, herr⟩ := hμ.exists_distributionalError_le ν fun _ _ => trivial
  have hd : p.depth ≤ c := by exact_mod_cast (depth_le_depth hp).trans hc
  exact (p.two_mul_le_two_pow_mul_discrepancy herr).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hd) discrepancy_nonneg)

/-- **Unified discrepancy bound on public-coin complexity**: if `f` has public-coin communication
complexity at most `c` with error `1 / 2 - γ`, then `2 γ ≤ 2 ^ c · disc_ν(f)` for every `ν`. -/
theorem two_mul_le_two_pow_mul_discrepancy {view : ∀ i, Ω → V i} {f : Ω → Bool} {γ : ℝ} {c : ℕ}
    (h : ecomplexityFun view (1 / 2 - γ) f ≤ c) (ν : PMF Ω) :
    2 * γ ≤ 2 ^ c * discrepancy view ν f := by
  obtain ⟨μ, hμ, hc⟩ := ecomplexity_le_iff.mp h
  exact hμ.two_mul_le_two_pow_mul_discrepancy hc ν

end PublicCoin

/-- Normalize a nonzero weight function `Ψ : Ω → ℝ` to the `ℓ¹` probability mass function
`|Ψ ω| / ‖Ψ‖₁`. -/
private noncomputable def absPMF (Ψ : Ω → ℝ) (hnorm : 0 < ∑ ω, |Ψ ω|) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (|Ψ ω| / ∑ a, |Ψ a|)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => div_nonneg (abs_nonneg _) hnorm.le),
      ← Finset.sum_div, div_self hnorm.ne', ENNReal.ofReal_one]

private theorem absPMF_toReal (Ψ : Ω → ℝ) (hnorm : 0 < ∑ ω, |Ψ ω|) (ω : Ω) :
    (absPMF Ψ hnorm ω).toReal = |Ψ ω| / ∑ a, |Ψ a| := by
  simp only [absPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hnorm.le)

/-- **Unified generalized discrepancy bound (deterministic)**: if `Ψ : Ω → ℝ` has positive `ℓ¹`
norm, correlation at least `γ * ‖Ψ‖₁` with `f`, and view-cylinder sums bounded by `D * ‖Ψ‖₁`, then
any deterministic protocol `p` erring with probability at most `ε` under a distribution `ν` with
density `|Ψ| / ‖Ψ‖₁` satisfies `γ - 2 * ε ≤ 2 ^ p.depth * D`. -/
theorem generalized_discrepancy_bound {view : ∀ i, Ω → V i} (p : ViewProtocol V Bool)
    (f : Ω → Bool) (Ψ : Ω → ℝ) (hnorm : 0 < ∑ ω, |Ψ ω|) (ν : PMF Ω)
    (hν : ∀ ω, (ν ω).toReal = |Ψ ω| / ∑ a, |Ψ a|) {γ D ε : ℝ}
    (hcorr : γ * (∑ ω, |Ψ ω|) ≤ ∑ ω, Ψ ω * signVal (f ω))
    (hcyl : ∀ φ : ∀ i, V i → Bool,
      |∑ ω with ω ∈ viewCylinder view φ, Ψ ω| ≤ D * (∑ ω, |Ψ ω|))
    (herr : p.distributionalError view ν (fun ω b => f ω = b) ≤ ε) :
    γ - 2 * ε ≤ (2 : ℝ) ^ p.depth * D := by
  classical
  set Z : ℝ := ∑ ω, |Ψ ω|
  let g : Ω → Bool := fun ω => decide (Ψ ω < 0)
  have hνg (ω : Ω) : (ν ω).toReal * signVal (g ω) = Ψ ω / Z := by
    rw [hν]
    by_cases h : Ψ ω < 0
    · simp only [g, decide_eq_true h, signVal_true, abs_of_neg h, Z]; ring
    · simp only [g, decide_eq_false h, signVal_false, abs_of_nonneg (not_lt.mp h), mul_one, Z]
  have hdisc : discrepancy view ν g ≤ D := ciSup_le fun φ => by
    simp_rw [hνg, ← Finset.sum_div, abs_div, abs_of_pos hnorm]
    exact (div_le_iff₀ hnorm).mpr (hcyl φ)
  have hupper : |∑ ω, (Ψ ω / Z) * signVal (p.run view ω)| ≤ (2 : ℝ) ^ p.depth * D := by
    have h1 := p.abs_sum_mul_signVal_le view ν g (fun _ _ => true)
    simp only [viewCylinder_true, Set.mem_univ, filter_true, hνg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdisc (by positivity))
  have herr_sum : ∑ ω, (if f ω ≠ p.run view ω then |Ψ ω| / Z else 0) ≤ ε := by
    rw [distributionalError_eq, PMF.errorProb_eq_sum] at herr
    refine le_trans (le_of_eq ?_) herr
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : f ω = p.run view ω <;> simp [h, hν, Z]
  have hpt (ω : Ω) :
      Ψ ω / Z * signVal (f ω) - 2 * (if f ω ≠ p.run view ω then |Ψ ω| / Z else 0) ≤
        Ψ ω / Z * signVal (p.run view ω) := by
    by_cases h : f ω = p.run view ω
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      have hneg : signVal (p.run view ω) = -signVal (f ω) := by
        cases hf : f ω <;> cases hp : p.run view ω <;> simp_all
      rw [hneg, mul_neg]
      have h1 : Ψ ω / Z * signVal (f ω) ≤ |Ψ ω| / Z := by
        calc Ψ ω / Z * signVal (f ω) ≤ |Ψ ω / Z * signVal (f ω)| := le_abs_self _
          _ = |Ψ ω| / Z := by rw [abs_mul, abs_signVal, mul_one, abs_div, abs_of_pos hnorm]
      linarith
  have hsum_pt :
      (∑ ω, Ψ ω / Z * signVal (f ω)) - 2 * ∑ ω, (if f ω ≠ p.run view ω then |Ψ ω| / Z else 0) ≤
        ∑ ω, Ψ ω / Z * signVal (p.run view ω) := by
    simpa only [sum_sub_distrib, ← mul_sum] using sum_le_sum fun ω _ => hpt ω
  have hcorr' : γ ≤ ∑ ω, Ψ ω / Z * signVal (f ω) := by
    have : ∑ ω, Ψ ω / Z * signVal (f ω) = (∑ ω, Ψ ω * signVal (f ω)) / Z := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this, le_div_iff₀ hnorm]
    exact hcorr
  exact (by linarith : γ - 2 * ε ≤ ∑ ω, Ψ ω / Z * signVal (p.run view ω)).trans
    ((le_abs_self _).trans hupper)

/-- **Unified generalized discrepancy bound (public-coin)**: if `μ` solves `f` with error at most
`ε` and support depth at most `c`, then `γ - 2 * ε ≤ 2 ^ c * D`. -/
theorem PublicCoin.generalized_discrepancy_bound {view : ∀ i, Ω → V i}
    {μ : PublicCoin V Bool} {c : ℕ} {f : Ω → Bool} (Ψ : Ω → ℝ)
    (hnorm : 0 < ∑ ω, |Ψ ω|) {γ D ε : ℝ}
    (hcorr : γ * (∑ ω, |Ψ ω|) ≤ ∑ ω, Ψ ω * signVal (f ω))
    (hcyl : ∀ φ : ∀ i, V i → Bool,
      |∑ ω with ω ∈ viewCylinder view φ, Ψ ω| ≤ D * (∑ ω, |Ψ ω|))
    (hsol : μ.Solves view ε (fun ω b => f ω = b) Set.univ)
    (hdepth : μ.depth ≤ c) :
    γ - 2 * ε ≤ (2 : ℝ) ^ c * D := by
  obtain ⟨p, hp_mem, hp_err⟩ := hsol.exists_distributionalError_le (absPMF Ψ hnorm) (by simp)
  have hp_depth : p.depth ≤ c :=
    Nat.cast_le.mp ((PublicCoin.depth_le_depth hp_mem).trans hdepth)
  have hD_nn : 0 ≤ D := by
    have := le_trans (abs_nonneg _) (hcyl fun _ _ => false)
    nlinarith
  calc γ - 2 * ε ≤ (2 : ℝ) ^ p.depth * D :=
        p.generalized_discrepancy_bound f Ψ hnorm (absPMF Ψ hnorm) (absPMF_toReal Ψ hnorm)
          hcorr hcyl hp_err
    _ ≤ (2 : ℝ) ^ c * D :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp_depth) hD_nn

end Discrepancy

/-! ### Partition distinguishing advantage -/

section PartitionDiscrepancy

open scoped Probability.PMF in
/-- **Leaf discrepancy method** for any `ViewProtocol`: the distinguishing advantage of `p` between
`D₁` and `D₀` is at most half the total `L¹` discrepancy across its leaf cylinders. -/
theorem discrepancy_method {ι : Type u} {V : ι → Type v} {Ω : Type r}
    (view : ∀ i, Ω → V i) (D₁ D₀ : PMF Ω) (p : ViewProtocol V Bool) :
    detAdv view D₁ D₀ p ≤
      (1 / 2 : ℝ) * ∑ ℓ : Fin p.leafCount,
        |(D₁.toOuterMeasure {ω | p.leaf view ω = ℓ}).toReal -
          (D₀.toOuterMeasure {ω | p.leaf view ω = ℓ}).toReal| := by
  have hpre : {ω | p.run view ω = true} = (p.leaf view) ⁻¹' {ℓ | p.leafOutput ℓ = true} := by
    ext ω
    simp [p.run_eq_leafOutput_leaf view]
  have hcell (D : PMF Ω) (ℓ : Fin p.leafCount) :
      (D.toOuterMeasure {ω | p.leaf view ω = ℓ}).toReal = ((D.map (p.leaf view)) ℓ).toReal := by
    rw [show {ω | p.leaf view ω = ℓ} = (p.leaf view) ⁻¹' {ℓ} from rfl,
      ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
  rw [detAdv_eq, hpre, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply]
  refine (Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist
    (D₁.map (p.leaf view)) (D₀.map (p.leaf view)) {ℓ | p.leafOutput ℓ = true}).trans_eq ?_
  rw [Probability.PMF.dist_eq]
  simp_rw [hcell]
  ring

end PartitionDiscrepancy

/-! ### Unified corruption bound -/

section Corruption

variable {ι : Type u} {V : ι → Type v} {Z : Type w} {Ω : Type r}

/-- If every leaf fiber labelled `z` has total weight at most `K`, the inputs on which the protocol
outputs `z` have total weight at most `#{ℓ | p.leafOutput ℓ = z} * K`. -/
private theorem sum_filter_run_le_mul [Fintype Ω] [DecidableEq Z]
    {M : Type*} [Semiring M] [PartialOrder M] [IsOrderedAddMonoid M]
    (view : ∀ i, Ω → V i) (p : ViewProtocol V Z) (z : Z) (w : Ω → M) {K : M}
    (hK : ∀ ℓ : Fin p.leafCount, p.leafOutput ℓ = z →
      ∑ ω with p.leaf view ω = ℓ, w ω ≤ K) :
    ∑ ω with p.run view ω = z, w ω ≤ #{ℓ | p.leafOutput ℓ = z} * K := by
  classical
  rw [sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := univ) (g := p.leaf view)
      (fun _ _ => mem_univ _), card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
  refine sum_le_sum fun ℓ _ => ?_
  have hcongr : ∑ ω with p.leaf view ω = ℓ, (if p.run view ω = z then w ω else 0) =
      ∑ ω with p.leaf view ω = ℓ, (if p.leafOutput ℓ = z then w ω else 0) :=
    sum_congr rfl fun ω hω => by
      rw [p.run_eq_leafOutput_leaf view, (mem_filter.mp hω).2]
  rw [hcongr]
  split_ifs with hℓ
  · simpa only [Nat.cast_one, one_mul] using hK ℓ hℓ
  · simp

/-- The function `f : Ω → Z` is `(α, δ)`-*corrupted* on `z` under `ν` with respect to `view` when
on every view cylinder `C = viewCylinder view φ`, the `ν`-mass of inputs in `C` where `f ω ≠ z` is
at least `α` times the mass where `f ω = z`, up to `δ`. -/
@[expose] def Corrupted [Fintype ι] [Fintype Ω] [DecidableEq Z] (view : ∀ i : ι, Ω → V i)
    (ν : PMF Ω) (f : Ω → Z) (z : Z) (α δ : ℝ) : Prop :=
  ∀ φ : ∀ i, V i → Bool,
    α * ∑ ω with ω ∈ viewCylinder view φ, (if f ω = z then (ν ω).toReal else 0) ≤
      (∑ ω with ω ∈ viewCylinder view φ, if f ω = z then 0 else (ν ω).toReal) + δ

namespace Corrupted

variable [Fintype ι] [Fintype Ω] [DecidableEq Z] {view : ∀ i, Ω → V i}
  {ν : PMF Ω} {f : Ω → Z} {z : Z} {α δ : ℝ}

/-- With at least one player, the empty view cylinder witnesses `0 ≤ δ`. -/
theorem nonneg [Nonempty ι] (h : Corrupted view ν f z α δ) : 0 ≤ δ := by
  simpa [viewCylinder_false] using h fun _ _ => false

omit [Fintype ι] in
/-- The `ν`-mass of `{ω | f ω = z}` is at most the mass where both `p.run view` and `f` equal `z`
plus the distributional error of `p`. -/
private theorem toReal_eq_le_add_distributionalError (view : ∀ i, Ω → V i) (p : ViewProtocol V Z)
    (ν : PMF Ω) (f : Ω → Z) (z : Z) :
    (ν.toOuterMeasure {ω | f ω = z}).toReal ≤
      (∑ ω : Ω, if p.run view ω = z ∧ f ω = z then (ν ω).toReal else 0) +
        p.distributionalError view ν (fun ω b => f ω = b) := by
  classical
  simp only [distributionalError_eq, PMF.errorProb_eq_sum, PMF.toOuterMeasure_apply_toReal,
    Set.mem_ofPred_eq, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  split_ifs <;> simp_all

/-- **Unified corruption bound for deterministic protocols** (generalizing [Razborov1992]): if `f`
is `(α, δ)`-corrupted on `z` under `ν` (with `α ≥ 0` and at least one player), then every protocol
`p` erring with probability `err` under `ν` satisfies
`α (ν(f⁻¹ z) - err) ≤ err + 2 ^ depth · δ`. -/
theorem mul_sub_distributionalError_le [Nonempty ι] (h : Corrupted view ν f z α δ) (hα : 0 ≤ α)
    (p : ViewProtocol V Z) :
    α * ((ν.toOuterMeasure {ω | f ω = z}).toReal -
        p.distributionalError view ν (fun ω b => f ω = b)) ≤
      p.distributionalError view ν (fun ω b => f ω = b) + 2 ^ p.depth * δ := by
  classical
  set w : Ω → ℝ := fun ω =>
    α * (if f ω = z then (ν ω).toReal else 0) - (if f ω = z then 0 else (ν ω).toReal)
  have hsum := p.sum_filter_run_le_mul view z w (K := δ) fun ℓ _ => by
    let φ : ∀ i, V i → Bool := fun i v => decide (v ∈ p.leafSide ℓ i)
    have hfilt : univ.filter (fun ω => p.leaf view ω = ℓ) =
        univ.filter (fun ω => ω ∈ viewCylinder view φ) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_viewCylinder, φ, decide_eq_true_eq]
      exact p.leaf_eq_iff
    rw [hfilt]
    have hφ := h φ
    simp only [w, sum_sub_distrib, ← mul_sum]
    linarith
  have hleaves : (#{ℓ | p.leafOutput ℓ = z} : ℝ) * δ ≤ 2 ^ p.depth * δ := by
    gcongr
    · exact h.nonneg
    · exact_mod_cast (card_le_univ _).trans (by simpa using p.leafCount_le_two_pow_depth)
  set E := p.distributionalError view ν (fun ω b => f ω = b)
  have hE : E = ∑ ω : Ω, if f ω = p.run view ω then 0 else (ν ω).toReal := by
    simp only [E, distributionalError_eq]
    exact PMF.errorProb_eq_sum _ ν p
  have hw : ∑ ω with p.run view ω = z, w ω =
      α * (∑ ω : Ω, if p.run view ω = z ∧ f ω = z then (ν ω).toReal else 0) -
        ∑ ω : Ω, if p.run view ω = z ∧ f ω ≠ z then (ν ω).toReal else 0 := by
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    simp only [w]
    split_ifs <;> simp_all
  have h₁ := toReal_eq_le_add_distributionalError view p ν f z
  have h₂ : (∑ ω : Ω, if p.run view ω = z ∧ f ω ≠ z then (ν ω).toReal else 0) ≤ E := by
    rw [hE]
    refine sum_le_sum fun ω _ => ?_
    split_ifs <;> simp_all
  have h₃ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h₁) hα
  linarith

/-- **Unified corruption bound on distributional complexity**. -/
theorem mul_sub_le_of_distributionalComplexity_le [Nonempty ι] (h : Corrupted view ν f z α δ)
    (hα : 0 ≤ α) {ε : ℝ} {c : ℕ}
    (hc : distributionalComplexity view ε (fun ω b => f ω = b) ν ≤ c) :
    α * ((ν.toOuterMeasure {ω | f ω = z}).toReal - ε) ≤ ε + 2 ^ c * δ := by
  obtain ⟨p, hp, hd⟩ := distributionalComplexity_le_iff.mp hc
  have hpow : (2 : ℝ) ^ p.depth * δ ≤ 2 ^ c * δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hd) h.nonneg
  have := h.mul_sub_distributionalError_le hα p
  have := mul_le_mul_of_nonneg_left (sub_le_sub_left hp
    (ν.toOuterMeasure {ω | f ω = z}).toReal) hα
  linarith

/-- **Unified corruption bound on public-coin complexity**. -/
theorem mul_sub_le_of_ecomplexityFun_le [Nonempty ι] (h : Corrupted view ν f z α δ) (hα : 0 ≤ α)
    {ε : ℝ} {c : ℕ} (hc : PublicCoin.ecomplexityFun view ε f ≤ c) :
    α * ((ν.toOuterMeasure {ω | f ω = z}).toReal - ε) ≤ ε + 2 ^ c * δ :=
  h.mul_sub_le_of_distributionalComplexity_le hα
    ((PublicCoin.distributionalComplexity_le_ecomplexity fun _ _ => trivial).trans hc)

end Corrupted

end Corruption

end Cslib.Communication.ViewProtocol
