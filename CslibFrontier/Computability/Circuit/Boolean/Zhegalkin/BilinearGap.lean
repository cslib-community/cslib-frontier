/-
Copyright (c) 2027 Yuki Obuchi, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Bilinear
import Mathlib.Tactic.LinearCombination

/-!
# Bilinear maps in fewer AND gates than rank

Obuchi ([Obuchi2026Bilinear]) computes every bilinear map `𝔽₂ⁿ × 𝔽₂ⁿ → 𝔽₂ⁿ`, `n = 4 ^ N`,
with `2 * 12 ^ N = 2 n ^ (log₄ 12)` AND gates, about `n ^ 1.7925`. Almost every such map has
bilinear rank at least `n² / 3`, and a quadratic circuit needs at least half the rank. So for
almost every map, AND gates of depth two beat both the rank and every quadratic circuit by a
polynomial factor.

The circuit is a *two-layer frame*. Its first layer computes products `ξⱼ(x) ηⱼ(y)` of linear
forms. Its second layer computes `λᵢ(x) * ∑ⱼ Q i j ξⱼ(x) ηⱼ(y)` for a 0/1 *wiring* `Q`, and
output `a` adds the second-layer gates `i` with `c i a = 1`. Because `xₖ xₖ = xₖ` for bits, the
frame computes the bilinear map `φ` exactly when the tensor
`Ω[k, l, s, a] = ∑ᵢⱼ Q i j λᵢ[k] cᵢ[a] ξⱼ[l] ηⱼ[s]` is symmetric in `k, l` with diagonal `φ`
(Lemma 1). Two frames of shape `(2, 2, 2)`, with `3 + 4` and `4 + 3` gates, are universal
(Lemmas 2 and 3). Tensor products of universal frames are universal (Lemma 4), so the `N`-th
power of their product is universal with `12 ^ N + 12 ^ N` AND gates.

The upper bound holds for every map. The lower bounds hold for all but a `2 ^ (-n)` fraction of the
`2 ^ (n ^ 3)` maps and give no explicit map.

Adapted from the MIT-licensed Lean 4 formalization accompanying [Obuchi2026Bilinear]
(`github.com/ObuchiYuki/bilinear-mc-gap`, commit `e0ae1a34`, modules `BilinearMcGap.Frame`,
`BilinearMcGap.Base`, `BilinearMcGap.Circuit` and `BilinearMcGap.Lower`), with values in `Bool`
instead of `ZMod 2`.

## Main results

* `Cslib.Circuits.Boolean.Zhegalkin.exists_xorAndCircuit_size_eq_bilinearMap`: every bilinear map
  on `𝔽₂^(4 ^ N)` is computed by an XOR–AND circuit with exactly `2 * 12 ^ N` AND gates
  (Theorem 1).
* `Cslib.Circuits.Boolean.Zhegalkin.card_three_mul_bilinearRank_lt_mul_two_pow_le`: at most a
  `2 ^ (-n)` fraction of the maps `𝔽₂ⁿ × 𝔽₂ⁿ → 𝔽₂ⁿ` have rank below `n² / 3` (Lemma 6).
* `Cslib.Circuits.Boolean.Zhegalkin.card_not_multiplicativeComplexity_lt_bilinearRank`,
  `Cslib.Circuits.Boolean.Zhegalkin.card_not_multiplicativeComplexity_lt_quadratic`: for
  `N ≥ 7`, all but a `2 ^ (-n)` fraction of the maps satisfy `3 MC(φ) < n² ≤ 3 R(φ)`, and for
  `N ≥ 9`, `6 MC(φ) < n² ≤ 6 qMC(φ)` (Theorem 2).

## References

* [Y. Obuchi, *Bilinear Maps in Fewer AND Gates than Rank*, PROOF.md Theorems 1 and 2,
  Lemmas 1–6][Obuchi2026Bilinear]
-/

public section

namespace Cslib.Circuits.Boolean.Zhegalkin

open Finset

private theorem bmul_self (z : Bool) : z * z = z := by revert z; decide

private theorem badd_self (z : Bool) : z + z = 0 := by revert z; decide

/-! ### Two-layer frames and the criterion `Ω` (Lemma 1) -/

/-- A two-layer frame of shape `(X, Y, D)` with gates `G` and products `P`: product `j` is
`ξⱼ(x) ηⱼ(y)`, and gate `i` multiplies `λᵢ(x)` by a wired sum of products and feeds the outputs
`a` with `c i a = 1`. -/
private structure Frame (X Y D G P : Type) where
  lam : G → X → Bool
  c : G → D → Bool
  xi : P → X → Bool
  eta : P → Y → Bool

variable {X Y D G P : Type} [Fintype G] [Fintype P]

private def lin {Z : Type} [Fintype Z] (ℓ : Z → Bool) (z : Z → Bool) : Bool := ∑ k, ℓ k * z k

/-- Output `a` of the frame with wiring `Q`. -/
private def Frame.eval [Fintype X] [Fintype Y] (Fr : Frame X Y D G P) (Q : G → P → Bool)
    (x : X → Bool) (y : Y → Bool) (a : D) : Bool :=
  ∑ i, Fr.c i a * (lin (Fr.lam i) x * ∑ j, Q i j * (lin (Fr.xi j) x * lin (Fr.eta j) y))

/-- The four-index tensor `Ω`. -/
private def Frame.omega (Fr : Frame X Y D G P) (Q : G → P → Bool) (k l : X) (s : Y) (a : D) :
    Bool :=
  ∑ i, ∑ j, Q i j * (Fr.lam i k * Fr.c i a * Fr.xi j l * Fr.eta j s)

/-- The wiring `Q` satisfies the criterion for `φ`. -/
private def Frame.Good (Fr : Frame X Y D G P) (Q : G → P → Bool) (φ : X → Y → D → Bool) : Prop :=
  (∀ k l s a, Fr.omega Q k l s a = Fr.omega Q l k s a) ∧ ∀ k s a, Fr.omega Q k k s a = φ k s a

/-- Every bilinear map of the frame's shape has a good wiring. -/
private def Frame.Universal (Fr : Frame X Y D G P) : Prop := ∀ φ, ∃ Q, Fr.Good Q φ

private theorem Frame.eval_eq [Fintype X] [Fintype Y] (Fr : Frame X Y D G P)
    (Q : G → P → Bool) (x : X → Bool) (y : Y → Bool) (a : D) :
    Fr.eval Q x y a = ∑ k, ∑ l, ∑ s, Fr.omega Q k l s a * (x k * x l * y s) := by
  simp only [Frame.eval, Frame.omega, lin, Finset.mul_sum, Finset.sum_mul]
  let e : (X × X × Y × G × P) ≃ (G × P × Y × X × X) :=
    { toFun := fun t => (t.2.2.2.1, t.2.2.2.2, t.2.2.1, t.2.1, t.1)
      invFun := fun t => (t.2.2.2.2, t.2.2.2.1, t.2.2.1, t.1, t.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.sum_equiv e
    (fun t : X × X × Y × G × P => Q t.2.2.2.1 t.2.2.2.2 * (Fr.lam t.2.2.2.1 t.1 *
        Fr.c t.2.2.2.1 a * Fr.xi t.2.2.2.2 t.2.1 * Fr.eta t.2.2.2.2 t.2.2.1) *
        (x t.1 * x t.2.1 * y t.2.2.1))
    (fun t : G × P × Y × X × X => Fr.c t.1 a * (Fr.lam t.1 t.2.2.2.2 * x t.2.2.2.2 *
        (Q t.1 t.2.1 * (Fr.xi t.2.1 t.2.2.2.1 * x t.2.2.2.1 * (Fr.eta t.2.1 t.2.2.1 *
          y t.2.2.1)))))
    (fun t => by simp only [e, Equiv.coe_fn_mk]; ring)
  simp only [Fintype.sum_prod_type] at h
  exact h.symm

/-- **Lemma 1 (sufficiency).** A good wiring computes `φ`: off-diagonal terms cancel in pairs
and `xₖ xₖ = xₖ` on the diagonal. -/
private theorem Frame.eval_of_good [Fintype X] [Fintype Y] (Fr : Frame X Y D G P)
    (Q : G → P → Bool) (φ : X → Y → D → Bool) (hQ : Fr.Good Q φ) (x : X → Bool) (y : Y → Bool)
    (a : D) : Fr.eval Q x y a = ∑ k, ∑ s, φ k s a * x k * y s := by
  classical
  rw [Fr.eval_eq]
  set g : X → X → Bool := fun k l => ∑ s, Fr.omega Q k l s a * (x k * x l * y s) with hg
  have split : ∀ k l, g k l = (if k = l then g k l else 0) + (if k = l then 0 else g k l) := by
    intro k l; split_ifs <;> simp
  have hoff : ∑ p : X × X, (if p.1 = p.2 then 0 else g p.1 p.2) = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
      (fun p _ => Prod.swap_swap p)
    · intro p _
      by_cases h : p.1 = p.2
      · simp [h]
      · have h' : ¬ p.2 = p.1 := fun e => h e.symm
        simp only [Prod.fst_swap, Prod.snd_swap, h, h', ite_false]
        have : g p.2 p.1 = g p.1 p.2 := by
          simp only [hg]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hQ.1 p.2 p.1 s a]; ring
        rw [this, badd_self]
    · intro p _ hne heq
      apply hne
      have : p.1 = p.2 := by
        have := congrArg Prod.fst heq; simpa using this.symm
      simp [this]
  calc ∑ k, ∑ l, ∑ s, Fr.omega Q k l s a * (x k * x l * y s) = ∑ k, ∑ l, g k l := rfl
    _ = ∑ k, ∑ l, (if k = l then g k l else 0) +
          ∑ p : X × X, (if p.1 = p.2 then 0 else g p.1 p.2) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => split k l
    _ = ∑ k, g k k := by rw [hoff, add_zero]; simp
    _ = ∑ k, ∑ s, φ k s a * x k * y s := by
        simp only [hg]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hQ.2 k s a, bmul_self]; ring

/-- The basis tensor `e_k ⊗ e_s ⊗ e_a`. -/
private def basisT [DecidableEq X] [DecidableEq Y] [DecidableEq D] (b : X × Y × D) :
    X → Y → D → Bool :=
  fun k s a => if (k, s, a) = b then 1 else 0

private theorem Frame.omega_lin (Fr : Frame X Y D G P) {B : Type} [Fintype B] (w : B → Bool)
    (Qb : B → G → P → Bool) (k l : X) (s : Y) (a : D) :
    Fr.omega (fun i j => ∑ b, w b * Qb b i j) k l s a = ∑ b, w b * Fr.omega (Qb b) k l s a := by
  simp only [Frame.omega, Finset.sum_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `Ω` is linear in the wiring, so good wirings for the basis tensors give universality. -/
private theorem Frame.universal_of_basis [Finite X] [Finite Y] [Finite D] [DecidableEq X]
    [DecidableEq Y] [DecidableEq D] (Fr : Frame X Y D G P)
    (h : ∀ b : X × Y × D, ∃ Q, Fr.Good Q (basisT b)) : Fr.Universal := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite D
  intro φ
  choose Qb hQb using h
  refine ⟨fun i j => ∑ b : X × Y × D, φ b.1 b.2.1 b.2.2 * Qb b i j, ?_, ?_⟩
  · intro k l s a
    rw [Fr.omega_lin, Fr.omega_lin]
    exact Finset.sum_congr rfl fun b _ => by rw [(hQb b).1]
  · intro k s a
    rw [Fr.omega_lin]
    simp only [(hQb _).2, basisT, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp

/-! ### Tensor products of frames (Lemma 4) -/

/-- The tensor product of two frames. -/
private def Frame.prod {X₁ Y₁ D₁ G₁ P₁ X₂ Y₂ D₂ G₂ P₂ : Type} (F₁ : Frame X₁ Y₁ D₁ G₁ P₁)
    (F₂ : Frame X₂ Y₂ D₂ G₂ P₂) :
    Frame (X₁ × X₂) (Y₁ × Y₂) (D₁ × D₂) (G₁ × G₂) (P₁ × P₂) where
  lam i k := F₁.lam i.1 k.1 * F₂.lam i.2 k.2
  c i a := F₁.c i.1 a.1 * F₂.c i.2 a.2
  xi j k := F₁.xi j.1 k.1 * F₂.xi j.2 k.2
  eta j s := F₁.eta j.1 s.1 * F₂.eta j.2 s.2

section Prod

variable {X₁ Y₁ D₁ G₁ P₁ X₂ Y₂ D₂ G₂ P₂ : Type} [Fintype G₁] [Fintype P₁] [Fintype G₂]
  [Fintype P₂]

private theorem Frame.omega_prod (F₁ : Frame X₁ Y₁ D₁ G₁ P₁) (F₂ : Frame X₂ Y₂ D₂ G₂ P₂)
    (Q₁ : G₁ → P₁ → Bool) (Q₂ : G₂ → P₂ → Bool) (k l : X₁ × X₂) (s : Y₁ × Y₂) (a : D₁ × D₂) :
    (F₁.prod F₂).omega (fun i j => Q₁ i.1 j.1 * Q₂ i.2 j.2) k l s a =
      F₁.omega Q₁ k.1 l.1 s.1 a.1 * F₂.omega Q₂ k.2 l.2 s.2 a.2 := by
  simp only [Frame.omega, Frame.prod, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  let e : (G₁ × G₂ × P₁ × P₂) ≃ (G₂ × P₂ × G₁ × P₁) :=
    { toFun := fun t => (t.2.1, t.2.2.2, t.1, t.2.2.1)
      invFun := fun t => (t.2.2.1, t.1, t.2.2.2, t.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.sum_equiv e
    (fun t : G₁ × G₂ × P₁ × P₂ => Q₁ t.1 t.2.2.1 * Q₂ t.2.1 t.2.2.2 *
      (F₁.lam t.1 k.1 * F₂.lam t.2.1 k.2 * (F₁.c t.1 a.1 * F₂.c t.2.1 a.2) *
        (F₁.xi t.2.2.1 l.1 * F₂.xi t.2.2.2 l.2) * (F₁.eta t.2.2.1 s.1 * F₂.eta t.2.2.2 s.2)))
    (fun t : G₂ × P₂ × G₁ × P₁ => Q₁ t.2.2.1 t.2.2.2 *
      (F₁.lam t.2.2.1 k.1 * F₁.c t.2.2.1 a.1 * F₁.xi t.2.2.2 l.1 * F₁.eta t.2.2.2 s.1) *
        (Q₂ t.1 t.2.1 * (F₂.lam t.1 k.2 * F₂.c t.1 a.2 * F₂.xi t.2.1 l.2 * F₂.eta t.2.1 s.2)))
    (fun t => by simp only [e, Equiv.coe_fn_mk]; ring)
  simp only [Fintype.sum_prod_type] at h
  exact h

/-- **Lemma 4.** The tensor product of universal frames is universal. -/
private theorem Frame.prod_universal [Finite X₁] [Finite Y₁] [Finite D₁] [Finite X₂]
    [Finite Y₂] [Finite D₂] (F₁ : Frame X₁ Y₁ D₁ G₁ P₁) (F₂ : Frame X₂ Y₂ D₂ G₂ P₂)
    (h₁ : F₁.Universal) (h₂ : F₂.Universal) : (F₁.prod F₂).Universal := by
  classical
  refine Frame.universal_of_basis _ fun b => ?_
  obtain ⟨Q₁, hQ₁⟩ := h₁ (basisT (b.1.1, b.2.1.1, b.2.2.1))
  obtain ⟨Q₂, hQ₂⟩ := h₂ (basisT (b.1.2, b.2.1.2, b.2.2.2))
  refine ⟨fun i j => Q₁ i.1 j.1 * Q₂ i.2 j.2, ?_, ?_⟩
  · intro k l s a
    rw [Frame.omega_prod, Frame.omega_prod, hQ₁.1, hQ₂.1]
  · intro k s a
    rw [Frame.omega_prod, hQ₁.2, hQ₂.2]
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩⟩ := b
    simp only [basisT, Prod.mk.injEq]
    split_ifs <;> simp_all [Prod.ext_iff]

end Prod

section Reindex

variable {X' Y' D' : Type}

/-- Rename the coordinates of a frame. -/
private def Frame.reindex (Fr : Frame X Y D G P) (eX : X' ≃ X) (eY : Y' ≃ Y) (eD : D' ≃ D) :
    Frame X' Y' D' G P where
  lam i k := Fr.lam i (eX k)
  c i a := Fr.c i (eD a)
  xi j k := Fr.xi j (eX k)
  eta j s := Fr.eta j (eY s)

private theorem Frame.reindex_universal (Fr : Frame X Y D G P) (eX : X' ≃ X) (eY : Y' ≃ Y)
    (eD : D' ≃ D) (h : Fr.Universal) : (Fr.reindex eX eY eD).Universal := by
  intro φ
  obtain ⟨Q, hQ⟩ := h (fun k s a => φ (eX.symm k) (eY.symm s) (eD.symm a))
  refine ⟨Q, fun k l s a => hQ.1 (eX k) (eX l) (eY s) (eD a), fun k s a => ?_⟩
  have := hQ.2 (eX k) (eY s) (eD a)
  simp only [Equiv.symm_apply_apply] at this
  exact this

end Reindex

/-! ### The two base frames (Lemmas 2 and 3) and their tensor powers -/

/-- Type A: gates `(x₁; {1})`, `(x₂; {2})`, `(x₁ + x₂; {1, 2})`, and the four products `xₖ yₛ`
(index `2k + s`). -/
private def typeA : Frame (Fin 2) (Fin 2) (Fin 2) (Fin 3) (Fin 4) where
  lam := ![![1, 0], ![0, 1], ![1, 1]]
  c := ![![1, 0], ![0, 1], ![1, 1]]
  xi := ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
  eta := ![![1, 0], ![0, 1], ![1, 0], ![0, 1]]

/-- Type B: the Karatsuba products `x₁y₁`, `x₂y₂`, `(x₁ + x₂)(y₁ + y₂)`, and the four gates
`(xᵤ; {a})` (index `2a + u`). -/
private def typeB : Frame (Fin 2) (Fin 2) (Fin 2) (Fin 4) (Fin 3) where
  lam := ![![1, 0], ![0, 1], ![1, 0], ![0, 1]]
  c := ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
  xi := ![![1, 0], ![0, 1], ![1, 1]]
  eta := ![![1, 0], ![0, 1], ![1, 1]]

/-- Wirings of type A for the eight basis tensors (basis index `4k + 2s + a`). -/
private def tA : Fin 8 → Fin 3 → Fin 4 → Bool :=
  ![![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![1, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 1, 0, 1], ![0, 1, 0, 0], ![0, 1, 0, 0]],
    ![![0, 0, 1, 0], ![1, 0, 1, 0], ![0, 0, 1, 0]],
    ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 0, 1]],
    ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]]

/-- Wirings of type B for the eight basis tensors (basis index `4k + 2s + a`). -/
private def tB : Fin 8 → Fin 4 → Fin 3 → Bool :=
  ![![![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 0, 0]],
    ![![1, 1, 1], ![1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![1, 1, 1], ![1, 0, 0]],
    ![![0, 1, 0], ![1, 1, 1], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![1, 1, 1]],
    ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]]

private def bidx (b : Fin 2 × Fin 2 × Fin 2) : Fin 8 :=
  ⟨b.1.val * 4 + b.2.1.val * 2 + b.2.2.val, by omega⟩

private theorem typeA_good : ∀ b, typeA.Good (tA (bidx b)) (basisT b) := by
  unfold Frame.Good Frame.omega basisT; decide

private theorem typeB_good : ∀ b, typeB.Good (tB (bidx b)) (basisT b) := by
  unfold Frame.Good Frame.omega basisT; decide

/-- **Lemma 2.** Type A is universal. -/
private theorem typeA_universal : typeA.Universal :=
  typeA.universal_of_basis fun b => ⟨_, typeA_good b⟩

/-- **Lemma 3.** Type B is universal. -/
private theorem typeB_universal : typeB.Universal :=
  typeB.universal_of_basis fun b => ⟨_, typeB_good b⟩

/-- The universal base frame of shape `(4, 4, 4)` with `12` gates and `12` products. -/
private def baseFrame : Frame (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 3 × Fin 4)
    (Fin 4 × Fin 3) :=
  typeA.prod typeB

private theorem baseFrame_universal : baseFrame.Universal :=
  Frame.prod_universal _ _ typeA_universal typeB_universal

/-- Coordinates, gates and products of the `N`-th power: `4 ^ N`, `12 ^ N` and `12 ^ N` of
them. -/
private def Idx : ℕ → Type
  | 0 => Unit
  | N + 1 => Idx N × (Fin 2 × Fin 2)

private def GT : ℕ → Type
  | 0 => Unit
  | N + 1 => GT N × (Fin 3 × Fin 4)

private def PT : ℕ → Type
  | 0 => Unit
  | N + 1 => PT N × (Fin 4 × Fin 3)

private instance instFintypeIdx : ∀ N, Fintype (Idx N)
  | 0 => inferInstanceAs (Fintype Unit)
  | N + 1 => @instFintypeProd _ _ (instFintypeIdx N) (inferInstanceAs (Fintype (Fin 2 × Fin 2)))

private instance instDecEqIdx : ∀ N, DecidableEq (Idx N)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | N + 1 => @instDecidableEqProd _ _ (instDecEqIdx N)
    (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))

private instance instFintypeGT : ∀ N, Fintype (GT N)
  | 0 => inferInstanceAs (Fintype Unit)
  | N + 1 => @instFintypeProd _ _ (instFintypeGT N) (inferInstanceAs (Fintype (Fin 3 × Fin 4)))

private instance instFintypePT : ∀ N, Fintype (PT N)
  | 0 => inferInstanceAs (Fintype Unit)
  | N + 1 => @instFintypeProd _ _ (instFintypePT N) (inferInstanceAs (Fintype (Fin 4 × Fin 3)))

private theorem card_Idx : ∀ N, Fintype.card (Idx N) = 4 ^ N
  | 0 => rfl
  | N + 1 => by
    change Fintype.card (Idx N × (Fin 2 × Fin 2)) = _
    rw [Fintype.card_prod, card_Idx N, Fintype.card_prod, Fintype.card_fin, pow_succ]

private theorem card_GT : ∀ N, Fintype.card (GT N) = 12 ^ N
  | 0 => rfl
  | N + 1 => by
    change Fintype.card (GT N × (Fin 3 × Fin 4)) = _
    rw [Fintype.card_prod, card_GT N, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      pow_succ]

private theorem card_PT : ∀ N, Fintype.card (PT N) = 12 ^ N
  | 0 => rfl
  | N + 1 => by
    change Fintype.card (PT N × (Fin 4 × Fin 3)) = _
    rw [Fintype.card_prod, card_PT N, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      pow_succ]

/-- Shape `(1, 1, 1)`: `x (x y) = x y`. -/
private def unitFrame : Frame Unit Unit Unit Unit Unit :=
  ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1⟩

private theorem unitFrame_universal : unitFrame.Universal := by
  intro φ
  refine ⟨fun _ _ => φ () () (), fun k l s a => ?_, fun k s a => ?_⟩
  · cases k; cases l; rfl
  · cases k; cases s; cases a; simp [Frame.omega, unitFrame]

/-- The `N`-th tensor power of the base frame. -/
private def powFrame : (N : ℕ) → Frame (Idx N) (Idx N) (Idx N) (GT N) (PT N)
  | 0 => unitFrame
  | N + 1 => (powFrame N).prod baseFrame

private theorem powFrame_universal : ∀ N, (powFrame N).Universal
  | 0 => unitFrame_universal
  | N + 1 => Frame.prod_universal _ _ (powFrame_universal N) baseFrame_universal

/-! ### The circuit of a frame -/

section Circuit

variable {a b m : ℕ}

/-- The XOR–AND circuit of a frame with wiring `Q`: AND gates `0, …, card P - 1` are the
products, and AND gates `card P + i` are the second-layer gates. -/
private noncomputable def Frame.toXorAndCircuit (Fr : Frame (Fin a) (Fin b) (Fin m) G P)
    (Q : G → P → Bool) : XorAndCircuit (a + b) m where
  size := Fintype.card P + Fintype.card G
  left r := if h : r.val < Fintype.card P then
      ⟨0, Fin.append (Fr.xi ((Fintype.equivFin P).symm ⟨r, h⟩)) 0, 0⟩
    else ⟨0, Fin.append (Fr.lam ((Fintype.equivFin G).symm ⟨r - Fintype.card P, by omega⟩)) 0, 0⟩
  right r := if h : r.val < Fintype.card P then
      ⟨0, Fin.append 0 (Fr.eta ((Fintype.equivFin P).symm ⟨r, h⟩)), 0⟩
    else ⟨0, 0, fun j => if hj : j.val < Fintype.card P then
      Q ((Fintype.equivFin G).symm ⟨r - Fintype.card P, by omega⟩)
        ((Fintype.equivFin P).symm ⟨j, hj⟩) else 0⟩
  output o := ⟨0, 0, fun r => if h : Fintype.card P ≤ r.val then
      Fr.c ((Fintype.equivFin G).symm ⟨r - Fintype.card P, by omega⟩) o else 0⟩

private theorem sum_append_left (ℓ : Fin a → Bool) (x : Fin a → Bool) (y : Fin b → Bool) :
    ∑ i, Fin.append ℓ (0 : Fin b → Bool) i * Fin.append x y i = lin ℓ x := by
  simp [Fin.sum_univ_add, lin]

private theorem sum_append_right (ℓ : Fin b → Bool) (x : Fin a → Bool) (y : Fin b → Bool) :
    ∑ i, Fin.append (0 : Fin a → Bool) ℓ i * Fin.append x y i = lin ℓ y := by
  simp [Fin.sum_univ_add, lin]

private theorem Frame.gateValues_product (Fr : Frame (Fin a) (Fin b) (Fin m) G P)
    (Q : G → P → Bool) (x : Fin a → Bool) (y : Fin b → Bool) (j : Fin (Fintype.card P)) :
    (Fr.toXorAndCircuit Q).gateValues (Fin.append x y) (Fin.castAdd (Fintype.card G) j) =
      lin (Fr.xi ((Fintype.equivFin P).symm j)) x *
        lin (Fr.eta ((Fintype.equivFin P).symm j)) y := by
  refine ((Fr.toXorAndCircuit Q).gateValues_apply _ (Fin.castAdd (Fintype.card G) j)).trans ?_
  have hj : (Fin.castAdd (Fintype.card G) j).val < Fintype.card P := j.isLt
  simp only [Frame.toXorAndCircuit, hj, dite_true, AffineForm.eval, sum_append_left,
    sum_append_right, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, zero_add]
  rfl

private theorem Frame.gateValues_second (Fr : Frame (Fin a) (Fin b) (Fin m) G P)
    (Q : G → P → Bool) (x : Fin a → Bool) (y : Fin b → Bool) (i : Fin (Fintype.card G)) :
    (Fr.toXorAndCircuit Q).gateValues (Fin.append x y) (Fin.natAdd (Fintype.card P) i) =
      lin (Fr.lam ((Fintype.equivFin G).symm i)) x *
        ∑ j, Q ((Fintype.equivFin G).symm i) j * (lin (Fr.xi j) x * lin (Fr.eta j) y) := by
  refine ((Fr.toXorAndCircuit Q).gateValues_apply _ (Fin.natAdd (Fintype.card P) i)).trans ?_
  have hi : ¬ (Fin.natAdd (Fintype.card P) i).val < Fintype.card P := by simp
  have hsub : (⟨(Fin.natAdd (Fintype.card P) i).val - Fintype.card P, by simp⟩ :
      Fin (Fintype.card G)) = i := Fin.ext (by simp)
  have hl : (Fr.toXorAndCircuit Q).left (Fin.natAdd (Fintype.card P) i) =
      ⟨0, Fin.append (Fr.lam ((Fintype.equivFin G).symm i)) 0, 0⟩ := by
    simp only [Frame.toXorAndCircuit, hi, dite_false, hsub]
  have hr : (Fr.toXorAndCircuit Q).right (Fin.natAdd (Fintype.card P) i) =
      ⟨0, 0, fun j => if hj : j.val < Fintype.card P then
        Q ((Fintype.equivFin G).symm i) ((Fintype.equivFin P).symm ⟨j, hj⟩) else 0⟩ := by
    simp only [Frame.toXorAndCircuit, hi, dite_false, hsub]
  rw [hl, hr]
  simp only [AffineForm.eval, sum_append_left, Pi.zero_apply, zero_mul, sum_const_zero, add_zero,
    zero_add]
  congr 1
  change ∑ j : Fin (Fintype.card P + i.val), _ = _
  rw [Fin.sum_univ_add]
  have hlt : ∀ j : Fin i.val, ¬ (Fin.natAdd (Fintype.card P) j).val < Fintype.card P := by simp
  simp only [Fin.val_castAdd, Fin.is_lt, dite_true, hlt, dite_false, zero_mul, sum_const_zero,
    add_zero]
  refine (Equiv.sum_comp (Fintype.equivFin P).symm
    (fun j => Q ((Fintype.equivFin G).symm i) j * (lin (Fr.xi j) x * lin (Fr.eta j) y))).symm.trans
    ?_ |>.symm
  refine sum_congr rfl fun j _ => ?_
  congr 1
  exact ((congrArg ((Fr.toXorAndCircuit Q).gateValues (Fin.append x y)) (Fin.ext rfl)).trans
    (Fr.gateValues_product Q x y j)).symm

/-- The circuit of a frame evaluates the frame. -/
private theorem Frame.eval_toXorAndCircuit (Fr : Frame (Fin a) (Fin b) (Fin m) G P)
    (Q : G → P → Bool) (x : Fin a → Bool) (y : Fin b → Bool) (o : Fin m) :
    (Fr.toXorAndCircuit Q).eval (Fin.append x y) o = Fr.eval Q x y o := by
  change (⟨0, 0, fun r => if h : Fintype.card P ≤ r.val then
      Fr.c ((Fintype.equivFin G).symm ⟨r - Fintype.card P, by omega⟩) o else 0⟩ :
      AffineForm (a + b) (Fintype.card P + Fintype.card G)).eval (Fin.append x y)
      ((Fr.toXorAndCircuit Q).gateValues (Fin.append x y)) = _
  simp only [AffineForm.eval, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, zero_add]
  rw [Fin.sum_univ_add]
  have hlt : ∀ j : Fin (Fintype.card P), ¬ Fintype.card P ≤ (Fin.castAdd (Fintype.card G) j).val :=
    fun j => by simp
  have hle : ∀ i : Fin (Fintype.card G), Fintype.card P ≤ (Fin.natAdd (Fintype.card P) i).val :=
    fun i => by simp
  have hsub (i : Fin (Fintype.card G)) : (⟨(Fin.natAdd (Fintype.card P) i).val - Fintype.card P,
      by simp⟩ : Fin (Fintype.card G)) = i := Fin.ext (by simp)
  simp only [hlt, hle, dite_false, dite_true, zero_mul, sum_const_zero, zero_add, hsub,
    Fr.gateValues_second]
  exact Equiv.sum_comp (Fintype.equivFin G).symm
    (fun i => Fr.c i o * (lin (Fr.lam i) x * ∑ j, Q i j * (lin (Fr.xi j) x * lin (Fr.eta j) y)))

end Circuit

/-! ### Theorem 1 -/

/-- **Theorem 1** ([Obuchi2026Bilinear]). Every bilinear map `𝔽₂ⁿ × 𝔽₂ⁿ → 𝔽₂ⁿ` with
`n = 4 ^ N` is computed by an XOR–AND circuit with exactly `12 ^ N + 12 ^ N = 2 n ^ (log₄ 12)`
AND gates, the circuit of the `N`-th power of the base frame with a suitable wiring. -/
theorem exists_xorAndCircuit_size_eq_bilinearMap (N : ℕ)
    (φ : Fin (4 ^ N) → Fin (4 ^ N) → Fin (4 ^ N) → Bool) :
    ∃ C : XorAndCircuit (4 ^ N + 4 ^ N) (4 ^ N), C.size = 2 * 12 ^ N ∧
      C.eval = bilinearMap φ := by
  let e : Fin (4 ^ N) ≃ Idx N := (Fintype.equivFinOfCardEq (card_Idx N)).symm
  obtain ⟨Q, hQ⟩ := Frame.reindex_universal (powFrame N) e e e (powFrame_universal N) φ
  refine ⟨((powFrame N).reindex e e e).toXorAndCircuit Q, ?_, funext fun z => funext fun o => ?_⟩
  · change Fintype.card (PT N) + Fintype.card (GT N) = _
    rw [card_PT, card_GT]; ring
  · rw [← Fin.append_castAdd_natAdd (f := z), Frame.eval_toXorAndCircuit,
      Frame.eval_of_good _ _ _ hQ]
    simp only [bilinearMap, Fin.append_left, Fin.append_right]

/-- Every bilinear map `𝔽₂ⁿ × 𝔽₂ⁿ → 𝔽₂ⁿ`, `n = 4 ^ N`, has multiplicative complexity at most
`2 * 12 ^ N`. -/
theorem multiplicativeComplexity_bilinearMap_le (N : ℕ)
    (φ : Fin (4 ^ N) → Fin (4 ^ N) → Fin (4 ^ N) → Bool) :
    multiplicativeComplexity (bilinearMap φ) ≤ 2 * 12 ^ N := by
  obtain ⟨C, hsize, heval⟩ := exists_xorAndCircuit_size_eq_bilinearMap N φ
  exact hsize ▸ heval ▸ C.multiplicativeComplexity_eval_le

/-! ### Lemma 6 and Theorem 2 -/

/-- **Lemma 6** ([Obuchi2026Bilinear]). At most a `2 ^ (-n)` fraction of the `2 ^ (n ^ 3)`
bilinear maps `𝔽₂ⁿ × 𝔽₂ⁿ → 𝔽₂ⁿ` have bilinear rank below `n² / 3`. -/
theorem card_three_mul_bilinearRank_lt_mul_two_pow_le (n : ℕ) :
    (univ.filter fun φ : Fin n → Fin n → Fin n → Bool => 3 * bilinearRank φ < n ^ 2).card *
      2 ^ n ≤ 2 ^ (n ^ 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun φ hφ => ?_))
    (card_bilinearRank_le_mul_two_pow_le n ((n ^ 2 - 1) / 3)
      (by have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn; omega))
  simp only [mem_filter, mem_univ, true_and] at hφ ⊢
  omega

private theorem six_mul_twelve_pow_lt (N : ℕ) (hN : 7 ≤ N) : 6 * 12 ^ N < 16 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    have : 6 * (12 ^ n * 12) = 12 * (6 * 12 ^ n) := by ring
    rw [this]
    calc 12 * (6 * 12 ^ n) < 12 * 16 ^ n := by omega
      _ ≤ 16 ^ n * 16 := by omega

private theorem twelve_mul_twelve_pow_lt (N : ℕ) (hN : 9 ≤ N) : 12 * 12 ^ N < 16 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    have : 12 * (12 ^ n * 12) = 12 * (12 * 12 ^ n) := by ring
    rw [this]
    calc 12 * (12 * 12 ^ n) < 12 * 16 ^ n := by omega
      _ ≤ 16 ^ n * 16 := by omega

private theorem four_pow_sq (N : ℕ) : (4 ^ N) ^ 2 = 16 ^ N := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **Theorem 2, part 1** ([Obuchi2026Bilinear]). Let `n = 4 ^ N` with `N ≥ 7`. For all but a
`2 ^ (-n)` fraction of the bilinear maps `φ : 𝔽₂ⁿ × 𝔽₂ⁿ → 𝔽₂ⁿ`,
`MC(φ) ≤ 2 * 12 ^ N < n² / 3 ≤ R(φ)`: fewer AND gates than the bilinear rank. -/
theorem card_not_multiplicativeComplexity_lt_bilinearRank (N : ℕ) (hN : 7 ≤ N) :
    (univ.filter fun φ : Fin (4 ^ N) → Fin (4 ^ N) → Fin (4 ^ N) → Bool =>
        ¬ (3 * multiplicativeComplexity (bilinearMap φ) < (4 ^ N) ^ 2 ∧
          (4 ^ N) ^ 2 ≤ 3 * bilinearRank φ)).card * 2 ^ (4 ^ N) ≤ 2 ^ ((4 ^ N) ^ 3) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun φ hφ => ?_))
    (card_three_mul_bilinearRank_lt_mul_two_pow_le (4 ^ N))
  simp only [mem_filter, mem_univ, true_and, not_and, not_le] at hφ ⊢
  refine hφ ?_
  have := multiplicativeComplexity_bilinearMap_le N φ
  have := six_mul_twelve_pow_lt N hN
  rw [four_pow_sq]
  omega

/-- **Theorem 2, part 2** ([Obuchi2026Bilinear]). Let `n = 4 ^ N` with `N ≥ 9`. For all but a
`2 ^ (-n)` fraction of the bilinear maps `φ : 𝔽₂ⁿ × 𝔽₂ⁿ → 𝔽₂ⁿ`,
`MC(φ) ≤ 2 * 12 ^ N < n² / 6 ≤ qMC(φ)`: AND gates of depth two beat every quadratic circuit. -/
theorem card_not_multiplicativeComplexity_lt_quadratic (N : ℕ) (hN : 9 ≤ N) :
    (univ.filter fun φ : Fin (4 ^ N) → Fin (4 ^ N) → Fin (4 ^ N) → Bool =>
        ¬ (6 * multiplicativeComplexity (bilinearMap φ) < (4 ^ N) ^ 2 ∧
          (((4 ^ N) ^ 2 : ℕ) : ℕ∞) ≤ 6 * quadraticMultiplicativeComplexity (bilinearMap φ))).card *
      2 ^ (4 ^ N) ≤ 2 ^ ((4 ^ N) ^ 3) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun φ hφ => ?_))
    (card_three_mul_bilinearRank_lt_mul_two_pow_le (4 ^ N))
  simp only [mem_filter, mem_univ, true_and] at hφ ⊢
  by_contra hR
  push Not at hR
  refine hφ ⟨?_, ?_⟩
  · have := multiplicativeComplexity_bilinearMap_le N φ
    have := twelve_mul_twelve_pow_lt N hN
    rw [four_pow_sq]
    omega
  · calc (((4 ^ N) ^ 2 : ℕ) : ℕ∞) ≤ ((3 * bilinearRank φ : ℕ) : ℕ∞) := Nat.cast_le.mpr hR
      _ = 3 * (bilinearRank φ : ℕ∞) := by push_cast; rfl
      _ ≤ 3 * (2 * quadraticMultiplicativeComplexity (bilinearMap φ)) := by
        gcongr
        exact bilinearRank_le_two_mul_quadraticMultiplicativeComplexity φ
      _ = 6 * quadraticMultiplicativeComplexity (bilinearMap φ) := by rw [← mul_assoc]; norm_num

end Cslib.Circuits.Boolean.Zhegalkin
