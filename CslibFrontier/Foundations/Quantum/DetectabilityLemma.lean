/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sharp Detectability Lemma (Anshu–Arad–Vidick 2016)

This module formalizes the **Anshu–Arad–Vidick (2016) Sharp Detectability Lemma**
([AnshuAradVidick2016], Lemma 2, sharpening [AharonovAradLandauVazirani2009]) for an arbitrary
layered projector Hamiltonian `H = ∑_{i=0}^{m-1} Q_i` on a complex Hilbert space `H`.

Given `m` orthogonal projections `Q_i : H →L[ℂ] H` partitioned into `g` commuting layers
(`LayeredProjectorHamiltonian`), define the layer projections `Π_r = ∏_{i ∈ L_r} (I - Q_i)` and
the detectability operator `DL(H) = Π_{g-1} ⋯ Π_0`.

1. **Greedy layer coloring** (`exists_layerColoring_of_conflictDegree_lt`): any family of
   operators whose non-commutation graph has maximum degree strictly less than `g` admits a
   `g`-layer commuting partition.
2. **Sharp AAV16 energy-drop and spectral-norm bounds** (`energy_dlOp_le`,
   `detectability_lemma_aav16`, `detectability_lemma_aav16_of_gap`,
   `detectability_lemma_aav16_norm`, `detectability_lemma_aav16_pow_norm`): if every `Q_i` fails
   to commute with at most `d` other projectors `Q_j`, then every state `ψ` satisfies
   `⟨DL(H) ψ, H (DL(H) ψ)⟩ ≤ d² (‖ψ‖² - ‖DL(H) ψ‖²)`. Consequently, for a frustration-free
   Hamiltonian with spectral gap `γ ≥ 0` on `(groundSubspace)ᗮ` and `d ≤ g` (`0 < g`),
   `‖DL(H)^ℓ - Π_GS‖ ≤ (γ / g² + 1)^{-ℓ / 2}` for every `ℓ : ℕ`.
3. **Sharp converse disturbance bounds** (`detectability_lemma_converse`,
   `norm_sq_sub_norm_sq_dlOp_le_sqrt`, `norm_sq_sub_norm_sq_dlOp_le_linear`): sharp bounds
   `‖(I - DL(H)) ψ‖² ≤ energy(ψ)`, `‖ψ‖² - ‖DL(H) ψ‖² ≤ 2 ‖ψ‖ √(energy(ψ))`, and
   `‖ψ‖² - ‖DL(H) ψ‖² ≤ (g (g + 1) / 2) · energy(ψ)`.

## Main definitions

* `Cslib.Quantum.LayeredProjectorHamiltonian`: `m` orthogonal projections partitioned into `g`
  commuting layers on a complex Hilbert space.
* `Cslib.Quantum.LayeredProjectorHamiltonian.hamOp`, `.energy`: the Hamiltonian `∑ i, Q i` and
  its expectation value `Re ⟪ψ, H ψ⟫`.
* `Cslib.Quantum.LayeredProjectorHamiltonian.layerProj`, `.dlPrefix`, `.dlOp`: layer projections
  `Π_r = ∏_{i ∈ L_r} (I - Q_i)` and the detectability operator `DL(H) = Π_{g-1} ⋯ Π_0`.
* `Cslib.Quantum.LayeredProjectorHamiltonian.groundSubspace`, `.gsProj`: the frustration-free
  ground subspace `⋂ i, ker(Q i)` and its orthogonal projection.

## Main results

* `Cslib.Quantum.exists_layerColoring_of_conflictDegree_lt`: greedy `g`-layer coloring from
  conflict degree `< g`.
* `Cslib.Quantum.LayeredProjectorHamiltonian.energy_dlOp_le`: exact AAV16 energy-drop inequality
  `energy (dlOp ψ) ≤ d² (‖ψ‖² - ‖dlOp ψ‖²)`.
* `Cslib.Quantum.LayeredProjectorHamiltonian.detectability_lemma_aav16`,
  `Cslib.Quantum.LayeredProjectorHamiltonian.detectability_lemma_aav16_norm`,
  `Cslib.Quantum.LayeredProjectorHamiltonian.detectability_lemma_aav16_pow_norm`: AAV16 sharp
  detectability bounds ([AnshuAradVidick2016], Lemma 2).
* `Cslib.Quantum.LayeredProjectorHamiltonian.detectability_lemma_converse`: sharp converse
  disturbance bound `‖(1 - dlOp) ψ‖² ≤ energy ψ`.

## References

* [D. Aharonov, I. Arad, Z. Landau, U. Vazirani, *The Detectability Lemma and Quantum Gap
  Amplification*][AharonovAradLandauVazirani2009].
* [A. Anshu, I. Arad, T. Vidick, *Simple Proof of the Detectability Lemma and Spectral Gap
  Amplification*][AnshuAradVidick2016], Lemma 2.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped InnerProductSpace

/-! ### Elementary orthogonal-projection helpers -/

section OrthoProjHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem re_inner_self_eq_norm_sq (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem one_sub_isIdemp {P : H →L[ℂ] H} (hId : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hId, sub_self, sub_zero]

private theorem proj_mul_one_sub {P : H →L[ℂ] H} (hId : P * P = P) :
    P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hId, sub_self]

private theorem fin_filter_lt_succ {n k : ℕ} (hk : k < n) :
    Finset.univ.filter (fun r : Fin n => r.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin n => r.val < k)) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun heq => Or.inl (Fin.ext heq)),
    fun h => h.elim (fun hr => hr ▸ Nat.lt_succ_self k) Nat.lt_succ_of_lt⟩

private theorem not_mem_fin_filter_lt {n k : ℕ} (hk : k < n) :
    (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun r : Fin n => r.val < k) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_irrefl, not_false_eq_true]

private theorem comm_one_sub_right {A B : H →L[ℂ] H} (h : A * B = B * A) :
    A * (1 - B) = (1 - B) * A := by
  rw [mul_sub, sub_mul, mul_one, one_mul, h]

private theorem comm_one_sub_both {A B : H →L[ℂ] H} (h : A * B = B * A) :
    (1 - A) * (1 - B) = (1 - B) * (1 - A) := by
  rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, one_mul, mul_sub, mul_one, h]
  abel

private theorem mul_isIdemp_of_comm {A B : H →L[ℂ] H} (hA : A * A = A) (hB : B * B = B)
    (hcomm : A * B = B * A) : (A * B) * (A * B) = A * B := by
  calc (A * B) * (A * B) = A * (B * A) * B := by simp only [mul_assoc]
    _ = A * (A * B) * B := by rw [hcomm]
    _ = (A * A) * (B * B) := by simp only [mul_assoc]
    _ = A * B := by rw [hA, hB]

private theorem listProd_comm_left {A : H →L[ℂ] H} {L : List (H →L[ℂ] H)}
    (hcomm : ∀ B ∈ L, A * B = B * A) : A * L.prod = L.prod * A := by
  induction L with
  | nil => simp only [List.prod_nil, mul_one, one_mul]
  | cons B bs ih =>
    rw [List.prod_cons, ← mul_assoc, hcomm B (List.mem_cons_self), mul_assoc,
      ih fun C hC => hcomm C (List.mem_cons_of_mem B hC), ← mul_assoc]

private theorem listProd_isIdemp_of_comm {L : List (H →L[ℂ] H)}
    (hId : ∀ A ∈ L, A * A = A)
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B = B * A) : L.prod * L.prod = L.prod := by
  induction L with
  | nil => simp only [List.prod_nil, mul_one]
  | cons A as ih =>
    rw [List.prod_cons]
    refine mul_isIdemp_of_comm (hId A (List.mem_cons_self))
      (ih (fun B hB => hId B (List.mem_cons_of_mem A hB))
        (fun B hB C hC => hcomm B (List.mem_cons_of_mem A hB) C (List.mem_cons_of_mem A hC)))
      (listProd_comm_left fun B hB => hcomm A (List.mem_cons_self) B (List.mem_cons_of_mem A hB))

private theorem listProd_reverse_of_comm {L : List (H →L[ℂ] H)}
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B = B * A) : L.reverse.prod = L.prod := by
  induction L with
  | nil => rfl
  | cons A as ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      ih fun B hB C hC => hcomm B (List.mem_cons_of_mem A hB) C (List.mem_cons_of_mem A hC)]
    exact (listProd_comm_left fun B hB =>
      hcomm A (List.mem_cons_self) B (List.mem_cons_of_mem A hB)).symm

private theorem mul_listProd_eq_of_mem {A : H →L[ℂ] H} {L : List (H →L[ℂ] H)}
    (hmem : A ∈ L) (hId : A * A = A)
    (hcomm : ∀ B ∈ L, A * B = B * A) : A * L.prod = L.prod := by
  induction L with
  | nil => cases hmem
  | cons B bs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [← mul_assoc, hId]
    · rw [← mul_assoc, hcomm B (List.mem_cons_self), mul_assoc,
        ih hmem' fun C hC => hcomm C (List.mem_cons_of_mem B hC)]

private theorem listProd_eq_self_of_forall_eq {L : List (H →L[ℂ] H)} {ψ : H}
    (h : ∀ A ∈ L, A ψ = ψ) : L.prod ψ = ψ := by
  induction L with
  | nil => simp only [List.prod_nil]; rfl
  | cons A as ih =>
    rw [List.prod_cons]
    change A (as.prod ψ) = ψ
    rw [ih fun B hB => h B (List.mem_cons_of_mem A hB), h A (List.mem_cons_self)]

variable [CompleteSpace H]

private theorem adjoint_eq_self_of_isSelfAdjoint {P : H →L[ℂ] H} (hSA : IsSelfAdjoint P) :
    ContinuousLinearMap.adjoint P = P :=
  hSA

private theorem inner_proj_left {P : H →L[ℂ] H} (hSA : IsSelfAdjoint P) (x y : H) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right P x y, adjoint_eq_self_of_isSelfAdjoint hSA]

private theorem inner_self_proj {P : H →L[ℂ] H} (hId : P * P = P) (hSA : IsSelfAdjoint P) (x : H) :
    ⟪x, P x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
  have hpp : P (P x) = P x := by
    change (P * P) x = P x
    rw [hId]
  rw [inner_proj_left hSA, hpp]

private theorem re_inner_self_proj {P : H →L[ℂ] H} (hId : P * P = P) (hSA : IsSelfAdjoint P)
    (x : H) : (⟪x, P x⟫_ℂ).re = ‖P x‖ ^ 2 := by
  rw [inner_self_proj hId hSA, re_inner_self_eq_norm_sq]

private theorem one_sub_isSelfAdjoint {P : H →L[ℂ] H} (hSA : IsSelfAdjoint P) :
    IsSelfAdjoint (1 - P) :=
  (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hSA

private theorem inner_proj_one_sub {P : H →L[ℂ] H} (hId : P * P = P) (hSA : IsSelfAdjoint P)
    (x y : H) : ⟪P x, (1 - P) y⟫_ℂ = 0 := by
  rw [inner_proj_left hSA]
  have h0 : P ((1 - P) y) = 0 := by
    change (P * (1 - P)) y = 0
    rw [proj_mul_one_sub hId]
    rfl
  rw [h0, inner_zero_right]

private theorem norm_sq_eq_proj_add_one_sub {P : H →L[ℂ] H} (hId : P * P = P)
    (hSA : IsSelfAdjoint P) (x : H) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 := by
  have hx : x = P x + (1 - P) x := by
    change x = P x + (x - P x)
    abel
  have horth : ⟪P x, (1 - P) x⟫_ℂ = 0 := inner_proj_one_sub hId hSA x x
  have h1 := congrArg Complex.re (inner_add_add_self (𝕜 := ℂ) (P x) ((1 - P) x))
  rw [← hx, re_inner_self_eq_norm_sq, Complex.add_re, Complex.add_re, Complex.add_re,
    re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq, horth, Complex.zero_re] at h1
  have h2 : (⟪(1 - P) x, P x⟫_ℂ).re = 0 := by
    rw [← inner_conj_symm, horth, map_zero, Complex.zero_re]
  rw [h2] at h1
  linarith

private theorem norm_proj_le {P : H →L[ℂ] H} (hId : P * P = P) (hSA : IsSelfAdjoint P) (x : H) :
    ‖P x‖ ≤ ‖x‖ := by
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sq_eq_proj_add_one_sub hId hSA x, sq_nonneg ‖(1 - P) x‖]
  nlinarith [norm_nonneg (P x), norm_nonneg x]

private theorem mul_isSelfAdjoint_of_comm {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hcomm : A * B = B * A) : IsSelfAdjoint (A * B) := by
  rw [IsSelfAdjoint, star_mul, hB.star_eq, hA.star_eq, hcomm]

private theorem listProd_isSelfAdjoint_of_comm {L : List (H →L[ℂ] H)}
    (hSA : ∀ A ∈ L, IsSelfAdjoint A)
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, A * B = B * A) : IsSelfAdjoint L.prod := by
  induction L with
  | nil => simpa only [List.prod_nil] using IsSelfAdjoint.one (R := H →L[ℂ] H)
  | cons A as ih =>
    rw [List.prod_cons]
    refine mul_isSelfAdjoint_of_comm (hSA A (List.mem_cons_self))
      (ih (fun B hB => hSA B (List.mem_cons_of_mem A hB))
        (fun B hB C hC => hcomm B (List.mem_cons_of_mem A hB) C (List.mem_cons_of_mem A hC)))
      (listProd_comm_left fun B hB => hcomm A (List.mem_cons_self) B (List.mem_cons_of_mem A hB))

private theorem norm_sq_one_sub_listProd_le {L : List (H →L[ℂ] H)}
    (hId : ∀ A ∈ L, A * A = A) (hSA : ∀ A ∈ L, IsSelfAdjoint A) (ψ : H) :
    ‖(1 - L.prod) ψ‖ ^ 2 ≤ (L.map (fun A => ‖(1 - A) ψ‖ ^ 2)).sum := by
  induction L with
  | nil =>
    rw [List.prod_nil, sub_self]
    change ‖(0 : H)‖ ^ 2 ≤ _
    simp only [norm_zero, zero_pow two_ne_zero, List.map_nil, List.sum_nil, le_refl]
  | cons A as ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    have hA_id : A * A = A := hId A (List.mem_cons_self)
    have hA_sa : IsSelfAdjoint A := hSA A (List.mem_cons_self)
    have hdecomp : (1 - A * as.prod) ψ = (1 - A) ψ + A ((1 - as.prod) ψ) := by
      change ψ - A (as.prod ψ) = (ψ - A ψ) + A (ψ - as.prod ψ)
      rw [map_sub]
      abel
    have hpyth : ‖(1 - A) ψ + A ((1 - as.prod) ψ)‖ ^ 2 =
        ‖(1 - A) ψ‖ ^ 2 + ‖A ((1 - as.prod) ψ)‖ ^ 2 := by
      have horth : ⟪(1 - A) ψ, A ((1 - as.prod) ψ)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_proj_one_sub hA_id hA_sa, map_zero]
      have h1 := congrArg Complex.re
        (inner_add_add_self (𝕜 := ℂ) ((1 - A) ψ) (A ((1 - as.prod) ψ)))
      rw [Complex.add_re, Complex.add_re, Complex.add_re, re_inner_self_eq_norm_sq,
        re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq, horth, Complex.zero_re] at h1
      have h2 : (⟪A ((1 - as.prod) ψ), (1 - A) ψ⟫_ℂ).re = 0 := by
        rw [← inner_conj_symm, horth, map_zero, Complex.zero_re]
      rw [h2] at h1
      linarith
    have hcontract : ‖A ((1 - as.prod) ψ)‖ ^ 2 ≤ ‖(1 - as.prod) ψ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_proj_le hA_id hA_sa _) 2
    have hih := ih (fun B hB => hId B (List.mem_cons_of_mem A hB))
      (fun B hB => hSA B (List.mem_cons_of_mem A hB))
    rw [hdecomp, hpyth]
    linarith

end OrthoProjHelpers

/-! ### Conflict graph and greedy layer coloring -/

section GreedyColoring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The finite set of indices `j ≠ i` whose operator `Q j` fails to commute with `Q i`. -/
noncomputable def conflictNeighbors {m : ℕ} (Q : Fin m → (H →L[ℂ] H)) (i : Fin m) :
    Finset (Fin m) := by
  classical exact Finset.univ.filter (fun j : Fin m => j ≠ i ∧ Q i * Q j ≠ Q j * Q i)

theorem mem_conflictNeighbors_iff {m : ℕ} (Q : Fin m → (H →L[ℂ] H)) (i j : Fin m) :
    j ∈ conflictNeighbors Q i ↔ j ≠ i ∧ Q i * Q j ≠ Q j * Q i := by
  classical
  simp only [conflictNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Greedy layer coloring: if every operator `Q i` fails to commute with strictly fewer than `g`
other operators `Q j` (with `0 < g`), then there exists a `g`-coloring `layer : Fin m → Fin g`
whose color classes consist of pairwise commuting operators. -/
theorem exists_layerColoring_of_conflictDegree_lt {m g : ℕ} (hg : 0 < g)
    (Q : Fin m → (H →L[ℂ] H))
    (hdeg : ∀ i : Fin m, (conflictNeighbors Q i).card < g) :
    ∃ layer : Fin m → Fin g, ∀ i j : Fin m, layer i = layer j → Q i * Q j = Q j * Q i := by
  classical
  suffices h : ∀ k ≤ m, ∃ c : Fin m → Fin g,
      ∀ i j : Fin m, i.val < k → j.val < k → c i = c j → Q i * Q j = Q j * Q i by
    obtain ⟨c, hc⟩ := h m (le_refl m)
    exact ⟨c, fun i j hij => hc i j i.isLt j.isLt hij⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun _ => ⟨0, hg⟩, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin m := ⟨k, hk⟩
    let N : Finset (Fin m) :=
      Finset.univ.filter (fun j : Fin m => j.val < k ∧ Q i₀ * Q j ≠ Q j * Q i₀)
    have hNsub : N ⊆ conflictNeighbors Q i₀ := by
      intro j hj
      rw [mem_conflictNeighbors_iff]
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨?_, hj.2⟩
      intro heq
      have hval : j.val = k := congrArg Fin.val heq
      omega
    have hcard : (N.image c).card < (Finset.univ : Finset (Fin g)).card := by
      calc (N.image c).card ≤ N.card := Finset.card_image_le
        _ ≤ (conflictNeighbors Q i₀).card := Finset.card_le_card hNsub
        _ < g := hdeg i₀
        _ = (Finset.univ : Finset (Fin g)).card := by simp only [Finset.card_univ, Fintype.card_fin]
    have hne : (Finset.univ \ N.image c).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin g)) ⊆ N.image c :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨col, hcol⟩ := hne
    rw [Finset.mem_sdiff] at hcol
    let c' : Fin m → Fin g := Function.update c i₀ col
    refine ⟨c', fun i j hi hj hij => ?_⟩
    by_cases h1 : i = i₀
    · subst h1
      by_cases h2 : j = i₀
      · subst h2; rfl
      · have hjlt : j.val < k := by
          have : j.val ≠ k := fun hv => h2 (Fin.ext hv)
          omega
        have hcj : c j = col := by
          have h1' : c' i₀ = col := Function.update_self i₀ col c
          have h2' : c' j = c j := Function.update_of_ne h2 col c
          rw [h1', h2'] at hij
          exact hij.symm
        by_contra hnc
        have hjN : j ∈ N := by
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hjlt, hnc⟩
        exact hcol.2 (Finset.mem_image.mpr ⟨j, hjN, hcj⟩)
    · by_cases h2 : j = i₀
      · subst h2
        have hilt : i.val < k := by
          have : i.val ≠ k := fun hv => h1 (Fin.ext hv)
          omega
        have hci : c i = col := by
          have h1' : c' i = c i := Function.update_of_ne h1 col c
          have h2' : c' i₀ = col := Function.update_self i₀ col c
          rw [h1', h2'] at hij
          exact hij
        by_contra hnc
        have hiN : i ∈ N := by
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hilt, fun heq => hnc heq.symm⟩
        exact hcol.2 (Finset.mem_image.mpr ⟨i, hiN, hci⟩)
      · have hilt : i.val < k := by
          have : i.val ≠ k := fun hv => h1 (Fin.ext hv)
          omega
        have hjlt : j.val < k := by
          have : j.val ≠ k := fun hv => h2 (Fin.ext hv)
          omega
        have h1' : c' i = c i := Function.update_of_ne h1 col c
        have h2' : c' j = c j := Function.update_of_ne h2 col c
        rw [h1', h2'] at hij
        exact hc i j hilt hjlt hij

end GreedyColoring

/-! ### Layered projector Hamiltonians and the detectability operator -/

/-- A layered projector Hamiltonian `H = ∑_{i : Fin m} Q_i` on a complex Hilbert space, where the
`m` orthogonal projections `Q_i` are partitioned into `g` mutually commuting layers. -/
structure LayeredProjectorHamiltonian (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (m g : ℕ) where
  /-- The local projector terms `Q_i`. -/
  Q : Fin m → (H →L[ℂ] H)
  /-- Each `Q_i` is idempotent. -/
  isIdemp : ∀ i, Q i * Q i = Q i
  /-- Each `Q_i` is self-adjoint. -/
  isSelfAdjoint : ∀ i, IsSelfAdjoint (Q i)
  /-- Partition of projector indices into `g` layers. -/
  layer : Fin m → Fin g
  /-- Projectors in the same layer commute. -/
  comm_same_layer : ∀ i j, layer i = layer j → Q i * Q j = Q j * Q i

namespace LayeredProjectorHamiltonian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {m g : ℕ}

/-- The Hamiltonian operator `H = ∑ i : Fin m, Q i`. -/
@[expose] noncomputable def hamOp (L : LayeredProjectorHamiltonian H m g) : H →L[ℂ] H :=
  ∑ i : Fin m, L.Q i

/-- The energy expectation value `Re ⟪ψ, H ψ⟫_ℂ` of a vector `ψ`. -/
@[expose] noncomputable def energy (L : LayeredProjectorHamiltonian H m g) (ψ : H) : ℝ :=
  (⟪ψ, L.hamOp ψ⟫_ℂ).re

/-- Exact sum-of-squares formula `energy ψ = ∑ i, ‖Q_i ψ‖²`. -/
theorem energy_eq_sum_norm_sq (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    L.energy ψ = ∑ i : Fin m, ‖L.Q i ψ‖ ^ 2 := by
  simp only [energy, hamOp, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => re_inner_self_proj (L.isIdemp i) (L.isSelfAdjoint i) ψ

/-- Every vector has nonnegative energy under a projector Hamiltonian. -/
theorem energy_nonneg (L : LayeredProjectorHamiltonian H m g) (ψ : H) : 0 ≤ L.energy ψ := by
  rw [L.energy_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The canonical list of projector indices belonging to layer `r`. -/
def layerIndices (L : LayeredProjectorHamiltonian H m g) (r : Fin g) : List (Fin m) :=
  (List.finRange m).filter (fun i => decide (L.layer i = r))

theorem layerIndices_def (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    L.layerIndices r = (List.finRange m).filter (fun i => decide (L.layer i = r)) := by
  rfl

private theorem mem_layerIndices_iff (L : LayeredProjectorHamiltonian H m g) (r : Fin g)
    (i : Fin m) : i ∈ L.layerIndices r ↔ L.layer i = r := by
  simp only [layerIndices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private theorem nodup_layerIndices (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    (L.layerIndices r).Nodup :=
  (List.nodup_finRange m).filter _

/-- Orthogonal projection onto the simultaneous ground space of layer `r`:
`Π_r = ∏_{i : layer i = r} (I - Q_i)`. -/
noncomputable def layerProj (L : LayeredProjectorHamiltonian H m g) (r : Fin g) : H →L[ℂ] H :=
  ((L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i)).prod

theorem layerProj_def (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    L.layerProj r = ((L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i)).prod := by
  rfl

private theorem layerProj_list_isIdemp (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    ∀ A ∈ (L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i), A * A = A := by
  intro A hA
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  exact one_sub_isIdemp (L.isIdemp i)

private theorem layerProj_list_isSelfAdjoint (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    ∀ A ∈ (L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i), IsSelfAdjoint A := by
  intro A hA
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  exact one_sub_isSelfAdjoint (L.isSelfAdjoint i)

private theorem layerProj_list_comm (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    ∀ A ∈ (L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i),
      ∀ B ∈ (L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i), A * B = B * A := by
  intro A hA B hB
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
  rw [L.mem_layerIndices_iff] at hi hj
  exact comm_one_sub_both (L.comm_same_layer i j (hi.trans hj.symm))

/-- Each layer operator `Π_r` is idempotent. -/
theorem layerProj_isIdemp (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    L.layerProj r * L.layerProj r = L.layerProj r :=
  listProd_isIdemp_of_comm (L.layerProj_list_isIdemp r) (L.layerProj_list_comm r)

/-- Each layer operator `Π_r` is self-adjoint. -/
theorem layerProj_isSelfAdjoint (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    IsSelfAdjoint (L.layerProj r) :=
  listProd_isSelfAdjoint_of_comm (L.layerProj_list_isSelfAdjoint r) (L.layerProj_list_comm r)

/-- Each layer operator `Π_r` is a contraction (`‖Π_r ψ‖ ≤ ‖ψ‖`). -/
theorem norm_layerProj_le (L : LayeredProjectorHamiltonian H m g) (r : Fin g) (ψ : H) :
    ‖L.layerProj r ψ‖ ≤ ‖ψ‖ :=
  norm_proj_le (L.layerProj_isIdemp r) (L.layerProj_isSelfAdjoint r) ψ

/-- Each projector `Q_i` annihilates its own layer projection: `Q_i * Π_{layer i} = 0`. -/
theorem Q_mul_layerProj (L : LayeredProjectorHamiltonian H m g) (i : Fin m) :
    L.Q i * L.layerProj (L.layer i) = 0 := by
  have hmem : (1 : H →L[ℂ] H) - L.Q i ∈
      (L.layerIndices (L.layer i)).map (fun j => (1 : H →L[ℂ] H) - L.Q j) :=
    List.mem_map.mpr ⟨i, (L.mem_layerIndices_iff _ _).mpr rfl, rfl⟩
  have habsorb : ((1 : H →L[ℂ] H) - L.Q i) * L.layerProj (L.layer i) = L.layerProj (L.layer i) :=
    mul_listProd_eq_of_mem hmem (one_sub_isIdemp (L.isIdemp i))
      (fun B hB => L.layerProj_list_comm (L.layer i) _ hmem B hB)
  calc L.Q i * L.layerProj (L.layer i)
      = L.Q i * (((1 : H →L[ℂ] H) - L.Q i) * L.layerProj (L.layer i)) := by rw [habsorb]
    _ = (L.Q i * ((1 : H →L[ℂ] H) - L.Q i)) * L.layerProj (L.layer i) := by rw [mul_assoc]
    _ = 0 := by rw [proj_mul_one_sub (L.isIdemp i), zero_mul]

/-- Layer union bound: `‖(I - Π_r) ψ‖² ≤ ∑_{i : layer i = r} ‖Q_i ψ‖²`. -/
theorem norm_sq_one_sub_layerProj_le (L : LayeredProjectorHamiltonian H m g) (r : Fin g) (ψ : H) :
    ‖(1 - L.layerProj r) ψ‖ ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => L.layer i = r), ‖L.Q i ψ‖ ^ 2 := by
  have h1 := norm_sq_one_sub_listProd_le (L.layerProj_list_isIdemp r)
    (L.layerProj_list_isSelfAdjoint r) ψ
  have hmap : (((L.layerIndices r).map (fun i => (1 : H →L[ℂ] H) - L.Q i)).map
      (fun A => ‖(1 - A) ψ‖ ^ 2)).sum =
      ((L.layerIndices r).map (fun i => ‖L.Q i ψ‖ ^ 2)).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, sub_sub_cancel]
  rw [hmap] at h1
  have hsum_eq : ((L.layerIndices r).map (fun i => ‖L.Q i ψ‖ ^ 2)).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => L.layer i = r), ‖L.Q i ψ‖ ^ 2 := by
    rw [← List.sum_toFinset _ (L.nodup_layerIndices r)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [List.mem_toFinset, L.mem_layerIndices_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
  exact h1.trans_eq hsum_eq

/-- Prefix product of the first `k` layer projections: `dlPrefix 0 = 1` and
`dlPrefix (k + 1) = Π_k * dlPrefix k`. -/
noncomputable def dlPrefix (L : LayeredProjectorHamiltonian H m g) : (k : ℕ) → k ≤ g → (H →L[ℂ] H)
  | 0, _ => 1
  | k + 1, hk => L.layerProj ⟨k, hk⟩ * L.dlPrefix k (Nat.le_of_succ_le hk)

/-- The detectability lemma operator `DL(H) = Π_{g-1} ⋯ Π_1 Π_0`. -/
noncomputable def dlOp (L : LayeredProjectorHamiltonian H m g) : H →L[ℂ] H :=
  L.dlPrefix g (le_refl g)

theorem dlPrefix_zero (L : LayeredProjectorHamiltonian H m g) (h : 0 ≤ g) :
    L.dlPrefix 0 h = 1 := by
  rfl

theorem dlPrefix_succ (L : LayeredProjectorHamiltonian H m g) {k : ℕ} (hk : k + 1 ≤ g) :
    L.dlPrefix (k + 1) hk = L.layerProj ⟨k, hk⟩ * L.dlPrefix k (Nat.le_of_succ_le hk) := by
  rfl

theorem dlOp_def (L : LayeredProjectorHamiltonian H m g) :
    L.dlOp = L.dlPrefix g (le_refl g) := by
  rfl

/-- Every prefix `dlPrefix k` is a contraction (`‖dlPrefix k ψ‖ ≤ ‖ψ‖`). -/
theorem norm_dlPrefix_le (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g) (ψ : H), ‖L.dlPrefix k hk ψ‖ ≤ ‖ψ‖
  | 0, _, ψ => by rw [dlPrefix]; exact le_refl _
  | k + 1, hk, ψ => by
    rw [dlPrefix]
    exact (L.norm_layerProj_le ⟨k, hk⟩ _).trans (L.norm_dlPrefix_le k (Nat.le_of_succ_le hk) ψ)

/-- The detectability operator `DL(H)` is a contraction (`‖DL(H) ψ‖ ≤ ‖ψ‖`). -/
theorem norm_dlOp_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖L.dlOp ψ‖ ≤ ‖ψ‖ :=
  L.norm_dlPrefix_le g (le_refl g) ψ

/-- Operator norm bound `‖DL(H)‖ ≤ 1`. -/
theorem opNorm_dlOp_le_one (L : LayeredProjectorHamiltonian H m g) : ‖L.dlOp‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    rw [one_mul]; exact L.norm_dlOp_le ψ

/-! ### Exact AAV16 energy-drop inequality and sharp detectability lemma -/

section AAV16

/-- Concatenation of layer index lists for layers `0, 1, ..., k - 1`. -/
private def flatLayerPrefix (L : LayeredProjectorHamiltonian H m g) : (k : ℕ) → k ≤ g → List (Fin m)
  | 0, _ => []
  | k + 1, hk => L.flatLayerPrefix k (Nat.le_of_succ_le hk) ++ L.layerIndices ⟨k, hk⟩

/-- All `m` projector indices ordered by increasing layer `0, ..., g - 1`. -/
private def flatLayerIndices (L : LayeredProjectorHamiltonian H m g) : List (Fin m) :=
  L.flatLayerPrefix g (le_refl g)

private theorem mem_flatLayerPrefix_iff (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g) (i : Fin m),
      i ∈ L.flatLayerPrefix k hk ↔ (L.layer i).val < k
  | 0, _, i => by simp only [flatLayerPrefix, List.not_mem_nil, Nat.not_lt_zero]
  | k + 1, hk, i => by
    rw [flatLayerPrefix, List.mem_append, L.mem_flatLayerPrefix_iff k (Nat.le_of_succ_le hk) i,
      L.mem_layerIndices_iff]
    constructor
    · rintro (h | h)
      · exact Nat.lt_succ_of_lt h
      · rw [h]; exact Nat.lt_succ_self k
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext heq)

private theorem nodup_flatLayerPrefix (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g), (L.flatLayerPrefix k hk).Nodup
  | 0, _ => List.nodup_nil
  | k + 1, hk => by
    rw [flatLayerPrefix, List.nodup_append]
    refine ⟨L.nodup_flatLayerPrefix k (Nat.le_of_succ_le hk), L.nodup_layerIndices ⟨k, hk⟩, ?_⟩
    intro i hi j hj hij
    subst hij
    rw [L.mem_flatLayerPrefix_iff] at hi
    rw [L.mem_layerIndices_iff] at hj
    rw [hj] at hi
    exact Nat.lt_irrefl k hi

private theorem length_flatLayerIndices (L : LayeredProjectorHamiltonian H m g) :
    L.flatLayerIndices.length = m := by
  have hnodup : L.flatLayerIndices.Nodup := L.nodup_flatLayerPrefix g (le_refl g)
  have htoFinset : L.flatLayerIndices.toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, flatLayerIndices, L.mem_flatLayerPrefix_iff, Finset.mem_univ,
      iff_true]
    exact (L.layer i).isLt
  have hcard := List.toFinset_card_of_nodup hnodup
  rw [htoFinset, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Sequential product applying `1 - Q i` along a list `xs` from left to right (so head is
applied first, tail last). -/
private noncomputable def seqApplyOp (L : LayeredProjectorHamiltonian H m g) (xs : List (Fin m)) :
    H →L[ℂ] H :=
  (xs.reverse.map (fun i => (1 : H →L[ℂ] H) - L.Q i)).prod

private theorem seqApplyOp_nil (L : LayeredProjectorHamiltonian H m g) :
    L.seqApplyOp [] = 1 := by
  simp only [seqApplyOp, List.reverse_nil, List.map_nil, List.prod_nil]

private theorem seqApplyOp_append (L : LayeredProjectorHamiltonian H m g) (xs ys : List (Fin m)) :
    L.seqApplyOp (xs ++ ys) = L.seqApplyOp ys * L.seqApplyOp xs := by
  simp only [seqApplyOp, List.reverse_append, List.map_append, List.prod_append]

private theorem seqApplyOp_layerIndices (L : LayeredProjectorHamiltonian H m g) (r : Fin g) :
    L.seqApplyOp (L.layerIndices r) = L.layerProj r := by
  rw [seqApplyOp, List.map_reverse, layerProj]
  exact listProd_reverse_of_comm (L.layerProj_list_comm r)

private theorem seqApplyOp_flatLayerPrefix (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g), L.seqApplyOp (L.flatLayerPrefix k hk) = L.dlPrefix k hk
  | 0, _ => L.seqApplyOp_nil
  | k + 1, hk => by
    rw [flatLayerPrefix, L.seqApplyOp_append, L.seqApplyOp_layerIndices,
      L.seqApplyOp_flatLayerPrefix k (Nat.le_of_succ_le hk), dlPrefix]

private theorem seqApplyOp_flatLayerIndices (L : LayeredProjectorHamiltonian H m g) :
    L.seqApplyOp L.flatLayerIndices = L.dlOp :=
  L.seqApplyOp_flatLayerPrefix g (le_refl g)

/-- The bijection `σ : Fin m ≃ Fin m` enumerating all `m` projectors in layer-application order. -/
private noncomputable def layerOrderEquiv (L : LayeredProjectorHamiltonian H m g) : Fin m ≃ Fin m :=
  let f : Fin m → Fin m := fun a => L.flatLayerIndices[a.val]'(by
    rw [L.length_flatLayerIndices]; exact a.isLt)
  have hfinj : Function.Injective f := by
    intro a b hab
    have hnodup := L.nodup_flatLayerPrefix g (le_refl g)
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hab
    exact Fin.ext h
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)

/-- Intermediate state `ψ_k = (I - Q_{σ(k-1)}) ⋯ (I - Q_{σ(0)}) ψ` after the first `k` single-term
projections in layer order. -/
private noncomputable def stepState (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    (k : ℕ) → k ≤ m → H
  | 0, _ => ψ
  | k + 1, hk => ((1 : H →L[ℂ] H) - L.Q (L.layerOrderEquiv ⟨k, hk⟩))
      (L.stepState ψ k (Nat.le_of_succ_le hk))

private theorem stepState_eq_seqApplyOp_take (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ∀ (k : ℕ) (hk : k ≤ m),
      L.stepState ψ k hk = L.seqApplyOp (L.flatLayerIndices.take k) ψ
  | 0, _ => by
    rw [stepState, List.take_zero, L.seqApplyOp_nil]
    rfl
  | k + 1, hk => by
    have hlt : k < L.flatLayerIndices.length := by
      rw [L.length_flatLayerIndices]; exact hk
    rw [List.take_succ_eq_append_getElem hlt, L.seqApplyOp_append]
    change _ = L.seqApplyOp [L.flatLayerIndices[k]'hlt] (L.seqApplyOp (L.flatLayerIndices.take k) ψ)
    rw [← L.stepState_eq_seqApplyOp_take ψ k (Nat.le_of_succ_le hk)]
    simp only [stepState, seqApplyOp, List.reverse_singleton, List.map_singleton,
      List.prod_singleton, layerOrderEquiv, Equiv.ofBijective_apply]

private theorem stepState_end (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    L.stepState ψ m (le_refl m) = L.dlOp ψ := by
  rw [L.stepState_eq_seqApplyOp_take ψ m (le_refl m)]
  have htake : L.flatLayerIndices.take m = L.flatLayerIndices :=
    List.take_of_length_le (L.length_flatLayerIndices.le)
  rw [htake, L.seqApplyOp_flatLayerIndices]

/-- Pythagoras telescoping identity along the sequential projector ordering:
`‖ψ‖² - ‖DL(H) ψ‖² = ∑ a : Fin m, ‖Q_{σ a} ψ_a‖²`. -/
private theorem norm_sq_sub_norm_sq_stepState (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ‖ψ‖ ^ 2 - ‖L.stepState ψ k hk‖ ^ 2 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => a.val < k),
          ‖L.Q (L.layerOrderEquiv a) (L.stepState ψ a.val (Nat.le_of_lt a.isLt))‖ ^ 2
  | 0, _ => by
    simp only [stepState, sub_self, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
  | k + 1, hk => by
    let a₀ : Fin m := ⟨k, hk⟩
    have hpyth := norm_sq_eq_proj_add_one_sub (L.isIdemp (L.layerOrderEquiv a₀))
      (L.isSelfAdjoint (L.layerOrderEquiv a₀)) (L.stepState ψ k (Nat.le_of_succ_le hk))
    have hstep : L.stepState ψ (k + 1) hk =
        ((1 : H →L[ℂ] H) - L.Q (L.layerOrderEquiv a₀))
          (L.stepState ψ k (Nat.le_of_succ_le hk)) := rfl
    have hih := L.norm_sq_sub_norm_sq_stepState ψ k (Nat.le_of_succ_le hk)
    rw [fin_filter_lt_succ hk, Finset.sum_insert (not_mem_fin_filter_lt hk), ← hih, hstep]
    linarith

/-- Non-commuting indices strictly between `a` and `k` in layer order. -/
private noncomputable def afterConflictTo (L : LayeredProjectorHamiltonian H m g)
    (a : Fin m) (k : ℕ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun b : Fin m =>
    a.val < b.val ∧ b.val < k ∧
      L.Q (L.layerOrderEquiv a) * L.Q (L.layerOrderEquiv b) ≠
      L.Q (L.layerOrderEquiv b) * L.Q (L.layerOrderEquiv a))

private theorem mem_afterConflictTo_iff (L : LayeredProjectorHamiltonian H m g)
    (a b : Fin m) (k : ℕ) :
    b ∈ L.afterConflictTo a k ↔
      a.val < b.val ∧ b.val < k ∧
        L.Q (L.layerOrderEquiv a) * L.Q (L.layerOrderEquiv b) ≠
        L.Q (L.layerOrderEquiv b) * L.Q (L.layerOrderEquiv a) := by
  classical
  simp only [afterConflictTo, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Core AAV16 commutator induction: moving `Q_{σ a}` past `P_{k-1} ⋯ P_{a+1}` accumulates only
terms `b` with `a < b < k` where `Q_{σ a}` and `Q_{σ b}` fail to commute. -/
private theorem norm_Q_stepState_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) (a : Fin m) :
    ∀ (k : ℕ) (_hak : a.val + 1 ≤ k) (hk : k ≤ m),
      ‖L.Q (L.layerOrderEquiv a) (L.stepState ψ k hk)‖ ≤
        ∑ b ∈ L.afterConflictTo a k,
          ‖L.Q (L.layerOrderEquiv b) (L.stepState ψ b.val (Nat.le_of_lt b.isLt))‖ := by
  intro k hak hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k = a.val
    · have ha_eq : (⟨k, hk⟩ : Fin m) = a := Fin.ext hbase
      have hzero : L.Q (L.layerOrderEquiv a) (L.stepState ψ (k + 1) hk) = 0 := by
        change (L.Q (L.layerOrderEquiv a) *
          ((1 : H →L[ℂ] H) - L.Q (L.layerOrderEquiv ⟨k, hk⟩)))
          (L.stepState ψ k (Nat.le_of_succ_le hk)) = 0
        rw [ha_eq, proj_mul_one_sub (L.isIdemp _)]
        rfl
      rw [hzero, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · have hak' : a.val + 1 ≤ k := by omega
      have hih := ih hak' (Nat.le_of_succ_le hk)
      let b₀ : Fin m := ⟨k, hk⟩
      have hab₀ : a.val < b₀.val := by change a.val < k; omega
      by_cases hcomm : L.Q (L.layerOrderEquiv a) * L.Q (L.layerOrderEquiv b₀) =
          L.Q (L.layerOrderEquiv b₀) * L.Q (L.layerOrderEquiv a)
      · have hcommP : L.Q (L.layerOrderEquiv a) *
            ((1 : H →L[ℂ] H) - L.Q (L.layerOrderEquiv b₀)) =
            ((1 : H →L[ℂ] H) - L.Q (L.layerOrderEquiv b₀)) * L.Q (L.layerOrderEquiv a) :=
          comm_one_sub_right hcomm
        have hle : ‖L.Q (L.layerOrderEquiv a) (L.stepState ψ (k + 1) hk)‖ ≤
            ‖L.Q (L.layerOrderEquiv a) (L.stepState ψ k (Nat.le_of_succ_le hk))‖ := by
          have hrew : L.Q (L.layerOrderEquiv a) (L.stepState ψ (k + 1) hk) =
              ((1 : H →L[ℂ] H) - L.Q (L.layerOrderEquiv b₀))
                (L.Q (L.layerOrderEquiv a) (L.stepState ψ k (Nat.le_of_succ_le hk))) := by
            change (L.Q (L.layerOrderEquiv a) *
              ((1 : H →L[ℂ] H) - L.Q (L.layerOrderEquiv b₀)))
              (L.stepState ψ k (Nat.le_of_succ_le hk)) = _
            rw [hcommP]
            rfl
          rw [hrew]
          exact norm_proj_le (one_sub_isIdemp (L.isIdemp _))
            (one_sub_isSelfAdjoint (L.isSelfAdjoint _)) _
        have hfeq : L.afterConflictTo a (k + 1) = L.afterConflictTo a k := by
          ext b
          simp only [L.mem_afterConflictTo_iff]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, ?_, h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
            · exact hlt
            · exfalso
              have hbe : b = b₀ := Fin.ext heq
              rw [hbe] at h3
              exact h3 hcomm
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
        rw [hfeq]
        exact hle.trans hih
      · have hrew : L.Q (L.layerOrderEquiv a) (L.stepState ψ (k + 1) hk) =
            L.Q (L.layerOrderEquiv a) (L.stepState ψ k (Nat.le_of_succ_le hk)) -
            L.Q (L.layerOrderEquiv a)
              (L.Q (L.layerOrderEquiv b₀) (L.stepState ψ k (Nat.le_of_succ_le hk))) := by
          change L.Q (L.layerOrderEquiv a)
            (L.stepState ψ k (Nat.le_of_succ_le hk) -
              L.Q (L.layerOrderEquiv b₀) (L.stepState ψ k (Nat.le_of_succ_le hk))) = _
          rw [map_sub]
        have htri : ‖L.Q (L.layerOrderEquiv a) (L.stepState ψ (k + 1) hk)‖ ≤
            ‖L.Q (L.layerOrderEquiv a) (L.stepState ψ k (Nat.le_of_succ_le hk))‖ +
            ‖L.Q (L.layerOrderEquiv b₀) (L.stepState ψ k (Nat.le_of_succ_le hk))‖ := by
          rw [hrew]
          refine (norm_sub_le _ _).trans ?_
          linarith [norm_proj_le (L.isIdemp (L.layerOrderEquiv a))
            (L.isSelfAdjoint (L.layerOrderEquiv a))
            (L.Q (L.layerOrderEquiv b₀) (L.stepState ψ k (Nat.le_of_succ_le hk)))]
        have hfins : L.afterConflictTo a (k + 1) = insert b₀ (L.afterConflictTo a k) := by
          ext b
          simp only [L.mem_afterConflictTo_iff, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2, h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
            · exact Or.inr ⟨h1, hlt, h3⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨h1, h2, h3⟩)
            · exact ⟨hab₀, Nat.lt_succ_self k, hcomm⟩
            · exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
        have hnotmem : b₀ ∉ L.afterConflictTo a k := by
          simp only [L.mem_afterConflictTo_iff, b₀, Nat.lt_irrefl, false_and, and_false,
            not_false_eq_true]
        rw [hfins, Finset.sum_insert hnotmem]
        linarith

/-- **AAV16 Exact Energy-Drop Inequality** ([AnshuAradVidick2016], Lemma 2): if every projector
`Q_i` fails to commute with at most `d` other projectors `Q_j`, then for every state `ψ`,
`energy (dlOp ψ) ≤ d² * (‖ψ‖² - ‖dlOp ψ‖²)`. -/
theorem energy_dlOp_le (L : LayeredProjectorHamiltonian H m g) {d : ℕ}
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    (ψ : H) :
    L.energy (L.dlOp ψ) ≤ (d : ℝ) ^ 2 * (‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2) := by
  classical
  let σ := L.layerOrderEquiv
  let term : Fin m → ℝ := fun b =>
    ‖L.Q (σ b) (L.stepState ψ b.val (Nat.le_of_lt b.isLt))‖
  let after : Fin m → Finset (Fin m) := fun a => L.afterConflictTo a m
  let before : Fin m → Finset (Fin m) := fun b =>
    Finset.univ.filter (fun a : Fin m =>
      a.val < b.val ∧ L.Q (σ a) * L.Q (σ b) ≠ L.Q (σ b) * L.Q (σ a))
  have hafter_card : ∀ a : Fin m, (after a).card ≤ d := by
    intro a
    have hsub : (after a).image σ ⊆ conflictNeighbors L.Q (σ a) := by
      intro j hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      rw [mem_conflictNeighbors_iff]
      simp only [after, L.mem_afterConflictTo_iff] at hb
      refine ⟨fun h => ?_, hb.2.2⟩
      have hab : b = a := σ.injective h
      omega
    calc (after a).card = ((after a).image σ).card :=
          (Finset.card_image_of_injective _ σ.injective).symm
      _ ≤ (conflictNeighbors L.Q (σ a)).card := Finset.card_le_card hsub
      _ ≤ d := hd (σ a)
  have hbefore_card : ∀ b : Fin m, (before b).card ≤ d := by
    intro b
    have hsub : (before b).image σ ⊆ conflictNeighbors L.Q (σ b) := by
      intro j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      rw [mem_conflictNeighbors_iff]
      simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨fun h => ?_, fun heq => ha.2 heq.symm⟩
      have hab : a = b := σ.injective h
      omega
    calc (before b).card = ((before b).image σ).card :=
          (Finset.card_image_of_injective _ σ.injective).symm
      _ ≤ (conflictNeighbors L.Q (σ b)).card := Finset.card_le_card hsub
      _ ≤ d := hd (σ b)
  have hpoint : ∀ a : Fin m,
      ‖L.Q (σ a) (L.dlOp ψ)‖ ^ 2 ≤ (d : ℝ) * ∑ b ∈ after a, term b ^ 2 := by
    intro a
    have hle := L.norm_Q_stepState_le ψ a m (Nat.succ_le_of_lt a.isLt) (le_refl m)
    rw [L.stepState_end ψ] at hle
    have hsq : ‖L.Q (σ a) (L.dlOp ψ)‖ ^ 2 ≤ (∑ b ∈ after a, term b) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hcs : (∑ b ∈ after a, term b) ^ 2 ≤ ((after a).card : ℝ) * ∑ b ∈ after a, term b ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcardR : ((after a).card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hafter_card a)
    exact (hsq.trans hcs).trans
      (mul_le_mul_of_nonneg_right hcardR (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have henergy : L.energy (L.dlOp ψ) = ∑ a : Fin m, ‖L.Q (σ a) (L.dlOp ψ)‖ ^ 2 := by
    rw [L.energy_eq_sum_norm_sq]
    exact (Equiv.sum_comp σ (fun i => ‖L.Q i (L.dlOp ψ)‖ ^ 2)).symm
  have hdouble : ∑ a : Fin m, ∑ b ∈ after a, term b ^ 2 =
      ∑ b : Fin m, ((before b).card : ℝ) * term b ^ 2 := by
    have hrew : ∀ a : Fin m, ∑ b ∈ after a, term b ^ 2 =
        ∑ b : Fin m, if b ∈ after a then term b ^ 2 else 0 := fun a => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcond : ∀ a : Fin m, (b ∈ after a) ↔ (a ∈ before b) := fun a => by
      simp only [after, before, L.mem_afterConflictTo_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, b.isLt, σ]
    simp_rw [hcond]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
  have htele : ∑ b : Fin m, term b ^ 2 = ‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2 := by
    have h := L.norm_sq_sub_norm_sq_stepState ψ m (le_refl m)
    rw [L.stepState_end ψ] at h
    have hfilt : Finset.univ.filter (fun a : Fin m => a.val < m) = Finset.univ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a.isLt]
    rw [hfilt] at h
    exact h.symm
  calc L.energy (L.dlOp ψ)
      = ∑ a : Fin m, ‖L.Q (σ a) (L.dlOp ψ)‖ ^ 2 := henergy
    _ ≤ ∑ a : Fin m, (d : ℝ) * ∑ b ∈ after a, term b ^ 2 :=
        Finset.sum_le_sum fun a _ => hpoint a
    _ = (d : ℝ) * ∑ a : Fin m, ∑ b ∈ after a, term b ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (d : ℝ) * ∑ b : Fin m, ((before b).card : ℝ) * term b ^ 2 := by rw [hdouble]
    _ ≤ (d : ℝ) * ∑ b : Fin m, (d : ℝ) * term b ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (Nat.cast_nonneg d)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hbefore_card b)) (sq_nonneg _)
    _ = (d : ℝ) ^ 2 * ∑ b : Fin m, term b ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, sq]
    _ = (d : ℝ) ^ 2 * (‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2) := by rw [htele]

/-- **Sharp Detectability Lemma (degree-`d` form)** ([AnshuAradVidick2016], Lemma 2):
for any state `ψ` whose post-detectability energy satisfies `ε * ‖DL(H) ψ‖² ≤ energy (DL(H) ψ)`
with `0 ≤ ε`, conflict degree `≤ d`, and `0 < d`,
`‖DL(H) ψ‖² ≤ ‖ψ‖² / (ε / d² + 1)`. -/
theorem detectability_lemma_aav16_of_degree (L : LayeredProjectorHamiltonian H m g)
    {d : ℕ} (hd_pos : 0 < d)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {ε : ℝ} (hε : 0 ≤ ε) (ψ : H)
    (hE : ε * ‖L.dlOp ψ‖ ^ 2 ≤ L.energy (L.dlOp ψ)) :
    ‖L.dlOp ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 / (ε / (d : ℝ) ^ 2 + 1) := by
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hd_pos) 2
  have hden : (0 : ℝ) < ε / (d : ℝ) ^ 2 + 1 := by positivity
  have hdrop := L.energy_dlOp_le hd ψ
  have h1 : ε * ‖L.dlOp ψ‖ ^ 2 ≤ (d : ℝ) ^ 2 * (‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2) := hE.trans hdrop
  rw [le_div_iff₀ hden]
  have h2 : (ε / (d : ℝ) ^ 2 + 1) * (d : ℝ) ^ 2 = ε + (d : ℝ) ^ 2 := by
    field_simp
  nlinarith

/-- **Sharp Detectability Lemma (layer-count `g` form)** ([AnshuAradVidick2016], Lemma 2):
if `0 < g`, every projector has conflict degree `≤ d ≤ g`, and
`ε * ‖DL(H) ψ‖² ≤ energy (DL(H) ψ)` (`0 ≤ ε`), then
`‖DL(H) ψ‖² ≤ ‖ψ‖² / (ε / g² + 1)`. -/
theorem detectability_lemma_aav16 (L : LayeredProjectorHamiltonian H m g)
    (hg : 0 < g) {d : ℕ} (hdg : d ≤ g)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {ε : ℝ} (hε : 0 ≤ ε) (ψ : H)
    (hE : ε * ‖L.dlOp ψ‖ ^ 2 ≤ L.energy (L.dlOp ψ)) :
    ‖L.dlOp ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 / (ε / (g : ℝ) ^ 2 + 1) := by
  have hg2 : (0 : ℝ) < (g : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hg) 2
  have hden : (0 : ℝ) < ε / (g : ℝ) ^ 2 + 1 := by positivity
  have hdiff : 0 ≤ ‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2 := by
    have hle := pow_le_pow_left₀ (norm_nonneg _) (L.norm_dlOp_le ψ) 2
    linarith
  have hd2_le : (d : ℝ) ^ 2 ≤ (g : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg d) (Nat.cast_le.mpr hdg) 2
  have h1 : ε * ‖L.dlOp ψ‖ ^ 2 ≤ (g : ℝ) ^ 2 * (‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2) :=
    (hE.trans (L.energy_dlOp_le hd ψ)).trans (mul_le_mul_of_nonneg_right hd2_le hdiff)
  rw [le_div_iff₀ hden]
  have h2 : (ε / (g : ℝ) ^ 2 + 1) * (g : ℝ) ^ 2 = ε + (g : ℝ) ^ 2 := by
    field_simp
  nlinarith

end AAV16

/-! ### Ground subspace, spectral gap, and operator-norm bounds -/

section GroundSubspace

/-- The frustration-free ground subspace `⋂_{i : Fin m} ker(Q_i)`. -/
def groundSubspace (L : LayeredProjectorHamiltonian H m g) : Submodule ℂ H :=
  ⨅ i : Fin m, LinearMap.ker (L.Q i).toLinearMap

theorem mem_groundSubspace_iff (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ψ ∈ L.groundSubspace ↔ ∀ i : Fin m, L.Q i ψ = 0 := by
  simp only [groundSubspace, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

theorem isClosed_groundSubspace (L : LayeredProjectorHamiltonian H m g) :
    IsClosed (L.groundSubspace : Set H) := by
  have hset : (L.groundSubspace : Set H) = ⋂ i : Fin m, (L.Q i) ⁻¹' {0} := by
    ext ψ
    simp only [SetLike.mem_coe, L.mem_groundSubspace_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (L.Q i).continuous

instance instHasOrthogonalProjectionGroundSubspace (L : LayeredProjectorHamiltonian H m g) :
    L.groundSubspace.HasOrthogonalProjection :=
  haveI : CompleteSpace L.groundSubspace := L.isClosed_groundSubspace.completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace L.groundSubspace

/-- Orthogonal projection `Π_GS` onto the frustration-free ground subspace. -/
noncomputable def gsProj (L : LayeredProjectorHamiltonian H m g) : H →L[ℂ] H :=
  L.groundSubspace.starProjection

theorem gsProj_apply_mem (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    L.gsProj ψ ∈ L.groundSubspace :=
  L.groundSubspace.starProjection_apply_mem ψ

theorem gsProj_eq_self_of_mem (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspace) : L.gsProj ψ = ψ :=
  L.groundSubspace.starProjection_eq_self_iff.mpr hψ

theorem gsProj_eq_zero_of_mem_orthogonal (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspaceᗮ) : L.gsProj ψ = 0 := by
  have hself : ⟪L.gsProj ψ, L.gsProj ψ⟫_ℂ = 0 := by
    rw [gsProj, ← L.groundSubspace.inner_starProjection_left_eq_right]
    exact (Submodule.mem_orthogonal _ _).mp hψ _ (L.groundSubspace.starProjection_apply_mem _)
  exact inner_self_eq_zero.mp hself

theorem sub_gsProj_mem_orthogonal (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ψ - L.gsProj ψ ∈ L.groundSubspaceᗮ :=
  L.groundSubspace.sub_starProjection_mem_orthogonal ψ

theorem norm_sub_gsProj_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖ψ - L.gsProj ψ‖ ≤ ‖ψ‖ := by
  have hsub : ψ - L.gsProj ψ = L.groundSubspaceᗮ.starProjection ψ := by
    rw [Submodule.starProjection_orthogonal]
    rfl
  rw [hsub]
  exact L.groundSubspaceᗮ.norm_starProjection_apply_le ψ

theorem layerProj_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g)
    (r : Fin g) {ψ : H} (hψ : ψ ∈ L.groundSubspace) :
    L.layerProj r ψ = ψ := by
  rw [L.mem_groundSubspace_iff] at hψ
  refine listProd_eq_self_of_forall_eq fun A hA => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  change ψ - L.Q i ψ = ψ
  rw [hψ i, sub_zero]

theorem dlPrefix_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g) {ψ : H}, ψ ∈ L.groundSubspace → L.dlPrefix k hk ψ = ψ
  | 0, _, _, _ => rfl
  | k + 1, hk, ψ, hψ => by
    rw [dlPrefix]
    change L.layerProj ⟨k, hk⟩ (L.dlPrefix k (Nat.le_of_succ_le hk) ψ) = ψ
    rw [L.dlPrefix_eq_self_of_mem_groundSubspace k (Nat.le_of_succ_le hk) hψ,
      L.layerProj_eq_self_of_mem_groundSubspace ⟨k, hk⟩ hψ]

/-- The detectability operator fixes every frustration-free ground state. -/
theorem dlOp_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspace) : L.dlOp ψ = ψ :=
  L.dlPrefix_eq_self_of_mem_groundSubspace g (le_refl g) hψ

theorem adjoint_dlPrefix_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g) {ψ : H},
      ψ ∈ L.groundSubspace → ContinuousLinearMap.adjoint (L.dlPrefix k hk) ψ = ψ
  | 0, _, _, _ => by
    change star (1 : H →L[ℂ] H) _ = _
    rw [star_one]
    rfl
  | k + 1, hk, ψ, hψ => by
    change star (L.dlPrefix (k + 1) hk) ψ = ψ
    rw [dlPrefix, star_mul]
    change (star (L.dlPrefix k (Nat.le_of_succ_le hk)))
      ((star (L.layerProj ⟨k, hk⟩)) ψ) = ψ
    rw [(L.layerProj_isSelfAdjoint ⟨k, hk⟩).star_eq,
      L.layerProj_eq_self_of_mem_groundSubspace ⟨k, hk⟩ hψ]
    exact L.adjoint_dlPrefix_eq_self_of_mem_groundSubspace k (Nat.le_of_succ_le hk) hψ

/-- The adjoint `DL(H)†` also fixes every frustration-free ground state. -/
theorem adjoint_dlOp_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspace) : ContinuousLinearMap.adjoint L.dlOp ψ = ψ :=
  L.adjoint_dlPrefix_eq_self_of_mem_groundSubspace g (le_refl g) hψ

/-- The detectability operator maps `(groundSubspace)ᗮ` into itself. -/
theorem dlOp_mem_groundSubspace_orthogonal (L : LayeredProjectorHamiltonian H m g) {ψ : H}
    (hψ : ψ ∈ L.groundSubspaceᗮ) : L.dlOp ψ ∈ L.groundSubspaceᗮ := by
  rw [Submodule.mem_orthogonal] at hψ ⊢
  intro φ hφ
  rw [← ContinuousLinearMap.adjoint_inner_left L.dlOp ψ φ,
    L.adjoint_dlOp_eq_self_of_mem_groundSubspace hφ]
  exact hψ φ hφ

/-- Every power `DL(H)^ℓ` fixes the frustration-free ground subspace. -/
theorem dlOp_pow_eq_self_of_mem_groundSubspace (L : LayeredProjectorHamiltonian H m g)
    (ℓ : ℕ) {ψ : H} (hψ : ψ ∈ L.groundSubspace) : (L.dlOp ^ ℓ) ψ = ψ := by
  induction ℓ with
  | zero => rw [pow_zero]; rfl
  | succ ℓ ih =>
    rw [pow_succ']
    change L.dlOp ((L.dlOp ^ ℓ) ψ) = ψ
    rw [ih, L.dlOp_eq_self_of_mem_groundSubspace hψ]

/-- Every power `DL(H)^ℓ` maps `(groundSubspace)ᗮ` into itself. -/
theorem dlOp_pow_mem_groundSubspace_orthogonal (L : LayeredProjectorHamiltonian H m g)
    (ℓ : ℕ) {ψ : H} (hψ : ψ ∈ L.groundSubspaceᗮ) : (L.dlOp ^ ℓ) ψ ∈ L.groundSubspaceᗮ := by
  induction ℓ with
  | zero => rw [pow_zero]; exact hψ
  | succ ℓ ih =>
    rw [pow_succ']
    exact L.dlOp_mem_groundSubspace_orthogonal ih

/-- Decomposition `(DL(H)^ℓ - Π_GS) ψ = DL(H)^ℓ (ψ - Π_GS ψ)` for all `ℓ : ℕ`. -/
theorem dlOp_pow_sub_gsProj_apply (L : LayeredProjectorHamiltonian H m g) (ℓ : ℕ) (ψ : H) :
    (L.dlOp ^ ℓ - L.gsProj) ψ = (L.dlOp ^ ℓ) (ψ - L.gsProj ψ) := by
  change (L.dlOp ^ ℓ) ψ - L.gsProj ψ = (L.dlOp ^ ℓ) (ψ - L.gsProj ψ)
  rw [map_sub, L.dlOp_pow_eq_self_of_mem_groundSubspace ℓ (L.gsProj_apply_mem ψ)]

/-- **Sharp Detectability Lemma on `(groundSubspace)ᗮ`** ([AnshuAradVidick2016], Lemma 2):
for a frustration-free Hamiltonian with spectral gap `γ ≥ 0` on `(groundSubspace)ᗮ` and conflict
degree `≤ d ≤ g` (`0 < g`), every `ψ ∈ (groundSubspace)ᗮ` obeys
`‖DL(H) ψ‖² ≤ ‖ψ‖² / (γ / g² + 1)`. -/
theorem detectability_lemma_aav16_of_gap (L : LayeredProjectorHamiltonian H m g)
    (hg : 0 < g) {d : ℕ} (hdg : d ≤ g)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ L.groundSubspaceᗮ, γ * ‖φ‖ ^ 2 ≤ L.energy φ)
    {ψ : H} (hψ : ψ ∈ L.groundSubspaceᗮ) :
    ‖L.dlOp ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 / (γ / (g : ℝ) ^ 2 + 1) :=
  L.detectability_lemma_aav16 hg hdg hd hγ ψ
    (hgap (L.dlOp ψ) (L.dlOp_mem_groundSubspace_orthogonal hψ))

/-- Pointwise contraction bound on `(groundSubspace)ᗮ`. -/
theorem norm_dlOp_le_of_gap (L : LayeredProjectorHamiltonian H m g)
    (hg : 0 < g) {d : ℕ} (hdg : d ≤ g)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ L.groundSubspaceᗮ, γ * ‖φ‖ ^ 2 ≤ L.energy φ)
    {ψ : H} (hψ : ψ ∈ L.groundSubspaceᗮ) :
    ‖L.dlOp ψ‖ ≤ (1 / Real.sqrt (γ / (g : ℝ) ^ 2 + 1)) * ‖ψ‖ := by
  have hden : 0 < γ / (g : ℝ) ^ 2 + 1 := by positivity
  have hsq := L.detectability_lemma_aav16_of_gap hg hdg hd hγ hgap hψ
  have hrhs_nonneg : 0 ≤ (1 / Real.sqrt (γ / (g : ℝ) ^ 2 + 1)) * ‖ψ‖ := by positivity
  have hsq' : ‖L.dlOp ψ‖ ^ 2 ≤ ((1 / Real.sqrt (γ / (g : ℝ) ^ 2 + 1)) * ‖ψ‖) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hden.le, inv_mul_eq_div]
    exact hsq
  nlinarith [norm_nonneg (L.dlOp ψ)]

/-- **Sharp Detectability Lemma (spectral norm bound)** ([AnshuAradVidick2016], Lemma 2):
`‖DL(H) - Π_GS‖ ≤ 1 / √(γ / g² + 1)`. -/
theorem detectability_lemma_aav16_norm (L : LayeredProjectorHamiltonian H m g)
    (hg : 0 < g) {d : ℕ} (hdg : d ≤ g)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ L.groundSubspaceᗮ, γ * ‖φ‖ ^ 2 ≤ L.energy φ) :
    ‖L.dlOp - L.gsProj‖ ≤ 1 / Real.sqrt (γ / (g : ℝ) ^ 2 + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  have h1 : (L.dlOp - L.gsProj) ψ = L.dlOp (ψ - L.gsProj ψ) := by
    simpa only [pow_one] using L.dlOp_pow_sub_gsProj_apply 1 ψ
  rw [h1]
  exact (L.norm_dlOp_le_of_gap hg hdg hd hγ hgap (L.sub_gsProj_mem_orthogonal ψ)).trans
    (mul_le_mul_of_nonneg_left (L.norm_sub_gsProj_le ψ) (by positivity))

/-- **Iterated Sharp Detectability Lemma** ([AnshuAradVidick2016], Lemma 2):
for every `ℓ : ℕ`, `‖DL(H)^ℓ - Π_GS‖ ≤ (1 / √(γ / g² + 1))^ℓ`. -/
theorem detectability_lemma_aav16_pow_norm (L : LayeredProjectorHamiltonian H m g)
    (hg : 0 < g) {d : ℕ} (hdg : d ≤ g)
    (hd : ∀ i : Fin m, (conflictNeighbors L.Q i).card ≤ d)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ L.groundSubspaceᗮ, γ * ‖φ‖ ^ 2 ≤ L.energy φ) (ℓ : ℕ) :
    ‖L.dlOp ^ ℓ - L.gsProj‖ ≤ (1 / Real.sqrt (γ / (g : ℝ) ^ 2 + 1)) ^ ℓ := by
  have hpow_orth : ∀ k : ℕ, ∀ φ ∈ L.groundSubspaceᗮ,
      ‖(L.dlOp ^ k) φ‖ ≤ (1 / Real.sqrt (γ / (g : ℝ) ^ 2 + 1)) ^ k * ‖φ‖ := by
    intro k
    induction k with
    | zero =>
      intro φ _
      rw [pow_zero, pow_zero, one_mul]
      exact le_refl _
    | succ k ih =>
      intro φ hφ
      rw [pow_succ']
      change ‖L.dlOp ((L.dlOp ^ k) φ)‖ ≤ _
      have hstep := L.norm_dlOp_le_of_gap hg hdg hd hγ hgap
        (L.dlOp_pow_mem_groundSubspace_orthogonal k hφ)
      have hih := ih φ hφ
      have hle := hstep.trans (mul_le_mul_of_nonneg_left hih (by positivity))
      simpa only [pow_succ', mul_assoc] using hle
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
  rw [L.dlOp_pow_sub_gsProj_apply ℓ ψ]
  exact (hpow_orth ℓ (ψ - L.gsProj ψ) (L.sub_gsProj_mem_orthogonal ψ)).trans
    (mul_le_mul_of_nonneg_left (L.norm_sub_gsProj_le ψ) (by positivity))

end GroundSubspace

/-! ### Sharp converse disturbance bounds -/

section Converse

private def dlPrefixList (L : LayeredProjectorHamiltonian H m g) :
    (k : ℕ) → k ≤ g → List (Fin g)
  | 0, _ => []
  | k + 1, hk => ⟨k, hk⟩ :: L.dlPrefixList k (Nat.le_of_succ_le hk)

private theorem dlPrefix_eq_listProd (L : LayeredProjectorHamiltonian H m g) :
    ∀ (k : ℕ) (hk : k ≤ g),
      L.dlPrefix k hk = ((L.dlPrefixList k hk).map L.layerProj).prod
  | 0, _ => rfl
  | k + 1, hk => by
    rw [dlPrefix, dlPrefixList, List.map_cons, List.prod_cons,
      L.dlPrefix_eq_listProd k (Nat.le_of_succ_le hk)]

private theorem dlPrefixList_sum (L : LayeredProjectorHamiltonian H m g) (f : Fin g → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ g),
      ((L.dlPrefixList k hk).map f).sum =
        ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k), f r
  | 0, _ => by
    simp only [dlPrefixList, List.map_nil, List.sum_nil, Nat.not_lt_zero, Finset.filter_false,
      Finset.sum_empty]
  | k + 1, hk => by
    rw [dlPrefixList, List.map_cons, List.sum_cons, fin_filter_lt_succ hk,
      Finset.sum_insert (not_mem_fin_filter_lt hk),
      L.dlPrefixList_sum f k (Nat.le_of_succ_le hk)]

private theorem norm_sq_one_sub_dlPrefix_le (L : LayeredProjectorHamiltonian H m g) (ψ : H)
    (k : ℕ) (hk : k ≤ g) :
    ‖(1 - L.dlPrefix k hk) ψ‖ ^ 2 ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k), ‖(1 - L.layerProj r) ψ‖ ^ 2 := by
  rw [L.dlPrefix_eq_listProd k hk]
  have h1 := norm_sq_one_sub_listProd_le (L := (L.dlPrefixList k hk).map L.layerProj)
    (fun A hA => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hA
      exact L.layerProj_isIdemp r)
    (fun A hA => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hA
      exact L.layerProj_isSelfAdjoint r)
    ψ
  rw [List.map_map] at h1
  exact h1.trans_eq (L.dlPrefixList_sum (fun r => ‖(1 - L.layerProj r) ψ‖ ^ 2) k hk)

private theorem sum_norm_sq_one_sub_layerProj_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ∑ r : Fin g, ‖(1 - L.layerProj r) ψ‖ ^ 2 ≤ L.energy ψ := by
  calc ∑ r : Fin g, ‖(1 - L.layerProj r) ψ‖ ^ 2
      ≤ ∑ r : Fin g, ∑ i ∈ Finset.univ.filter (fun i : Fin m => L.layer i = r), ‖L.Q i ψ‖ ^ 2 :=
        Finset.sum_le_sum fun r _ => L.norm_sq_one_sub_layerProj_le r ψ
    _ = ∑ i : Fin m, ‖L.Q i ψ‖ ^ 2 :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = L.energy ψ := (L.energy_eq_sum_norm_sq ψ).symm

/-- **Sharp Converse Detectability Bound**: `‖(I - DL(H)) ψ‖² ≤ energy(ψ)`. -/
theorem detectability_lemma_converse (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖(1 - L.dlOp) ψ‖ ^ 2 ≤ L.energy ψ := by
  have h1 := L.norm_sq_one_sub_dlPrefix_le ψ g (le_refl g)
  have hfilt : Finset.univ.filter (fun r : Fin g => r.val < g) = Finset.univ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r.isLt]
  rw [hfilt] at h1
  exact h1.trans (L.sum_norm_sq_one_sub_layerProj_le ψ)

/-- Square-root norm-drop converse: `‖ψ‖² - ‖DL(H) ψ‖² ≤ 2 ‖ψ‖ √(energy(ψ))`. -/
theorem norm_sq_sub_norm_sq_dlOp_le_sqrt (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2 ≤ 2 * ‖ψ‖ * Real.sqrt (L.energy ψ) := by
  have hconv := L.detectability_lemma_converse ψ
  have hnorm_sub : ‖(1 - L.dlOp) ψ‖ ≤ Real.sqrt (L.energy ψ) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hconv
  have hdiff : ‖ψ‖ - ‖L.dlOp ψ‖ ≤ Real.sqrt (L.energy ψ) := by
    have hrev : ‖ψ‖ - ‖L.dlOp ψ‖ ≤ ‖ψ - L.dlOp ψ‖ := norm_sub_norm_le ψ (L.dlOp ψ)
    exact hrev.trans hnorm_sub
  have hsum : ‖ψ‖ + ‖L.dlOp ψ‖ ≤ 2 * ‖ψ‖ := by linarith [L.norm_dlOp_le ψ]
  have hdiff_nonneg : 0 ≤ ‖ψ‖ - ‖L.dlOp ψ‖ := by linarith [L.norm_dlOp_le ψ]
  calc ‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2
      = (‖ψ‖ + ‖L.dlOp ψ‖) * (‖ψ‖ - ‖L.dlOp ψ‖) := by ring
    _ ≤ (2 * ‖ψ‖) * Real.sqrt (L.energy ψ) :=
        mul_le_mul hsum hdiff hdiff_nonneg (by positivity)

private theorem norm_sq_sub_norm_sq_dlPrefix_le (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ∀ (k : ℕ) (hk : k ≤ g),
      ‖ψ‖ ^ 2 - ‖L.dlPrefix k hk ψ‖ ^ 2 ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin g => r.val < k),
          ((r.val + 1 : ℕ) : ℝ) *
            ∑ s ∈ Finset.univ.filter (fun s : Fin g => s.val ≤ r.val),
              ‖(1 - L.layerProj s) ψ‖ ^ 2
  | 0, _ => by
    rw [dlPrefix]
    change ‖ψ‖ ^ 2 - ‖ψ‖ ^ 2 ≤ _
    simp only [sub_self, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, le_refl]
  | k + 1, hk => by
    let r₀ : Fin g := ⟨k, hk⟩
    have hpyth := norm_sq_eq_proj_add_one_sub (L.layerProj_isIdemp r₀)
      (L.layerProj_isSelfAdjoint r₀) (L.dlPrefix k (Nat.le_of_succ_le hk) ψ)
    have hfilt : Finset.univ.filter (fun s : Fin g => s.val ≤ k) =
        insert r₀ (Finset.univ.filter (fun s : Fin g => s.val < k)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, r₀]
      constructor
      · intro h
        rcases Nat.lt_or_eq_of_le h with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · exact le_refl k
        · exact le_of_lt hlt
    have hnotmem : r₀ ∉ Finset.univ.filter (fun s : Fin g => s.val < k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀, Nat.lt_irrefl,
        not_false_eq_true]
    have hstep_sq : ‖(1 - L.layerProj r₀) (L.dlPrefix k (Nat.le_of_succ_le hk) ψ)‖ ^ 2 ≤
        ((k + 1 : ℕ) : ℝ) *
          ∑ s ∈ Finset.univ.filter (fun s : Fin g => s.val ≤ k), ‖(1 - L.layerProj s) ψ‖ ^ 2 := by
      rw [hfilt, Finset.sum_insert hnotmem]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · change ‖(1 - L.layerProj r₀) ψ‖ ^ 2 ≤ _
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero, zero_add,
          Nat.cast_one, one_mul, le_refl]
      · have hdecomp : (1 - L.layerProj r₀) (L.dlPrefix k (Nat.le_of_succ_le hk) ψ) =
            (1 - L.layerProj r₀) ψ -
            (1 - L.layerProj r₀) ((1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ) := by
          rw [← map_sub]
          congr 1
          change L.dlPrefix k (Nat.le_of_succ_le hk) ψ =
            ψ - (ψ - L.dlPrefix k (Nat.le_of_succ_le hk) ψ)
          abel
        have htri : ‖(1 - L.layerProj r₀) (L.dlPrefix k (Nat.le_of_succ_le hk) ψ)‖ ≤
            ‖(1 - L.layerProj r₀) ψ‖ + ‖(1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ‖ := by
          rw [hdecomp]
          linarith [norm_sub_le ((1 - L.layerProj r₀) ψ)
              ((1 - L.layerProj r₀) ((1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ)),
            norm_proj_le (one_sub_isIdemp (L.layerProj_isIdemp r₀))
              (one_sub_isSelfAdjoint (L.layerProj_isSelfAdjoint r₀))
              ((1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ)]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : (‖(1 - L.layerProj r₀) ψ‖ +
              ‖(1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ‖) ^ 2 ≤
            2 * (‖(1 - L.layerProj r₀) ψ‖ ^ 2 +
              ‖(1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ‖ ^ 2) := by
          nlinarith [sq_nonneg (‖(1 - L.layerProj r₀) ψ‖ -
            ‖(1 - L.dlPrefix k (Nat.le_of_succ_le hk)) ψ‖)]
        have hpref := L.norm_sq_one_sub_dlPrefix_le ψ k (Nat.le_of_succ_le hk)
        have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          have : 2 ≤ k + 1 := by omega
          exact_mod_cast this
        have hsum_nonneg : 0 ≤ ‖(1 - L.layerProj r₀) ψ‖ ^ 2 +
            ∑ s ∈ Finset.univ.filter (fun s : Fin g => s.val < k),
              ‖(1 - L.layerProj s) ψ‖ ^ 2 :=
          add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        nlinarith
    have hih := L.norm_sq_sub_norm_sq_dlPrefix_le ψ k (Nat.le_of_succ_le hk)
    rw [fin_filter_lt_succ hk, Finset.sum_insert (not_mem_fin_filter_lt hk)]
    have hstep_eq : L.dlPrefix (k + 1) hk ψ =
        L.layerProj r₀ (L.dlPrefix k (Nat.le_of_succ_le hk) ψ) := rfl
    rw [hstep_eq]
    linarith

/-- Linear norm-drop converse: `‖ψ‖² - ‖DL(H) ψ‖² ≤ (g (g + 1) / 2) · energy(ψ)`
(sharp at `g = 1`, where it equals `energy(ψ)`). -/
theorem norm_sq_sub_norm_sq_dlOp_le_linear (L : LayeredProjectorHamiltonian H m g) (ψ : H) :
    ‖ψ‖ ^ 2 - ‖L.dlOp ψ‖ ^ 2 ≤ ((g * (g + 1) : ℝ) / 2) * L.energy ψ := by
  have h1 := L.norm_sq_sub_norm_sq_dlPrefix_le ψ g (le_refl g)
  have hfilt : Finset.univ.filter (fun r : Fin g => r.val < g) = Finset.univ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r.isLt]
  rw [hfilt] at h1
  have hsum_tri : ∑ r : Fin g, ((r.val + 1 : ℕ) : ℝ) = (g * (g + 1) : ℝ) / 2 := by
    have hnat_aux : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hnat : 2 * ∑ r : Fin g, (r.val + 1) = g * (g + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) g]
      exact hnat_aux g
    have hcast : (2 : ℝ) * ∑ r : Fin g, ((r.val + 1 : ℕ) : ℝ) = (g * (g + 1) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hbound : ∑ r : Fin g, ((r.val + 1 : ℕ) : ℝ) *
      ∑ s ∈ Finset.univ.filter (fun s : Fin g => s.val ≤ r.val),
        ‖(1 - L.layerProj s) ψ‖ ^ 2 ≤
      ((g * (g + 1) : ℝ) / 2) * ∑ s : Fin g, ‖(1 - L.layerProj s) ψ‖ ^ 2 := by
    calc ∑ r : Fin g, ((r.val + 1 : ℕ) : ℝ) *
          ∑ s ∈ Finset.univ.filter (fun s : Fin g => s.val ≤ r.val),
            ‖(1 - L.layerProj s) ψ‖ ^ 2
        ≤ ∑ r : Fin g, ((r.val + 1 : ℕ) : ℝ) * ∑ s : Fin g, ‖(1 - L.layerProj s) ψ‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = (∑ r : Fin g, ((r.val + 1 : ℕ) : ℝ)) * ∑ s : Fin g, ‖(1 - L.layerProj s) ψ‖ ^ 2 :=
          (Finset.sum_mul _ _ _).symm
      _ = ((g * (g + 1) : ℝ) / 2) * ∑ s : Fin g, ‖(1 - L.layerProj s) ψ‖ ^ 2 := by
          rw [hsum_tri]
  exact (h1.trans hbound).trans
    (mul_le_mul_of_nonneg_left (L.sum_norm_sq_one_sub_layerProj_le ψ) (by positivity))

end Converse

end LayeredProjectorHamiltonian

end Cslib.Quantum
