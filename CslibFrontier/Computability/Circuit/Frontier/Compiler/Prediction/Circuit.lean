/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Prediction.Shift
public import Cslib.Computability.Circuit.Basic
import CslibFrontier.Computability.Circuit.Boolean.BitListSynthesis

/-!
# A Boolean circuit for the signed register

The predictor is evaluated once and its outputs remain available through every stage.
For each block a row computes the validity bits for capacities zero through `d` and the
`d` payloads. Each new bit uses at most seven binary gates, independent of the capacity.
The final output lists the payloads and a single acceptance bit.
-/

namespace Cslib.Circuits.Frontier.Compiler.Prediction

open Boolean.BitListSynthesis (full_bin_mem synthesis_mux)

private abbrev B2 : Interpretation (fullSignature 2 Bool) Bool :=
  fullInterpretation (k := 2)

private abbrev Row (d : ℕ) (I : Type*) := Fin (d + 1) ⊕ Fin d × I

private def row {k : ℕ} {I : Type*} (d : ℕ) (pad : I → Bool) (x : Fin k → I → Bool)
    (p : Fin k → Bool) (g : Fin k → Bool → Bool) : Row d I → Bool :=
  Sum.elim (fun j => fits p g j) fun ji => slot pad x g ji.1 ji.2

private theorem synthesis_mux_of {n a b : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {w u v : (Fin n → Bool) → Bool} (hw : w ∈ s)
    (hu : Synthesis B2 s {u} a) (hv : Synthesis B2 s {v} b) :
    Synthesis B2 s {fun z => if w z then u z else v z} (a + b + 3) :=
  (hu.union hv).trans (synthesis_mux (Set.mem_union_left _ hw)
    (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    (Set.mem_union_right _ (Set.mem_union_left _ rfl)))

private theorem row_synthesis {n k d : ℕ} {I : Type*} {s : Set ((Fin n → Bool) → Bool)}
    (pad : I → Bool) (x : (Fin n → Bool) → Fin (k + 1) → I → Bool)
    (p : (Fin n → Bool) → Fin (k + 1) → Bool) (g : (Fin n → Bool) → Fin (k + 1) → Bool → Bool)
    (hx : ∀ i, (fun z => x z 0 i) ∈ s) (hp : (fun z => p z 0) ∈ s)
    (hg : ∀ b, (fun z => g z 0 b) ∈ s)
    (hr : ∀ a, (fun z => row d pad (Fin.tail (x z)) (Fin.tail (p z)) (Fin.tail (g z)) a) ∈ s)
    (a : Row d I) :
    Synthesis B2 s {fun z => row d pad (x z) (p z) (g z) a} 7 := by
  have skip := full_bin_mem (hg true) hp (fun b r => !b && r)
  have take := full_bin_mem (hg true) hp (fun b r => !b || r)
  rcases a with j | ⟨⟨v, hv⟩, i⟩
  · cases j using Fin.cases with
    | zero =>
      exact (synthesis_mux_of (hg false) (Synthesis.full_const false)
        (skip.full_binary (Synthesis.of_mem (hr (.inl 0))) (· && ·))).mono .rfl .rfl (by decide)
    | succ j =>
      exact synthesis_mux_of (hg false)
        (take.full_binary (Synthesis.of_mem (hr (.inl j.castSucc))) (· && ·))
        (skip.full_binary (Synthesis.of_mem (hr (.inl j.succ))) (· && ·))
  · have old := Synthesis.of_mem (I := B2) (hr (.inr (⟨v, hv⟩, i)))
    cases v with
    | zero =>
      simp only [row, Sum.elim_inr, slot, ite_apply]
      have pick := full_bin_mem (hg true) (hx i) (fun b r => if b then pad i else r)
      exact (synthesis_mux_of (hg false) pick old).mono .rfl .rfl (by decide)
    | succ v =>
      simp only [row, Sum.elim_inr, slot, ite_apply]
      exact (synthesis_mux_of (hg false) (Synthesis.of_mem (hr (.inr (⟨v, by lia⟩, i)))) old).mono
        .rfl .rfl (by decide)

private theorem rows_synthesis {n k d : ℕ} {I : Type*} [Fintype I]
    {s : Set ((Fin n → Bool) → Bool)} (pad : I → Bool)
    (x : (Fin n → Bool) → Fin k → I → Bool) (p : (Fin n → Bool) → Fin k → Bool)
    (g : (Fin n → Bool) → Fin k → Bool → Bool)
    (hx : ∀ j i, (fun z => x z j i) ∈ s) (hp : ∀ j, (fun z => p z j) ∈ s)
    (hg : ∀ j b, (fun z => g z j b) ∈ s) :
    Synthesis B2 s
      (Set.range fun a : Row d I => fun z => row d pad (x z) (p z) (g z) a)
      (Fintype.card (Row d I) * (1 + k * 7)) := by
  induction k with
  | zero =>
    refine (Synthesis.family _ (fun _ => 1) ?_).mono .rfl .rfl (by simp)
    rintro (j | ⟨j, i⟩)
    · exact Synthesis.full_const true
    · exact Synthesis.full_const (pad i)
  | succ k ih =>
    refine ((ih (fun z => Fin.tail (x z)) (fun z => Fin.tail (p z)) (fun z => Fin.tail (g z))
      (fun j => hx j.succ) (fun j => hp j.succ) (fun j => hg j.succ)).trans
      (Synthesis.family _ (fun _ => 7) (row_synthesis pad x p g
        (fun i => Set.mem_union_left _ (hx 0 i)) (Set.mem_union_left _ (hp 0))
        (fun b => Set.mem_union_left _ (hg 0 b)) (fun a => Set.mem_union_right _ ⟨a, rfl⟩)))).mono
      .rfl .rfl ?_
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.succ_mul, ← add_assoc 1, Nat.mul_add _ _ 7]
    lia

/-- Realize the signed register using one copy of a full binary predictor. The input
and output equivalences cost no gates. The input indices of the blocks may overlap.
Each guess has two bits, selection and sign, indexed by false and true respectively. -/
public theorem exists_shift_circuit {n k a b : ℕ} {I : Type*} [Fintype I]
    (c : Circuit (fullSignature 2 Bool) n k) (d : ℕ) (pad : I → Bool)
    (index : Fin k → I → Fin n) (input : Fin n ⊕ Fin k × Bool ≃ Fin a)
    (output : Fin d × I ⊕ Unit ≃ Fin b) :
    ∃ v : Circuit (fullSignature 2 Bool) a b,
      v.size ≤ c.size + (d + 1 + d * Fintype.card I) * (1 + k * 7) ∧
      ∀ (z : Fin a → Bool),
        let x := fun i => z (input (.inl i))
        let g := fun j r => z (input (.inr (j, r)))
        v.eval fullInterpretation z ∘ output =
          Sum.elim (fun ji => slot pad (fun j i => x (index j i)) g ji.1 ji.2)
            (fun _ => fits (c.eval fullInterpretation x) g d) := by
  let c' := c.mapInputs (fun i => input (.inl i))
  have hraw (i : Fin a) : (fun z : Fin a → Bool => z i) ∈ available B2 c'.program :=
    inputs_subset_available c'.program ⟨i, rfl⟩
  have hpred (j : Fin k) :
      (fun z => c.eval fullInterpretation (fun i => z (input (.inl i))) j) ∈
        available B2 c'.program :=
    ⟨c'.outputs j, funext fun z => congrFun (c.eval_mapInputs _ fullInterpretation z) j⟩
  obtain ⟨g₂, p₂, hg₂, _, hout⟩ := rows_synthesis (d := d) pad
    (fun z j i => z (input (.inl (index j i))))
    (fun z => c.eval fullInterpretation (fun i => z (input (.inl i))))
    (fun z j r => z (input (.inr (j, r))))
    (fun j i => hraw (input (.inl (index j i)))) hpred (fun j r => hraw (input (.inr (j, r))))
    c'.size c'.program Set.Subset.rfl
  choose wires hw using fun r => mem_available.mp (hout ⟨r, rfl⟩)
  refine ⟨⟨p₂, Sum.elim (fun ji => wires (.inr ji))
    (fun _ => wires (.inl (.last d))) ∘ output.symm⟩, by simpa [Row, c'] using hg₂, fun z => ?_⟩
  funext o
  simp only [Circuit.eval, Function.comp_apply, Equiv.symm_apply_apply]
  cases o with
  | inl ji => exact hw (.inr ji) z
  | inr => exact hw (.inl (.last d)) z

end Cslib.Circuits.Frontier.Compiler.Prediction
