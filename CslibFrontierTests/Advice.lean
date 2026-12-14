/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Complexity.Classes.Advice.LogSpace
import CslibFrontier.Computability.Complexity.Classes.BPP.Reduction
import CslibFrontier.Computability.Complexity.Classes.NP.Advice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

/-!
# Polynomial advice clients

Prefix substitution preserves live suffix inputs, including empty prefixes and suffixes.
The empty and full languages inhabit the advice class using actual constant-time deciders.
-/

namespace CslibFrontierTests.Advice

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

example (x : BitString 2) (r : BitString 2) :
    (substitute (prependInputs (fun _ : Fin 1 => true)) ![false, true]) 0 = true ∧
    (substitute (prependInputs (fun _ : Fin 1 => true)) ![false, true]) 1 = false ∧
    substitute (prependInputs (n := 2) Fin.elim0) x = x ∧
    substitute (prependInputs (n := 0) r) Fin.elim0 = r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [substitute_prependInputs]
    rfl
  · rw [substitute_prependInputs]
    rfl
  · rw [substitute_prependInputs]
    ext i
    fin_cases i <;> rfl
  · rw [substitute_prependInputs]
    ext i
    fin_cases i <;> rfl

private theorem top_mem_advice : (⊤ : Language Bool) ∈ PAdvice := by
  refine ⟨fun _ => [], (by change PolynomiallyBounded fun _ : ℕ => 0; fun_prop),
    Set.univ, ?_, fun _ => Iff.rfl⟩
  exact ⟨fun _ => true, ComputableInPolyTime.const _, fun _ => by simp⟩

private theorem zero_mem_advice : (0 : Language Bool) ∈ PAdvice := by
  refine ⟨fun _ => [true], (by change PolynomiallyBounded fun _ : ℕ => 1; fun_prop),
    ∅, ?_, fun _ => Iff.rfl⟩
  exact ⟨fun _ => false, ComputableInPolyTime.const _, fun _ => by simp⟩

example :
    (⊤ : Language Bool) ∈ PPoly ∧
    (0 : Language Bool) ∈ PPoly ∧
    (⊤ : Language Bool) ∈ PAdvice ∧
    (0 : Language Bool) ∈ PAdvice :=
  ⟨PAdvice_subset_PPoly top_mem_advice,
    PAdvice_subset_PPoly zero_mem_advice,
    PPoly_eq_PAdvice ▸ PPoly.of_advice PPoly.top_mem (fun _ => [])
      (by change PolynomiallyBounded fun _ : ℕ => 0; fun_prop) (fun _ => Iff.rfl),
    PPoly_subset_PAdvice PPoly.zero_mem⟩

/-! ### Generic `enc`-indexed `WithAdvice` across `P`, `NP`, `BPP`, `L`, `NL` -/

section GenericOperator

open Cslib.Complexity

-- `WithAdvice` works on arbitrary `enc : α ↪ List Bool` (here `encNat`) across `P`, `NP`, `BPP`,
-- `L`, and `NL`, with zero advice recovering each base class via `simp` / `scoped grind`.
example :
    WithAdvice P encNat (fun _ => 0) = P encNat ∧
    WithAdvice NP encNat (fun _ => 0) = NP encNat ∧
    WithAdvice BPP encNat (fun _ => 0) = BPP encNat ∧
    WithAdvice L encNat (fun _ => 0) = L encNat ∧
    WithAdvice NL encNat (fun _ => 0) = NL encNat := by
  simp

example (length : ℕ → ℕ) :
    P encNat ⊆ WithAdvice P encNat length ∧
    NP encNat ⊆ WithAdvice NP encNat length ∧
    BPP encNat ⊆ WithAdvice BPP encNat length ∧
    L encNat ⊆ WithAdvice L encNat length ∧
    NL encNat ⊆ WithAdvice NL encNat length :=
  ⟨P_subset_WithAdvice encNat length,
    NP_subset_WithAdvice encNat length,
    BPP_subset_WithAdvice encNat length,
    L_subset_WithAdvice encNat length,
    NL_subset_WithAdvice encNat length⟩

example :
    P encNat ⊆ WithPolyAdvice P encNat ∧
    NP encNat ⊆ NPPoly encNat ∧
    BPP encNat ⊆ WithPolyAdvice BPP encNat ∧
    L encNat ⊆ WithPolyAdvice L encNat ∧
    NL encNat ⊆ WithPolyAdvice NL encNat :=
  ⟨P_subset_WithPolyAdvice encNat,
    NP_subset_NPPoly,
    BPP_subset_WithPolyAdvice encNat,
    L_subset_WithPolyAdvice encNat,
    NL_subset_WithPolyAdvice encNat⟩

example (length : ℕ → ℕ) :
    WithAdvice L encNat length ⊆ WithAdvice P encNat length ∧
    WithAdvice P encNat length ⊆ WithAdvice NP encNat length ∧
    WithAdvice P encNat length ⊆ WithAdvice BPP encNat length ∧
    WithPolyAdvice L encNat ⊆ WithPolyAdvice P encNat :=
  ⟨WithAdvice.mono_class L_subset_P,
    WithAdvice.mono_class P_subset_NP,
    WithAdvice.mono_class P_subset_BPP,
    WithPolyAdvice.mono_class L_subset_P⟩

example (A : Set ℕ) (hP : A ∈ P encNat) :
    Aᶜ ∈ WithAdvice P encNat (fun _ => 1) ∧
    Aᶜ ∈ WithPolyAdvice P encNat ∧
    Aᶜ ∈ WithAdvice BPP encNat (fun _ => 1) ∧
    Aᶜ ∈ WithPolyAdvice BPP encNat :=
  ⟨compl_mem_WithAdvice_P (P_subset_WithAdvice encNat (fun _ => 1) hP),
    compl_mem_WithPolyAdvice_P (P_subset_WithPolyAdvice encNat hP),
    compl_mem_WithAdvice_BPP (BPP_subset_WithAdvice encNat (fun _ => 1) (P_subset_BPP hP)),
    compl_mem_WithPolyAdvice_BPP (BPP_subset_WithPolyAdvice encNat (P_subset_BPP hP))⟩

example (A : Set ℕ) (h : A ∈ WithAdvice P encNat (fun _ => 1)) :
    A ∈ WithAdvice P encNat (fun n => n + 1) :=
  WithAdvice_P_mono encNat (.const 1) (fun _ => by omega) h

example (A : Set ℕ) (h : A ∈ P encNat) : A ∈ WithPolyAdvice P encNat :=
  subset_WithPolyAdvice (C := P)
    (fun _ ⟨v, hv, hvA⟩ => ⟨fun p => v p.2, hv.comp (.snd encBits encNat), fun p => hvA p.2⟩) h

example (length : ℕ → ℕ) (A : Set (List Bool)) :
    (A ∈ PWithAdvice length ↔ A ∈ WithAdvice P encBits length) ∧
    (A ∈ WithAdvice P encBits length ↔
      ∃ advice : ℕ → List Bool, (∀ n, (advice n).length = length n) ∧
        ∃ B ∈ P (encProd encBits encBits), ∀ x, x ∈ A ↔ (advice (encBits x).length, x) ∈ B) ∧
    (A ∈ WithPolyAdvice P encBits ↔
      ∃ advice : ℕ → List Bool, PolynomiallyBounded (fun n => (advice n).length) ∧
        ∃ B ∈ P (encProd encBits encBits), ∀ x, x ∈ A ↔ (advice (encBits x).length, x) ∈ B) :=
  ⟨by rw [PWithAdvice_eq_WithAdvice], mem_WithAdvice_iff, mem_WithPolyAdvice_iff⟩

/-! ### Input-length-clocked advice vs. pair-input advice -/

example :
    PWithInputClockedAdvice encNat (fun _ => 0) = P encNat ∧
    WithAdvice P encNat (fun n => n + 1) = PWithInputClockedAdvice encNat (fun n => n + 1) ∧
    PWithAdvice (fun n => n + 1) = PWithInputClockedAdvice encBits (fun n => n + 1) :=
  ⟨PWithInputClockedAdvice_zero_eq_P encNat,
    WithAdvice_P_eq_PWithInputClockedAdvice encNat (by fun_prop),
    PWithAdvice_eq_PWithInputClockedAdvice (by fun_prop)⟩

example (length : ℕ → ℕ) :
    P encNat ⊆ PWithInputClockedAdvice encNat length ∧
    PWithInputClockedAdvice encNat length ⊆ WithAdvice P encNat length ∧
    PWithInputClockedAdvice encNat length ⊆ WithPolyAdvice P encNat :=
  ⟨P_subset_PWithInputClockedAdvice encNat length,
    PWithInputClockedAdvice_subset_WithAdvice encNat length,
    PWithInputClockedAdvice_subset_WithPolyAdvice encNat length⟩

example {length : ℕ → ℕ}
    (hsuper : ∀ p : ℕ → ℕ, PolynomiallyBounded p → ∃ N, ∀ n ≥ N, p n ≤ length n)
    {A : Set ℕ} (v : ℕ × List Bool → Bool) (t s : ℕ → ℕ)
    (ht : PolynomiallyBounded t) (hs : PolynomiallyBounded s)
    (hv : ComputableInTimeAndSpace v (encProd encNat encBits) encBool
      (fun p => t (encNat p.1).length) (fun p => s (encNat p.1).length))
    (hA : ∀ a, a ∈ A ↔ v (a, List.replicate (length (encNat a).length) false) = true) :
    A ∈ P encNat ∧ PWithInputClockedAdvice encNat length = WithPolyAdvice P encNat :=
  ⟨mem_P_of_PWithInputClockedAdvice_zeroAdvice hsuper v t s ht hs hv hA,
    PWithInputClockedAdvice_eq_WithPolyAdvice_of_superpoly encNat hsuper⟩

end GenericOperator

end CslibFrontierTests.Advice
