/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.SingleQubitLayer
public import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Tactic.NormNum

/-!
# Depth-2 `QAC⁰` circuit definitions and clean `Parity_n` / `Fanout_n` specifications

This module defines the multi-qubit `CZ` gate (`Cslib.Quantum.multiCZ`, `Cslib.Quantum.czOn`),
disjoint multi-qubit `CZ` layers (`Cslib.Quantum.QACLayer`), depth-2 `QAC⁰` circuits
(`Cslib.Quantum.Depth2QAC`), and exact clean unitary specifications for `Parity_n` and `Fanout_n` on
`n + 1 + a` qubits (`Cslib.Quantum.CleanlyComputesParity`, `Cslib.Quantum.CleanlyComputesFanout`).

## Main definitions

* `Cslib.Quantum.multiCZ`, `Cslib.Quantum.czOn`: unbounded-fanin multi-qubit `CZ` gates.
* `Cslib.Quantum.QACLayer`, `Cslib.Quantum.QACLayer.unitary`: a single layer of pairwise-disjoint
  nonempty multi-qubit `CZ` gates and its diagonal unitary matrix.
* `Cslib.Quantum.Depth2QAC`, `Cslib.Quantum.Depth2QAC.unitary`, `Cslib.Quantum.Depth2QAC.eval`:
  depth-2 `QAC⁰` circuits `W₃ · L₂ · W₂ · L₁ · W₁`.
* `Cslib.Quantum.parityInput`: basis string `|x, b, 0^a⟩` with `n` inputs, `1` target/control bit,
  and `a` clean ancillas.
* `Cslib.Quantum.CleanlyComputesParity`, `Cslib.Quantum.CleanlyComputesFanout`: clean unitary
  specifications for `Parity_n` and `Fanout_n`.

## Main results

* `Cslib.Quantum.multiCZ_apply`, `Cslib.Quantum.czOn_apply`: diagonal matrix entries of multi-qubit
  `CZ` gates.
* `Cslib.Quantum.place_multiCZ_eq_czOn`: placing `multiCZ k` along an embedding `e` equals
  `czOn (Finset.univ.image e)`.
* `Cslib.Quantum.QACLayer.unitary_apply_eq_prod`: diagonal matrix entries of a `QACLayer` as a
  product of its block `czOn` entries.

## Implementation notes

`multiCZ`, `czOn`, and `QACLayer.unitary` are constructed as diagonal matrices of `±1` signs and
kept opaque behind their entry lemmas (`multiCZ_apply`, `czOn_apply`,
`QACLayer.unitary_apply_eq_prod`). By contrast, `Depth2QAC.unitary`, `Depth2QAC.eval`,
`parityInput`, `CleanlyComputesParity`, and `CleanlyComputesFanout` are `@[expose]`d so clients
can unfold circuit actions directly. The wire layout places the `n` input/target bits on wires
`0..n-1`, the control/parity bit on wire `n`, and the `a` clean ancillas on wires `n+1..n+a`.

## References

* [D. Padé, S. Fenner, D. Grier, T. Thierauf, *Depth-2 QAC circuits cannot simulate quantum
  parity*][PadeFennerGrierThierauf2020]
* [Y. Shi, *Both Toffoli and Controlled-NOT need little help to do universal quantum
  computation*][Shi2003]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum

open Matrix Finset

variable {N k : ℕ}

private lemma diag_sign_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hstar : ∀ x, star (d x) = d x) (hsq : ∀ x, d x * d x = 1) :
    Matrix.diagonal d ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have h1 : (fun x => d x * star (d x)) = fun _ => (1 : ℂ) :=
    funext fun x => by rw [hstar x, hsq x]
  change Matrix.diagonal (fun x => d x * star (d x)) = 1
  rw [h1, Matrix.diagonal_one]

/-- The `k`-qubit multi-controlled-`Z` gate `CZ_k = I - 2 |1^k⟩⟨1^k|`. -/
noncomputable def multiCZ (k : ℕ) : Gate k :=
  ⟨Matrix.diagonal (fun z : Fin k → Bool => if ∀ i, z i = true then (-1 : ℂ) else 1),
    diag_sign_mem_unitary _
      (fun z => by split_ifs <;> simp)
      (fun z => by split_ifs <;> norm_num)⟩

/-- Matrix entries of `multiCZ k`: diagonal with `-1` on `|1^k⟩` and `1` elsewhere. -/
theorem multiCZ_apply (k : ℕ) (y x : Fin k → Bool) :
    (multiCZ k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
      if y = x then (if ∀ i, y i = true then (-1 : ℂ) else 1) else 0 :=
  Matrix.diagonal_apply _ y x

/-- Multi-qubit `CZ` acting on the qubit subset `S ⊆ Fin N`. -/
noncomputable def czOn (S : Finset (Fin N)) : unitaryGroup (Fin N → Bool) ℂ :=
  ⟨Matrix.diagonal (fun z : Fin N → Bool => if ∀ q ∈ S, z q = true then (-1 : ℂ) else 1),
    diag_sign_mem_unitary _
      (fun z => by split_ifs <;> simp)
      (fun z => by split_ifs <;> norm_num)⟩

/-- Matrix entries of `czOn S`: diagonal with `-1` when all qubits in `S` are `true`. -/
theorem czOn_apply (S : Finset (Fin N)) (y x : Fin N → Bool) :
    (czOn S : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if y = x then (if ∀ q ∈ S, y q = true then (-1 : ℂ) else 1) else 0 :=
  Matrix.diagonal_apply _ y x

/-- Placing `multiCZ k` on wires `e : Fin k ↪ Fin N` produces `czOn (Finset.univ.image e)`. -/
theorem place_multiCZ_eq_czOn (e : Fin k ↪ Fin N) :
    place e (multiCZ k) = czOn (Finset.univ.image e) := by
  apply Subtype.ext
  ext y x
  rw [place_apply, multiCZ_apply, czOn_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ j, (¬∃ i, e i = j) → y j = x j
    · rw [ite_eq_left hoff, ite_eq_right]
      intro hcomp
      apply hyx
      funext j
      by_cases hj : ∃ i, e i = j
      · rcases hj with ⟨i, rfl⟩
        exact congrFun hcomp i
      · exact hoff j hj
    · rw [ite_eq_right hoff]

/-- A single layer of pairwise-disjoint unbounded-fanin multi-qubit `CZ` gates on `N` qubits. -/
structure QACLayer (N : ℕ) where
  /-- Pairwise disjoint nonempty subsets of qubits acted on by `CZ` gates in this layer. -/
  blocks : Finset (Finset (Fin N))
  /-- Every `CZ` gate acts on a nonempty subset of qubits. -/
  nonempty_blocks : ∀ S ∈ blocks, S.Nonempty
  /-- Gates in a single layer act on pairwise disjoint qubit subsets. -/
  pairwiseDisjoint : (blocks : Set (Finset (Fin N))).PairwiseDisjoint id

/-- The diagonal unitary matrix of a disjoint `QAC` layer `L`. -/
noncomputable def QACLayer.unitary (L : QACLayer N) : unitaryGroup (Fin N → Bool) ℂ :=
  ⟨Matrix.diagonal (fun z => ∏ S ∈ L.blocks, (if ∀ q ∈ S, z q = true then (-1 : ℂ) else 1)),
    diag_sign_mem_unitary _
      (fun z => by
        rw [star_prod]
        exact Finset.prod_congr rfl fun S _ => by split_ifs <;> simp)
      (fun z => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun S _ => by split_ifs <;> norm_num)⟩

/-- Matrix entries of `L.unitary`: diagonal product of the `czOn S` phase factors over
`S ∈ L.blocks`. -/
theorem QACLayer.unitary_apply_eq_prod (L : QACLayer N) (y x : Fin N → Bool) :
    (L.unitary : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if y = x then ∏ S ∈ L.blocks, (czOn S : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y y
      else 0 := by
  change (Matrix.diagonal _) y x = _
  rw [Matrix.diagonal_apply]
  refine if_congr Iff.rfl ?_ rfl
  exact Finset.prod_congr rfl fun S _ => by rw [czOn_apply, ite_eq_left rfl]

/-- A depth-2 `QAC⁰` circuit `W₃ · L₂ · W₂ · L₁ · W₁` on `N` qubits. -/
structure Depth2QAC (N : ℕ) where
  /-- First layer of single-qubit unitaries. -/
  w1 : Fin N → Gate 1
  /-- First layer of disjoint multi-qubit `CZ` gates. -/
  l1 : QACLayer N
  /-- Middle layer of single-qubit unitaries. -/
  w2 : Fin N → Gate 1
  /-- Second layer of disjoint multi-qubit `CZ` gates. -/
  l2 : QACLayer N
  /-- Final layer of single-qubit unitaries. -/
  w3 : Fin N → Gate 1

/-- The unitary operator `W₃ · L₂ · W₂ · L₁ · W₁` of a depth-2 `QAC⁰` circuit. -/
@[expose] noncomputable def Depth2QAC.unitary (C : Depth2QAC N) :
    unitaryGroup (Fin N → Bool) ℂ :=
  singleLayer C.w3 * C.l2.unitary * singleLayer C.w2 * C.l1.unitary * singleLayer C.w1

/-- Action of a depth-2 `QAC⁰` circuit on `N`-qubit states. -/
@[expose] noncomputable def Depth2QAC.eval (C : Depth2QAC N) : Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  unitaryEquiv C.unitary

/-- Basis string `|x, b, 0^a⟩` on `n + 1 + a` qubits: `x` on wires `0..n-1`, target/control bit `b`
on wire `n`, and `a` clean ancillas set to `false` on wires `n+1..n+a`. -/
@[expose] def parityInput (n a : ℕ) (x : Fin n → Bool) (b : Bool) : Fin (n + 1 + a) → Bool :=
  fun k => if hk : k.val < n then x ⟨k.val, hk⟩ else if k.val = n then b else false

/-- A depth-2 `QAC⁰` circuit cleanly computes unitary `Parity_n` with `a` clean ancillas if
`C |x, b, 0^a⟩ = |x, b ⊕ Parity(x), 0^a⟩` for all `x : Fin n → Bool` and `b : Bool`. -/
@[expose] def CleanlyComputesParity (n a : ℕ) (C : Depth2QAC (n + 1 + a)) : Prop :=
  ∀ (x : Fin n → Bool) (b : Bool),
    C.eval (ket (parityInput n a x b)) = ket (parityInput n a x (b ^^ Cslib.parity n x))

/-- A depth-2 `QAC⁰` circuit cleanly computes unitary `Fanout_n` with `a` clean ancillas if
`C |y, b, 0^a⟩ = |y ⊕ b^n, b, 0^a⟩` for all `y : Fin n → Bool` and `b : Bool`. -/
@[expose] def CleanlyComputesFanout (n a : ℕ) (C : Depth2QAC (n + 1 + a)) : Prop :=
  ∀ (y : Fin n → Bool) (b : Bool),
    C.eval (ket (parityInput n a y b)) = ket (parityInput n a (fun i => y i ^^ b) b)

end Cslib.Quantum
