/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.ENat.Lattice

/-!
# XOR–AND circuits in affine normal form

Over `𝔽₂`, exclusive or and constants are linear, so a circuit over `{⊕, ∧, 1}` is described
completely by its AND gates. Each input of an AND gate, and each output, is an affine form in the
circuit inputs and the earlier AND gates. An `XorAndCircuit n m` records exactly these forms. Its
`size` is its number of AND gates. The `m` outputs read the same gates, so a gate shared by several
outputs is counted once.

`Bool` is the field `𝔽₂` here, with `+` exclusive or and `*` conjunction (Mathlib's
`BooleanRing Bool`).

A circuit is *quadratic* when no AND gate reads another AND gate. These are the level-one
circuits `L₁` of Mirwald and Schnorr and the quadratic circuits of Boyar and Find: every AND gate
multiplies two affine forms in the inputs. `quadraticMultiplicativeComplexity f` is the least number
of AND gates in a quadratic circuit computing `f`, and `⊤` when there is none (for instance when
`f` has an output of degree three).

`Zhegalkin.Complexity` proves that the least `size` of an `XorAndCircuit` computing `f` is
`multiplicativeComplexity f`, the least number of conjunction gates of a `{⊕, ∧, 1}`-circuit.

## Main definitions

* `Cslib.Circuits.Boolean.Zhegalkin.AffineForm`: an affine form over `𝔽₂` in the inputs and some
  AND-gate values.
* `Cslib.Circuits.Boolean.Zhegalkin.XorAndCircuit`: AND gates with affine inputs and affine outputs;
  `XorAndCircuit.gateValues` and `XorAndCircuit.eval` evaluate it.
* `Cslib.Circuits.Boolean.Zhegalkin.XorAndCircuit.IsQuadratic`: no AND gate reads an AND gate.
* `Cslib.Circuits.Boolean.Zhegalkin.XorAndCircuit.ofProducts`: the quadratic circuit with given
  products of affine forms in the inputs.
* `Cslib.Circuits.Boolean.Zhegalkin.quadraticMultiplicativeComplexity`: the least number of AND
  gates of a quadratic circuit, in `ℕ∞`.

## Main results

* `Cslib.Circuits.Boolean.Zhegalkin.XorAndCircuit.gateValues_apply`: every AND gate multiplies its
  two affine forms, evaluated at the inputs and the earlier gates.
* `Cslib.Circuits.Boolean.Zhegalkin.le_quadraticMultiplicativeComplexity_iff`: lower bounds on the
  quadratic cost are lower bounds on the size of every quadratic circuit.

## References

* [R. Mirwald, C.-P. Schnorr, *The multiplicative complexity of quadratic Boolean
  forms*][MirwaldSchnorr1992]
* [J. Boyar, M. G. Find, *Multiplicative complexity of vector valued Boolean
  functions*][BoyarFind2018]
* [Y. Obuchi, *Six AND Gates Beat Seven*, §1][Obuchi2026SixSeven], for the circuit model
-/

public section

namespace Cslib.Circuits.Boolean.Zhegalkin

open Finset

variable {n m k : ℕ}

/-- An affine form over `𝔽₂` in `n` inputs and `k` AND-gate values: a constant plus a sum of
inputs and gate values. -/
structure AffineForm (n k : ℕ) where
  /-- The constant term. -/
  const : Bool
  /-- The coefficient of each input. -/
  input : Fin n → Bool
  /-- The coefficient of each AND-gate value. -/
  gate : Fin k → Bool

namespace AffineForm

/-- The value of an affine form at the inputs `x` and the gate values `g`. -/
@[expose] def eval (A : AffineForm n k) (x : Fin n → Bool) (g : Fin k → Bool) : Bool :=
  A.const + ∑ i, A.input i * x i + ∑ j, A.gate j * g j

end AffineForm

/-- An XOR–AND circuit in affine normal form with `n` inputs and `m` outputs. AND gate `r`
multiplies two affine forms in the inputs and the gates before `r`, and each output is an affine
form in the inputs and all gates. -/
structure XorAndCircuit (n m : ℕ) where
  /-- The number of AND gates. -/
  size : ℕ
  /-- The first factor of each AND gate. -/
  left : (r : Fin size) → AffineForm n r
  /-- The second factor of each AND gate. -/
  right : (r : Fin size) → AffineForm n r
  /-- The affine form of each output. -/
  output : Fin m → AffineForm n size

namespace XorAndCircuit

/-- The values of the first `k` AND gates at the inputs `x`, computed gate by gate. -/
@[expose] def prefixValues (C : XorAndCircuit n m) (x : Fin n → Bool) :
    (k : ℕ) → k ≤ C.size → Fin k → Bool
  | 0, _ => Fin.elim0
  | k + 1, h =>
    let v := prefixValues C x k (Nat.le_of_succ_le h)
    Fin.snoc v ((C.left ⟨k, h⟩).eval x v * (C.right ⟨k, h⟩).eval x v)

variable (C : XorAndCircuit n m) (x : Fin n → Bool)

/-- The values of all AND gates at the inputs `x`. -/
@[expose] def gateValues : Fin C.size → Bool :=
  C.prefixValues x C.size le_rfl

/-- The values of the outputs at the inputs `x`. -/
@[expose] def eval : Fin m → Bool :=
  fun j => (C.output j).eval x (C.gateValues x)

private theorem prefixValues_castLE (k : ℕ) :
    ∀ (K : ℕ) (hK : K ≤ C.size) (hkK : k ≤ K) (j : Fin k),
      C.prefixValues x K hK (Fin.castLE hkK j) = C.prefixValues x k (hkK.trans hK) j := by
  intro K
  induction K with
  | zero => intro _ hkK j; exact absurd j.isLt (by omega)
  | succ K ih =>
    intro hK hkK j
    rcases Nat.lt_or_ge k (K + 1) with hlt | hge
    · have hc : (Fin.castLE hkK j : Fin (K + 1)) =
          Fin.castSucc (Fin.castLE (Nat.le_of_lt_succ hlt) j) := rfl
      rw [hc]
      simp only [prefixValues, Fin.snoc_castSucc]
      exact ih _ _ j
    · obtain rfl : k = K + 1 := le_antisymm hkK hge
      rfl

/-- The gate values computed up to any stage agree with the final gate values. -/
private theorem prefixValues_eq (k : ℕ) (hk : k ≤ C.size) (j : Fin k) :
    C.prefixValues x k hk j = C.gateValues x (Fin.castLE hk j) :=
  (C.prefixValues_castLE x k C.size le_rfl hk j).symm

/-- AND gate `r` multiplies its two affine forms, evaluated at the inputs and the gates before
`r`. -/
theorem gateValues_apply (r : Fin C.size) :
    C.gateValues x r =
      (C.left r).eval x (fun j => C.gateValues x (Fin.castLE r.isLt.le j)) *
        (C.right r).eval x (fun j => C.gateValues x (Fin.castLE r.isLt.le j)) := by
  have hlast := C.prefixValues_eq x (r.val + 1) r.isLt (Fin.last r.val)
  have hr : (Fin.castLE r.isLt (Fin.last r.val) : Fin C.size) = r := Fin.ext rfl
  rw [hr] at hlast
  have hv : C.prefixValues x r.val r.isLt.le =
      fun j => C.gateValues x (Fin.castLE r.isLt.le j) :=
    funext fun j => C.prefixValues_eq x r.val r.isLt.le j
  rw [← hlast, ← hv]
  simp only [prefixValues, Fin.snoc_last]

/-- A circuit is *quadratic* (level one) when no AND gate reads another AND gate, so each gate
multiplies two affine forms in the inputs. -/
@[expose] def IsQuadratic : Prop :=
  ∀ r, (C.left r).gate = 0 ∧ (C.right r).gate = 0

/-- The quadratic circuit whose AND gate `r` multiplies the affine forms `left r` and `right r` in
the inputs, with outputs `output`. -/
@[expose] def ofProducts {t : ℕ} (left right : Fin t → AffineForm n 0)
    (output : Fin m → AffineForm n t) : XorAndCircuit n m where
  size := t
  left r := ⟨(left r).const, (left r).input, 0⟩
  right r := ⟨(right r).const, (right r).input, 0⟩
  output := output

section OfProducts

variable {t : ℕ} (left right : Fin t → AffineForm n 0) (output : Fin m → AffineForm n t)

theorem ofProducts_isQuadratic : (ofProducts left right output).IsQuadratic :=
  fun _ => ⟨rfl, rfl⟩

/-- Gate `r` of `ofProducts` is the product of `left r` and `right r`. -/
theorem gateValues_ofProducts (r : Fin t) :
    (ofProducts left right output).gateValues x r =
      (left r).eval x Fin.elim0 * (right r).eval x Fin.elim0 :=
  ((ofProducts left right output).gateValues_apply x r).trans
    (by simp [ofProducts, AffineForm.eval])

end OfProducts

end XorAndCircuit

/-- The *quadratic multiplicative complexity* of `f`: the least number of AND gates in a quadratic
XOR–AND circuit computing `f`, or `⊤` when no quadratic circuit computes `f`. -/
noncomputable def quadraticMultiplicativeComplexity (f : (Fin n → Bool) → Fin m → Bool) : ℕ∞ :=
  ⨅ (C : XorAndCircuit n m) (_ : C.IsQuadratic ∧ C.eval = f), (C.size : ℕ∞)

/-- A quadratic circuit bounds the quadratic multiplicative complexity of what it computes. -/
theorem XorAndCircuit.quadraticMultiplicativeComplexity_eval_le (C : XorAndCircuit n m)
    (hC : C.IsQuadratic) : quadraticMultiplicativeComplexity C.eval ≤ C.size :=
  iInf₂_le C ⟨hC, rfl⟩

/-- Lower bounds on quadratic multiplicative complexity bound every quadratic circuit. -/
theorem le_quadraticMultiplicativeComplexity_iff {f : (Fin n → Bool) → Fin m → Bool} {s : ℕ} :
    (s : ℕ∞) ≤ quadraticMultiplicativeComplexity f ↔
      ∀ C : XorAndCircuit n m, C.IsQuadratic → C.eval = f → s ≤ C.size := by
  simp only [quadraticMultiplicativeComplexity, le_iInf_iff, Nat.cast_le, and_imp]

end Cslib.Circuits.Boolean.Zhegalkin
