/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import CslibFrontier.Languages.Digital.Circuit
import CslibFrontier.Languages.Digital.Linear
import CslibFrontier.Languages.Digital.Matrix
import CslibFrontier.Languages.Digital.Period
import CslibFrontier.Languages.Digital.NetlistPrint
import CslibFrontier.Computability.Circuit.Boolean.Iteration

/-! # Tests for digital netlist text, step maps and linearity by structure

* **A 7-bit Fibonacci LFSR** with feedback polynomial `x^7 + x^6 + 1` (`lfsrText`): the text is
  read as the explicit netlist `lfsrParsed`, which is in the printable normal form, so it is
  also read back from its printed text. Its next-state logic is one `XOR` gate, so its step map
  is `𝔽₂`-linear by `Cslib.Digital.Netlist.isLinearMap_step`, with no evaluation on any state.
  The step map is computed on a few states by `decide +kernel`, and its state returns after
  `127 = 2^7 - 1` cycles from a unit state.
* **An affine variant** with an `XNOR` tap (`xnorText`, gates written before the flip-flops
  they feed): affine by `Cslib.Digital.Netlist.isAffine_step`, not linear (it maps `0` to a
  nonzero state), with the all-ones state fixed.
* **An LFSR with an input** XORed into the feedback (`inputText`): linear in the input and the
  state together.
* **Rejections**: a combinational loop, with the nets of the loop in the message; a net with two
  drivers, a net without a driver, two instances with one name, an unsupported instance type, a
  wrong number of pins and a missing `.end`.
* **The iteration library**: the LFSR's step map is a De Morgan circuit with at most `6` gates,
  so `Cslib.Circuits.Boolean.Iteration.fixed_power` bounds circuits for its iterates.
* **The period**: the LFSR's state matrix is the companion matrix of `x^7 + x^6 + 1`, which is
  primitive by Lucas-Lehmer for `127 = 2^7 - 1` and Rabin's checks, so every nonzero state has
  period `127`. A Galois form read from text has the transposed companion matrix and the same
  periods, related to the Fibonacci form by a checked similarity certificate.
* **A refuted variant**: with the tap moved, `x^7 + x^5 + 1` is reducible, Rabin's checks fail,
  `X` has order `93`, every state returns after `93` cycles and the unit state has period `93`.
* **Coprimality**: run together with a system of period `2^k`, the LFSR has combined period
  `127 * 2^k`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DigitalNetlist

open Cslib Cslib.Digital Cslib.Digital.Text
open scoped Matrix

/-- The message of a rejected text. -/
def errorOf : Except String ParsedNetlist → Option String
  | .ok _ => none
  | .error e => some e

/-! ### A 7-bit Fibonacci LFSR, `x^7 + x^6 + 1` -/

/-- A Fibonacci LFSR for `x^7 + x^6 + 1`: the register holds `s_t` to `s_{t+6}` in `q0` to `q6`
and shifts down, with `s_{t+7} = s_{t+6} + s_t` entering at `q6`. -/
def lfsrText : String := ".title 7-bit Fibonacci LFSR, x^7 + x^6 + 1
* the register shifts towards q0
FF0 dff q0 q1
FF1 dff q1 q2
FF2 dff q2 q3
FF3 dff q3 q4
FF4 dff q4 q5
FF5 dff q5 q6
FF6 dff q6 fb
* the feedback s(t+7) = s(t+6) + s(t)
U1 xor fb q6 q0
.end
"

/-- The netlist that `lfsrText` describes: signals `0` to `6` are `q0` to `q6` and signal `7`
is `fb`. -/
abbrev lfsrParsed : ParsedNetlist where
  netlist := { inputs := 0, next := [1, 2, 3, 4, 5, 6, 7], gates := [(.xor, [6, 0])] }
  inputNames := []
  regInsts := ["FF0".toList, "FF1".toList, "FF2".toList, "FF3".toList, "FF4".toList,
    "FF5".toList, "FF6".toList]
  regNames := ["q0".toList, "q1".toList, "q2".toList, "q3".toList, "q4".toList, "q5".toList,
    "q6".toList]
  gateInsts := ["U1".toList]
  gateNames := ["fb".toList]

/-- The LFSR. -/
abbrev lfsr : Netlist := lfsrParsed.netlist

/-- **The reading of the text.** -/
theorem lfsrText_parse : parse lfsrText = .ok lfsrParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The netlist is in the printable normal form, so its printed text reads back. -/
theorem lfsr_print : parse (print lfsrParsed) = .ok lfsrParsed :=
  parse_print (by decide +kernel)

/-- The LFSR is well formed, so its step map is the evaluation of its circuit. -/
theorem lfsr_step_eq_eval (u : BitString 0) (x : BitString 7) :
    lfsr.step u x = (lfsr.circuit (by decide +kernel)).eval interpretation (Fin.append u x) :=
  lfsr.step_eq_eval _ u x

/-- **The LFSR's step map is `𝔽₂`-linear**, by structure. -/
theorem lfsr_isLinearMap :
    IsLinearMap Bool fun z : BitString lfsr.inputs × BitString lfsr.regs => lfsr.step z.1 z.2 :=
  lfsr.isLinearMap_step (by decide +kernel)

/-- The unit state `1 0 0 0 0 0 0` steps to `0 0 0 0 0 0 1`, and that to `0 0 0 0 0 1 1`. -/
theorem lfsr_step :
    lfsr.step 0 (![true, false, false, false, false, false, false] : BitString 7) =
        ![false, false, false, false, false, false, true] ∧
      lfsr.step 0 (![false, false, false, false, false, false, true] : BitString 7) =
        ![false, false, false, false, false, true, true] := by
  decide +kernel

/-- From a unit state, the state returns after `2^7 - 1 = 127` cycles. -/
theorem lfsr_iterate_127 :
    (lfsr.step 0)^[127] (![true, false, false, false, false, false, false] : BitString 7) =
      ![true, false, false, false, false, false, false] := by
  decide +kernel

/-- **The matrix of the LFSR**, read off from the steps from the unit states: the companion
matrix of `x^7 + x^6 + 1` (ones above the diagonal, and the last row `1 0 0 0 0 0 1`). -/
theorem lfsr_stateMatrix :
    lfsr.stateMatrix = Matrix.of ![![false, true, false, false, false, false, false],
      ![false, false, true, false, false, false, false],
      ![false, false, false, true, false, false, false],
      ![false, false, false, false, true, false, false],
      ![false, false, false, false, false, true, false],
      ![false, false, false, false, false, false, true],
      ![true, false, false, false, false, false, true]] := by
  decide +kernel

/-- So the step map is `x ↦ C x` with this matrix. -/
theorem lfsr_step_eq_mulVec (x : BitString 7) :
    lfsr.step 0 x = lfsr.stateMatrix *ᵥ x := by
  have h := lfsr.step_eq_mulVec (by decide +kernel) 0 x
  have h0 : lfsr.step 0 0 = 0 := by decide +kernel
  rw [h, h0, Matrix.mulVec_zero, zero_add, add_zero]

/-- **The iteration library applies**: every iterate of the LFSR's step map has a De Morgan
circuit within the budget of `Cslib.Circuits.Boolean.Iteration.fixed_power`, for a step circuit
of `4 * 1 + 2 = 6` gates. -/
example (T L : ℕ) (hL : 0 < L) (hLN : L ≤ 2 ^ 7) :
    ∃ out : Circuits.Circuit Circuits.Boolean.signature 7 7,
      out.Computes Circuits.Boolean.interpretation (lfsr.step 0)^[T] ∧
      out.size ≤ 40000 * Circuits.Boolean.Iteration.powerBudget 7 6 (2 ^ 7) L := by
  obtain ⟨c, hc, hsize⟩ := lfsr.exists_circuit_step 0
  obtain ⟨out, hout, hosize⟩ := Circuits.Boolean.Iteration.fixed_power 7 c T L hL hLN
  have heq : c.eval Circuits.Boolean.interpretation = lfsr.step 0 := funext hc
  refine ⟨out, by rwa [heq] at hout, hosize.trans ?_⟩
  unfold Circuits.Boolean.Iteration.powerBudget
  have : c.size ≤ 6 := hsize
  gcongr

/-! ### An affine variant with an `XNOR` tap -/

/-- The LFSR with an `XNOR` tap, its gate written before the flip-flops. -/
def xnorText : String := ".title 7-bit LFSR with an XNOR tap
U1 XNOR fb q6 q0
FF0 DFF q0 q1
FF1 DFF q1 q2
FF2 DFF q2 q3
FF3 DFF q3 q4
FF4 DFF q4 q5
FF5 DFF q5 q6
FF6 DFF q6 fb
.END
"

/-- The netlist that `xnorText` describes. -/
abbrev xnorParsed : ParsedNetlist :=
  { lfsrParsed with netlist := { lfsr with gates := [(.xnor, [6, 0])] } }

/-- The LFSR with an `XNOR` tap. -/
abbrev xnorLfsr : Netlist := xnorParsed.netlist

/-- The reading of the text, with the gate sorted before the flip-flops' numbering. -/
theorem xnorText_parse : parse xnorText = .ok xnorParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **The `XNOR` variant's step map is affine**, by structure. -/
theorem xnor_isAffine :
    BitString.IsAffine fun z : BitString xnorLfsr.inputs × BitString xnorLfsr.regs =>
      xnorLfsr.step z.1 z.2 :=
  xnorLfsr.isAffine_step (by decide +kernel)

/-- The structure is not linear: the step map sends `0` to the state `0 0 0 0 0 0 1`. -/
theorem xnor_step_zero :
    xnorLfsr.isLinear = false ∧
      xnorLfsr.step 0 0 = (![false, false, false, false, false, false, true] : BitString 7) := by
  decide +kernel

/-- So the `XNOR` variant's step map is not linear. -/
theorem xnor_not_isLinearMap :
    ¬IsLinearMap Bool fun z : BitString xnorLfsr.inputs × BitString xnorLfsr.regs =>
      xnorLfsr.step z.1 z.2 := by
  intro h
  have h0 : xnorLfsr.step 0 0 = 0 := (IsLinearMap.mk' _ h).map_zero
  revert h0
  decide +kernel

/-- The all-ones state is fixed. -/
theorem xnor_step_ones : xnorLfsr.step 0 (fun _ => true) = fun _ => true := by
  decide +kernel

/-! ### An LFSR with an input -/

/-- The LFSR with the input `din` XORed into its feedback. -/
def inputText : String := ".title 7-bit LFSR with an input
.input din
FF0 dff q0 q1
FF1 dff q1 q2
FF2 dff q2 q3
FF3 dff q3 q4
FF4 dff q4 q5
FF5 dff q5 q6
FF6 dff q6 fb2
U1 xor fb q6 q0
U2 xor fb2 fb din
.end
"

/-- The netlist that `inputText` describes: signal `0` is `din`, `1` to `7` are `q0` to `q6`,
`8` is `fb` and `9` is `fb2`. -/
abbrev inputParsed : ParsedNetlist where
  netlist := { inputs := 1, next := [2, 3, 4, 5, 6, 7, 9]
               gates := [(.xor, [7, 1]), (.xor, [8, 0])] }
  inputNames := ["din".toList]
  regInsts := lfsrParsed.regInsts
  regNames := lfsrParsed.regNames
  gateInsts := ["U1".toList, "U2".toList]
  gateNames := ["fb".toList, "fb2".toList]

/-- The reading of the text. -/
theorem inputText_parse : parse inputText = .ok inputParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **Linear in the input and the state together.** -/
theorem input_isLinearMap :
    IsLinearMap Bool fun z : BitString inputParsed.netlist.inputs ×
        BitString inputParsed.netlist.regs => inputParsed.netlist.step z.1 z.2 :=
  inputParsed.netlist.isLinearMap_step (by decide +kernel)

/-! ### Rejections -/

/-- **A combinational loop** `x → y → x` through an `AND` and an `OR` gate. -/
def loopText : String := ".title a loop
.input a
FF1 dff q y
U1 and x a y
U2 or y x q
.end
"

/-- The loop is rejected, with its nets in the message. -/
theorem loopText_rejected :
    errorOf (parse loopText) = some "combinational loop: x -> y -> x" := by
  decide +kernel

/-- A loop through a flip-flop is not combinational, and is accepted. -/
theorem shift_accepted : (parse ".title
FF1 dff q y
U1 not y q
.end").toOption.isSome = true := by
  decide +kernel

/-- A net driven by an input and by a flip-flop is rejected. -/
theorem twoDrivers_rejected :
    errorOf (parse ".title\n.input a\nFF1 dff a a\n.end") =
      some "net with two drivers: a" := by
  decide +kernel

/-- A pin on a net without a driver is rejected. -/
theorem undriven_rejected :
    errorOf (parse ".title\nFF1 dff q z\n.end") = some "net without a driver: z" := by
  decide +kernel

/-- Two instances with one name are rejected. -/
theorem twoInstances_rejected :
    errorOf (parse ".title\nFF1 dff q r\nFF1 dff r q\n.end") = some "two instances named FF1" := by
  decide +kernel

/-- An unsupported instance type is rejected. -/
theorem nand_rejected :
    errorOf (parse ".title\nFF1 dff q y\nU1 nand y q q\n.end") =
      some "unsupported instance: U1 nand" := by
  decide +kernel

/-- A gate with the wrong number of pins is rejected. -/
theorem pins_rejected :
    errorOf (parse ".title\nFF1 dff q y\nU1 not y q q\n.end") =
      some "wrong number of pins: U1" := by
  decide +kernel

/-- A text without `.end` is rejected. -/
theorem missingEnd_rejected : errorOf (parse ".title\nFF1 dff q q\n") = some "missing .end" := by
  decide +kernel

/-! ### The period of the 7-bit LFSR, by Lucas-Lehmer -/

/-- The feedback polynomial `x^7 + x^6 + 1` as a code. -/
abbrev lfsrPoly : ℕ := 0b11000001

/-- **Companion check**: the extracted state matrix is the Fibonacci companion matrix of
`x^7 + x^6 + 1`. -/
theorem lfsr_stateMatrix_companion : lfsr.stateMatrix = companion 7 lfsrPoly.testBit := by
  decide +kernel

theorem lfsrPoly_log2 : lfsrPoly.log2 = 7 := by decide +kernel

/-- **Lucas-Lehmer**: `2^7 - 1 = 127` is prime, by Mathlib's test evaluated in the kernel. -/
theorem mersenne_seven_prime : (mersenne 7).Prime :=
  lucas_lehmer_sufficiency 7 (by decide) (show lucasLehmerResidue 7 = 0 by decide +kernel)

/-- **`x^7 + x^6 + 1` is primitive**: Rabin's checks and the Mersenne prime `127`. -/
theorem lfsrPoly_primitive : Irreducible (polyOfCode lfsrPoly) ∧
    orderOf (AdjoinRoot.root (polyOfCode lfsrPoly)) = 2 ^ lfsrPoly.log2 - 1 :=
  irreducible_and_orderOf_root_of_rabinCheck (lfsrPoly_log2 ▸ mersenne_seven_prime)
    (by decide +kernel)

/-- **The 7-bit LFSR has period `127` from every nonzero state.** -/
theorem lfsr_minimalPeriod {x : BitString 7} (hx : x ≠ 0) :
    Function.minimalPeriod (lfsr.step 0) x = 127 := by
  have h := lfsr.minimalPeriod_step_of_primitive (by decide +kernel) (by decide +kernel)
    (by rw [lfsr_stateMatrix_companion]; exact aeval_companion lfsrPoly_log2 (by decide))
    lfsrPoly_primitive hx
  rwa [lfsrPoly_log2] at h

/-! ### The Galois form, and the similarity certificate -/

/-- A Galois LFSR for `x^7 + x^6 + 1`: the register shifts up, `q0` takes `q6`, and `q6` takes
`q5 + q6`. -/
def galoisText : String := ".title 7-bit Galois LFSR, x^7 + x^6 + 1
FF0 dff q0 q6
FF1 dff q1 q0
FF2 dff q2 q1
FF3 dff q3 q2
FF4 dff q4 q3
FF5 dff q5 q4
FF6 dff q6 t
U1 xor t q5 q6
.end
"

/-- The netlist that `galoisText` describes: signals `0` to `6` are `q0` to `q6`, `7` is `t`. -/
abbrev galoisParsed : ParsedNetlist :=
  { lfsrParsed with
    netlist := { inputs := 0, next := [6, 0, 1, 2, 3, 4, 7], gates := [(.xor, [5, 6])] }
    gateNames := ["t".toList] }

/-- The Galois LFSR. -/
abbrev galois : Netlist := galoisParsed.netlist

/-- The reading of the text. -/
theorem galoisText_parse : parse galoisText = .ok galoisParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **Companion check**: the Galois state matrix is the transposed companion matrix. -/
theorem galois_stateMatrix_companion : galois.stateMatrix = (companion 7 lfsrPoly.testBit)ᵀ := by
  decide +kernel

/-- **The Galois LFSR has period `127` from every nonzero state.** -/
theorem galois_minimalPeriod {x : BitString 7} (hx : x ≠ 0) :
    Function.minimalPeriod (galois.step 0) x = 127 := by
  have h := galois.minimalPeriod_step_of_primitive (by decide +kernel) (by decide +kernel)
    (by rw [galois_stateMatrix_companion]
        exact aeval_companion_transpose lfsrPoly_log2 (by decide))
    lfsrPoly_primitive hx
  rwa [lfsrPoly_log2] at h

/-- The similarity certificate `T`, with `T C_F = C_G T`. -/
abbrev simT : Matrix (Fin 7) (Fin 7) Bool := ofRows 7 [1, 96, 48, 24, 12, 6, 2]

/-- The left inverse of `simT`. -/
abbrev simT' : Matrix (Fin 7) (Fin 7) Bool := ofRows 7 [1, 64, 96, 112, 120, 124, 126]

/-- **The similarity certificate checks**: `T' T = 1` and `T C_F = C_G T`. -/
theorem sim_check : simT' * simT = 1 ∧ simT * lfsr.stateMatrix = galois.stateMatrix * simT := by
  decide +kernel

/-- **Fibonacci and Galois forms generate the same sequences**: `T` maps each Fibonacci state to
a Galois state with the same period, and each readout of one form is a readout of the other. -/
theorem fibonacci_galois (x : BitString 7) (t : ℕ) :
    Function.minimalPeriod (galois.step 0) (simT *ᵥ x) =
        Function.minimalPeriod (lfsr.step 0) x ∧
      ∀ w : BitString 7, w ⬝ᵥ (lfsr.step 0)^[t] x =
        (w ᵥ* simT') ⬝ᵥ (galois.step 0)^[t] (simT *ᵥ x) := by
  rw [lfsr.step_zero_eq_mulVec (by decide +kernel) (by decide +kernel),
    galois.step_zero_eq_mulVec (by decide +kernel) (by decide +kernel), iterate_mulVec,
    iterate_mulVec]
  exact ⟨minimalPeriod_mulVec_of_similar sim_check.1 sim_check.2 x,
    fun w => (readout_of_similar sim_check.1 sim_check.2 t).1 w x⟩

/-! ### A refuted variant: `x^7 + x^5 + 1` is not primitive -/

/-- The LFSR with the tap moved to `q5`: feedback polynomial `x^7 + x^5 + 1`. -/
abbrev shortLfsr : Netlist := { lfsr with gates := [(.xor, [5, 0])] }

/-- `x^7 + x^5 + 1` as a code. -/
abbrev shortPoly : ℕ := 0b10100001

theorem shortLfsr_stateMatrix_companion :
    shortLfsr.stateMatrix = companion 7 shortPoly.testBit := by
  decide +kernel

/-- Rabin's checks fail. -/
theorem shortPoly_rabinCheck : rabinCheck shortPoly = false := by decide +kernel

/-- **`x^7 + x^5 + 1` is reducible**: it is `(x^2 + x + 1)(x^5 + x^4 + x^3 + x + 1)`. -/
theorem shortPoly_not_irreducible : ¬Irreducible (polyOfCode shortPoly) := by
  intro h
  have hmul : polyOfCode shortPoly = polyOfCode 7 * polyOfCode 59 := by
    rw [← polyOfCode_mulCode]; congr 1
  rw [hmul] at h
  rcases h.isUnit_or_isUnit rfl with h7 | h59
  · have := Polynomial.natDegree_eq_zero_of_isUnit h7
    rw [natDegree_polyOfCode (by decide)] at this
    exact absurd this (by decide)
  · have := Polynomial.natDegree_eq_zero_of_isUnit h59
    rw [natDegree_polyOfCode (by decide)] at this
    exact absurd this (by decide)

/-- The order certificate for `93 = 3 * 31`. -/
def shortCert : OrderCert where
  factors := [3, 31]
  primes := [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩, ⟨31, 3, [2, 3, 5]⟩]

/-- **`X` has order `93` modulo `x^7 + x^5 + 1`**, not `127`. -/
theorem shortPoly_orderOf : orderOf (AdjoinRoot.root (polyOfCode shortPoly)) = 93 :=
  OrderCert.orderOf_root (c := shortCert) (by decide +kernel)

/-- **Every state of the refuted variant returns after `93 < 127` cycles.** -/
theorem shortLfsr_isPeriodicPt (x : BitString 7) :
    Function.IsPeriodicPt (shortLfsr.step 0) 93 x :=
  shortLfsr.isPeriodicPt_step (by decide +kernel) (by decide +kernel)
    (by rw [shortLfsr_stateMatrix_companion]; exact aeval_companion (by decide +kernel) (by decide))
    (by rw [← shortPoly_orderOf]; exact pow_orderOf_eq_one _) x

/-- The unit state has period exactly `93`. -/
theorem shortLfsr_minimalPeriod :
    Function.minimalPeriod (shortLfsr.step 0)
      (![true, false, false, false, false, false, false] : BitString 7) = 93 := by
  set x : BitString 7 := ![true, false, false, false, false, false, false]
  have h3 : ¬Function.IsPeriodicPt (shortLfsr.step 0) 3 x := by
    unfold Function.IsPeriodicPt Function.IsFixedPt; decide +kernel
  have h31 : ¬Function.IsPeriodicPt (shortLfsr.step 0) 31 x := by
    unfold Function.IsPeriodicPt Function.IsFixedPt; decide +kernel
  have hd := (shortLfsr_isPeriodicPt x).minimalPeriod_dvd
  have hdiv : Function.minimalPeriod (shortLfsr.step 0) x ∈ Nat.divisors 93 :=
    Nat.mem_divisors.2 ⟨hd, by decide⟩
  rw [show Nat.divisors 93 = {1, 3, 31, 93} by decide] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  rcases hdiv with h | h | h | h
  · exact absurd (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 (h ▸ one_dvd 3)) h3
  · exact absurd (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 (h ▸ dvd_rfl)) h3
  · exact absurd (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 (h ▸ dvd_rfl)) h31
  · exact h

/-! ### Coprimality with a modulator's period -/

/-- `gcd(127, 2^10) = 1`, by `decide`. -/
theorem lfsr_coprime_1024 : Nat.Coprime 127 1024 := by decide

/-- **Combined period with a power-of-two modulator**: run together with any system `g` whose
state `y` has period `2 ^ k`, the 7-bit LFSR from a nonzero state has combined period
`127 * 2 ^ k`. -/
theorem lfsr_combined_period {β : Type*} (g : β → β) (y : β) (k : ℕ)
    (hy : Function.minimalPeriod g y = 2 ^ k) {x : BitString 7} (hx : x ≠ 0) :
    Function.minimalPeriod (Prod.map (lfsr.step 0) g) (x, y) = 127 * 2 ^ k := by
  rw [minimalPeriod_prodMap_of_coprime, lfsr_minimalPeriod hx, hy]
  rw [lfsr_minimalPeriod hx, hy]
  exact coprime_two_pow_sub_one_two_pow (n := 7) (by decide) k

end CslibFrontierTests.DigitalNetlist
