/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import Mathlib.Data.ZMod.Basic
public import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Algorithms.Quantum.DLogRecovery
import CslibFrontier.Algorithms.Quantum.KitaevDiscreteLog
import CslibFrontier.Algorithms.Quantum.PhaseDecoderBits
import CslibFrontier.Algorithms.Quantum.RepeatSelect
import CslibFrontier.Computability.Circuit.Quantum.Staged
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Tactic.PolyTime

/-!
# Shor's algorithm for discrete logarithms

**Shor's theorem for discrete logarithms**: a polynomial-time uniform family of quantum circuits
over the Hadamard, NOT, CNOT and Toffoli gates computes discrete logarithms with bounded error
(`Cslib.Quantum.exists_uniformCircuitFamily_discreteLog`). Let `N > 1`, let `g` be coprime to
`N`, and let `h ≡ g ^ ℓ (mod N)` for some `ℓ`, all three below `2 ^ w`. On the input
`N ‖ g ‖ h`, three binary numerals of `w` bits (least significant bit first), the circuit leaves
on its first `3 w` qubits a number `ℓ'` with `g ^ ℓ' ≡ h (mod N)` (some logarithm of `h`, not
necessarily the least), with probability at least
`2 / 3`.

The circuit is an instance of the repeat-and-select circuit
(`Cslib.Quantum.exists_uniformCircuitFamily_repeatSelect`) on inputs of length `n = 3 w`.

1. **Blocks**: `k = 4 w` blocks, each started on `|0…0⟩|N⟩|g⟩|h⟩|1⟩`.
2. **Two phase estimates**: in every block, Kitaev's phase estimation with `m = 2 w` levels and
   `K = 800 (w + 4)` repetitions, controlled by `g ^ e` in the first half and by `h ^ e` in the
   second (`Cslib.Quantum.exists_kitaevRegDiscreteLog_phaseDecode`), estimates `s / r` and
   `(s ℓ mod r) / r` for the order `r` of `g` and a uniform `s < r`. Both estimates are within
   `2 ^ -(m + 2)` with `s` coprime to `r` with probability at least `φ(r) / (2 r) ≥ 1 / (2 w)`.
   Some block of the `4 w` succeeds with probability at least `1 - e ^ (-2) ≥ 2 / 3`.
3. **Selection**: Shor's post-processing (`Cslib.Quantum.dlogCandidate`) of every block, and the
   first candidate that passes the check `g ^ ℓ' ≡ h (mod N)`.

**Scope.** Step 6 of the Shor plan (issue 20506): discrete logarithms as a search problem, with
an explicit input encoding and success probability, and with no gate-approximation cost.

**Deviations from [Shor][Shor1997].** Shor computes logarithms modulo a prime `p` to a
generator `g`. Here `N` is any modulus, `g` any unit modulo `N`, and `h` any power of `g`; the
three numbers share one width `w`. The output `ℓ'` is some logarithm, determined modulo the order
of `g`, not necessarily the least one. Phase estimation is Kitaev's, with the phase gate `S`
compiled exactly into Hadamard, NOT, CNOT and Toffoli gates by Aharonov's real encoding. It
replaces Shor's quantum Fourier transform `A_q` with `q` a power of `2` and `p < q < 2 p`, and
his recovery of the logarithm modulo the prime powers dividing `p - 1` (pp. 22–23). The polynomial
bound on the circuit size is existential, not explicit. The classical post-processing runs inside
the circuit.

## Main results

* `Cslib.Quantum.exists_uniformCircuitFamily_discreteLog`: Shor's theorem for discrete
  logarithms.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §6 (arXiv:quant-ph/9508027v2, pp. 19–24)
* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002], §13.5
-/

public section

namespace Cslib.Quantum

open Finset Real Cslib.BitString Turing.MultiTapeTM

local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-! ### Parameters and selection -/

/-- The precision `m = 2 (n / 3)` of the phase estimates on inputs of length `n`. -/
private abbrev dlogPrec (n : ℕ) : ℕ := 2 * (n / 3)

/-- The repetitions `K = 800 (n / 3 + 4)` of each of Kitaev's tests on inputs of length `n`. -/
private abbrev dlogReps (n : ℕ) : ℕ := 800 * (n / 3 + 4)

/-- The control qubits of one phase estimate on inputs of length `n`. -/
private abbrev dlogT (n : ℕ) : ℕ := dlogPrec n * 2 * dlogReps n

/-- The part `i` of the input `x` of length `n`: the number on its `n / 3` bits from
`i (n / 3)` on. -/
private def dlogPart (n i : ℕ) (x : List Bool) : ℕ :=
  lsbValue ((x.drop (i * (n / 3))).take (n / 3))

/-- The check `g ^ ℓ ≡ h (mod N)` for the parts `N`, `g`, `h` of the input `x`. -/
private def dlogCheck (n : ℕ) (x : List Bool) (ℓ : ℕ) : Bool :=
  isLog (dlogPart n 0 x) (dlogPart n 1 x) (dlogPart n 2 x) ℓ

/-- The logarithm candidate of one block with measured bits `l`: Shor's post-processing of its
two phase estimates. -/
private def dlogBlockLog (n : ℕ) (x l : List Bool) : ℕ :=
  dlogCandidate (dlogPart n 0 x) (dlogPart n 1 x) (dlogPart n 2 x)
    (phaseDecodeBits (dlogPrec n) (dlogReps n) (l.take (dlogT n)))
    (phaseDecodeBits (dlogPrec n) (dlogReps n) ((l.drop (dlogT n)).take (dlogT n)))

/-- **The selection** for `k` blocks of `B` bits after the input of length `n`: the first block
candidate that passes the check, else `0`, in `n` bits. -/
private def dlogOutput (B k : ℕ → ℕ) (q : ℕ × List Bool) : List Bool :=
  lowBits q.1 ((((List.range (k q.1)).map fun j =>
      dlogBlockLog q.1 (q.2.take q.1) ((q.2.drop (q.1 + j * B q.1)).take (B q.1))).find?
    (dlogCheck q.1 (q.2.take q.1))).getD 0)

open ComputableInPolyTime in
private theorem dlogPart_polyTime {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    {x : γ → List Bool} (i : ℕ) (hn : ComputableInPolyTime n enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a => dlogPart (n a) i (x a)) enc encNat := by
  have hw := (unary_div_const 3).comp hn
  exact bitsLsbValue (bitsTakeWithInput (bitsDropWithInput hx (unary_mul' (const i) hw)) hw)

open ComputableInPolyTime in
private theorem dlogBlockLog_polyTime {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ}
    {x l : γ → List Bool} (hn : ComputableInPolyTime n enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) (hl : ComputableInPolyTime l enc encBits) :
    ComputableInPolyTime (fun a => dlogBlockLog (n a) (x a) (l a)) enc encNat := by
  have hw := (unary_div_const 3).comp hn
  have hm : ComputableInPolyTime (fun a => dlogPrec (n a)) enc encUnary := unary_mul' (const 2) hw
  have hK : ComputableInPolyTime (fun a => dlogReps (n a)) enc encUnary :=
    unary_mul' (const 800) (unary_add' hw (const 4))
  have hT : ComputableInPolyTime (fun a => dlogT (n a)) enc encUnary :=
    unary_mul' (unary_mul' hm (const 2)) hK
  exact dlogCandidate_polyTime.comp (((dlogPart_polyTime 0 hn hx).prod
    ((dlogPart_polyTime 1 hn hx).prod (dlogPart_polyTime 2 hn hx))).prod
    ((phaseDecodeBits_polyTime.comp ((hm.prod hK).prod (bitsTakeWithInput hl hT))).prod
      (phaseDecodeBits_polyTime.comp ((hm.prod hK).prod
        (bitsTakeWithInput (bitsDropWithInput hl hT) hT)))))

private theorem isLog_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => isLog p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encNat (encProd encNat encNat)) encNat) encBool := by
  open ComputableInPolyTime in
  have hN := (fst encNat (encProd encNat encNat)).comp
    (fst (encProd encNat (encProd encNat encNat)) encNat)
  have hg := ((fst encNat encNat).comp (snd encNat (encProd encNat encNat))).comp
    (fst (encProd encNat (encProd encNat encNat)) encNat)
  have hh := ((snd encNat encNat).comp (snd encNat (encProd encNat encNat))).comp
    (fst (encProd encNat (encProd encNat encNat)) encNat)
  have hℓ := snd (encProd encNat (encProd encNat encNat)) encNat
  refine (decide_eq' (computableInPolyTime_powMod hN hg hℓ) (binary_mod' hh hN)).of_enc_eq
    fun p => congrArg encBool (beq_eq_decide _ _)

open ComputableInPolyTime in
private theorem dlogOutput_polyTime {B k : ℕ → ℕ} (hB : ComputableInPolyTime B encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime (dlogOutput B k) (encProd encUnary encBits) encBits := by
  have hn := fst encUnary encBits
  have hb := snd encUnary encBits
  have hx := bitsTakeWithInput hb hn
  -- the inputs of a block: the whole input and the block number `j` in unary
  have hq := fst (encProd encUnary encBits) encUnary
  have hj := snd (encProd encUnary encBits) encUnary
  have hnq := hn.comp hq
  have hBq := (hB.comp hn).comp hq
  have hblock := dlogBlockLog_polyTime hnq (hx.comp hq) (bitsTakeWithInput
    (bitsDropWithInput (hb.comp hq) (unary_add' hnq (unary_mul' hj hBq))) hBq)
  have hcands := mapWith hblock id' (range.comp (hk.comp hn))
  have hcheck : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ =>
      dlogCheck p.1.1 (p.1.2.take p.1.1) p.2) (encProd (encProd encUnary encBits) encNat)
      encBool := by
    have hq' := fst (encProd encUnary encBits) encNat
    have hℓ := snd (encProd encUnary encBits) encNat
    have h0 := dlogPart_polyTime 0 (hn.comp hq') (hx.comp hq')
    have h1 := dlogPart_polyTime 1 (hn.comp hq') (hx.comp hq')
    have h2 := dlogPart_polyTime 2 (hn.comp hq') (hx.comp hq')
    exact isLog_polyTime.comp ((h0.prod (h1.prod h2)).prod hℓ)
  exact bitsLow hn ((findWithInput hcands hcheck).optionGetDWithInput (const 0))

/-- The parts of the input `N ‖ g ‖ h` are `N`, `g` and `h`. -/
private theorem dlogPart_input {w N g h : ℕ} (hN : N < 2 ^ w) (hg : g < 2 ^ w) (hh : h < 2 ^ w) :
    dlogPart (3 * w) 0 (lowBits w N ++ lowBits w g ++ lowBits w h) = N ∧
      dlogPart (3 * w) 1 (lowBits w N ++ lowBits w g ++ lowBits w h) = g ∧
      dlogPart (3 * w) 2 (lowBits w N ++ lowBits w g ++ lowBits w h) = h := by
  have h3 : 3 * w / 3 = w := by omega
  simp only [dlogPart, h3, List.append_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [zero_mul, List.drop_zero, List.take_left' (length_lowBits w N), lsbValue_lowBits hN]
  · rw [one_mul, List.drop_left' (length_lowBits w N), List.take_left' (length_lowBits w g),
      lsbValue_lowBits hg]
  · rw [show 2 * w = w + w by omega, ← List.drop_drop, List.drop_left' (length_lowBits w N),
      List.drop_left' (length_lowBits w g), List.take_of_length_le (by simp),
      lsbValue_lowBits hh]

/-- **The selection finds a logarithm** on the input `N ‖ g ‖ h` when the candidate of some
block is one. -/
private theorem pow_lsbValue_dlogOutput {B k : ℕ → ℕ} {w N g h : ℕ} (hN : 1 < N)
    (hNw : N < 2 ^ w) (hgw : g < 2 ^ w) (hhw : h < 2 ^ w) {bits : List Bool}
    (htake : bits.take (3 * w) = lowBits w N ++ lowBits w g ++ lowBits w h)
    (hj : ∃ j < k (3 * w), (g : ZMod N) ^ dlogBlockLog (3 * w) (bits.take (3 * w))
      ((bits.drop (3 * w + j * B (3 * w))).take (B (3 * w))) = h) :
    (g : ZMod N) ^ lsbValue (dlogOutput B k (3 * w, bits)) = h := by
  obtain ⟨hpN, hpg, hph⟩ := dlogPart_input hNw hgw hhw
  have hcheck (ℓ : ℕ) :
      dlogCheck (3 * w) (bits.take (3 * w)) ℓ = true ↔ (g : ZMod N) ^ ℓ = h := by
    rw [dlogCheck, htake, hpN, hpg, hph, isLog_iff (by omega)]
  obtain ⟨j, hj, hc⟩ := hj
  set cands := (List.range (k (3 * w))).map fun j =>
    dlogBlockLog (3 * w) (bits.take (3 * w)) ((bits.drop (3 * w + j * B (3 * w))).take (B (3 * w)))
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (xs := cands) (p := dlogCheck (3 * w) (bits.take (3 * w)))).mpr
      ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, (hcheck _).mpr hc⟩)
  obtain ⟨j', -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hc')
  have hlt : dlogBlockLog (3 * w) (bits.take (3 * w))
      ((bits.drop (3 * w + j' * B (3 * w))).take (B (3 * w))) < 2 ^ (3 * w) := by
    rw [dlogBlockLog, htake, hpN, hpg, hph]
    exact (dlogCandidate_lt (by omega) _ _ _ _).trans
      (hNw.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  simp only [dlogOutput]
  rw [hc', Option.getD_some, lsbValue_lowBits hlt]
  exact (hcheck _).mp (List.find?_some hc')

/-- **One block succeeds**: both phase estimates from its measured bits `l` are within
`2 ^ -(m + 2)` of `s / r` and `(s ℓ mod r) / r`, for some `s < r` coprime to `r`. -/
private abbrev DLogBlockFinds (n r ℓ : ℕ) (l : List Bool) : Prop :=
  ∃ s < r, Nat.Coprime s r ∧
    ‖(phaseDecodeBits (dlogPrec n) (dlogReps n) (l.take (dlogT n)) : ℝ) - s / r‖ₒ ≤
      1 / 2 ^ (dlogPrec n + 2) ∧
    ‖(phaseDecodeBits (dlogPrec n) (dlogReps n) ((l.drop (dlogT n)).take (dlogT n)) : ℝ) -
      (s * ℓ % r : ℕ) / r‖ₒ ≤ 1 / 2 ^ (dlogPrec n + 2)

/-- **A successful block yields a logarithm**: Shor's post-processing of its two phase
estimates is a logarithm of `h` to the base `g`. -/
private theorem pow_dlogBlockLog {w N g h r ℓ : ℕ} (hN : 1 < N) (hNw : N < 2 ^ w)
    (hgw : g < 2 ^ w) (hhw : h < 2 ^ w) (hr : orderOf (g : ZMod N) = r)
    (hh : (h : ZMod N) = (g : ZMod N) ^ ℓ) {l : List Bool} (hl : DLogBlockFinds (3 * w) r ℓ l) :
    (g : ZMod N) ^ dlogBlockLog (3 * w) (lowBits w N ++ lowBits w g ++ lowBits w h) l = h := by
  obtain ⟨hpN, hpg, hph⟩ := dlogPart_input hNw hgw hhw
  obtain ⟨s, hs, hcop, h₁, h₂⟩ := hl
  have hprec : (1 : ℝ) / 2 ^ (dlogPrec (3 * w) + 2) ≤ 1 / 2 ^ (2 * Nat.clog 2 N) := by
    have := Nat.clog_le_of_le_pow hNw.le
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two (by simp only [dlogPrec]; omega))
  rw [dlogBlockLog, hpN, hpg, hph]
  exact pow_dlogCandidate hN hr hh hs hcop (h₁.trans hprec) (h₂.trans hprec)

/-! ### One block -/

/-- The width of a block on inputs of length `n`, for the register widths `wC`. -/
private abbrev dlogWidth (wC : ℕ × List ℕ × List ℕ → ℕ) (n : ℕ) : ℕ :=
  wC (n / 3, dlogExpsG (dlogPrec n) (dlogReps n), dlogExpsH (dlogPrec n) (dlogReps n))

/-- The gates of a block on inputs of length `n`: Kitaev's tests with the controlled two-base
modular exponentiation `C`. -/
private def dlogBlockCodes (C : ℕ × List ℕ × List ℕ → List GateCode) (n : ℕ) :
    List PhaseGateCode :=
  kitaevCodes (dlogT n + dlogT n) (dlogMask (dlogPrec n) (dlogReps n))
    (C (n / 3, dlogExpsG (dlogPrec n) (dlogReps n), dlogExpsH (dlogPrec n) (dlogReps n)))

/-- Reading `c` qubits from `a` on is a slice of the list of all qubits. -/
private theorem ofFn_readBit_add {B a c : ℕ} (h : a + c ≤ B) (Z : Fin B → Bool) :
    (List.ofFn fun i : Fin c => readBit Z (a + i)) = ((List.ofFn Z).drop a).take c := by
  rw [← take_drop_ofFn_readBit (V := B) h]
  exact congrArg _ (congrArg _ (congrArg List.ofFn (funext fun i => readBit_of_lt Z i.isLt)))

/-- The start state of a block: the trailing zeros of `1` drop out. -/
private theorem inputState_dlogBlock {w N g h T W : ℕ} (hw : 0 < w) :
    inputState W (List.replicate T false ++ (lowBits w N ++ lowBits w g ++ lowBits w h) ++
      List.replicate (3 * w - 3 * w) false ++ [true]) =
    inputState W (List.replicate T false ++ lowBits w N ++ lowBits w g ++ lowBits w h ++
      lowBits w 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have h1 : lowBits (v + 1) 1 = [true] ++ List.replicate v false := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    rcases i with _ | i <;> simp [lowBits, Nat.testBit_succ]
  rw [h1, Nat.sub_self, List.replicate_zero, List.append_nil,
    show ∀ l : List Bool, l ++ ([true] ++ List.replicate v false) = l ++ [true] ++
      List.replicate v false from fun l => (List.append_assoc ..).symm,
    inputState_append_replicate_false]
  simp only [List.append_assoc]

/-- **The success probability of one block**: from its start state, one block succeeds with
probability at least `φ(r) / r · (1 - 8 m exp (-K / 800))`. -/
private theorem le_measureProb_dlogBlock {wC : ℕ × List ℕ × List ℕ → ℕ}
    {C : ℕ × List ℕ × List ℕ → List GateCode}
    (hrun : ∀ (n m K W : ℕ), wC (n, dlogExpsG m K, dlogExpsH m K) ≤ W → 0 < m →
      ∀ (N g h : ℕ), 1 < N → N < 2 ^ n → g < 2 ^ n → h < 2 ^ n →
      ∀ (r : ℕ) [NeZero r], orderOf (g : ZMod N) = r →
      ∀ ℓ : ℕ, (h : ZMod N) = (g : ZMod N) ^ ℓ →
      (Nat.totient r / r : ℝ) * (1 - 8 * m * exp (-(K : ℝ) / 800)) ≤
        measureProb
          (Circuit.run (Circuit.ofPhaseCodes W
            (kitaevCodes (m * 2 * K + m * 2 * K) (dlogMask m K)
              (C (n, dlogExpsG m K, dlogExpsH m K))))
            (inputState W (List.replicate (m * 2 * K + m * 2 * K) false ++ lowBits n N ++
              lowBits n g ++ lowBits n h ++ lowBits n 1)))
          (univ.filter fun X => ∃ s < r, Nat.Coprime s r ∧
            ‖phaseDecode (fun i k => readBit X (dlogLayout m K (false, (i, k)))) - s / r‖ₒ ≤
              1 / 2 ^ (m + 2) ∧
            ‖phaseDecode (fun i k => readBit X (dlogLayout m K (true, (i, k)))) -
              (s * ℓ % r : ℕ) / r‖ₒ ≤ 1 / 2 ^ (m + 2)))
    (hwle : ∀ n es fs, 2 * (es.length + 4 * n) ≤ wC (n, es, fs))
    {w N g h : ℕ} (hw : 0 < w) (hN : 1 < N) (hNw : N < 2 ^ w) (hgw : g < 2 ^ w)
    (hhw : h < 2 ^ w) {r : ℕ} [NeZero r] (hr : orderOf (g : ZMod N) = r) {ℓ : ℕ}
    (hh : (h : ZMod N) = (g : ZMod N) ^ ℓ) :
    (Nat.totient r / r : ℝ) *
        (1 - 8 * (dlogPrec (3 * w) : ℝ) * exp (-(dlogReps (3 * w) : ℝ) / 800)) ≤
      measureProb (Circuit.run (Circuit.ofPhaseCodes (dlogWidth wC (3 * w))
          (dlogBlockCodes C (3 * w)))
        (inputState (dlogWidth wC (3 * w)) (List.replicate (dlogT (3 * w) + dlogT (3 * w)) false ++
          (lowBits w N ++ lowBits w g ++ lowBits w h) ++ List.replicate (3 * w - 3 * w) false ++
            [true])))
        (univ.filter fun Z => DLogBlockFinds (3 * w) r ℓ (List.ofFn Z)) := by
  have h3 : 3 * w / 3 = w := by omega
  set m := dlogPrec (3 * w)
  set K := dlogReps (3 * w)
  have hW := hwle w (dlogExpsG m K) (dlogExpsH m K)
  rw [show (dlogExpsG m K).length = m * 2 * K + m * 2 * K by simp [dlogExpsG]] at hW
  have := hrun w m K _ le_rfl (by simp only [m, dlogPrec]; omega) N g h hN hNw hgw hhw r hr ℓ hh
  rw [show dlogWidth wC (3 * w) = wC (w, dlogExpsG m K, dlogExpsH m K) by
      simp only [dlogWidth, h3, m, K],
    show dlogBlockCodes C (3 * w) = kitaevCodes (m * 2 * K + m * 2 * K) (dlogMask m K)
      (C (w, dlogExpsG m K, dlogExpsH m K)) by simp only [dlogBlockCodes, h3, m, K],
    inputState_dlogBlock hw]
  refine this.trans (le_of_eq (congrArg _ (filter_congr fun Z _ => ?_)))
  have e1 : phaseDecode (fun i k => readBit Z (dlogLayout m K (false, (i, k)))) =
      (phaseDecodeBits m K ((List.ofFn Z).take (m * 2 * K)) : ℝ) := by
    have he := phaseDecode_kitaevLayout_eq (m := m) (K := K)
      (fun j : Fin (m * 2 * K) => readBit Z j)
    rwa [show (List.ofFn fun j : Fin (m * 2 * K) => readBit Z j) =
      (List.ofFn Z).take (m * 2 * K) by
        simpa using ofFn_readBit_add (a := 0) (c := m * 2 * K) (by omega) Z] at he
  have e2 : phaseDecode (fun i k => readBit Z (dlogLayout m K (true, (i, k)))) =
      (phaseDecodeBits m K (((List.ofFn Z).drop (m * 2 * K)).take (m * 2 * K)) : ℝ) := by
    rw [← ofFn_readBit_add (by omega)]
    exact phaseDecode_kitaevLayout_eq (fun j : Fin (m * 2 * K) => readBit Z (m * 2 * K + j))
  rw [e1, e2]

/-! ### The success probability -/

/-- **`4 w` blocks succeed with probability at least `2 / 3`**: with `m = 2 w` and
`K = 800 (w + 4)`, one block succeeds with probability at least `1 / (2 w)` when the order `r`
is below `2 ^ w`. -/
private theorem two_thirds_le_dlog_bound {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (hrw : r < 2 ^ w) :
    2 / 3 ≤ 1 - (1 - (Nat.totient r / r : ℝ) *
      (1 - 8 * (dlogPrec (3 * w) : ℝ) * exp (-(dlogReps (3 * w) : ℝ) / 800))) ^
        (4 * (3 * w / 3)) := by
  have h3 : 3 * w / 3 = w := by omega
  simp only [dlogPrec, dlogReps, h3]
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hφ : 1 / (w : ℝ) ≤ Nat.totient r / r := by
    have hlog := Nat.log_lt_of_lt_pow (b := 2) hr.ne' hrw
    have : (r : ℝ) ≤ Nat.totient r * w :=
      mod_cast (Nat.le_totient_mul_log_add_one _).trans (Nat.mul_le_mul_left _ (by omega))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hφ1 : (Nat.totient r / r : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.totient_le r)
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have he4 : (32 : ℝ) * w ≤ exp ((w : ℝ) + 4) := by
    rw [exp_add, show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, exp_add, exp_add, exp_add]
    have h2 : (7 : ℝ) ≤ exp 1 * exp 1 := by nlinarith
    have h4 : (32 : ℝ) ≤ exp 1 * exp 1 * exp 1 * exp 1 := by
      rw [show exp 1 * exp 1 * exp 1 * exp 1 = (exp 1 * exp 1) * (exp 1 * exp 1) by ring]
      nlinarith
    calc (32 : ℝ) * w ≤ (w + 1) * 32 := by linarith
      _ ≤ _ := mul_le_mul (add_one_le_exp _) h4 (by norm_num) (exp_pos _).le
  set ε := 1 - 8 * ((2 * w : ℕ) : ℝ) * exp (-((800 * (w + 4) : ℕ) : ℝ) / 800)
  have hε : 1 / 2 ≤ ε ∧ ε ≤ 1 := by
    have hx : -((800 * (w + 4) : ℕ) : ℝ) / 800 = -((w : ℝ) + 4) := by
      push_cast
      ring
    have hpos := exp_pos (-((w : ℝ) + 4))
    have hmul : exp (-((w : ℝ) + 4)) * exp ((w : ℝ) + 4) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    simp only [ε, hx]
    push_cast
    constructor <;> nlinarith
  set q := (Nat.totient r / r : ℝ) * ε
  have hq : 1 / (2 * (w : ℝ)) ≤ q := by
    calc 1 / (2 * (w : ℝ)) = 1 / w * (1 / 2) := by field_simp
      _ ≤ q := mul_le_mul hφ hε.1 (by norm_num) (by positivity)
  have hq1 : q ≤ 1 := by
    have : 0 ≤ (Nat.totient r / r : ℝ) := by positivity
    nlinarith
  have h := pow_le_one_third (p := 1 - q) (δ := 1 / (2 * (w : ℝ))) (k := 4 * w)
    (by linarith) (by linarith) (by
      push_cast
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith)
  linarith

/-! ### The uniform family -/

private theorem dlogExpsG_eq (m K : ℕ) :
    dlogExpsG m K = kitaevExps m K ++ (List.range (m * 2 * K)).map fun _ => 0 := by
  simp [dlogExpsG, kitaevExps, List.ofFn_fin_append, List.ofFn_const]

private theorem dlogExpsH_eq (m K : ℕ) :
    dlogExpsH m K = ((List.range (m * 2 * K)).map fun _ => 0) ++ kitaevExps m K := by
  simp [dlogExpsH, kitaevExps, List.ofFn_fin_append, List.ofFn_const]

private theorem dlogMask_eq (m K : ℕ) : dlogMask m K = kitaevMask m K ++ kitaevMask m K := by
  simp only [dlogMask, kitaevMask, List.ofFn_fin_append]

private theorem dlogParams_polyTime :
    ComputableInPolyTime (fun n => (n / 3, dlogExpsG (dlogPrec n) (dlogReps n),
        dlogExpsH (dlogPrec n) (dlogReps n))) encUnary
      (encProd encUnary (encProd (encList encNat) (encList encNat))) := by
  have hdiv := ComputableInPolyTime.unary_div_const 3
  have hm : ComputableInPolyTime dlogPrec encUnary encUnary := by polytime
  have hK : ComputableInPolyTime dlogReps encUnary encUnary := by polytime
  have he := computableInPolyTime_kitaevExps hm hK
  simp only [dlogExpsG_eq, dlogExpsH_eq]
  polytime

/-- **Shor's theorem for discrete logarithms**: discrete logarithms are computed with bounded
error in polynomial time on a quantum computer. A polynomial-time uniform family of quantum
circuits over the Hadamard, NOT, CNOT and Toffoli gates does the following for all `N > 1`, `g`
coprime to `N` and `h ≡ g ^ ℓ (mod N)`, all below `2 ^ w`. On the input `N ‖ g ‖ h` of three
binary numerals of `w` bits (least significant bit first), it leaves a number `ℓ'` with
`g ^ ℓ' ≡ h (mod N)` on its first `3 w` qubits with probability at least `2 / 3`. -/
theorem exists_uniformCircuitFamily_discreteLog :
    ∃ F : UniformCircuitFamily, ∀ (w N g h : ℕ), 1 < N → N < 2 ^ w → g < 2 ^ w → h < 2 ^ w →
      Nat.Coprime g N → (∃ ℓ : ℕ, (h : ZMod N) = (g : ZMod N) ^ ℓ) →
      2 / 3 ≤ measureProb (Circuit.run (Circuit.ofCodes (F.width (3 * w)) (F.gates (3 * w)))
          (inputState (F.width (3 * w)) (lowBits w N ++ lowBits w g ++ lowBits w h)))
        (univ.filter fun Y =>
          (g : ZMod N) ^ lsbValue (List.ofFn fun i : Fin (3 * w) => readBit Y i) = h) := by
  obtain ⟨wC, C, -, hw, hC, hwle, -, hcl, hrun⟩ := exists_kitaevRegDiscreteLog_phaseDecode
  have hB : ComputableInPolyTime (dlogWidth wC) encUnary encUnary := hw.comp dlogParams_polyTime
  have hT : ComputableInPolyTime (fun n => dlogT n + dlogT n) encUnary encUnary := by polytime
  have hk : ComputableInPolyTime (fun n => 4 * (n / 3)) encUnary encUnary := by polytime
  have hblk : ComputableInPolyTime (dlogBlockCodes C) encUnary (encList encPhaseGateCode) := by
    have hm : ComputableInPolyTime dlogPrec encUnary encUnary := by polytime
    have hK : ComputableInPolyTime dlogReps encUnary encUnary := by polytime
    have hmask := computableInPolyTime_kitaevMask hm hK
    have hcodes : dlogBlockCodes C = fun n => kitaevCodes (dlogT n + dlogT n)
        (kitaevMask (dlogPrec n) (dlogReps n) ++ kitaevMask (dlogPrec n) (dlogReps n))
        (C (n / 3, dlogExpsG (dlogPrec n) (dlogReps n), dlogExpsH (dlogPrec n) (dlogReps n))) :=
      funext fun n => by simp only [dlogBlockCodes, dlogMask_eq]
    rw [hcodes]
    exact computableInPolyTime_kitaevCodes hT (by polytime) (hC.comp dlogParams_polyTime)
  have hsize (n : ℕ) : 2 * (dlogT n + dlogT n + 4 * (n / 3)) ≤ dlogWidth wC n := by
    have := hwle (n / 3) (dlogExpsG (dlogPrec n) (dlogReps n)) (dlogExpsH (dlogPrec n) (dlogReps n))
    rwa [show (dlogExpsG (dlogPrec n) (dlogReps n)).length = dlogT n + dlogT n by
      simp [dlogExpsG]] at this
  obtain ⟨G, hG⟩ := exists_uniformCircuitFamily_repeatSelect (B := dlogWidth wC)
    (t := fun n => dlogT n + dlogT n) (u := id) (k := fun n => 4 * (n / 3))
    (blk := dlogBlockCodes C) (F := dlogOutput (dlogWidth wC) fun n => 4 * (n / 3)) hB hT
    ComputableInPolyTime.id' hk hblk (dlogOutput_polyTime hB hk) (fun _ _ => length_lowBits _ _)
    (fun n => wellFormed_kitaevCodes (by have := hsize n; omega) _ fun g hg => (hcl _ g hg).2)
    (fun _ => le_rfl) (fun n hk => by have := hsize n; simp only [id]; omega)
  refine ⟨G, fun w N g h hN hNw hgw hhw hcop ⟨ℓ, hh⟩ => ?_⟩
  have hlen : (lowBits w N ++ lowBits w g ++ lowBits w h).length = 3 * w := by
    simp only [List.length_append, length_lowBits]
    omega
  have hG' := hG (lowBits w N ++ lowBits w g ++ lowBits w h)
  rw [hlen] at hG'
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hNw; omega
  have : NeZero N := ⟨by omega⟩
  have hr0 : 0 < orderOf (g : ZMod N) := by
    rw [← ZMod.coe_unitOfCoprime g hcop, orderOf_units]
    exact orderOf_pos _
  have : NeZero (orderOf (g : ZMod N)) := ⟨hr0.ne'⟩
  have hrN : orderOf (g : ZMod N) ≤ N := orderOf_le_card_univ.trans (ZMod.card N).le
  refine (two_thirds_le_dlog_bound hw0 hr0 (by omega)).trans (hG'
    (DLogBlockFinds (3 * w) (orderOf (g : ZMod N)) ℓ) (fun l => (g : ZMod N) ^ lsbValue l = h) _
    (le_measureProb_dlogBlock hrun hwle hw0 hN hNw hgw hhw rfl hh)
    fun bits _ htake ⟨j, hj, hQ⟩ => pow_lsbValue_dlogOutput hN hNw hgw hhw htake ⟨j, hj, ?_⟩)
  rw [htake]
  exact pow_dlogBlockLog hN hNw hgw hhw rfl hh hQ

end Cslib.Quantum
