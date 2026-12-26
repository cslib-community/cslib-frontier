/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Counter
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Algorithms.Quantum.DLogRecovery
import CslibFrontier.Algorithms.Quantum.ShorDiscreteLog
import CslibFrontier.Computability.Complexity.Classes.BQP.AdaptiveSearch
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd

/-!
# Least discrete logarithm and `DISCRETE_LOG ∈ BQP`

Two results completing the discrete-logarithm part of the Shor plan (issue 20506):

1. **Least discrete logarithm** (`Cslib.Quantum.exists_uniformCircuitFamily_leastDiscreteLog`):
   a polynomial-time uniform family of quantum circuits over the Hadamard, NOT, CNOT and Toffoli
   gates outputs, for all `N > 1`, `g` coprime to `N`, and `h ≡ g ^ ℓ (mod N)` all below `2 ^ w`,
   the **least** discrete logarithm `ℓ' < orderOf (g : ZMod N)` with `g ^ ℓ' ≡ h (mod N)` on its
   first `3 w` qubits with probability at least `2 / 3`.

   The circuit instantiates the shared Kitaev repeat-and-select assembly
   `Cslib.Quantum.exists_uniformCircuitFamily_dlogRepeatSelect`
   (`CslibFrontier/Algorithms/Quantum/ShorDiscreteLog.lean`) with minimum-valid-candidate classical
   selection (`Cslib.Quantum.selectLeastLog`, `CslibFrontier/Algorithms/Quantum/DLogRecovery.lean`)
   across the `4 w` parallel blocks. Because every valid logarithm `ℓ'` satisfies
   `ℓ % orderOf (g : ZMod N) ≤ ℓ'` and every successful block recovers `ℓ % orderOf (g : ZMod N)`,
   taking the minimum among all candidates passing `g ^ ℓ' ≡ h (mod N)` returns the exact least
   discrete logarithm whenever at least one block succeeds.

2. **Discrete logarithm as a decision problem in `BQP`** (`Cslib.Complexity.DISCRETE_LOG_mem_BQP`):
   `Cslib.Complexity.DISCRETE_LOG` asks, for binary-encoded `(N, g, h, k)`, whether `1 < N`,
   `Nat.Coprime g N`, and `∃ ℓ ≤ k, (g : ZMod N) ^ ℓ = h`. A single query (`T = 1`, `δ = 1 / 3`)
   via `Cslib.Complexity.mem_BQP_of_adaptiveSearch` to the least-discrete-logarithm family decides
   `DISCRETE_LOG` in `BQP`: classical post-processing checks `1 < N`, `Nat.gcd g N = 1`,
   `g ^ ℓ' ≡ h (mod N)`, and `ℓ' ≤ k`.

**Deviations from [Shor][Shor1997].** Shor computes discrete logarithms modulo a prime `p` to a
generator `g` as a search problem; the bounded-exponent decision version `DISCRETE_LOG` is the
standard BQP decision corollary. Here `N` is any modulus `> 1`, `g` any unit modulo `N`, and `h`
any residue; Kitaev's phase estimation ([Kitaev, Shen, Vyalyi][KitaevShenVyalyi2002], §13.5) with
the phase gate `S` compiled exactly by Aharonov's real encoding replaces Shor's quantum Fourier
transform `A_q`. The polynomial size bound is existential, and classical post-processing runs
inside the circuit.

## Main definitions

* `Cslib.Complexity.DiscreteLogBoundInstance`, `Cslib.Complexity.encDiscreteLogBoundInstance`:
  instances `(N, g, h, k)` and their binary encoding.
* `Cslib.Complexity.DISCRETE_LOG`: the instances `(N, g, h, k)` with `1 < N`, `g` coprime to `N`,
  and `g ^ ℓ ≡ h (mod N)` for some `ℓ ≤ k`.

## Main results

* `Cslib.Quantum.exists_uniformCircuitFamily_leastDiscreteLog`: uniform quantum circuits computing
  the least discrete logarithm with probability at least `2 / 3`.
* `Cslib.Complexity.DISCRETE_LOG_mem_BQP`: discrete logarithm as a decision problem is in `BQP`.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §6 (arXiv:quant-ph/9508027v2, pp. 19–24)
* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002], §13.5
-/

public section

namespace Cslib.Quantum

open Cslib.BitString Turing.MultiTapeTM

/-! ### Least discrete logarithm: minimum-valid block selection and uniform family -/

/-- The selection for `4 * (n / 3)` blocks of `B n` bits after the input of length `n`: the
minimum block candidate passing `g ^ ℓ' ≡ h (mod N)`, else `0`, in `n` bits. -/
private def leastDLogOutput (B : ℕ → ℕ) (q : ℕ × List Bool) : List Bool :=
  lowBits q.1 (selectLeastLog (dlogPart q.1 0 (q.2.take q.1))
    (dlogPart q.1 1 (q.2.take q.1)) (dlogPart q.1 2 (q.2.take q.1))
    ((List.range (4 * (q.1 / 3))).map fun j =>
      dlogBlockLog q.1 (q.2.take q.1)
        ((q.2.drop (q.1 + j * B q.1)).take (B q.1))))

/-- The classical minimum-valid-candidate selection across the `4 * (n / 3)` blocks is
polynomial-time. -/
private theorem leastDLogOutput_polyTime {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime (leastDLogOutput B) (encProd encUnary encBits) encBits := by
  polytime [leastDLogOutput]

/-- When some block yields `ℓ % orderOf (g : ZMod N)`, `leastDLogOutput` outputs a discrete
logarithm strictly below `orderOf (g : ZMod N)`. -/
private theorem leastDLogOutput_spec {B : ℕ → ℕ} {w N g h ℓ : ℕ} (hN : 1 < N)
    (hcop : Nat.Coprime g N) (hNw : N < 2 ^ w) (hgw : g < 2 ^ w) (hhw : h < 2 ^ w)
    (hh : (h : ZMod N) = (g : ZMod N) ^ ℓ) {bits : List Bool}
    (htake : bits.take (3 * w) = lowBits w N ++ lowBits w g ++ lowBits w h)
    (hj : ∃ j < 4 * w, dlogBlockLog (3 * w) (bits.take (3 * w))
      ((bits.drop (3 * w + j * B (3 * w))).take (B (3 * w))) = ℓ % orderOf (g : ZMod N)) :
    (g : ZMod N) ^ lsbValue (leastDLogOutput B (3 * w, bits)) = h ∧
      lsbValue (leastDLogOutput B (3 * w, bits)) < orderOf (g : ZMod N) := by
  obtain ⟨hpN, hpg, hph⟩ := dlogPart_input hNw hgw hhw
  have : NeZero N := ⟨by omega⟩
  have hr0 : 0 < orderOf (g : ZMod N) := by
    rw [← ZMod.coe_unitOfCoprime g hcop, orderOf_units]
    exact orderOf_pos _
  have hlt : ℓ % orderOf (g : ZMod N) < 2 ^ (3 * w) :=
    (Nat.mod_lt ℓ hr0).trans <|
      (orderOf_le_card_univ.trans (ZMod.card N).le).trans_lt
        (hNw.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  obtain ⟨j, hj, hc⟩ := hj
  have hsel : leastDLogOutput B (3 * w, bits) = lowBits (3 * w) (ℓ % orderOf (g : ZMod N)) := by
    simp only [leastDLogOutput, htake, hpN, hpg, hph]
    rw [selectLeastLog_eq_mod_orderOf hr0 hh
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), by rwa [← htake]⟩)]
  rw [hsel, lsbValue_lowBits hlt, pow_mod_orderOf, hh]
  exact ⟨rfl, Nat.mod_lt ℓ hr0⟩

/-- **Shor's theorem for least discrete logarithms**: a polynomial-time uniform family of quantum
circuits over the Hadamard, NOT, CNOT and Toffoli gates computes the **least** discrete logarithm
with bounded error. For all `N > 1`, `g` coprime to `N`, and `h ≡ g ^ ℓ (mod N)` all below `2 ^ w`,
on the input `N ‖ g ‖ h` of three `w`-bit binary numerals (least significant bit first), it leaves
on its first `3 w` qubits the unique `ℓ' < orderOf (g : ZMod N)` with `g ^ ℓ' ≡ h (mod N)` with
probability at least `2 / 3`. -/
theorem exists_uniformCircuitFamily_leastDiscreteLog :
    ∃ F : UniformCircuitFamily, ∀ (w N g h : ℕ), 1 < N → N < 2 ^ w → g < 2 ^ w → h < 2 ^ w →
      Nat.Coprime g N → (∃ ℓ : ℕ, (h : ZMod N) = (g : ZMod N) ^ ℓ) →
      2 / 3 ≤ measureProb (Circuit.run (Circuit.ofCodes (F.width (3 * w)) (F.gates (3 * w)))
          (inputState (F.width (3 * w)) (lowBits w N ++ lowBits w g ++ lowBits w h)))
        (Finset.univ.filter fun Y =>
          (g : ZMod N) ^
              Cslib.BitString.lsbValue (List.ofFn fun i : Fin (3 * w) => readBit Y i) = h ∧
          Cslib.BitString.lsbValue (List.ofFn fun i : Fin (3 * w) => readBit Y i) <
            orderOf (g : ZMod N)) :=
  exists_uniformCircuitFamily_dlogRepeatSelect
    (F := leastDLogOutput)
    (fun hB => leastDLogOutput_polyTime hB)
    (fun _ _ _ => length_lowBits _ _)
    (fun _ N g h l => (g : ZMod N) ^ lsbValue l = h ∧ lsbValue l < orderOf (g : ZMod N))
    fun _ _ _ _ _ _ hN hNw hgw hhw hcop hh _ htake hj =>
      leastDLogOutput_spec hN hcop hNw hgw hhw hh htake hj

end Cslib.Quantum

/-! ### Discrete logarithm as a decision problem in `BQP` -/

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- An instance of discrete logarithm as a decision problem: modulus `N`, base `g`, target `h`,
and upper bound `k` on the exponent. -/
@[ext]
structure DiscreteLogBoundInstance where
  /-- The modulus. -/
  N : ℕ
  /-- The base. -/
  g : ℕ
  /-- The target residue. -/
  h : ℕ
  /-- The upper bound on the discrete logarithm. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The binary encoding of discrete-logarithm decision instances: `N`, `g`, `h`, and `k` in
binary, least significant bit first and right-nested framed
(`encProd encNat (encProd encNat (encProd encNat encNat))`). -/
enc_structure encDiscreteLogBoundInstance : DiscreteLogBoundInstance where
  N : encNat,
  g : encNat,
  h : encNat,
  k : encNat

/-- **Discrete logarithm as a decision problem**: instances `(N, g, h, k)` with `1 < N`, `g`
coprime to `N`, and `g ^ ℓ ≡ h (mod N)` for some `ℓ ≤ k`. -/
@[expose] def DISCRETE_LOG : Set DiscreteLogBoundInstance :=
  {x | 1 < x.N ∧ Nat.Coprime x.g x.N ∧ ∃ ℓ ≤ x.k, (x.g : ZMod x.N) ^ ℓ = x.h}

attribute [nolint defsWithUnderscore] DISCRETE_LOG

/-! #### Non-vacuity and boundary witnesses -/

private example (x : DiscreteLogBoundInstance) :
    encDiscreteLogBoundInstance x =
      encProd encNat (encProd encNat (encProd encNat encNat)) (x.N, (x.g, (x.h, x.k))) :=
  rfl

private example : (⟨5, 2, 3, 3⟩ : DiscreteLogBoundInstance) ∈ DISCRETE_LOG :=
  ⟨by decide, by decide, 3, le_rfl, by decide⟩

private example : (⟨5, 2, 3, 2⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨-, -, ℓ, hℓ, hpow⟩
  interval_cases ℓ <;> revert hpow <;> decide

private example : (⟨7, 2, 4, 3⟩ : DiscreteLogBoundInstance) ∈ DISCRETE_LOG :=
  ⟨by decide, by decide, 2, by decide, by decide⟩

private example : (⟨7, 2, 3, 10⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨-, -, ℓ, hℓ, hpow⟩
  interval_cases ℓ <;> revert hpow <;> decide

private example : (⟨6, 2, 4, 2⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨-, hcop, -⟩
  exact absurd hcop (by decide)

private example : (⟨0, 1, 1, 0⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨hN, -⟩
  exact absurd hN (by decide)

private example : (⟨1, 0, 0, 0⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨hN, -⟩
  exact absurd hN (by decide)

private example : (⟨5, 7, 9, 2⟩ : DiscreteLogBoundInstance) ∈ DISCRETE_LOG :=
  ⟨by decide, by decide, 2, le_rfl, by decide⟩

private example : (⟨5, 2, 1, 0⟩ : DiscreteLogBoundInstance) ∈ DISCRETE_LOG :=
  ⟨by decide, by decide, 0, le_rfl, by decide⟩

private example : ∃ (w N g h : ℕ), 1 < N ∧ N < 2 ^ w ∧ g < 2 ^ w ∧ h < 2 ^ w ∧
    Nat.Coprime g N ∧ (∃ ℓ : ℕ, (h : ZMod N) = (g : ZMod N) ^ ℓ) :=
  ⟨2, 3, 2, 2, by decide, by decide, by decide, by decide, by decide, 1, by decide⟩

/-! #### Single-query reduction to `exists_uniformCircuitFamily_leastDiscreteLog` -/

open Quantum Cslib.BitString

/-- The query sent to the least-discrete-logarithm circuit: `N ‖ g ‖ h`, each in `w` bits where
`w = (encDiscreteLogBoundInstance a).length`. -/
private def dlogQuery (p : DiscreteLogBoundInstance × List (List Bool)) : List Bool :=
  let w := (encDiscreteLogBoundInstance p.1).length
  lowBits w p.1.N ++ lowBits w p.1.g ++ lowBits w p.1.h

/-- The classical decision from the single query answer `ys`: check `1 < N`, `gcd g N = 1`,
`g ^ ℓ' ≡ h (mod N)`, and `ℓ' ≤ k` for `ℓ' = lsbValue (ys.headD [])`. -/
private def dlogDecision (p : DiscreteLogBoundInstance × List (List Bool)) : Bool :=
  let ℓ := lsbValue (p.2.headD [])
  decide (1 < p.1.N) && decide (Nat.gcd p.1.g p.1.N = 1) &&
    isLog p.1.N p.1.g p.1.h ℓ && decide (ℓ ≤ p.1.k)

open Classical in
/-- The specification predicate for the least-discrete-logarithm search query: `q` unpacks to
`(N, g, h)` with `1 < N`, `g` coprime to `N`, and `y` encodes the least discrete logarithm
`ℓ' < orderOf (g : ZMod N)` with `g ^ ℓ' = h`. -/
private noncomputable def leastDLogOk (p : List Bool × List Bool) : Bool :=
  let w := p.1.length / 3
  let N := dlogPart (3 * w) 0 p.1
  let g := dlogPart (3 * w) 1 p.1
  let h := dlogPart (3 * w) 2 p.1
  let ℓ := lsbValue p.2
  decide (1 < N ∧ Nat.Coprime g N ∧ (g : ZMod N) ^ ℓ = h ∧ ℓ < orderOf (g : ZMod N))

/-- Each of `N`, `g`, and `h` fits strictly below `2 ^ (encDiscreteLogBoundInstance a).length`. -/
private theorem fields_lt_two_pow_encLength (a : DiscreteLogBoundInstance) :
    a.N < 2 ^ (encDiscreteLogBoundInstance a).length ∧
      a.g < 2 ^ (encDiscreteLogBoundInstance a).length ∧
      a.h < 2 ^ (encDiscreteLogBoundInstance a).length := by
  have bound {n : ℕ} (hle : (encNat n).length ≤ (encDiscreteLogBoundInstance a).length) :
      n < 2 ^ (encDiscreteLogBoundInstance a).length :=
    (Nat.lt_size_self n).trans_le <| Nat.pow_le_pow_right zero_lt_two <| by
      rwa [encNat_apply, Nat.size_eq_bits_len] at hle
  exact ⟨bound (encDiscreteLogBoundInstance_N_length_le a),
    bound (encDiscreteLogBoundInstance_g_length_le a),
    bound (encDiscreteLogBoundInstance_h_length_le a)⟩

/-- The query word has length `3 * (encDiscreteLogBoundInstance a).length`. -/
private theorem length_dlogQuery (a : DiscreteLogBoundInstance) (ys : List (List Bool)) :
    (dlogQuery (a, ys)).length = 3 * (encDiscreteLogBoundInstance a).length := by
  simp only [dlogQuery, List.length_append, length_lowBits]
  omega

/-- Constructing `dlogQuery` is computable in polynomial time. -/
private theorem dlogQuery_polyTime :
    ComputableInPolyTime dlogQuery
      (encProd encDiscreteLogBoundInstance (encList encBits)) encBits := by
  polytime [dlogQuery]

/-- Computing `dlogDecision` is computable in polynomial time. -/
private theorem dlogDecision_polyTime :
    ComputableInPolyTime dlogDecision
      (encProd encDiscreteLogBoundInstance (encList encBits)) encBool := by
  have _ := isLog_polyTime
  polytime [dlogDecision]

/-- Characterization of `leastDLogOk` on `dlogQuery (a, ys)`. -/
private theorem leastDLogOk_dlogQuery_iff (a : DiscreteLogBoundInstance) (ys : List (List Bool))
    (y : List Bool) :
    leastDLogOk (dlogQuery (a, ys), y) = true ↔
      1 < a.N ∧ Nat.Coprime a.g a.N ∧ (a.g : ZMod a.N) ^ lsbValue y = a.h ∧
        lsbValue y < orderOf (a.g : ZMod a.N) := by
  obtain ⟨hN, hg, hh⟩ := fields_lt_two_pow_encLength a
  obtain ⟨hpN, hpg, hph⟩ := dlogPart_input hN hg hh
  dsimp only [leastDLogOk]
  rw [decide_eq_true_eq, length_dlogQuery, Nat.mul_div_right _ (by decide), dlogQuery,
    hpN, hpg, hph]

/-- On any valid length-1 answer list for `leastDLogOk`, `dlogDecision` decides `DISCRETE_LOG`. -/
private theorem dlogDecision_eq_true_iff (a : DiscreteLogBoundInstance) (ys : List (List Bool))
    (hlen : ys.length = 1)
    (hv : AdaptiveSearch.Valid leastDLogOk (fun ys => dlogQuery (a, ys)) ys) :
    dlogDecision (a, ys) = true ↔ a ∈ DISCRETE_LOG := by
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen
  dsimp only [dlogDecision, List.headD_cons]
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, lsbValue y, of_decide_eq_true h.2, (isLog_iff (by omega)).mp h.1.2⟩
  · rintro ⟨hN, hcop, ℓ, hℓk, hpow⟩
    have : NeZero a.N := ⟨by omega⟩
    have hr0 : 0 < orderOf (a.g : ZMod a.N) := by
      rw [← ZMod.coe_unitOfCoprime a.g hcop, orderOf_units]
      exact orderOf_pos _
    have hlt : ℓ % orderOf (a.g : ZMod a.N) < 2 ^ (encDiscreteLogBoundInstance a).length :=
      (Nat.mod_lt ℓ hr0).trans <|
        (orderOf_le_card_univ.trans (ZMod.card a.N).le).trans_lt (fields_lt_two_pow_encLength a).1
    have hok := hv 0 (by simp)
      ⟨lowBits (encDiscreteLogBoundInstance a).length (ℓ % orderOf (a.g : ZMod a.N)),
        (leastDLogOk_dlogQuery_iff a [] _).mpr <| by
          rw [lsbValue_lowBits hlt, pow_mod_orderOf, hpow]
          exact ⟨hN, hcop, rfl, Nat.mod_lt ℓ hr0⟩⟩
    obtain ⟨-, -, hpow', hlt'⟩ := (leastDLogOk_dlogQuery_iff a [] y).mp hok
    have hmod := (orderOf_pos_iff.mp hr0).pow_eq_pow_iff_modEq.mp (hpow'.trans hpow.symm)
    have hle : lsbValue y ≤ a.k :=
      calc lsbValue y = lsbValue y % orderOf (a.g : ZMod a.N) := (Nat.mod_eq_of_lt hlt').symm
        _ = ℓ % orderOf (a.g : ZMod a.N) := hmod
        _ ≤ ℓ := Nat.mod_le ℓ _
        _ ≤ a.k := hℓk
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hN, hcop⟩, (isLog_iff (by omega)).mpr hpow'⟩, decide_eq_true hle⟩

/-- A least-discrete-logarithm circuit family achieves `searchProb leastDLogOk ≥ 1 - 1 / 3` on
every satisfiable query `dlogQuery (a, ys)`. -/
private theorem two_thirds_le_searchProb_leastDLogOk {F : UniformCircuitFamily}
    (hF : ∀ (w N g h : ℕ), 1 < N → N < 2 ^ w → g < 2 ^ w → h < 2 ^ w →
      Nat.Coprime g N → (∃ ℓ : ℕ, (h : ZMod N) = (g : ZMod N) ^ ℓ) →
      2 / 3 ≤ measureProb (Circuit.run (Circuit.ofCodes (F.width (3 * w)) (F.gates (3 * w)))
          (inputState (F.width (3 * w)) (lowBits w N ++ lowBits w g ++ lowBits w h)))
        (Finset.univ.filter fun Y =>
          (g : ZMod N) ^
              Cslib.BitString.lsbValue (List.ofFn fun i : Fin (3 * w) => readBit Y i) = h ∧
          Cslib.BitString.lsbValue (List.ofFn fun i : Fin (3 * w) => readBit Y i) <
            orderOf (g : ZMod N)))
    (a : DiscreteLogBoundInstance) (ys : List (List Bool))
    (hs : ∃ y, leastDLogOk (dlogQuery (a, ys), y) = true) :
    1 - (1 / 3 : ℝ) ≤ F.searchProb leastDLogOk (dlogQuery (a, ys)) := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨hN, hcop, hpow, -⟩ := (leastDLogOk_dlogQuery_iff a ys y).mp hy
  obtain ⟨hNw, hgw, hhw⟩ := fields_lt_two_pow_encLength a
  set w := (encDiscreteLogBoundInstance a).length
  have h1 := hF w a.N a.g a.h hN hNw hgw hhw hcop ⟨lsbValue y, hpow.symm⟩
  rw [UniformCircuitFamily.searchProb]
  generalize hl : (dlogQuery (a, ys)).length = l
  obtain rfl : l = 3 * w := hl.symm.trans (length_dlogQuery a ys)
  refine (show (1 : ℝ) - 1 / 3 ≤ 2 / 3 by norm_num).trans (h1.trans_eq ?_)
  congr 1
  ext Y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, leastDLogOk_dlogQuery_iff]
  exact ⟨fun h => ⟨hN, hcop, h⟩, fun h => h.2.2⟩

/-- **Discrete logarithm as a decision problem is in `BQP`**: a polynomial-time uniform family of
quantum circuits over the Hadamard, NOT, CNOT and Toffoli gates decides with bounded error whether
there exists `ℓ ≤ k` with `g ^ ℓ ≡ h (mod N)`, for binary-encoded `(N, g, h, k)` with `1 < N` and
`g` coprime to `N`. -/
theorem DISCRETE_LOG_mem_BQP : DISCRETE_LOG ∈ BQP encDiscreteLogBoundInstance := by
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily_leastDiscreteLog
  exact mem_BQP_of_adaptiveSearch F (ok := leastDLogOk) (L := fun n => 3 * n) (T := fun _ => 1)
    (by polytime) (by polytime) dlogQuery_polyTime length_dlogQuery dlogDecision_polyTime
    (δ := fun _ => 1 / 3) (fun _ => by norm_num) (two_thirds_le_searchProb_leastDLogOk hF)
    fun a ys hlen _ hv => dlogDecision_eq_true_iff a ys hlen hv

end Cslib.Complexity
