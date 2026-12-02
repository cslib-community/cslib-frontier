/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Interactive.GKR.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.List.OfFn

/-! # A Boolean input family with unbounded GKR depth -/

public section

namespace CslibFrontierTests.GKRDepthTime

open Cslib Cslib.Complexity Cslib.Probability Cslib.Interactive.GKR Turing.MultiTapeTM

/-- Every level squares the first value of the preceding level. The input level represents
every bit of the word, and every subsequent level contains one gate. -/
def circuit (n : ℕ) : LayeredCircuit where
  depth := n + 1
  width i := if i = 0 then n.size else 0
  gate _ _ := .mul
  left _ _ _ := false
  right _ _ _ := false

private def wiring (q : WiringQuery ℕ) : Bool :=
  decide (Gate.mul = q.gate) && (q.leftGate.all (!·) && q.rightGate.all (!·))

open ComputableInLogSpace in
private theorem wiring_space :
    ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool := by
  have fields : ComputableInLogSpace
      (fun q : WiringQuery ℕ => (q.index, q.gate, q.layer, q.outGate, q.leftGate, q.rightGate))
      (encWiringQuery ℕ encUnary encNat) (encWiringQueryFields ℕ encUnary encNat) :=
    of_eq (encWiringQuery_apply ℕ encUnary encNat)
  have labels := snd' (snd' (snd' (snd' fields)))
  exact bool_and (equal (const Gate.mul) (fst' (snd' fields)))
    (bool_and ((bitsAll (!·)).comp (fst' labels)) ((bitsAll (!·)).comp (snd' labels)))

private theorem wiring_correct (n : ℕ) (g : Gate) (i : ℕ) (_ : i < (circuit n).depth)
    (a : Fin ((circuit n).width (i + 1)) → Bool) (b c : Fin ((circuit n).width i) → Bool) :
    wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (circuit n).isWiring g i a b c := by
  have bits {k : ℕ} (f : Fin k → Bool) :
      (List.ofFn f).all (!·) = decide ((fun _ => false) = f) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      funext i
      have ha := h (f i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      cases hb : f i <;> simp_all
    · rintro rfl v hv
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hv
      rfl
  apply Bool.eq_iff_iff.mpr
  simp only [wiring, LayeredCircuit.isWiring, Bool.and_eq_true, decide_eq_true_eq]
  rw [bits b, bits c]
  simp only [decide_eq_true_eq]
  rfl

/-- Total represented gate capacity across all levels. -/
def size (n : ℕ) : ℕ := n + 1 + 2 ^ n.size

/-- A prime between 100 and 200 times the input length plus one. -/
noncomputable def prime (n : ℕ) : ℕ :=
  (Nat.exists_prime_lt_and_le_two_mul (100 * (n + 1)) (by omega)).choose

private theorem prime_range (n : ℕ) : (prime n).Prime ∧ 100 * (n + 1) < prime n ∧
    prime n ≤ 2 * (100 * (n + 1)) :=
  (Nat.exists_prime_lt_and_le_two_mul (100 * (n + 1)) (by omega)).choose_spec

private theorem true_first_correct (p : ℕ) (suffix : List Bool) :
    (Instance.ofBooleanWord p (true :: suffix)).CorrectOutputFor circuit := by
  let n := (true :: suffix).length
  let x := tableFn p ((circuit n).width 0) ((true :: suffix).map Bool.toNat)
  have hinput : x (fun _ => false) = 1 := by
    simp [x, tableFn, List.ofFn_const, BitString.binaryValue_replicate_false]
  have hvalue (k : ℕ) : (circuit n).value x k (fun _ => false) = 1 := by
    induction k with
    | zero => exact hinput
    | succ k ih =>
      change (circuit n).value x k (fun _ => false) * (circuit n).value x k (fun _ => false) = 1
      rw [ih, one_mul]
  change tableFn p ((circuit n).width (circuit n).depth) [1] = (circuit n).output x
  funext label
  have hlabel : label = fun _ => false := funext fun i => Fin.elim0 i
  rw [hlabel, LayeredCircuit.output, hvalue]
  simp [tableFn, List.ofFn_const, BitString.binaryValue_replicate_false]

/-- A single native verifier covers all input words and all depths, on primes exceeding the
soundness threshold. Its control reads the input length and binary layer labels. -/
theorem on_boolean_words :
    ∃ (check : LineEquation ℕ → WordOracleComp Unit Bool) (t : Instance ℕ → ℕ)
      (Q : ℕ → ℕ),
    ComputesOracleInTimeOn (encInstance ℕ encNat) encBool t (verifierWithLineCheck circuit check) ∧
    PolynomiallyBounded Q ∧
    ∀ w : List Bool, let n := w.length
      t (Instance.ofBooleanWord (prime n) w) ≤ (2 * n + 2) * Q (size n).log2 ∧
        (prime n).Prime ∧ minModulus (circuit n) ≤ prime n ∧
        (∀ suffix, w = true :: suffix → ∃ P,
          acceptProb (verifierWithLineCheck circuit check
            (Instance.ofBooleanWord (prime n) w)) P = 1) := by
  open ComputableInPolyTime in
  have hd : ComputableInPolyTime (fun n => (circuit n).depth) encNat encNat :=
    binary_add' id' (const 1)
  have hw : ComputableInPolyTime (fun q : ℕ × ℕ => (circuit q.1).width q.2)
      (encProd encNat encNat) encUnary :=
    ite_decide (decide_eq' (snd _ _) (const 0)) (binary_size.comp (fst _ _)) (const 0)
  have hfield : PolyBounded size prime := PolyBounded.of_forall_le 200 1 fun n => by
    have h := (prime_range n).2.2
    simp only [size, pow_one]
    have := Nat.zero_le (2 ^ n.size)
    omega
  obtain ⟨check, t, Q, machine, hQ, htime, hcomplete, _⟩ :=
    exists_time_uniformVerifier_of_paddedWiring
    circuit hd hw (by intros; simp [circuit]) wiring_space wiring_correct size prime
    (by intro n; exact (Nat.le_succ n).trans (Nat.le_add_right _ _))
    (by intro n; simp [circuit, size]) hfield
  have hmin (n : ℕ) : minModulus (circuit n) ≤ prime n := by
    have hbudget : minModulus (circuit n) = 3 * (1 + 5 * n.size) := by
      simp [minModulus, layerCost, circuit, List.range_succ_eq_map, Function.comp_def]
    change minModulus (circuit n) ≤ prime n
    rw [hbudget]
    have h := (prime_range n).2.1
    have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  refine ⟨check, t, Q, machine, hQ, fun w => ⟨?_, (prime_range _).1, hmin _, ?_⟩⟩
  · simpa only [circuit, Nat.mul_two, Nat.two_mul, Nat.add_assoc] using htime w
  · rintro suffix rfl
    exact hcomplete _ (prime_range _).1 (hmin _) (true_first_correct _ suffix)

/-- For polynomial-size circuits containing their input positions, the source space measures
`log S` and `log n` agree up to a single constant factor (with one added at length zero). -/
theorem polynomial_size_space (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hs : PolyBounded id S) :
    ∃ c, ∀ n, n.log2 ≤ (S n).log2 ∧ (S n).log2 ≤ c * (n.log2 + 1) := by
  obtain ⟨a, b, h⟩ := hs.exists_le
  refine ⟨a.size + 2 * b + 1, fun n => ⟨?_, ?_⟩⟩
  · simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (hn n)
  · have hbits := length_encNat_le_of_le_mul_pow (h n)
    rw [encNat_apply, Nat.size_eq_bits_len] at hbits
    exact (Nat.log2_le_size (S n)).trans hbits

end CslibFrontierTests.GKRDepthTime
