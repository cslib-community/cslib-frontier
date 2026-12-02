/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearReduction
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.FineGrained.CircuitCounting
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# The algorithmic method for linear-size circuits

If every language in `NTIME (2 ^ n)` has a `LinearReduction`, then some language in `E ^ NP` has no
circuits of size `C * n + C`, for any `C`: one language, chosen before `C`. The proof is Williams's
witness-circuit argument ([Williams2010], proof of Theorem 6.1, printed pp. 20–21, with Lemma 3.2
and Theorem 3.2): a nondeterministic machine guesses a circuit for the witness language, builds the
violated-clause circuit (`AlgorithmsToLowerBounds.smallWitnessLanguage_mem_NTIME_of_polyTime`) and
decides its unsatisfiability with the subexponential circuit-satisfiability algorithm of
`CircuitCounting.decidableInSubexpTime_CircuitSAT_size`. This puts a language of `NTIME (2 ^ n)`
into `NTIME (2 ^ n / (n + 1) ^ k)`, against the fine hierarchy
(`Cslib.Complexity.exists_NTIME_two_pow_div_pow_ssubset`).

The reduction's clause addresses have linearly many bits, not `n + O(log n)`: this is enough here
because the satisfiability algorithm saves `2 ^ (δ * size)` for **every** `δ > 0`, so `δ` is chosen
after the size constant. A single polynomial saving would not suffice
(see the scope note in `Cslib.Complexity.AlgorithmsToLowerBounds`).

**This is a step, not the cited result.** The theorems assume a `LinearReduction` for every
language in `NTIME (2 ^ n)`, which is the construction a faithful proof must supply. The reduction
itself is built from the succinct tableau in `AlgorithmsToLowerBounds.nonempty_linearReduction`,
which gives the hypothesis-free `Cslib.Complexity.exists_mem_ENP_forall_not_mem_SIZE_linear`
([#1539](https://github.com/cslib-community/cslib-frontier/issues/1539), Corollary C.1).

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction.witnessLanguage_not_mem_SIZE`: for one
  reduction of a language outside `NTIME (2 ^ n / (n + 1) ^ k)`, its witness language is not in
  `SIZE (C * n + C)`, for every `C`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction`:
  with a `LinearReduction` for every `H ∈ NTIME (2 ^ n)`, one language in `E ^ NP` is outside
  `SIZE (C * n + C)` for every `C`.

## References

* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010],
  author's May 4, 2010 version.
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Cslib Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Cslib.Logic.PL Filter

/-- **The envelope.** For polynomially bounded `p` and `B`, and constants `c0, e, k`, eventually
`p n + (c0 * (2 ^ ((n + 1) / 4 + 1) * (B n + 1) ^ e) + c0) ≤ 2 ^ n / (n + 1) ^ k`. -/
private theorem eventually_envelope_le {p B : ℕ → ℕ} (hp : PolynomiallyBounded p)
    (hB : PolynomiallyBounded B) (c0 e k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      p n + (c0 * (2 ^ ((n + 1) / 4 + 1) * (B n + 1) ^ e) + c0) ≤ 2 ^ n / (n + 1) ^ k := by
  have hr : PolynomiallyBounded fun n => (p n + c0 + 2 * c0 * (B n + 1) ^ e) * (n + 1) ^ k := by
    fun_prop
  obtain ⟨P, d, hP⟩ := polynomiallyBounded_iff_le.1 hr
  filter_upwards [Nat.eventually_mul_add_one_pow_le_pow_div (P + 1) d 2 (b := 2) one_lt_two
    (by norm_num)] with n hn
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))]
  have h2 : 0 < 2 ^ ((n + 1) / 4) := Nat.two_pow_pos _
  have e1 : p n * (n + 1) ^ k ≤ 2 ^ ((n + 1) / 4) * (p n * (n + 1) ^ k) :=
    Nat.le_mul_of_pos_left _ h2
  have e2 : c0 * (n + 1) ^ k ≤ 2 ^ ((n + 1) / 4) * (c0 * (n + 1) ^ k) :=
    Nat.le_mul_of_pos_left _ h2
  calc (p n + (c0 * (2 ^ ((n + 1) / 4 + 1) * (B n + 1) ^ e) + c0)) * (n + 1) ^ k
      ≤ 2 ^ ((n + 1) / 4) *
          ((p n + c0 + 2 * c0 * (B n + 1) ^ e) * (n + 1) ^ k) := by
        rw [pow_succ]
        nlinarith [e1, e2]
    _ ≤ 2 ^ ((n + 1) / 4) * 2 ^ (n / 2) := by
        gcongr
        exact (hP n).trans (hn.trans' (Nat.mul_le_mul_right _ (Nat.le_succ P)))
    _ ≤ 2 ^ n := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **A total decider with time in the number of gates.** For every `δ > 0` one machine decides
`CircuitSAT` on every circuit, within time `c * (2 ^ (δ * size) * (|enc| + 1) ^ e) + c`. -/
private theorem exists_totalDecider {δ : ℝ} (hδ : 0 < δ) :
    ∃ (sat : (Σ n, Circuit signature n 1) → Bool) (TS SS : (Σ n, Circuit signature n 1) → ℕ)
      (c e : ℕ), ComputableInO sat (Boolean.encCircuit 1) encBool TS SS ∧
      (∀ x, sat x = true ↔ x ∈ CircuitSAT) ∧
      ∀ x, (TS x : ℝ) ≤
        c * (2 ^ (δ * (x.2.size : ℝ)) * (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) + c := by
  obtain ⟨e, h⟩ := CircuitCounting.decidableInSubexpTime_CircuitSAT_size δ hδ
  obtain ⟨g, t, c, hg, hA, ht⟩ := h.exists_computableInO
  exact ⟨g, t, t, c, e, hg, fun x => (hA x).symm, ht⟩


namespace LinearReduction

/-- **A step of the algorithmic method, for one reduction and one constant.** Let `R` be a
`LinearReduction` of a language `H` that is not in `NTIME (2 ^ n / (n + 1) ^ k)`. Then the witness
language of `R` has no circuits of size `C * n + C`, for every `C`. Only the constants `A`, `s` and
the exponent of the SAT algorithm depend on `C`; `H`, `k` and `R` are fixed first, so the witness
language is one language for all `C` (`exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction`). -/
theorem witnessLanguage_not_mem_SIZE {H : Set (List Bool)} (R : LinearReduction H) {k : ℕ}
    (hHnot : H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k)) (C : ℕ) :
    (R.witnessLanguage : Language Bool) ∉ SIZE (fun n => C * n + C) := by
  intro hwit
  apply hHnot
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 10 * (R.lin + 1) * (C + 1) + 20 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  -- the gate budget of the guessed circuit
  obtain ⟨s, hs_def⟩ : ∃ s : List Bool → ℕ, ∀ x, s x =
      C * (2 * x.length + 1 + R.variableBits x) + C + 2 := ⟨_, fun _ => rfl⟩
  have hs : ComputableInPolyTime s encBits encUnary := by
    have hvb := R.variableBits_polyTime
    have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
      fun_prop
    have hfun : s = fun x : List Bool =>
        C * (2 * x.length + 1 + R.variableBits x) + C + 2 :=
      funext hs_def
    rw [hfun]
    fun_prop
  -- circuits for the witness language, with the instance hardwired, are small witnesses
  have hsmall : ∀ x, x ∈ H → ∃ W : Circuit signature (R.variableBits x) 1, W.size ≤ s x ∧
      (SuccinctVerifier.toCNF (R.decoder x)).eval (fun y => W.eval interpretation y 0) = true := by
    intro x hx
    have h1 := hwit ((delimit x).length + R.variableBits x)
    obtain ⟨Cf, hCf, hCfsize⟩ := complexity_le_iff.mp h1
    refine ⟨prefixCircuit (delimit x) Cf, ?_, ?_⟩
    · rw [size_prefixCircuit, hs_def]
      have hCfsize' : Cf.size ≤ C * ((delimit x).length + R.variableBits x) + C := hCfsize
      have hfl : (delimit x).length = 2 * x.length + 1 := length_delimit x
      have e1 : C * ((delimit x).length + R.variableBits x) =
          C * (2 * x.length + 1 + R.variableBits x) := by rw [hfl]
      omega
    · have hsat := SAT.eval_witnessBit (R.expand_mem_SAT hx)
      rw [R.expand_eq_relabel, CNF.eval_relabel] at hsat
      rw [← R.expand_eq_relabel] at hsat
      have hW : (fun y => (prefixCircuit (delimit x) Cf).eval interpretation y 0) =
          (fun v => SAT.witnessBit (R.expand x, v)) ∘ (Fin.val ∘ Cslib.BitString.equivFin _) := by
        funext y
        exact R.eval_prefixCircuit_witnessLanguage x Cf hCf y
      rw [hW]
      exact hsat
  have hHeq : AlgorithmsToLowerBounds.smallWitnessLanguage R.decoder s = H := by
    ext x
    constructor
    · rintro ⟨W, -, hW⟩
      exact (R.mem_iff x).2 ⟨_, hW⟩
    · intro hx
      exact hsmall x hx
  -- the size of the query circuits
  have hsize_query : ∀ x : List Bool, (R.decoder x).size + 3 * s x + 17 ≤ A * x.length + A := by
    intro x
    have h1 := R.size_decoder_le x
    have h2 := R.variableBits_le x
    have h3 : C * R.variableBits x ≤ C * (R.lin * x.length + R.lin) :=
      Nat.mul_le_mul_left C h2
    rw [hs_def, hA]
    nlinarith [Nat.zero_le (C * R.lin * x.length), Nat.zero_le (C * x.length),
      Nat.zero_le (R.lin * x.length), Nat.zero_le (C * R.lin), Nat.zero_le x.length,
      Nat.zero_le C, Nat.zero_le R.lin]
  -- the SAT algorithm, with the exponent chosen after the size constant
  have hδ : (0 : ℝ) < 1 / (4 * (A : ℝ)) := by
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    positivity
  obtain ⟨sat, TS, SS, c0, e, hsatO, hspec, hTS⟩ := exists_totalDecider hδ
  -- the time bound
  obtain ⟨Lq, hLq⟩ : ∃ Lq : ℕ → ℕ, ∀ n, Lq n = R.lin * n + R.lin := ⟨_, fun _ => rfl⟩
  obtain ⟨Sq, hSq⟩ : ∃ Sq : ℕ → ℕ, ∀ n, Sq n = A * n + A := ⟨_, fun _ => rfl⟩
  obtain ⟨Benc, hBenc_def⟩ : ∃ Benc : ℕ → ℕ, ∀ n, Benc n =
      2 * Lq n + 1 + (2 * Sq n * (23 + 8 * (Lq n + Sq n)) + 1 + (2 * (Lq n + Sq n) + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hBenc : PolynomiallyBounded Benc := by
    have hfun : Benc = fun n => 2 * (R.lin * n + R.lin) + 1 +
        (2 * (A * n + A) * (23 + 8 * ((R.lin * n + R.lin) + (A * n + A))) + 1 +
          (2 * ((R.lin * n + R.lin) + (A * n + A)) + 1)) := by
      funext n
      rw [hBenc_def, hLq, hSq]
    rw [hfun]
    fun_prop
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ → ℕ, ∀ n,
      t n = c0 * (2 ^ ((n + 1) / 4 + 1) * (Benc n + 1) ^ e) + c0 := ⟨_, fun _ => rfl⟩
  have ht : ∀ x (c : Σ n, Circuit signature n 1), c.1 = R.addressBits x →
      c.2.size ≤ (R.decoder x).size + 3 * s x + 17 → TS c ≤ t (encBits x).length := by
    intro x c hc1 hcs
    simp only [encBits_apply]
    set n := x.length with hn
    have hq : c.1 ≤ Lq n := by rw [hc1, hLq]; exact R.addressBits_le x
    have hsz : c.2.size ≤ Sq n := by rw [hSq]; exact hcs.trans (hsize_query x)
    have hlen : (encCircuit 1 c).length ≤ Benc n := by
      rw [encCircuit_apply, length_encPair]
      simp only [encUnary_apply, List.length_replicate]
      have h3 := length_encCode_le c.2
      rw [hBenc_def]
      calc 2 * c.1 + 1 + (encCode c.2.code).length
          ≤ 2 * c.1 + 1 + (2 * c.2.size * (23 + 8 * (c.1 + c.2.size)) + 1 +
              (2 * (c.1 + c.2.size) + 1)) := by omega
        _ ≤ _ := by gcongr
    have h1 := hTS c
    have hexp : (1 / (4 * (A : ℝ))) * (c.2.size : ℝ) ≤ ((((n + 1) / 4 + 1 : ℕ)) : ℝ) := by
      have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA1
      have hszr : (c.2.size : ℝ) ≤ (A : ℝ) * ((n : ℝ) + 1) := by
        have : (c.2.size : ℝ) ≤ ((A * n + A : ℕ) : ℝ) := by
          rw [← hSq]; exact_mod_cast hsz
        push_cast at this
        linarith
      have hnat : n + 1 ≤ 4 * ((n + 1) / 4) + 3 := by omega
      have hnatr : (n : ℝ) + 1 ≤ 4 * (((n + 1) / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
      have hA0 : (0 : ℝ) < 4 * (A : ℝ) := by positivity
      calc (1 / (4 * (A : ℝ))) * (c.2.size : ℝ)
          ≤ (1 / (4 * (A : ℝ))) * ((A : ℝ) * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hszr (by positivity)
        _ = ((n : ℝ) + 1) / 4 := by field_simp
        _ ≤ ((((n + 1) / 4 + 1 : ℕ)) : ℝ) := by push_cast; linarith
    have hpow : (2 : ℝ) ^ ((1 / (4 * (A : ℝ))) * (c.2.size : ℝ)) ≤ (2 : ℝ) ^ ((n + 1) / 4 + 1) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rwa [Real.rpow_natCast] at this
    have hlenr : ((encCircuit 1 c).length : ℝ) + 1 ≤ (Benc n : ℝ) + 1 := by
      have : ((encCircuit 1 c).length : ℝ) ≤ (Benc n : ℝ) := by exact_mod_cast hlen
      linarith
    have hc0 : (0 : ℝ) ≤ c0 := Nat.cast_nonneg _
    have h2 : (TS c : ℝ) ≤ (c0 : ℝ) * ((2 : ℝ) ^ ((n + 1) / 4 + 1) * ((Benc n : ℝ) + 1) ^ e) + c0 :=
      h1.trans (by gcongr)
    rw [ht_def]
    exact_mod_cast h2
  have hq := R.addressBits_polyTime
  have hr := R.variableBits_polyTime
  obtain ⟨p, hp, hNTIME⟩ := AlgorithmsToLowerBounds.smallWitnessLanguage_mem_NTIME_of_polyTime
    (D := R.decoder) (s := s) (enc := encBits) (t := t) (sat := sat) (TS := TS) (SS := SS)
    hq hr hs R.decoder_polyTime hsatO hspec ht
  rw [hHeq] at hNTIME
  refine NTIME_mono_of_eventually_le ?_ hNTIME
  filter_upwards [eventually_envelope_le hp hBenc c0 e k] with n hn
  rw [ht_def]
  exact hn

end LinearReduction

/-- **A step, not the cited result: `E ^ NP ⊄ SIZE (O (n))` given linear-size reductions.** If every
language in `NTIME (2 ^ n)` has a `LinearReduction`, then one language in `E ^ NP` has, for every
`C`, no circuits of size `C * n + C`: it is the witness language of a reduction of a language
outside `NTIME (2 ^ n / (n + 1) ^ k)`, fixed before `C`. The reductions are constructed from the
succinct tableau in `AlgorithmsToLowerBounds.nonempty_linearReduction`, which removes the
hypothesis: `Cslib.Complexity.exists_mem_ENP_forall_not_mem_SIZE_linear`
([#1539](https://github.com/cslib-community/cslib-frontier/issues/1539), Corollary C.1). -/
theorem exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction
    (hred : ∀ H ∈ NTIME encBits (fun n => 2 ^ n), Nonempty (LinearReduction H)) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * n + C) := by
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH, hHnot⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := hred H hH
  exact ⟨R.witnessLanguage, R.witnessLanguage_mem_ENP,
    fun C => R.witnessLanguage_not_mem_SIZE hHnot C⟩

end Cslib.Complexity.AlgorithmsToLowerBounds
