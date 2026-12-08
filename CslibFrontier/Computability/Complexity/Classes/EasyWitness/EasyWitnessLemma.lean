/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.ExactLengthVerifier
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.FormulaVerifier
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomization
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.HardPSPACE
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.PSPACEinMA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Tactic.PolyTime

/-!
# The easy-witness lemma

**The easy-witness lemma** of Impagliazzo, Kabanets and Wigderson
([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2; [MurrayWilliams2018], Lemma 1.1)
(`Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly`): if `NEXP ⊆ P/poly`, then every
verifier `V` that runs in time `2 ^ poly(|x|)` on witnesses of an exact length `ℓ x < 2 ^ poly(|x|)`
has easy witnesses: there is a `c` such that every instance `x` with a witness that `V` accepts has
an accepted witness made of the first `ℓ x` bits of the truth table of a De Morgan circuit with at
most `c * (|x| + 1) ^ c` gates.

For verifiers of languages in `NE` (`Cslib.Complexity.EasyWitness.NEVerifier`), suppose not. Then
`NEXP ⊆ P/poly` gives `PSPACE ⊆ P/poly`, hence `PSPACE ⊆ MA`
(`PSPACE_subset_MA_of_PSPACE_subset_PPoly`); the instances without easy witnesses give, for
every language in `MA`, circuits of size `C (n + 1) ^ c₀` at infinitely many lengths, for one
exponent `c₀` (`frequently_small_of_hardWitnesses`); and some language in `PSPACE` needs more
than `(n + 1) ^ (c₀ + 1)` gates at all large lengths (`exists_mem_PSPACE_eventually_lt`), which is
a contradiction. A verifier with longer witnesses becomes a verifier for `NE` on the instances `x`
padded to length `(|x| + 1) ^ k`.

For the formulas of a polynomial-time succinct 3-CNF reduction `R` of a problem `H`, the lemma
applied to the verifier of the satisfying truth tables of the formula of `x`
(`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.tableVerifier`), on padded instances,
gives witness circuits of polynomial size
(`Cslib.Complexity.EasyWitness.succinctWitness_of_NEXP_subset_PPoly`), the form that the proof of
`NEXP ⊄ ACC⁰` uses.

## Main results

* `Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly`: the easy-witness lemma.
* `Cslib.Complexity.EasyWitness.succinctWitness_of_NEXP_subset_PPoly`: polynomial-size witness
  circuits for succinct formulas.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version][Williams2014]
-/

open Turing Turing.MultiTapeTM

public section

namespace Cslib.Complexity.EasyWitness

open Circuits Circuits.Boolean Filter

/-- The easy-witness lemma for the verifiers of languages in `NE`. -/
private theorem easyWitness_NEVerifier
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    (V : NEVerifier) :
    ∃ c : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x → V.verify (x, y) = true →
      ∃ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ c * (x.length + 1) ^ c ∧
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true := by
  by_contra hcon
  have hfail : ∀ c : ℕ, ∃ x y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true ∧
      ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ c * (x.length + 1) ^ c →
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) ≠ true := by
    intro c
    by_contra hc
    refine hcon ⟨c, fun x y hy hVy => ?_⟩
    by_contra hxf
    exact hc ⟨x, y, hy, hVy, fun f hf hfV => hxf ⟨f, hf, hfV⟩⟩
  obtain ⟨c₀, hsmall⟩ := frequently_small_of_hardWitnesses hN V hfail
  obtain ⟨K, hKP, hKhard⟩ := exists_mem_PSPACE_eventually_lt (c₀ + 1)
  have hS : ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ PPoly :=
    fun L hL => hN L (EXP_subset_NEXP (PSPACE_subset_EXP hL))
  obtain ⟨C, hC⟩ := hsmall K (PSPACE_subset_MA_of_PSPACE_subset_PPoly hS hKP)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hKhard
  obtain ⟨n, hn, hle⟩ := hC (max N₁ C)
  have hlt := hN₁ n (le_of_max_le_left hn)
  have hCn : C * (n + 1) ^ c₀ ≤ n * (n + 1) ^ c₀ :=
    Nat.mul_le_mul_right _ (le_of_max_le_right hn)
  have hpow : (n + 1) ^ (c₀ + 1) = n * (n + 1) ^ c₀ + (n + 1) ^ c₀ := by ring
  have hpos : 1 ≤ (n + 1) ^ c₀ := Nat.one_le_pow _ _ (by omega)
  omega

/-! ### Verifiers with exponentially long witnesses -/

/-- A polynomial time bound of a verifier is exponential on witnesses of exponential length. -/
private theorem exists_time_le_of_polyTime {ℓ : List Bool → ℕ} {B : ℕ}
    (hℓ : ∀ w, ℓ w + 1 ≤ 2 ^ (B * (w.length + 1))) {T : List Bool × List Bool → ℕ} {C d : ℕ}
    (hT : ∀ a, T a ≤ C * ((encProd encBits encBits a).length + 1) ^ d) :
    ∃ C' k, ∀ w y, y.length = ℓ w → T (w, y) ≤ C' * 2 ^ (k * w.length) := by
  refine ⟨C * 2 ^ (d * (B + 3)), d * (B + 3), fun w y hy => ?_⟩
  have hX : (encProd encBits encBits (w, y)).length + 1 ≤ 2 ^ ((B + 3) * (w.length + 1)) := by
    rw [length_encProd]
    simp only [encBits_apply]
    have h1 : w.length + 1 ≤ 2 ^ w.length := Nat.lt_two_pow_self
    have h2 : 2 ^ w.length ≤ 2 ^ (B * (w.length + 1) + w.length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (B * (w.length + 1)) ≤ 2 ^ (B * (w.length + 1) + w.length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (B * (w.length + 1) + w.length + 2) ≤ 2 ^ ((B + 3) * (w.length + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h5 : 2 ^ (B * (w.length + 1) + w.length + 2) =
        4 * 2 ^ (B * (w.length + 1) + w.length) := by
      rw [pow_add]
      ring
    have := hℓ w
    omega
  calc T (w, y) ≤ C * (2 ^ ((B + 3) * (w.length + 1))) ^ d :=
        (hT _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX d))
    _ = C * 2 ^ (d * (B + 3)) * 2 ^ (d * (B + 3) * w.length) := by
        rw [← pow_mul, mul_assoc C, ← pow_add]
        congr 2
        ring

/-- Padding a verifier whose witness length and running time are `2 ^ poly(|x|)`: on the words
`delimit x ++ z` with `|z| = (|x| + 1) ^ k` it is a verifier for a language in `NE`. -/
private theorem exists_NEVerifier_padded (V : ExactLengthVerifier) {B k : ℕ}
    (hV : ∀ x y, y.length = V.witnessLen x →
      V.witnessLen x + V.time (x, y) < 2 ^ (B * (x.length + 1) ^ k)) :
    ∃ V' : NEVerifier, ∀ w, isPadded k w = true →
      V'.witnessLen w = V.witnessLen (undelimit w) ∧
        ∀ y, V'.verify (w, y) = V.verify (undelimit w, y) := by
  have hexp : ∀ w, isPadded k w = true →
      2 ^ (B * ((undelimit w).length + 1) ^ k) ≤ 2 ^ (B * (w.length + 1)) := by
    intro w hw
    have hz : (dropDelimited w).length = ((undelimit w).length + 1) ^ k := of_decide_eq_true hw
    have := length_undelimit_add_dropDelimited_le w
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  have hℓ : ∀ w, (if isPadded k w = true then V.witnessLen (undelimit w) else 0) + 1 ≤
      2 ^ (B * (w.length + 1)) := by
    intro w
    split_ifs with hw
    · have h := hV (undelimit w) (List.replicate (V.witnessLen (undelimit w)) false) (by simp)
      have := hexp w hw
      omega
    · exact Nat.one_le_two_pow
  have hℓp : ComputableInPolyTime
      (fun w => if isPadded k w = true then V.witnessLen (undelimit w) else 0) encBits encNat := by
    have h1 := V.witnessLen_polyTime
    have h2 := computableInPolyTime_isPadded k
    polytime
  have hg : ComputableInPolyTime (fun q : List Bool × List Bool => (undelimit q.1, q.2))
      (encProd encBits encBits) (encProd encBits encBits) := by polytime
  have hc : ComputableInPolyTime (fun q : List Bool × List Bool => isPadded k q.1)
      (encProd encBits encBits) encBool := (computableInPolyTime_isPadded k).comp (.fst _ _)
  have hf : ComputableInPolyTime (fun _ : List Bool × List Bool => false)
      (encProd encBits encBits) encBool := by polytime
  obtain ⟨dg, _, hdg⟩ := hg.exists_degree
  obtain ⟨dc, _, hdc⟩ := hc.exists_degree
  obtain ⟨df, _, hdf⟩ := hf.exists_degree
  have hO := hdc.inO.ite (V.verify_computableInO.comp hdg.inO) hdf.inO
  -- the polynomial part of the running time
  obtain ⟨C₁, k₁, h₁⟩ := exists_time_le_of_polyTime hℓ
    (T := fun q => ((encProd encBits encBits q).length + 1) ^ dc +
      (((encProd encBits encBits q).length + 1) ^ dg +
        ((encProd encBits encBits q).length + 1) ^ df)) (C := 3) (d := dc + dg + df) fun a => by
    have h : ∀ e ≤ dc + dg + df, ((encProd encBits encBits a).length + 1) ^ e ≤
        ((encProd encBits encBits a).length + 1) ^ (dc + dg + df) :=
      fun e he => Nat.pow_le_pow_right (by omega) he
    have := h dc (by omega)
    have := h dg (by omega)
    have := h df (by omega)
    omega
  refine ⟨⟨⟨_, _, _, _, hℓp, hO⟩, ⟨B, hℓ⟩, C₁ + 2 ^ B, k₁ + B, fun w y hy => ?_⟩, fun w hw => ?_⟩
  · have h1 := h₁ w y hy
    have h2 : (if isPadded k w = true then V.time (undelimit w, y) else 0) ≤
        2 ^ (B * (w.length + 1)) := by
      split_ifs with hw
      · have h := hV (undelimit w) y (by simpa [hw] using hy)
        have := hexp w hw
        omega
      · exact Nat.zero_le _
    have h3 : (C₁ + 2 ^ B) * 2 ^ ((k₁ + B) * w.length) =
        C₁ * 2 ^ ((k₁ + B) * w.length) + 2 ^ B * 2 ^ ((k₁ + B) * w.length) := add_mul _ _ _
    have h4 : C₁ * 2 ^ (k₁ * w.length) ≤ C₁ * 2 ^ ((k₁ + B) * w.length) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
    have h5 : 2 ^ (B * (w.length + 1)) ≤ 2 ^ B * 2 ^ ((k₁ + B) * w.length) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    simp only at h1 ⊢
    split_ifs at h2 ⊢ <;> omega
  · simp [hw]

/-- **The easy-witness lemma** ([ImpagliazzoKabanetsWigderson2002]; [Williams2014], Theorem 5.2;
[MurrayWilliams2018], Lemma 1.1). If `NEXP ⊆ P/poly`, then for every verifier `V` with witnesses of
length `ℓ x` and with `ℓ x` and its running time below `2 ^ poly(|x|)`, there is a `c` such that
every `x` with a witness `y` that `V` accepts has an accepted witness made of the first `ℓ x` bits
of the truth table of a Boolean function on `⌈log₂ (ℓ x)⌉` inputs with at most
`c * (|x| + 1) ^ c` gates.

* [Williams2014], Theorem 5.2, which it takes from [ImpagliazzoKabanetsWigderson2002], states that
  every language in `NEXP` has universal witness circuits of polynomial size: for every correct
  exponential-time verifier there is a `c` bounding the circuit size for each instance.
* [MurrayWilliams2018], Lemma 1.1, states the lemma for verifiers of problems in `NTIME[2 ^ n]`
  under circuits of size `s(n)`, with a bound `s(s(n ^ k) ^ k) ^ k` whose `k` is the same for all
  verifiers. Here the hypothesis is `NEXP ⊆ P/poly`, the case of polynomial `s`, and `c` depends
  on `V`.
* [ImpagliazzoKabanetsWigderson2002], Theorem 31 (authors' version of May 22, 2002), gives under
  `NEXP ⊆ P/poly` a witness circuit of size at most `n ^ d` for every sufficiently large accepted
  instance of length `n`, with `d` depending on the language.
* A verifier (`Cslib.Complexity.EasyWitness.ExactLengthVerifier`) is a function of the instance and
  a witness of length exactly `ℓ x`, with `ℓ` computable in polynomial time into binary, computed on
  multi-tape machines. Definition 2.2 of [MurrayWilliams2018] instead lets witnesses have any
  length `O(t(n))`.
* Circuits are De Morgan circuits (`Cslib.Circuits.Boolean.signature`), measured by their number
  of gates. A witness circuit is a Boolean function whose truth table, in the order of
  `MCSP.truthTable` (input `j` is bit `j` of the position, least significant first) and cut to
  `ℓ x` bits, is an accepted witness. -/
theorem easyWitness_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    (V : ExactLengthVerifier)
    (hV : ∃ B k : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x →
      V.witnessLen x + V.time (x, y) < 2 ^ (B * (x.length + 1) ^ k)) :
    ∃ c : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x → V.verify (x, y) = true →
      ∃ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ c * (x.length + 1) ^ c ∧
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true := by
  obtain ⟨B, k, hV⟩ := hV
  obtain ⟨V', hV'⟩ := exists_NEVerifier_padded V hV
  obtain ⟨c, hc⟩ := easyWitness_NEVerifier hN V'
  refine ⟨max (c * 3 ^ c) ((k + 1) * c), fun x y hy hVy => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = delimit x ++ List.replicate ((x.length + 1) ^ k) false := ⟨_, rfl⟩
  have hw1 : undelimit w = x := by rw [hw, undelimit_delimit_append]
  have hok : isPadded k w = true := by
    refine decide_eq_true ?_
    rw [hw, dropDelimited_delimit_append, undelimit_delimit_append, List.length_replicate]
  have hlenw : w.length + 1 ≤ 3 * (x.length + 1) ^ (k + 1) := by
    rw [hw, List.length_append, length_delimit, List.length_replicate]
    have h1 : x.length + 1 ≤ (x.length + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
    have h2 : (x.length + 1) ^ k ≤ (x.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    omega
  obtain ⟨hℓ, hv⟩ := hV' w hok
  rw [hw1] at hℓ hv
  obtain ⟨f, hf, hfV⟩ := hc w y (by rw [hℓ]; exact hy) (by rw [hv]; exact hVy)
  rw [← hℓ]
  refine ⟨f, hf.trans ?_, by rw [← hv]; exact hfV⟩
  calc c * (w.length + 1) ^ c ≤ c * (3 ^ c * (x.length + 1) ^ ((k + 1) * c)) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [pow_mul, ← Nat.mul_pow]
        exact Nat.pow_le_pow_left hlenw c
    _ = c * 3 ^ c * (x.length + 1) ^ ((k + 1) * c) := (mul_assoc _ _ _).symm
    _ ≤ max (c * 3 ^ c) ((k + 1) * c) * (x.length + 1) ^ max (c * 3 ^ c) ((k + 1) * c) :=
        Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-! ### Succinct formulas -/

/-- **Polynomial-size witness circuits for succinct formulas from `NEXP ⊆ P/poly`**, a
consequence of the easy-witness lemma (`easyWitness_of_NEXP_subset_PPoly`): if `NEXP ⊆ P/poly`,
then for every polynomial-time succinct 3-CNF reduction `R` of a problem `H` there is a `c` such
that the formula of every `x ∈ H` is satisfied by the assignment, with variables read in binary, of
a De Morgan circuit with at most `c * (|x| + 1) ^ c` gates. This is the easy-witness lemma for the
verifier of the satisfying truth tables of the formulas
(`CookLevin.Quasilinear.PolySuccinctReduction.tableVerifier`), on instances `x` padded to length
`(|x| + 1) ^ (D + 1)`, where `(|x| + 1) ^ D` bounds the number of input bits of the tables. -/
theorem succinctWitness_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    {H : Set (List Bool)} (R : CookLevin.Quasilinear.PolySuccinctReduction H) :
    ∃ c : ℕ, ∀ x ∈ H, ∃ C : Circuit signature (R.variableBits x) 1,
      C.size ≤ c * (x.length + 1) ^ c ∧
      (R.formula x).eval (fun v => C.eval interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true := by
  obtain ⟨D, A, hA⟩ : ∃ D A : ℕ, ∀ x : List Bool, R.tableBits x ≤ A * (x.length + 1) ^ D :=
    ⟨1, 6 + R.slack, fun x => by rw [pow_one]; exact R.tableBits_le_mul x⟩
  have hok := computableInPolyTime_isPadded (D + 1)
  -- the verifier of the padded formulas is a verifier for `NE`
  have hlen : ∀ w, R.tableLen (isPadded (D + 1)) w + 1 ≤ 2 ^ ((A + 1) * (w.length + 1)) := by
    intro w
    by_cases hw : isPadded (D + 1) w = true
    · have hz : (dropDelimited w).length = ((undelimit w).length + 1) ^ (D + 1) :=
        of_decide_eq_true hw
      have hlw := length_undelimit_add_dropDelimited_le w
      have hb : R.tableBits (undelimit w) ≤ A * (w.length + 1) := by
        refine (hA _).trans (Nat.mul_le_mul_left _ ?_)
        calc ((undelimit w).length + 1) ^ D ≤ ((undelimit w).length + 1) ^ (D + 1) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_succ D)
          _ ≤ w.length + 1 := by omega
      simp only [CookLevin.Quasilinear.PolySuccinctReduction.tableLen, hw, ↓reduceIte]
      have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hb
      have h2 : 1 ≤ 2 ^ (A * (w.length + 1)) := Nat.one_le_two_pow
      calc 2 ^ R.tableBits (undelimit w) + 1 ≤ 2 ^ (A * (w.length + 1)) * 2 := by omega
        _ = 2 ^ (A * (w.length + 1) + 1) := (pow_succ _ _).symm
        _ ≤ 2 ^ ((A + 1) * (w.length + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    · simp only [CookLevin.Quasilinear.PolySuccinctReduction.tableLen, hw, Bool.false_eq_true,
        ↓reduceIte]
      exact Nat.one_le_two_pow
  obtain ⟨T, S, hTp, -, hO⟩ := (R.computableInPolyTime_tableVerifier hok).exists_computableInO
  obtain ⟨CT, dT, hTle⟩ := hTp.exists_le
  obtain ⟨c, hc⟩ := easyWitness_NEVerifier hN
    ⟨⟨R.tableLen (isPadded (D + 1)), R.tableVerifier (isPadded (D + 1)), T, S,
      R.computableInPolyTime_tableLen hok, hO⟩, ⟨A + 1, hlen⟩,
      exists_time_le_of_polyTime hlen hTle⟩
  refine ⟨max (c * 3 ^ c + 2) ((D + 1) * c), fun x hx => ?_⟩
  -- the padded instance `w = delimit x ++ false ^ ((|x| + 1) ^ (D + 1))`
  obtain ⟨w, hw⟩ : ∃ w, w = delimit x ++ List.replicate ((x.length + 1) ^ (D + 1)) false :=
    ⟨_, rfl⟩
  have hw1 : undelimit w = x := by rw [hw, undelimit_delimit_append]
  have hok' : isPadded (D + 1) w = true := by
    refine decide_eq_true ?_
    rw [hw, dropDelimited_delimit_append, undelimit_delimit_append, List.length_replicate]
  have hlenw : w.length + 1 ≤ 3 * (x.length + 1) ^ (D + 1) := by
    rw [hw, List.length_append, length_delimit, List.length_replicate]
    have : x.length + 1 ≤ (x.length + 1) ^ (D + 1) := Nat.le_self_pow (by omega) _
    omega
  subst hw1
  obtain ⟨T₁, hT₁, hTV₁⟩ := R.exists_tableVerifier_eq_true hok' hx
  obtain ⟨f, hfc, hfV⟩ := hc w T₁ hT₁ hTV₁
  obtain ⟨C, hCs, hCsat⟩ := R.exists_circuit_of_tableVerifier hok' hfV
  refine ⟨C, hCs.trans ?_, hCsat⟩
  -- its size
  set m := (undelimit w).length
  have h1 : (w.length + 1) ^ c ≤ 3 ^ c * (m + 1) ^ ((D + 1) * c) := by
    rw [pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hlenw c
  have h2 : 1 ≤ (m + 1) ^ ((D + 1) * c) := Nat.one_le_pow _ _ (by omega)
  calc complexity interpretation (single f) + 2 ≤ c * (w.length + 1) ^ c + 2 :=
        Nat.add_le_add_right hfc 2
    _ ≤ c * (3 ^ c * (m + 1) ^ ((D + 1) * c)) + 2 * (m + 1) ^ ((D + 1) * c) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (by omega)
    _ = (c * 3 ^ c + 2) * (m + 1) ^ ((D + 1) * c) := by ring
    _ ≤ max (c * 3 ^ c + 2) ((D + 1) * c) * (m + 1) ^ max (c * 3 ^ c + 2) ((D + 1) * c) :=
        Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end Cslib.Complexity.EasyWitness
