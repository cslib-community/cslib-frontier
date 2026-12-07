/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import Cslib.Computability.Circuit.Boolean.Shannon
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional exponential circuit lower bound in `EXPSPACE`

This module constructs an explicit language `Cslib.Complexity.shannonHardLanguage` in
`EXPSPACE encBits` whose `n`-bit slices require more than `2 ^ n / (n + 1)` De Morgan gates for
all sufficiently large `n` (`Cslib.Complexity.eventually_shannon_lt_complexity_slice`), and hence
separates `EXPSPACE` from `P/poly` (`Cslib.Complexity.not_EXPSPACE_subset_PPolyOn`)
[Shannon1949], [Kannan1982], [AroraBarak09].

At input length `n`, `shannonHardLanguage` evaluates the lexicographically first truth table
`T : List Bool` of length `2 ^ n` (least as a MSB-first binary value `BitString.binaryValue T`)
whose De Morgan circuit complexity exceeds `2 ^ n / (n + 1)`. On padded pairs `(x, N)` encoded by
`encProd encBits encUnary` with `N` in unary, recognizing the truth-table value at threshold
`N / (x.length + 1)` lies in `Σ₃^P` (`SigmaP_subset_PSPACE 3`), and substituting `N = 2 ^ x.length`
via `ComputableInO.unary_two_pow` places `shannonHardLanguage` in `DSPACE (2 ^ O(n)) ⊆ EXPSPACE`.

## Main definitions

* `Cslib.Complexity.shannonHardLanguage`: the language in `EXPSPACE encBits` choosing the
  lexicographically least truth table at each length `n` exceeding `2 ^ n / (n + 1)` gates.

## Main results

* `Cslib.Complexity.shannonHardLanguage_mem_EXPSPACE`: `shannonHardLanguage ∈ EXPSPACE encBits`.
* `Cslib.Complexity.eventually_shannon_lt_complexity_slice`: for all sufficiently large `n`,
  `2 ^ n / (n + 1) < complexity interpretation (single (shannonHardLanguage.slice n))`.
* `Cslib.Complexity.shannonHardLanguage_notMem_SIZE_poly`: `shannonHardLanguage ∉ SIZE (c (n+1)^k)`
  for all `c k : ℕ`.
* `Cslib.Complexity.not_EXPSPACE_subset_PPolyOn`: `¬ EXPSPACE encBits ⊆ PPolyOn encBits`.

## References

* [C. E. Shannon, *The Synthesis of Two-Terminal Switching Circuits*][Shannon1949]
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean _root_.Turing.MultiTapeTM Filter

/-! ### Exponential space padding from `PSPACE` -/

/-- Arithmetic bound placing the space budget of a `PSPACE` decider composed with unary
`2 ^ n` padding inside `O(2 ^ ((df + 2) * (n + 2)))`. -/
private theorem padSpace_le_two_pow (c C₂ cf df n : ℕ) :
    c * (n + (C₂ * 2 ^ n + 2 ^ n) + cf * (2 * n + 1 + 2 ^ n + 1) ^ df + 1) ≤
      c * (C₂ + 3 + cf) * 2 ^ ((df + 2) * (n + 2)) + c := by
  set E := (df + 2) * (n + 2)
  have hbase : 2 * n + 1 + 2 ^ n + 1 ≤ 2 ^ (n + 2) := by
    have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
    omega
  have hpow : (2 * n + 1 + 2 ^ n + 1) ^ df ≤ 2 ^ E := by
    calc (2 * n + 1 + 2 ^ n + 1) ^ df
        ≤ (2 ^ (n + 2)) ^ df := Nat.pow_le_pow_left hbase df
      _ = 2 ^ (df * (n + 2)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by dsimp only [E]; nlinarith)
  have h2n : 2 ^ n ≤ 2 ^ E :=
    Nat.pow_le_pow_right (by norm_num) (by dsimp only [E]; nlinarith)
  have hn_le : n ≤ 2 ^ E := Nat.lt_two_pow_self.le.trans h2n
  have h1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hinner : n + (C₂ * 2 ^ n + 2 ^ n) + cf * (2 * n + 1 + 2 ^ n + 1) ^ df + 1 ≤
      (C₂ + 3 + cf) * 2 ^ E := by
    have hC2 : C₂ * 2 ^ n ≤ C₂ * 2 ^ E := Nat.mul_le_mul_left C₂ h2n
    have hcf' : cf * (2 * n + 1 + 2 ^ n + 1) ^ df ≤ cf * 2 ^ E := Nat.mul_le_mul_left cf hpow
    linarith
  have hmul : c * (n + (C₂ * 2 ^ n + 2 ^ n) + cf * (2 * n + 1 + 2 ^ n + 1) ^ df + 1) ≤
      c * (C₂ + 3 + cf) * 2 ^ E := by
    calc c * (n + (C₂ * 2 ^ n + 2 ^ n) + cf * (2 * n + 1 + 2 ^ n + 1) ^ df + 1)
        ≤ c * ((C₂ + 3 + cf) * 2 ^ E) := Nat.mul_le_mul_left c hinner
      _ = c * (C₂ + 3 + cf) * 2 ^ E := by ring
  exact hmul.trans (Nat.le_add_right _ _)

/-- Padding a `PSPACE` language on `(x, N)` (with `N` in unary) at `N = 2 ^ x.length` lands in
`EXPSPACE encBits`. -/
private theorem setOf_mem_EXPSPACE_of_mem_PSPACE_pad {B : Set (List Bool × ℕ)}
    (hB : B ∈ PSPACE (encProd encBits encUnary)) :
    {x : List Bool | (x, 2 ^ x.length) ∈ B} ∈ EXPSPACE encBits := by
  classical
  obtain ⟨f, hfPS, hfB⟩ := mem_PSPACE.mp hB
  obtain ⟨Sf, hSf, hfS⟩ := hfPS.exists_inSpace
  obtain ⟨cf, df, hcf⟩ := hSf.exists_le
  obtain ⟨C₂, htwoPow⟩ :=
    ComputableInPolyTime.length_bits.exists_computableInO_unary_two_pow
  have hid : ComputableInO (fun x : List Bool => x) encBits encBits
      (fun x => x.length) (fun x => x.length) :=
    ComputableInO.of_eq (f := fun x : List Bool => x) fun _ => rfl
  obtain ⟨t, c, hc, -⟩ := hfS.comp (ComputableInSpace.of_inO (hid.prod htwoPow))
  have hdec : DecidableInTimeAndSpace {x : List Bool | (x, 2 ^ x.length) ∈ B} encBits t
      (fun x => c * (x.length + (C₂ * 2 ^ x.length + 2 ^ x.length) +
        cf * (2 * x.length + 1 + 2 ^ x.length + 1) ^ df + 1)) := by
    have hfx : (fun x : List Bool => f (x, 2 ^ x.length)) =
        indicator {x : List Bool | (x, 2 ^ x.length) ∈ B} := by
      funext x
      rw [Bool.eq_iff_iff, ← hfB (x, 2 ^ x.length)]
      simp [indicator]
    rw [hfx] at hc
    exact hc.mono (fun _ => le_rfl) fun x => by
      have hlen : (encProd encBits encUnary (x, 2 ^ x.length)).length =
          2 * x.length + 1 + 2 ^ x.length := by
        simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
      have hS_le : Sf (x, 2 ^ x.length) ≤ cf * (2 * x.length + 1 + 2 ^ x.length + 1) ^ df :=
        hlen ▸ hcf (x, 2 ^ x.length)
      exact Nat.mul_le_mul_left c (by dsimp only [encBits_apply]; omega)
  refine DSPACE_two_pow_subset_EXPSPACE (h := fun n => (df + 2) * (n + 2)) (by fun_prop)
    (mem_DSPACE_iff.mpr ⟨c * (C₂ + 3 + cf), c, t,
      hdec.mono (fun _ => le_rfl) fun x => padSpace_le_two_pow c C₂ cf df x.length⟩)

/-! ### Shannon-hard truth tables -/

private def IsShannonHard (n N : ℕ) (T : List Bool) : Prop :=
  T.length = N ∧
    N / (n + 1) < complexity interpretation (single (MCSP.tableFunction n T))

private def IsFirstShannonHard (n N : ℕ) (T : List Bool) : Prop :=
  IsShannonHard n N T ∧
    ∀ T', IsShannonHard n N T' → BitString.binaryValue T ≤ BitString.binaryValue T'

private theorem IsFirstShannonHard.unique {n N : ℕ} {T₁ T₂ : List Bool}
    (h₁ : IsFirstShannonHard n N T₁) (h₂ : IsFirstShannonHard n N T₂) : T₁ = T₂ :=
  BitString.binaryValue_injective_of_length_eq (h₁.1.1.trans h₂.1.1.symm)
    ((h₁.2 _ h₂.1).antisymm (h₂.2 _ h₁.1))

private theorem exists_isFirstShannonHard {n N : ℕ} (h : ∃ T, IsShannonHard n N T) :
    ∃ T, IsFirstShannonHard n N T := by
  classical
  have hex : ∃ v, ∃ T, IsShannonHard n N T ∧ BitString.binaryValue T = v :=
    let ⟨T, hT⟩ := h
    ⟨_, T, hT, rfl⟩
  obtain ⟨T, hT, hv⟩ := Nat.find_spec hex
  exact ⟨T, hT, fun T' hT' => hv ▸ Nat.find_min' hex ⟨T', hT', rfl⟩⟩

private theorem eventually_exists_isShannonHard :
    ∀ᶠ n in atTop, ∃ T, IsShannonHard n (2 ^ n) T := by
  obtain ⟨N₀, hN₀⟩ := Shannon.lt_complexity
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  obtain ⟨f, hf⟩ := hN₀ n (le_of_max_le_left hn)
  refine ⟨List.ofFn (MCSP.truthTable n f), by simp, ?_⟩
  rw [MCSP.tableFunction_ofFn_truthTable]
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hmul : (2 ^ n / (n + 1)) * n < 2 ^ n := by
    have hdiv := Nat.div_mul_le_self (2 ^ n) (n + 1)
    have hpos : 0 < 2 ^ n / (n + 1) := Nat.div_pos Nat.lt_two_pow_self (by omega)
    nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hreal : ((2 ^ n / (n + 1) : ℕ) : ℝ) < (2 : ℝ) ^ n / n :=
    (lt_div_iff₀ hn0).mpr (by exact_mod_cast hmul)
  exact_mod_cast hreal.trans hf

/-- **The Shannon-hard `EXPSPACE` language**: at each input length `n`, evaluates on `x` the
lexicographically first truth table of length `2 ^ n` whose De Morgan circuit complexity exceeds
`2 ^ n / (n + 1)` (empty on lengths where no such table exists). -/
def shannonHardLanguage : Language Bool :=
  {x | ∃ T, IsFirstShannonHard x.length (2 ^ x.length) T ∧ MCSP.tableValue T x = true}

/-- Padded version on `(x, N)` with `N` in unary, agreeing with `shannonHardLanguage` when
`N = 2 ^ x.length`. -/
private def paddedHardLanguage : Set (List Bool × ℕ) :=
  {p | p.2 = 2 ^ p.1.length ∧ ∃ T, IsFirstShannonHard p.1.length p.2 T ∧
    MCSP.tableValue T p.1 = true}

/-! ### The `Σ₃^P` verifier on padded inputs -/

private abbrev padInEnc : List Bool × ℕ ↪ List Bool := encProd encBits encUnary

private def padLen (p : List Bool × ℕ) : ℕ := (padInEnc p).length

private theorem padLen_eq (p : List Bool × ℕ) : padLen p = 2 * p.1.length + 1 + p.2 := by
  simp only [padLen, padInEnc, length_encProd, encBits_apply, encUnary_apply, List.length_replicate]

private noncomputable def tablePoly : Polynomial ℕ := Polynomial.X

private noncomputable def certPoly : Polynomial ℕ :=
  Polynomial.X + (Polynomial.X + Polynomial.X) +
    Polynomial.X * (3 + 2 * (Polynomial.X + Polynomial.X))

private theorem eval_certPoly (L : ℕ) : certPoly.eval L = certLength L L := by
  simp [certPoly, certLength]

private def paddedVerifier (z : (List Bool × ℕ) × List Bool) : Bool :=
  let (p, w) := z
  let (x, N) := p
  let L := padLen p
  let C := certLength L L
  let s := N / (x.length + 1)
  let T := w.take N
  let T' := (w.drop L).take N
  let c := w.drop (2 * L)
  let c' := w.drop (2 * L + C)
  decide (N = 2 ^ x.length) &&
    (!MCSP.tableVerifier ((T, s), c) &&
      (!decide (BitString.binaryValue T' < BitString.binaryValue T) ||
        MCSP.tableVerifier ((T', s), c'))) &&
    MCSP.tableValue T x

private theorem certLength_budget_le (x : List Bool) (N : ℕ) :
    certLength x.length (MCSP.budget x.length (N / (x.length + 1))) ≤
      certLength (padLen (x, N)) (padLen (x, N)) := by
  have hL : padLen (x, N) = 2 * x.length + 1 + N := padLen_eq (x, N)
  have hx : x.length ≤ padLen (x, N) := by omega
  have hs : MCSP.budget x.length (N / (x.length + 1)) ≤ padLen (x, N) :=
    (Nat.min_le_left _ _).trans ((Nat.div_le_self N _).trans (by omega))
  unfold certLength
  gcongr

private theorem paddedVerifier_append (p : List Bool × ℕ) {w₁ w₂ : List Bool}
    (h₁ : w₁.length = padLen p) (h₂ : w₂.length = padLen p + certLength (padLen p) (padLen p))
    (w₃ : List Bool) :
    paddedVerifier (p, w₁ ++ (w₂ ++ w₃)) =
      (decide (p.2 = 2 ^ p.1.length) &&
        (!MCSP.tableVerifier ((w₁.take p.2, p.2 / (p.1.length + 1)),
            w₂.drop (padLen p) ++ w₃) &&
          (!decide (BitString.binaryValue (w₂.take p.2) < BitString.binaryValue (w₁.take p.2)) ||
            MCSP.tableVerifier ((w₂.take p.2, p.2 / (p.1.length + 1)), w₃))) &&
        MCSP.tableValue (w₁.take p.2) p.1) := by
  have hNL : p.2 ≤ padLen p := by rw [padLen_eq]; omega
  have hw₁ : (w₁ ++ (w₂ ++ w₃)).take p.2 = w₁.take p.2 :=
    List.take_append_of_le_length (by omega)
  have hw₂ : ((w₁ ++ (w₂ ++ w₃)).drop (padLen p)).take p.2 = w₂.take p.2 := by
    rw [← h₁, List.drop_left]
    exact List.take_append_of_le_length (by omega)
  have hc : (w₁ ++ (w₂ ++ w₃)).drop (2 * padLen p) = w₂.drop (padLen p) ++ w₃ := by
    rw [Nat.two_mul, ← List.drop_drop, ← h₁, List.drop_left, h₁,
      List.drop_append_of_le_length (by omega)]
  have hc' : (w₁ ++ (w₂ ++ w₃)).drop (2 * padLen p + certLength (padLen p) (padLen p)) = w₃ := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, h₁, h₂]; ring)
  simp only [paddedVerifier, hw₁, hw₂, hc, hc']

private theorem paddedVerifier_complete (x : List Bool) (N : ℕ)
    (hmem : N = 2 ^ x.length ∧ ∃ T, IsFirstShannonHard x.length N T ∧
      MCSP.tableValue T x = true) :
    let L := padLen (x, N)
    let C := certLength L L
    ∃ w₁, w₁.length = L ∧ ∀ w₂, w₂.length = L + C → ∃ w₃, w₃.length = C ∧
      paddedVerifier ((x, N), w₁ ++ (w₂ ++ w₃)) = true := by
  intro L C
  have hNL : N ≤ L := by dsimp only [L]; rw [padLen_eq]; omega
  rcases hmem with ⟨hN, T, hT, hval⟩
  refine ⟨T ++ List.replicate (L - N) false, by simp [hT.1.1]; omega, fun w₂ h₂ => ?_⟩
  have hT'len : (w₂.take N).length = 2 ^ x.length := by
    rw [List.length_take, Nat.min_eq_left (by omega), hN]
  have hTlen : T.length = 2 ^ x.length := hT.1.1.trans hN
  obtain ⟨w₃, h₃, hw₃⟩ : ∃ w₃ : List Bool, w₃.length = C ∧
      (BitString.binaryValue (w₂.take N) < BitString.binaryValue T →
        MCSP.tableVerifier ((w₂.take N, N / (x.length + 1)), w₃) = true) := by
    by_cases hlt : BitString.binaryValue (w₂.take N) < BitString.binaryValue T
    · have heasy : complexity interpretation
          (single (MCSP.tableFunction x.length (w₂.take N))) ≤ N / (x.length + 1) :=
        not_lt.1 fun h => absurd (hT.2 _ ⟨hT'len.trans hN.symm, h⟩) (not_le.2 hlt)
      obtain ⟨u, hu, hV⟩ := MCSP.exists_tableVerifier_append hT'len heasy
      refine ⟨u ++ List.replicate (C - u.length) false, ?_, fun _ => hV _⟩
      have hcb : certLength x.length (MCSP.budget x.length (N / (x.length + 1))) ≤ C :=
        certLength_budget_le x N
      simp only [List.length_append, List.length_replicate]
      omega
    · exact ⟨List.replicate C false, by simp, fun h => absurd h hlt⟩
  refine ⟨w₃, h₃, ?_⟩
  rw [paddedVerifier_append (x, N) (by simp [hT.1.1]; omega) h₂]
  have htakeT : (T ++ List.replicate (L - N) false).take N = T := by
    rw [← hT.1.1, List.take_left]
  rw [htakeT]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_false_iff_not, not_lt]
  refine ⟨⟨hN, ?_, ?_⟩, hval⟩
  · cases hc : MCSP.tableVerifier ((T, N / (x.length + 1)), w₂.drop L ++ w₃)
    · rfl
    · exact absurd (MCSP.complexity_le_of_tableVerifier hTlen hc) (not_le.2 hT.1.2)
  · by_cases hlt : BitString.binaryValue (w₂.take N) < BitString.binaryValue T
    · exact Or.inr (hw₃ hlt)
    · exact Or.inl (not_lt.1 hlt)

private theorem paddedVerifier_sound (x : List Bool) (N : ℕ) :
    let L := padLen (x, N)
    let C := certLength L L
    (∃ w₁, w₁.length = L ∧ ∀ w₂, w₂.length = L + C → ∃ w₃, w₃.length = C ∧
      paddedVerifier ((x, N), w₁ ++ (w₂ ++ w₃)) = true) →
    N = 2 ^ x.length ∧ ∃ T, IsFirstShannonHard x.length N T ∧ MCSP.tableValue T x = true := by
  intro L C
  have hNL : N ≤ L := by dsimp only [L]; rw [padLen_eq]; omega
  rintro ⟨w₁, h₁, h⟩
  have hpad (u : List Bool) (hu : u.length ≤ L + C) :
      (u ++ List.replicate (L + C - u.length) false).length = L + C := by
    simp only [List.length_append, List.length_replicate]
    omega
  have key (w₂ : List Bool) (h₂ : w₂.length = L + C) :
      ∃ w₃, w₃.length = C ∧
        N = 2 ^ x.length ∧
        MCSP.tableVerifier ((w₁.take N, N / (x.length + 1)), w₂.drop L ++ w₃) = false ∧
        (BitString.binaryValue (w₂.take N) < BitString.binaryValue (w₁.take N) →
          MCSP.tableVerifier ((w₂.take N, N / (x.length + 1)), w₃) = true) ∧
        MCSP.tableValue (w₁.take N) x = true := by
    obtain ⟨w₃, h₃, hV⟩ := h w₂ h₂
    rw [paddedVerifier_append (x, N) h₁ h₂] at hV
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_false_iff_not, not_lt] at hV
    exact ⟨w₃, h₃, hV.1.1, hV.1.2.1, fun hlt => hV.1.2.2.resolve_left (not_le.2 hlt), hV.2⟩
  obtain ⟨_, _, hN, _, _, hval⟩ := key _ (hpad [] (Nat.zero_le _))
  have hTlen : (w₁.take N).length = N := by rw [List.length_take, Nat.min_eq_left (by omega)]
  refine ⟨hN, w₁.take N, ⟨⟨hTlen, ?_⟩, fun T' hT' => ?_⟩, hval⟩
  · by_contra hle
    obtain ⟨u, hu, hV⟩ := MCSP.exists_tableVerifier_append (hTlen.trans hN) (not_lt.1 hle)
    have hu_le : (List.replicate L false ++ u).length ≤ L + C := by
      have hcb : certLength x.length (MCSP.budget x.length (N / (x.length + 1))) ≤ C :=
        certLength_budget_le x N
      simp only [List.length_append, List.length_replicate]
      omega
    obtain ⟨w₃, -, -, hw, -, -⟩ := key _ (hpad _ hu_le)
    rw [List.append_assoc, List.drop_left' (by simp), List.append_assoc, hV] at hw
    exact Bool.noConfusion hw
  · by_contra hlt
    have hT'le : T'.length ≤ L + C := by rw [hT'.1]; omega
    obtain ⟨w₃, -, -, -, hw, -⟩ := key _ (hpad _ hT'le)
    have htake : (T' ++ List.replicate (L + C - T'.length) false).take N = T' := by
      rw [← hT'.1, List.take_left]
    rw [htake] at hw
    exact absurd (MCSP.complexity_le_of_tableVerifier (hT'.1.trans hN) (hw (not_le.1 hlt)))
      (not_le.2 hT'.2)

private theorem isAlternatingVerifier_padded :
    IsAlternatingVerifier padInEnc true [tablePoly, tablePoly + certPoly, certPoly]
      paddedVerifier paddedHardLanguage := by
  rintro ⟨x, N⟩
  simp only [List.map_cons, List.map_nil, Polynomial.eval_add, tablePoly, Polynomial.eval_X,
    eval_certPoly, alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil]
  exact ⟨paddedVerifier_complete x N, paddedVerifier_sound x N⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_paddedVerifier :
    ComputableInPolyTime paddedVerifier (encProd padInEnc encBits) encBool := by
  have hp : ComputableInPolyTime (fun z : (List Bool × ℕ) × List Bool => z.1)
      (encProd padInEnc encBits) padInEnc := fst padInEnc encBits
  have hw : ComputableInPolyTime (fun z : (List Bool × ℕ) × List Bool => z.2)
      (encProd padInEnc encBits) encBits := snd padInEnc encBits
  have hx : ComputableInPolyTime (fun z : (List Bool × ℕ) × List Bool => z.1.1)
      (encProd padInEnc encBits) encBits := (fst encBits encUnary).comp hp
  have hN : ComputableInPolyTime (fun z : (List Bool × ℕ) × List Bool => z.1.2)
      (encProd padInEnc encBits) encUnary := (snd encBits encUnary).comp hp
  have hxn : ComputableInPolyTime (fun z : (List Bool × ℕ) × List Bool => z.1.1.length)
      (encProd padInEnc encBits) encUnary := length_bits.comp hx
  have hL : ComputableInPolyTime (fun z : (List Bool × ℕ) × List Bool => padLen z.1)
      (encProd padInEnc encBits) encUnary :=
    (encoding_length padInEnc).comp hp
  have hC : ComputableInPolyTime
      (fun z : (List Bool × ℕ) × List Bool => certLength (padLen z.1) (padLen z.1))
      (encProd padInEnc encBits) encUnary := by
    unfold certLength
    fun_prop
  have hs : ComputableInPolyTime
      (fun z : (List Bool × ℕ) × List Bool => z.1.2 / (z.1.1.length + 1))
      (encProd padInEnc encBits) encNat :=
    unary_to_binary.comp (unary_div' hN (by fun_prop))
  have hNbin : ComputableInPolyTime (fun z : (List Bool × ℕ) × List Bool => z.1.2)
      (encProd padInEnc encBits) encNat := unary_to_binary.comp hN
  have hpow : ComputableInPolyTime (fun z : (List Bool × ℕ) × List Bool => 2 ^ z.1.1.length)
      (encProd padInEnc encBits) encNat := binary_two_pow.comp hxn
  have hNeq : ComputableInPolyTime
      (fun z : (List Bool × ℕ) × List Bool => decide (z.1.2 = 2 ^ z.1.1.length))
      (encProd padInEnc encBits) encBool := hNbin.decide_eq' hpow
  have hT := bitsTakeWithInput hw hN
  have hT' := bitsTakeWithInput (bitsDropWithInput hw hL) hN
  have hc := bitsDropWithInput hw (show ComputableInPolyTime
    (fun z : (List Bool × ℕ) × List Bool => 2 * padLen z.1)
    (encProd padInEnc encBits) encUnary by fun_prop)
  have hc' := bitsDropWithInput hw (show ComputableInPolyTime
    (fun z : (List Bool × ℕ) × List Bool => 2 * padLen z.1 + certLength (padLen z.1) (padLen z.1))
    (encProd padInEnc encBits) encUnary by fun_prop)
  have hnotV := bool_not.comp'
    (MCSP.computableInPolyTime_tableVerifier.comp' ((hT.prod hs).prod hc))
  have hlt := bool_not.comp' (binary_lt' (bitsBinaryValue.comp' hT') (bitsBinaryValue.comp' hT))
  have hV' := MCSP.computableInPolyTime_tableVerifier.comp' ((hT'.prod hs).prod hc')
  have hval := MCSP.computableInPolyTime_tableValue.comp (hT.prod hx)
  unfold paddedVerifier
  exact bool_and' (bool_and' hNeq (bool_and' hnotV (bool_or' hlt hV'))) hval

/-- **`shannonHardLanguage` lies in `EXPSPACE encBits`.** -/
theorem shannonHardLanguage_mem_EXPSPACE :
    (shannonHardLanguage : Set (List Bool)) ∈ EXPSPACE encBits := by
  have hSigma : paddedHardLanguage ∈ SigmaP 3 padInEnc :=
    ⟨_, paddedVerifier, rfl, computableInPolyTime_paddedVerifier, isAlternatingVerifier_padded⟩
  have hPSPACE : paddedHardLanguage ∈ PSPACE padInEnc := SigmaP_subset_PSPACE 3 hSigma
  have heq : (shannonHardLanguage : Set (List Bool)) =
      {x : List Bool | (x, 2 ^ x.length) ∈ paddedHardLanguage} := by
    ext x
    simp [shannonHardLanguage, paddedHardLanguage]
  rw [heq]
  exact setOf_mem_EXPSPACE_of_mem_PSPACE_pad hPSPACE

/-! ### Exponential circuit lower bound and `EXPSPACE ⊄ P/poly` -/

/-- For all sufficiently large `n`, the `n`-bit slice of `shannonHardLanguage` requires more than
`2 ^ n / (n + 1)` De Morgan gates. -/
theorem eventually_shannon_lt_complexity_slice :
    ∀ᶠ n in atTop,
      2 ^ n / (n + 1) < complexity interpretation (single (shannonHardLanguage.slice n)) := by
  filter_upwards [eventually_exists_isShannonHard] with n h
  obtain ⟨T, hT⟩ := exists_isFirstShannonHard h
  have hslice : shannonHardLanguage.slice n = MCSP.tableFunction n T := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    change (∃ T', IsFirstShannonHard (List.ofFn x).length (2 ^ (List.ofFn x).length) T' ∧
      MCSP.tableValue T' (List.ofFn x) = true) ↔ MCSP.tableValue T (List.ofFn x) = true
    simp only [List.length_ofFn]
    exact ⟨fun ⟨T', hT', hv⟩ => hT.unique hT' ▸ hv, fun hv => ⟨T, hT, hv⟩⟩
  rw [hslice]
  exact hT.1.2

/-- `shannonHardLanguage` escapes `SIZE (fun n => c * (n + 1) ^ k)` for every `c` and `k`. -/
theorem shannonHardLanguage_notMem_SIZE_poly (c k : ℕ) :
    shannonHardLanguage ∉ SIZE fun n => c * (n + 1) ^ k := by
  intro hSIZE
  have hpoly : PolynomiallyBounded (fun n => (c + 1) * (n + 1) ^ (k + 1)) := by fun_prop
  obtain ⟨n, hhard, hdom⟩ :=
    (eventually_shannon_lt_complexity_slice.and hpoly.eventually_lt_two_pow).exists
  have hle : complexity interpretation (single (shannonHardLanguage.slice n)) ≤ c * (n + 1) ^ k :=
    hSIZE n
  have hmul : c * (n + 1) ^ k * (n + 1) < 2 ^ n := by
    calc c * (n + 1) ^ k * (n + 1) = c * (n + 1) ^ (k + 1) := by ring
      _ ≤ (c + 1) * (n + 1) ^ (k + 1) := Nat.mul_le_mul_right _ (Nat.le_succ c)
      _ < 2 ^ n := hdom
  have hdiv : c * (n + 1) ^ k ≤ 2 ^ n / (n + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr hmul.le
  exact absurd (hle.trans hdiv) (not_le.mpr hhard)

/-- **`EXPSPACE ⊄ P/poly`**: `shannonHardLanguage` lies in `EXPSPACE encBits` but not in
`PPolyOn encBits`. -/
theorem not_EXPSPACE_subset_PPolyOn : ¬ EXPSPACE encBits ⊆ PPolyOn encBits := by
  intro hsub
  have hP : shannonHardLanguage ∈ PPoly :=
    mem_PPolyOn_encBits_iff.mp (hsub shannonHardLanguage_mem_EXPSPACE)
  obtain ⟨k, hk⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hP
  exact shannonHardLanguage_notMem_SIZE_poly k k hk

end Cslib.Complexity
