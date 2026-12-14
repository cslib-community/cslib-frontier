/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Advice.LengthComparison
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Fintype.Card

/-!
# Strict exact-advice hierarchies

Strict pointwise growth of arbitrary advice lengths gives strict containment when the upper
length is eventually at most the number of inputs. The bounds and advice need not be computable.
A fixed native polynomial-time decoder reads a bit of the advice at the zero-based,
most-significant-bit-first binary input index. This reindexes the source's `1..2^n` inputs.
Its unary index accumulator is capped by the advice length, so even very large binary indices
cost polynomial time in the full encoded advice/input pair.

This generalizes the fixed-one-bit argument of the official tighter Theorem 4.1 addendum
[GoldreichAdviceHierarchyAddendum]. A countable enumeration of native P predicates replaces
machine enumeration. Each predicate fails at one assigned length, sufficient for the exact
(no exceptional inputs) convention explicitly discussed in the addendum. The capacity condition
is only eventual; no restriction on the empty-input slice is needed. Strict positivity of the
length increase is explicit, as required by the exact-length model qualification in
[Goldreich2007DraftR2], Exercise 3.3 / Theorem 4.1. Exercise 3.3 places the upper-capacity
restriction in its guideline; this theorem does not drop that restriction.

## Main results

* `Cslib.Complexity.PWithAdvice_ssubset_of_lt`: a strict hierarchy under eventual capacity.
* `Cslib.Complexity.PWithAdvice_pred_ssubset`: the positive fixed-one-bit hierarchy.
* `Cslib.Complexity.PWithAdvice_const_ssubset_succ`: strictness at every constant advice length.
* `Cslib.Complexity.PWithAdvice_two_pow_eq_univ`: pair-input `P/2^n` contains every bit language.
* `Cslib.Complexity.PWithInputClockedAdvice_two_pow_eq_WithPolyAdvice`: input-clocked sequential
  `P/2^n` collapses to `P/poly`.
* `Cslib.Complexity.WithPolyAdvice_P_ssubset_univ`: `P/poly` does not contain every bit language.
* `Cslib.Complexity.PWithInputClockedAdvice_two_pow_ssubset_PWithAdvice`: strict separation between
  input-clocked sequential `P/2^n` and pair-input `P/2^n`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Strictly larger exact advice bounds give strict containment when the upper bound is
at most the truth-table size at all sufficiently large lengths. Neither bound is assumed
computable. The running-time convention is polynomial in the complete advice/input pair. -/
theorem PWithAdvice_ssubset_of_lt {lower upper : ℕ → ℕ}
    (hlt : ∀ n, lower n < upper n)
    (hcap : ∀ᶠ n in Filter.atTop, upper n ≤ 2 ^ n) :
    PWithAdvice lower ⊂ PWithAdvice upper := by
  classical
  obtain ⟨N, hcap⟩ := Filter.eventually_atTop.mp hcap
  obtain ⟨predicates, hpredicates⟩ :=
    (countable_P (encProd encBits encBits)).exists_eq_range ⟨∅, empty_mem_P⟩
  let observations (j : ℕ) (a : Fin (lower (j + N)) → Bool)
      (i : Fin (upper (j + N))) : Bool :=
    decide ((List.ofFn a, BitString.binaryWord (j + N) i.val) ∈ predicates j)
  have hmissing (j : ℕ) : ∃ b : Fin (upper (j + N)) → Bool,
      ∀ a, observations j a ≠ b := by
    by_contra! h
    have hc := Fintype.card_le_of_surjective (observations j) h
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (hlt (j + N))).not_ge hc
  choose missing hmissing using hmissing
  let advice (n : ℕ) : List Bool :=
    if h : N ≤ n then List.ofFn (missing (n - N)) else List.replicate (upper n) false
  have hlength (n : ℕ) : (advice n).length = upper n := by
    dsimp only [advice]
    split_ifs with h
    · simp only [List.length_ofFn]
      congr 1
      omega
    · exact List.length_replicate
  let lookup (p : List Bool × List Bool) : Bool :=
    p.1.getD (BitString.boundedBinaryValue p.1.length p.2) false
  have hlookup : ComputableInPolyTime lookup (encProd encBits encBits) encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop)
      (ComputableInPolyTime.bitsBoundedBinaryValueWithInput
        (ComputableInPolyTime.length_bits_comp (by fun_prop)) (by fun_prop)) false
  let L : Set (List Bool) := {x | lookup (advice x.length, x) = true}
  have hL : L ∈ PWithAdvice upper :=
    ⟨advice, hlength, {p | lookup p = true},
      ⟨lookup, hlookup, fun _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
  have hnot : L ∉ PWithAdvice lower := by
    rintro ⟨otherAdvice, hother, A, hA, hLA⟩
    obtain ⟨j, hj⟩ := hpredicates ▸ hA
    let a : Fin (lower (j + N)) → Bool := fun i =>
      (otherAdvice (j + N))[i.val]'(by rw [hother]; exact i.isLt)
    have ha : List.ofFn a = otherAdvice (j + N) :=
      List.ext_getElem (by simp [hother]) fun _ _ _ => by simp [a]
    refine hmissing j a (funext fun i => ?_)
    have hi : i.val < 2 ^ (j + N) := i.isLt.trans_le (hcap _ (by omega))
    have hadvice : advice (j + N) = List.ofFn (missing j) := by
      dsimp only [advice]
      rw [dite_eq_left (by omega), Nat.add_sub_cancel]
    have heval : lookup (advice (j + N), BitString.binaryWord (j + N) i.val) =
        decide ((otherAdvice (j + N), BitString.binaryWord (j + N) i.val) ∈ predicates j) :=
      Bool.eq_iff_iff.mpr (by
        simpa only [L, Set.mem_ofPred_eq, encBits_apply, BitString.length_binaryWord hi, ← hj,
          decide_eq_true_eq] using hLA (BitString.binaryWord (j + N) i.val))
    simpa [observations, ha, lookup, hadvice, BitString.boundedBinaryValue_eq,
      Nat.min_eq_right i.isLt.le] using heval.symm
  exact Set.ssubset_iff_subset_ne.mpr ⟨PWithAdvice_subset_of_lt hlt,
    fun heq => hnot (heq.symm ▸ hL)⟩

/-- The official fixed-one-bit hierarchy, with positivity explicit so natural subtraction
really removes a bit. The truth-table capacity is needed only eventually. -/
theorem PWithAdvice_pred_ssubset {length : ℕ → ℕ} (hpos : ∀ n, 0 < length n)
    (hcap : ∀ᶠ n in Filter.atTop, length n ≤ 2 ^ n) :
    PWithAdvice (fun n => length n - 1) ⊂ PWithAdvice length :=
  PWithAdvice_ssubset_of_lt (fun n => Nat.sub_lt (hpos n) (by decide)) hcap

/-- Every fixed number of advice bits is strictly weaker than one more bit. This includes
zero bits, and imposes no truth-table-capacity condition on the finitely many short lengths. -/
theorem PWithAdvice_const_ssubset_succ (k : ℕ) :
    PWithAdvice (fun _ => k) ⊂ PWithAdvice (fun _ => k + 1) :=
  PWithAdvice_ssubset_of_lt (fun _ => Nat.lt_succ_self _) <|
    Filter.eventually_atTop.mpr ⟨k + 1, fun _ hn => hn.trans (Nat.lt_two_pow_self.le)⟩

/-- **Complete-pair `P/2^n` contains every bit language:** supplying the `2 ^ n`-bit truth table
for each input length `n` lets a single polynomial-time pair decider look up `x ∈ L` in time
polynomial in `|x| + 2 ^ |x|`. -/
theorem PWithAdvice_two_pow_eq_univ : PWithAdvice (fun n => 2 ^ n) = Set.univ := by
  classical
  ext L
  simp only [Set.mem_univ, iff_true]
  let advice (n : ℕ) : List Bool :=
    List.ofFn fun i : Fin (2 ^ n) => decide (BitString.binaryWord n i.val ∈ L)
  let lookup (p : List Bool × List Bool) : Bool :=
    p.1.getD (BitString.boundedBinaryValue p.1.length p.2) false
  have hlookup : ComputableInPolyTime lookup (encProd encBits encBits) encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop)
      (ComputableInPolyTime.bitsBoundedBinaryValueWithInput
        (ComputableInPolyTime.length_bits_comp (by fun_prop)) (by fun_prop)) false
  refine ⟨advice, fun _ => List.length_ofFn, {p | lookup p = true},
    ⟨lookup, hlookup, fun _ => Iff.rfl⟩, fun x => ?_⟩
  have hlt : BitString.binaryValue x < 2 ^ x.length := BitString.binaryValue_lt_two_pow x
  simp only [Set.mem_ofPred_eq, encBits_apply, lookup, advice, List.length_ofFn,
    BitString.boundedBinaryValue_eq, Nat.min_eq_right hlt.le, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, decide_eq_true_eq,
    BitString.binaryWord_binaryValue]

/-- Input-length-clocked sequential `P/2^n` collapses identically to `WithPolyAdvice P encBits`
(`P/poly`). -/
theorem PWithInputClockedAdvice_two_pow_eq_WithPolyAdvice :
    PWithInputClockedAdvice encBits (fun n => 2 ^ n) = WithPolyAdvice P encBits :=
  PWithInputClockedAdvice_eq_WithPolyAdvice_of_superpoly encBits fun _ hp =>
    let ⟨N, hN⟩ := Filter.eventually_atTop.mp hp.eventually_lt_two_pow
    ⟨N, fun n hn => (hN n hn).le⟩

/-- Strip trailing `false` padding and one sentinel `true` bit from a fixed-width word. -/
private def stripSentinel (w : List Bool) : List Bool :=
  (w.reverse.dropWhile (! ·)).tail.reverse

private theorem stripSentinel_append_true_replicate (u : List Bool) (k : ℕ) :
    stripSentinel (u ++ [true] ++ List.replicate k false) = u := by
  have hrev : (u ++ [true] ++ List.replicate k false).reverse =
      List.replicate k false ++ true :: u.reverse := by
    simp [List.reverse_append, List.append_assoc]
  have hdrop : ∀ m : ℕ, (List.replicate m false ++ true :: u.reverse).dropWhile (! ·) =
      true :: u.reverse := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simpa only [List.replicate_succ, List.cons_append, List.dropWhile_cons,
        Bool.not_false, ↓reduceIte] using ih
  simp only [stripSentinel, hrev, hdrop k, List.tail_cons, List.reverse_reverse]

/-- **`P/poly` is strictly smaller than `Set.univ`** (proved directly by countability and
length-by-length counting, without circuit dependencies). -/
theorem WithPolyAdvice_P_ssubset_univ : WithPolyAdvice P encBits ⊂ Set.univ := by
  classical
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq => ?_⟩
  let PSub := {A : Set (List Bool × List Bool) // A ∈ P (encProd encBits encBits)}
  have hcountP : Countable PSub := (countable_P (encProd encBits encBits)).to_subtype
  have hcount : Countable (PSub × ℕ × ℕ) := inferInstance
  have hne : Nonempty (PSub × ℕ × ℕ) := ⟨⟨⟨∅, empty_mem_P⟩, 0, 0⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (PSub × ℕ × ℕ)
  let boundOf (k n : ℕ) : ℕ := (enum k).2.1 * (n + 1) ^ (enum k).2.2
  have hex_len (k M : ℕ) : ∃ n, M ≤ n ∧ boundOf k n + 1 < 2 ^ n := by
    have hpoly : PolynomiallyBounded (fun n => boundOf k n + 1) := by
      dsimp only [boundOf]
      fun_prop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpoly.eventually_lt_two_pow
    exact ⟨max M N, le_max_left _ _, hN _ (le_max_right _ _)⟩
  let nSeq : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_len 0 0))
    (fun k prev => Classical.choose (hex_len (k + 1) (prev + 1)))
  have hnSeq_strict : StrictMono nSeq := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (Classical.choose_spec (hex_len (k + 1) (nSeq k + 1))).1
  have hnSeq_lt (k : ℕ) : boundOf k (nSeq k) + 1 < 2 ^ nSeq k := by
    cases k with
    | zero => exact (Classical.choose_spec (hex_len 0 0)).2
    | succ k => exact (Classical.choose_spec (hex_len (k + 1) (nSeq k + 1))).2
  let obs (k : ℕ) (f : Fin (boundOf k (nSeq k) + 1) → Bool) (i : Fin (2 ^ nSeq k)) : Bool :=
    decide ((stripSentinel (List.ofFn f), BitString.binaryWord (nSeq k) i.val) ∈ (enum k).1.val)
  have hmissing (k : ℕ) : ∃ b : Fin (2 ^ nSeq k) → Bool, ∀ f, obs k f ≠ b := by
    by_contra! h
    have hc := Fintype.card_le_of_surjective (obs k) h
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (hnSeq_lt k)).not_ge hc
  choose missing hmissing using hmissing
  let L : Set (List Bool) :=
    {x | ∃ k, ∃ h : x.length = nSeq k,
      missing k ⟨BitString.binaryValue x, h ▸ BitString.binaryValue_lt_two_pow x⟩ = true}
  have hL : L ∈ WithPolyAdvice P encBits := heq.symm ▸ Set.mem_univ L
  obtain ⟨adv, hadv_poly, A, hA, hLA⟩ := hL
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hadv_poly
  obtain ⟨k, hk⟩ := henum (⟨A, hA⟩, c, d)
  have hAeq : (enum k).1.val = A := congrArg (fun t => t.1.val) hk
  have hbound_eq : boundOf k (nSeq k) = c * (nSeq k + 1) ^ d := by
    simp only [boundOf, hk]
  let w : List Bool := adv (nSeq k)
  have hw_le : w.length ≤ boundOf k (nSeq k) := hbound_eq ▸ hcd (nSeq k)
  let padded : List Bool := w ++ [true] ++ List.replicate (boundOf k (nSeq k) - w.length) false
  have hpadded_len : padded.length = boundOf k (nSeq k) + 1 := by
    simp only [padded, List.length_append, List.length_singleton, List.length_replicate]
    omega
  let f : Fin (boundOf k (nSeq k) + 1) → Bool := fun j => padded[j.val]'(by omega)
  have hf_strip : stripSentinel (List.ofFn f) = w := by
    have hof : List.ofFn f = padded :=
      List.ext_getElem (by simp [hpadded_len]) fun _ _ _ => by simp only [List.getElem_ofFn, f]
    rw [hof]
    exact stripSentinel_append_true_replicate w _
  refine hmissing k f (funext fun i => ?_)
  have hi_len : (BitString.binaryWord (nSeq k) i.val).length = nSeq k :=
    BitString.length_binaryWord i.isLt
  have hmem_L : BitString.binaryWord (nSeq k) i.val ∈ L ↔ missing k i = true := by
    constructor
    · rintro ⟨k', hk', hm⟩
      obtain rfl := hnSeq_strict.injective (hi_len.symm.trans hk')
      simpa only [BitString.binaryValue_binaryWord] using hm
    · intro hm
      refine ⟨k, hi_len, ?_⟩
      simpa only [BitString.binaryValue_binaryWord] using hm
  have heval := hLA (BitString.binaryWord (nSeq k) i.val)
  rw [encBits_apply, hi_len] at heval
  rw [Bool.eq_iff_iff, ← hmem_L, heval]
  simp only [obs, hf_strip, hAeq, decide_eq_true_eq, w]

/-- **Strict separation of input-clocked vs. pair-input `P/2^n`:** sequential input-length-clocked
`P/2^n` (which collapses to `P/poly`) is strictly contained in pair-input `P/2^n` (which equals
`Set.univ`). -/
theorem PWithInputClockedAdvice_two_pow_ssubset_PWithAdvice :
    PWithInputClockedAdvice encBits (fun n => 2 ^ n) ⊂ PWithAdvice (fun n => 2 ^ n) := by
  rw [PWithInputClockedAdvice_two_pow_eq_WithPolyAdvice, PWithAdvice_two_pow_eq_univ]
  exact WithPolyAdvice_P_ssubset_univ

end Cslib.Complexity
