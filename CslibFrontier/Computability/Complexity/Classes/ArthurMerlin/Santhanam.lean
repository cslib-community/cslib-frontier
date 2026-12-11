/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.MAWithAdvice
public import CslibFrontier.Computability.Complexity.Classes.Promise.Circuit
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.PSPACEinMA
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredChecker
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.BoundedPrefix
import CslibFrontier.Tactic.PolyTime

/-!
# Santhanam's circuit lower bounds for `PromiseMA` and `MA / 1`

This module formalizes Santhanam's unconditional fixed-polynomial circuit lower bounds for
promise Merlin–Arthur (`PromiseMA`) and Merlin–Arthur with one bit of semantic advice (`MA / 1`)
[Santhanam][Santhanam2007], [Santhanam][Santhanam2009] over non-uniform De Morgan circuits (`SIZE`,
counting all gates under `Cslib.Circuits.Boolean.interpretation`).

## Proof outline

Fix `k : ℕ`. We split on whether `PSPACE encBits ⊆ PPolyOn encBits`:

1. **Collapse branch (`PSPACE ⊆ P/poly`):** By `EasyWitness.PSPACE_subset_MA_of_PSPACE_subset_PPoly`
   [LundFortnowKarloffNisan1992], [Shamir1992], `PSPACE encBits ⊆ MA encBits`. Kannan's `Σ₃`
   language `Kannan.language k` lies in `Σ₃ ⊆ PSPACE ⊆ MA` and escapes
   `SIZE (fun n => c * (n + 1) ^ k)` for every `c` (`Kannan.language_notMem_SIZE k`).
2. **Hardness branch (`PSPACE ⊄ P/poly`):** The `PSPACE`-hard anchored QBF value language
   `QBFProtocol.anchoredLanguage` (`QBFProtocol.anchoredLanguage_pspaceHard`) lies outside `PPoly`
   and admits a polynomial-time same-length randomized checker
   (`QBFProtocol.exists_checker_anchoredLanguage`) with perfect completeness against `evalPrefix C`
   and soundness error `≤ 1 / 3` against every proof string.
   Using the dyadic length pairing `mOfLen (2 ^ e * (2 * m + 1)) = m`, whenever
   `QBFProtocol.anchoredLanguage ∉ PPoly` there exist infinitely many lengths `n` where
   `(n + 1) ^ (k + 1) < S (mOfLen n) ≤ 2 ^ (k + 1) * (n + 1) ^ (k + 1)`.
   Restricting to those lengths yields a length-oblivious `PromiseMA` problem—and immediately a
   language in `MAWithAdvice (fun _ => 1)`—escaping `PromiseSIZE (fun n => c * (n + 1) ^ k)` for
   every `c`.

## Main results

* `Cslib.Complexity.exists_mem_MAWithAdvice_one_notMem_SIZE`: **Santhanam's `MA / 1` circuit lower
  bound** ([Santhanam][Santhanam2007]; [Santhanam][Santhanam2009]): `MA / 1 ⊄ SIZE(O(n^k))` for
  every `k`.
* `Cslib.Complexity.exists_mem_PromiseMA_notMem_PromiseSIZE`: **Santhanam's `PromiseMA` circuit
  lower bound** ([Santhanam][Santhanam2007]; [Santhanam][Santhanam2009]):
  `PromiseMA ⊄ PromiseSIZE(O(n^k))` for every `k`.

## References

* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [R. Santhanam, *Circuit Lower Bounds for Merlin-Arthur Classes*][Santhanam2007]
* [R. Santhanam, *Circuit Lower Bounds for Merlin-Arthur Classes*][Santhanam2009]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Polynomial
open _root_.Turing.MultiTapeTM

/-! ### 1. Length-oblivious `PromiseMA` to `MA / 1` -/

/-- The length-oblivious promise problem restricting `A` to words whose length satisfies `Good`. -/
private def lengthOblivious (Good : ℕ → Prop) (A : Set (List Bool)) :
    PromiseProblem (List Bool) where
  yes := {w | Good w.length ∧ w ∈ A}
  no := {w | Good w.length ∧ w ∉ A}
  disjoint := Set.disjoint_left.2 fun _ h₁ h₂ => h₂.2 h₁.2

/-- Constant-verdict `BoundedErrorAt`: if `f (a, r) = b` for all `r`, then `BoundedErrorAt`
holds. -/
private theorem boundedErrorAt_of_forall_eq {α : Type} {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {f : α × List Bool → Bool} {a : α} {b : Bool}
    (h : ∀ r : Fin (p.eval (enc a).length) → Bool, f (a, List.ofFn r) = b) :
    BoundedErrorAt enc p f a b := by
  dsimp only [BoundedErrorAt]
  rw [filter_true_of_mem fun r _ => h r, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  omega

/-- A length-oblivious `PromiseMA` problem—whose promise either includes all words of length `n` or
excludes all words of length `n`—yields a language in `MAWithAdvice (fun _ => 1)`. -/
private theorem mem_MAWithAdvice_one_of_lengthOblivious {Good : ℕ → Prop} {A : Set (List Bool)}
    (hQ : lengthOblivious Good A ∈ PromiseMA encBits) :
    {w : List Bool | Good w.length ∧ w ∈ A} ∈ MAWithAdvice (fun _ => 1) := by
  classical
  obtain ⟨q, p, V, hV, hMA⟩ := hQ
  let V' : (List Bool × List Bool) × List Bool → Bool := fun z => decide (z.2 = [true]) && V z.1
  have hV'_poly : ComputableInPolyTime V' encMAWithAdviceInput encBool := by
    polytime [V']
  have hagree (z : List Bool × List Bool) (raw : List Bool) :
      V' (z, raw) = V' (z, raw.take 2) := by
    dsimp only [V']
    rcases raw with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩ <;> simp
  obtain ⟨k, State, hfin, tm, t, s, ht, hs, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix (encA := encProd encBits encBits) (encB := encBool)
      (cap := fun _ => 1) (.const 1) hV'_poly hagree
  refine ⟨fun n => [decide (Good n)], fun _ => rfl, q, p, V', t, s, ht, hs,
    ⟨k, State, hfin, tm, htm⟩, fun w => ?_⟩
  constructor
  · rintro ⟨hgood, hwA⟩
    obtain ⟨y, hy⟩ := (hMA w).1 ⟨hgood, hwA⟩
    exact ⟨y, hy.congr fun _ => by simp [V', hgood]⟩
  · intro hwNot y
    by_cases hgood : Good w.length
    · have hno := (hMA w).2 ⟨hgood, fun hwA => hwNot ⟨hgood, hwA⟩⟩ y
      exact hno.congr fun _ => by simp [V', hgood]
    · exact boundedErrorAt_of_forall_eq fun _ => by simp [V', hgood]

/-! ### 2. Dyadic length-pairing (`oddPart` and `mOfLen`) -/

section DyadicPairing

/-- One halving step stripping a factor of `2` from an even number and fixing odd numbers. -/
private def stripTwoStep (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else x

/-- The odd part of `n`, computed by `n` iterations of `stripTwoStep`. -/
private def oddPart (n : ℕ) : ℕ :=
  stripTwoStep^[n] n

/-- Target sub-instance length extracted from a padded length `n`:
`mOfLen (2 ^ e * (2 * m + 1)) = m`. -/
private def mOfLen (n : ℕ) : ℕ :=
  oddPart n / 2

private theorem stripTwoStep_le (x : ℕ) : stripTwoStep x ≤ x := by
  unfold stripTwoStep
  split_ifs
  · exact Nat.div_le_self x 2
  · exact le_rfl

private theorem iterate_stripTwoStep_le (t x : ℕ) : stripTwoStep^[t] x ≤ x := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (stripTwoStep_le x)

private theorem stripTwoStep_two_mul (x : ℕ) : stripTwoStep (2 * x) = x := by
  unfold stripTwoStep
  simp

private theorem iterate_stripTwoStep_odd {x : ℕ} (hx : x % 2 = 1) (t : ℕ) :
    stripTwoStep^[t] x = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, stripTwoStep, hx]
    simpa using ih

private theorem iterate_stripTwoStep_two_pow_mul (e y : ℕ) :
    stripTwoStep^[e] (2 ^ e * y) = y := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, stripTwoStep_two_mul, ih]

private theorem oddPart_two_pow_mul_odd (e m : ℕ) :
    oddPart (2 ^ e * (2 * m + 1)) = 2 * m + 1 := by
  set n := 2 ^ e * (2 * m + 1)
  have he : e ≤ n := by
    have h1 : e ≤ 2 ^ e := Nat.lt_two_pow_self.le
    have h2 : 2 ^ e ≤ 2 ^ e * (2 * m + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact h1.trans h2
  rw [oddPart]
  conv_lhs => arg 2; rw [show n = (n - e) + e by omega]
  rw [Function.iterate_add_apply, iterate_stripTwoStep_two_pow_mul,
    iterate_stripTwoStep_odd (by omega)]

private theorem mOfLen_two_pow_mul_odd (e m : ℕ) :
    mOfLen (2 ^ e * (2 * m + 1)) = m := by
  rw [mOfLen, oddPart_two_pow_mul_odd]
  omega

private theorem mOfLen_le (n : ℕ) : mOfLen n ≤ n :=
  (Nat.div_le_self _ 2).trans (iterate_stripTwoStep_le n n)

@[local fun_prop]
private theorem computableInPolyTime_mOfLen :
    ComputableInPolyTime mOfLen encUnary encUnary := by
  have hstep : ComputableInPolyTime (fun p : Unit × ℕ => stripTwoStep p.2)
      (encProd (encFinEnum Unit) encUnary) encUnary := by
    polytime [stripTwoStep]
  have hodd : ComputableInPolyTime oddPart encUnary encUnary :=
    (ComputableInPolyTime.iterateWith_spec (par := fun _ : ℕ => ()) (count := id)
      (init := id) (step := fun _ x => stripTwoStep x) (encIn := encUnary)
      (.const ()) .id' .id' hstep
      (fun n _ x => x ≤ n) (fun _ => le_rfl)
      (fun _ _ x _ hx => (stripTwoStep_le x).trans hx)
      (size := id) (ComputableInPolyTime.polyBounded .id') (fun _ _ x _ hx => by
        simpa only [encUnary_apply, List.length_replicate, id_eq] using hx)).1
  polytime [mOfLen]

/-- **Dyadic gap lemma**: if `S : ℕ → ℕ` is not polynomially bounded, then for every `k` and `N`
there exists `n ≥ N` such that `(n + 1) ^ (k + 1) < S (mOfLen n) ≤ 2 ^ (k + 1) * (n + 1) ^ (k + 1)`.
-/
private theorem exists_goodLen_ge {S : ℕ → ℕ} (hS : ¬ PolynomiallyBounded S) (k N : ℕ) :
    ∃ n ≥ N, (n + 1) ^ (k + 1) < S (mOfLen n) ∧
      S (mOfLen n) ≤ 2 ^ (k + 1) * (n + 1) ^ (k + 1) := by
  have hm_ex : ∃ m ≥ N, (2 * m + 2) ^ (k + 1) < S m := by
    by_contra hall
    push Not at hall
    refine hS ((show PolynomiallyBounded fun m =>
        (2 * m + 2) ^ (k + 1) + (Finset.range N).sup S by fun_prop).mono_of_le fun m => ?_)
    exact (le_or_gt N m).elim (fun hm => (hall m hm).trans (Nat.le_add_right _ _)) fun hm =>
      (Finset.le_sup (f := S) (Finset.mem_range.2 hm)).trans (Nat.le_add_left _ _)
  obtain ⟨m, hmN, hmS⟩ := hm_ex
  let f : ℕ → ℕ := fun e => (2 ^ e * (2 * m + 1) + 1) ^ (k + 1)
  have hex : ∃ e, S m ≤ f e := ⟨S m, (Nat.lt_two_pow_self.le.trans
    (by nlinarith [Nat.one_le_two_pow (n := S m)])).trans (Nat.le_self_pow k.succ_ne_zero _)⟩
  classical
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from fun h0 =>
    hmS.not_ge (by simpa [f, h0, show 2 * m + 1 + 1 = 2 * m + 2 by omega] using Nat.find_spec hex))
  refine ⟨2 ^ e * (2 * m + 1), by nlinarith [Nat.one_le_two_pow (n := e)], ?_, ?_⟩
  · simpa [mOfLen_two_pow_mul_odd, f] using Nat.lt_of_not_ge (Nat.find_min hex (by omega))
  · rw [mOfLen_two_pow_mul_odd, ← Nat.mul_pow]
    refine (he ▸ Nat.find_spec hex).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ', mul_assoc]
    omega

end DyadicPairing

/-! ### 3. Santhanam's `PromiseMA` and `MA / 1` circuit lower bounds -/

section SanthanamTheorems

/-- Any length-oblivious restriction of the dyadic-padded anchored QBF language to lengths whose
sub-instance slice admits circuits of size `≤ sizePoly.eval n` lies in `PromiseMA encBits`. -/
private theorem lengthOblivious_anchoredLanguage_mem_PromiseMA
    {sizePoly : Polynomial ℕ} {Good : ℕ → Prop}
    (hGood : ∀ n, Good n →
      complexity interpretation (single (QBFProtocol.anchoredLanguage.slice (mOfLen n))) ≤
        sizePoly.eval n) :
    lengthOblivious Good {w | w.take (mOfLen w.length) ∈ QBFProtocol.anchoredLanguage} ∈
      PromiseMA encBits := by
  obtain ⟨q, chk, hchk_pt, hchk_comp, hchk_sound⟩ := QBFProtocol.exists_checker_anchoredLanguage
  let boundPoly : Polynomial ℕ := C 124 * (sizePoly + 1) * (X + sizePoly + 2)
  let certPoly : Polynomial ℕ := 2 * boundPoly + 1
  let V : List Bool × List Bool → Bool := fun z =>
    chk (z.1.take (mOfLen z.1.length),
      undelimit (z.2.take (certPoly.eval z.1.length)),
      (z.2.drop (certPoly.eval z.1.length)).take (q.eval (mOfLen z.1.length)))
  have hV_pt : ComputableInPolyTime V (encProd encBits encBits) encBool := by
    have _ : ComputableInPolyTime (fun z : List Bool × List Bool => mOfLen z.1.length)
        (encProd encBits encBits) encUnary := computableInPolyTime_mOfLen.comp (by polytime)
    exact hchk_pt.comp (by polytime)
  refine ⟨certPoly, q, V, hV_pt, fun w => ?_⟩
  set n := w.length
  set m := mOfLen n
  have hmn : m ≤ n := mOfLen_le n
  have htake_len : (w.take m).length = m := List.length_take_of_le hmn
  have hq_le : q.eval m ≤ q.eval (encBits w).length := Polynomial.eval_mono q hmn
  constructor
  · rintro ⟨hgood, hwMem⟩
    obtain ⟨C, hC_comp, hC_size⟩ := exists_computes_size_eq_complexity
      (I := interpretation) (f := single (QBFProtocol.anchoredLanguage.slice (w.take m).length))
    let certBytes := BitString.padWord (boundPoly.eval n) (evalPrefix C)
    have hcert_len : certBytes.length = certPoly.eval w.length := by
      simpa [certPoly] using BitString.length_padWord (by
        simpa [boundPoly] using length_evalPrefix_le_of_le (htake_len.le.trans hmn) C
          (hC_size.le.trans (htake_len.symm ▸ hGood n hgood)))
    refine ⟨BitString.ofList _ certBytes, boundedErrorAt_of_forall_eq fun r => ?_⟩
    dsimp only [V]
    rw [BitString.ofFn_ofList (by exact hcert_len), List.take_left' hcert_len,
      List.drop_left' hcert_len,
      show undelimit certBytes = evalPrefix C from undelimit_delimit_append _ _,
      ← BitString.ofFn_ofList (n := q.eval (w.take m).length)
        (word := (List.ofFn r).take (q.eval m))
        (by rw [List.length_take, List.length_ofFn, htake_len, Nat.min_eq_left hq_le])]
    exact hchk_comp (w.take m) C hC_comp hwMem _
  · rintro ⟨_, hwNot⟩ y
    have hlen_y : (List.ofFn y).length = certPoly.eval w.length := List.length_ofFn
    simp only [boundedErrorAt_false_iff, acceptCount, V]
    simp_rw [List.take_left' hlen_y, List.drop_left' hlen_y]
    rw [BitString.card_filter_take hq_le
      (fun u => chk (w.take m, undelimit (List.ofFn y), u) = true)]
    have hmul := Nat.mul_le_mul_left (2 ^ (q.eval (encBits w).length - q.eval m))
      (htake_len ▸ hchk_sound (w.take m) hwNot (undelimit (List.ofFn y)))
    rw [← pow_add, Nat.sub_add_cancel hq_le] at hmul
    linarith

/-- Unified length-oblivious core of Santhanam's theorem: for every `k`, there exist a length
predicate `Good` and a language `A` whose length-oblivious promise problem lies in `PromiseMA`
and escapes `PromiseSIZE (fun n => c * (n + 1) ^ k)` for every `c`. -/
private theorem exists_lengthOblivious_PromiseMA_notMem_PromiseSIZE (k : ℕ) :
    ∃ (Good : ℕ → Prop) (A : Set (List Bool)),
      lengthOblivious Good A ∈ PromiseMA encBits ∧
      ∀ c : ℕ, lengthOblivious Good A ∉ PromiseSIZE fun n => c * (n + 1) ^ k := by
  by_cases hPS : PSPACE encBits ⊆ PPolyOn encBits
  · have hQ_eq : lengthOblivious (fun _ => True) (Kannan.language k : Set (List Bool)) =
        PromiseProblem.ofSet (Kannan.language k : Set (List Bool)) := by
      ext w <;> exact iff_of_eq (true_and _)
    exact ⟨fun _ => True, _, hQ_eq ▸ ofSet_mem_PromiseMA.2
      (EasyWitness.PSPACE_subset_MA_of_PSPACE_subset_PPoly
        (fun L hL => mem_PPolyOn_encBits_iff.1 (hPS hL)) (Kannan.language_mem_PSPACE k)),
      fun c hc => Kannan.language_notMem_SIZE k c (ofSet_mem_PromiseSIZE.mp (hQ_eq ▸ hc))⟩
  · let L : Language Bool := QBFProtocol.anchoredLanguage
    have hHard : L ∉ PPoly := fun hL => hPS fun A hA =>
      (QBFProtocol.anchoredLanguage_pspaceHard encBits A hA).mem_PPolyOn
        (mem_PPolyOn_encBits_iff.2 hL)
    let sizePoly : Polynomial ℕ := C (2 ^ (k + 1)) * (X + 1) ^ (k + 1)
    let Good : ℕ → Prop := fun n =>
      (n + 1) ^ (k + 1) < complexity interpretation (single (L.slice (mOfLen n))) ∧
        complexity interpretation (single (L.slice (mOfLen n))) ≤ sizePoly.eval n
    refine ⟨Good, {w | w.take (mOfLen w.length) ∈ L},
      lengthOblivious_anchoredLanguage_mem_PromiseMA fun _ h => h.2, ?_⟩
    rintro c ⟨(L' : Language Bool), hL'_size, hyes, hno⟩
    obtain ⟨n, hn_ge, hgt, hle⟩ := exists_goodLen_ge (mem_PPoly.not.1 hHard) k (c + 2)
    have hgood : Good n := ⟨hgt, by simpa [sizePoly] using hle⟩
    have hslice_eq : L.slice (mOfLen n) =
        fun y => L'.slice n (substitute (padInputs (mOfLen n) n) y) := by
      funext y
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff]
      exact ⟨fun hy => hyes ⟨by simpa using hgood,
          by simpa [take_ofFn_substitute_padInputs (mOfLen_le n)] using hy⟩,
        fun hL' => by_contra fun hy => Set.disjoint_right.1 hno
          ⟨by simpa using hgood, by simpa [take_ofFn_substitute_padInputs (mOfLen_le n)] using hy⟩
          hL'⟩
    have hsub := hslice_eq ▸ (complexity_substitute_le (padInputs (mOfLen n) n) _).trans
      (Nat.add_le_add_right (hL'_size n) 2)
    nlinarith [Nat.one_le_pow k (n + 1) (by omega),
      (Nat.mul_le_mul_right ((n + 1) ^ k) (by omega : c + 3 ≤ n + 1)).trans_eq
        (pow_succ' (n + 1) k).symm]

/-- **Santhanam's `PromiseMA` circuit lower bound** ([Santhanam][Santhanam2007];
[Santhanam][Santhanam2009]): for every fixed `k : ℕ`, there is a promise problem in
`PromiseMA encBits` not solved by any non-uniform De Morgan circuit family of size
`O(n ^ k)`. -/
theorem exists_mem_PromiseMA_notMem_PromiseSIZE (k : ℕ) :
    ∃ Q ∈ PromiseMA encBits, ∀ c : ℕ, Q ∉ PromiseSIZE fun n => c * (n + 1) ^ k :=
  let ⟨_, _, hMA, hNot⟩ := exists_lengthOblivious_PromiseMA_notMem_PromiseSIZE k
  ⟨_, hMA, hNot⟩

/-- **Santhanam's `MA / 1` circuit lower bound** ([Santhanam][Santhanam2007];
[Santhanam][Santhanam2009]): for every fixed `k : ℕ`, there is a language in
`MAWithAdvice (fun _ => 1)` (Merlin–Arthur with one bit of semantic advice) that has no
non-uniform De Morgan circuits of size `O(n ^ k)`. -/
theorem exists_mem_MAWithAdvice_one_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ MAWithAdvice (fun _ => 1) ∧
      ∀ c : ℕ, L ∉ SIZE fun n => c * (n + 1) ^ k := by
  obtain ⟨Good, A, hMA, hNot⟩ := exists_lengthOblivious_PromiseMA_notMem_PromiseSIZE k
  refine ⟨{w | Good w.length ∧ w ∈ A}, mem_MAWithAdvice_one_of_lengthOblivious hMA, fun c hc => ?_⟩
  exact hNot c ⟨_, hc, subset_rfl, (lengthOblivious Good A).disjoint⟩

end SanthanamTheorems

end Cslib.Complexity
