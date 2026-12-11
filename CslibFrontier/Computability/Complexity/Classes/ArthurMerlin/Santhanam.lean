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

* `Cslib.Complexity.exists_mem_PromiseMA_notMem_PromiseSIZE`: **Santhanam's theorem**
  ([Santhanam][Santhanam2009], Theorem 1): `PromiseMA ⊄ PromiseSIZE(O(n^k))` for every `k`.
* `Cslib.Complexity.exists_mem_MAWithAdvice_one_notMem_SIZE`: **Santhanam's `MA / 1` corollary**
  ([Santhanam][Santhanam2009], Corollary 1): `MA / 1 ⊄ SIZE(O(n^k))` for every `k`.

## References

* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [R. Santhanam, *Circuit Lower Bounds for Merlin-Arthur Classes*][Santhanam2007]
* [R. Santhanam, *Circuit Lower Bounds for Merlin-Arthur Classes*][Santhanam2009], Theorem 1 and
  Corollary 1
* [A. Shamir, *IP = PSPACE*][Shamir1992]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Polynomial
open _root_.Turing.MultiTapeTM

/-! ### 1. Length-oblivious `PromiseMA` to `MA / 1` -/

/-- A length-oblivious `PromiseMA` problem—whose promise either includes all words of length `n` or
excludes all words of length `n`—yields a language in `MAWithAdvice (fun _ => 1)`. -/
private theorem mem_MAWithAdvice_one_of_lengthOblivious {Good : ℕ → Prop} {A : Set (List Bool)}
    (hQ : ({ yes := {w | Good w.length ∧ w ∈ A},
             no := {w | Good w.length ∧ w ∉ A},
             disjoint := Set.disjoint_left.2 fun _ h₁ h₂ => h₂.2 h₁.2 } :
      PromiseProblem (List Bool)) ∈ PromiseMA encBits) :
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
    · dsimp only [BoundedErrorAt]
      rw [filter_true_of_mem fun _ _ => by simp [V', hgood], card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      omega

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
    let B : ℕ := (Finset.range N).sup S
    have hpoly : PolynomiallyBounded fun m => (2 * m + 2) ^ (k + 1) + B := by fun_prop
    refine hS (hpoly.mono_of_le fun m => ?_)
    by_cases hm : N ≤ m
    · exact (hall m hm).trans (Nat.le_add_right _ _)
    · exact (Finset.le_sup (f := S) (Finset.mem_range.2 (Nat.lt_of_not_ge hm))).trans
        (Nat.le_add_left _ _)
  obtain ⟨m, hmN, hmS⟩ := hm_ex
  let f : ℕ → ℕ := fun e => (2 ^ e * (2 * m + 1) + 1) ^ (k + 1)
  have hex : ∃ e, S m ≤ f e := by
    refine ⟨S m, ?_⟩
    have h1 : S m ≤ 2 ^ S m := Nat.lt_two_pow_self.le
    have h2 : 2 ^ S m ≤ 2 ^ S m * (2 * m + 1) + 1 :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)
    exact (h1.trans h2).trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)
  classical
  let e₁ := Nat.find hex
  have he₁_spec : S m ≤ f e₁ := Nat.find_spec hex
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hle : S m ≤ (2 * m + 2) ^ (k + 1) := by
      simpa only [f, h0, pow_zero, one_mul, show 2 * m + 1 + 1 = 2 * m + 2 by omega] using he₁_spec
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero he₁_ne
  have he_lt : f e < S m := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
  let n := 2 ^ e * (2 * m + 1)
  refine ⟨n, ?_, ?_, ?_⟩
  · have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have : 2 * m + 1 ≤ n := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 * m + 1) hpos
    omega
  · rwa [mOfLen_two_pow_mul_odd]
  · rw [mOfLen_two_pow_mul_odd]
    refine he₁_spec.trans ?_
    rw [he]
    dsimp only [f]
    have hbase : 2 ^ (e + 1) * (2 * m + 1) + 1 ≤ 2 * (n + 1) := by
      dsimp only [n]
      rw [pow_succ', mul_assoc]
      omega
    calc (2 ^ (e + 1) * (2 * m + 1) + 1) ^ (k + 1)
        ≤ (2 * (n + 1)) ^ (k + 1) := Nat.pow_le_pow_left hbase (k + 1)
      _ = 2 ^ (k + 1) * (n + 1) ^ (k + 1) := Nat.mul_pow 2 (n + 1) (k + 1)

end DyadicPairing

/-! ### 3. Santhanam's `PromiseMA` and `MA / 1` circuit lower bounds -/

section SanthanamTheorems

/-- Prefix restriction fixing inputs `≥ m` to `false`, for extracting a circuit for
`QBFProtocol.anchoredLanguage.slice m` from a circuit for the padded language at length `n ≥ m`. -/
private def prefixRestriction (m n : ℕ) (j : Fin n) : Fin m ⊕ Bool :=
  if h : j.val < m then .inl ⟨j.val, h⟩ else .inr false

private theorem take_ofFn_substitute_prefixRestriction {m n : ℕ} (h : m ≤ n) (y : Fin m → Bool) :
    (List.ofFn (substitute (prefixRestriction m n) y)).take m = List.ofFn y := by
  refine List.ext_getElem (by simp [h]) fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₂
  simp [prefixRestriction, substitute, h₂]

/-- Unified length-oblivious core of Santhanam's theorem: for every `k`, there exist a length
predicate `Good` and a language `A` whose length-oblivious promise problem lies in `PromiseMA`
and escapes `PromiseSIZE (fun n => c * (n + 1) ^ k)` for every `c`. -/
private theorem exists_lengthOblivious_PromiseMA_notMem_PromiseSIZE (k : ℕ) :
    ∃ (Good : ℕ → Prop) (A : Set (List Bool)),
      ({ yes := {w | Good w.length ∧ w ∈ A},
         no := {w | Good w.length ∧ w ∉ A},
         disjoint := Set.disjoint_left.2 fun _ h₁ h₂ => h₂.2 h₁.2 } :
        PromiseProblem (List Bool)) ∈ PromiseMA encBits ∧
      ∀ c : ℕ,
        ({ yes := {w | Good w.length ∧ w ∈ A},
           no := {w | Good w.length ∧ w ∉ A},
           disjoint := Set.disjoint_left.2 fun _ h₁ h₂ => h₂.2 h₁.2 } :
          PromiseProblem (List Bool)) ∉ PromiseSIZE fun n => c * (n + 1) ^ k := by
  by_cases hPS : PSPACE encBits ⊆ PPolyOn encBits
  · let Kset : Set (List Bool) := (Kannan.language k : Set (List Bool))
    have hQ_eq : (⟨{w | True ∧ w ∈ Kset}, {w | True ∧ w ∉ Kset},
        Set.disjoint_left.2 fun _ h₁ h₂ => h₂.2 h₁.2⟩ : PromiseProblem (List Bool)) =
        PromiseProblem.ofSet Kset := by
      ext w <;> simp [PromiseProblem.ofSet]
    exact ⟨fun _ => True, Kset, by
      rw [hQ_eq, ofSet_mem_PromiseMA_iff]
      exact EasyWitness.PSPACE_subset_MA_of_PSPACE_subset_PPoly
        (fun L hL => mem_PPolyOn_encBits_iff.1 (hPS hL))
        (SigmaP_subset_PSPACE 3 (Kannan.language_mem_SigmaP_three k)),
      fun c hc => Kannan.language_notMem_SIZE k c (ofSet_mem_PromiseSIZE.mp (hQ_eq ▸ hc))⟩
  · let L : Language Bool := QBFProtocol.anchoredLanguage
    have hHard : L ∉ PPoly := fun hL => hPS fun A hA =>
      (QBFProtocol.anchoredLanguage_pspaceHard encBits A hA).mem_PPolyOn
        (mem_PPolyOn_encBits_iff.2 hL)
    obtain ⟨q, chk, hchk_pt, hchk_comp, hchk_sound⟩ := QBFProtocol.exists_checker_anchoredLanguage
    let sizePoly : Polynomial ℕ := C (2 ^ (k + 1)) * (X + 1) ^ (k + 1)
    let boundPoly : Polynomial ℕ := C 124 * (sizePoly + 1) * (X + sizePoly + 2)
    let certPoly : Polynomial ℕ := 2 * boundPoly + 1
    let Good : ℕ → Prop := fun n =>
      (n + 1) ^ (k + 1) < complexity interpretation (single (L.slice (mOfLen n))) ∧
        complexity interpretation (single (L.slice (mOfLen n))) ≤ sizePoly.eval n
    let V : List Bool × List Bool → Bool := fun z =>
      chk (z.1.take (mOfLen z.1.length),
        undelimit (z.2.take (certPoly.eval z.1.length)),
        (z.2.drop (certPoly.eval z.1.length)).take (q.eval (mOfLen z.1.length)))
    have hV_pt : ComputableInPolyTime V (encProd encBits encBits) encBool := by
      have _ : ComputableInPolyTime (fun z : List Bool × List Bool => mOfLen z.1.length)
          (encProd encBits encBits) encUnary :=
        computableInPolyTime_mOfLen.comp (by polytime)
      exact hchk_pt.comp (by polytime)
    refine ⟨Good, {w | w.take (mOfLen w.length) ∈ L}, ?_, ?_⟩
    · refine ⟨certPoly, q, V, hV_pt, fun w => ?_⟩
      set n := w.length
      set m := mOfLen n
      have hmn : m ≤ n := mOfLen_le n
      have htake_len : (w.take m).length = m := by rw [List.length_take, Nat.min_eq_left hmn]
      have hq_le : q.eval m ≤ q.eval n := Polynomial.eval_mono q hmn
      constructor
      · rintro ⟨hgood, hwMem⟩
        obtain ⟨C, hC_comp, hC_size⟩ := exists_computes_size_eq_complexity
          (I := interpretation) (f := single (L.slice (w.take m).length))
        let certBytes := BitString.padWord (boundPoly.eval n) (evalPrefix C)
        have hcert_len : certBytes.length = certPoly.eval (encBits w).length := by
          have hpre : (evalPrefix C).length ≤ boundPoly.eval n := by
            simpa [boundPoly] using length_evalPrefix_le_of_le (htake_len.le.trans hmn) C
              (hC_size.le.trans (Eq.mpr (by rw [htake_len]) hgood.2))
          simpa [certPoly] using BitString.length_padWord hpre
        let y : Fin (certPoly.eval (encBits w).length) → Bool := BitString.ofList _ certBytes
        refine ⟨y, ?_⟩
        dsimp only [BoundedErrorAt]
        rw [filter_true_of_mem fun r _ => ?_, card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        · omega
        · have hlen_y : (List.ofFn y).length = certPoly.eval w.length := List.length_ofFn
          let ρ := BitString.ofList (q.eval (w.take m).length) ((List.ofFn r).take (q.eval m))
          have hρ : List.ofFn ρ = (List.ofFn r).take (q.eval m) := BitString.ofFn_ofList (by
            rw [List.length_take, List.length_ofFn, encBits_apply, htake_len,
              Nat.min_eq_left hq_le])
          dsimp only [V]
          rw [List.take_left' hlen_y, List.drop_left' hlen_y,
            show List.ofFn y = certBytes from BitString.ofFn_ofList hcert_len,
            show undelimit certBytes = evalPrefix C from undelimit_delimit_append _ _, ← hρ]
          exact hchk_comp (w.take m) C hC_comp hwMem ρ
      · rintro ⟨_, hwNot⟩ y
        rw [boundedErrorAt_false_iff, acceptCount]
        have hlen_y : (List.ofFn y).length = certPoly.eval w.length := List.length_ofFn
        dsimp only [V]
        simp_rw [List.take_left' hlen_y, List.drop_left' hlen_y]
        change 3 * #{r : Fin (q.eval n) → Bool |
          chk (w.take m, _, (List.ofFn r).take (q.eval m)) = true} ≤ 2 ^ q.eval n
        rw [BitString.card_filter_take hq_le
          (fun u => chk (w.take m, undelimit (List.ofFn y), u) = true)]
        have hmul := Nat.mul_le_mul_left (2 ^ (q.eval n - q.eval m))
          (htake_len ▸ hchk_sound (w.take m) hwNot (undelimit (List.ofFn y)))
        rw [← pow_add, Nat.sub_add_cancel hq_le] at hmul
        linarith
    · rintro c ⟨L', hL'_size, hyes, hno⟩
      let L'L : Language Bool := L'
      obtain ⟨n, hn_ge, hgt, hle⟩ := exists_goodLen_ge (mem_PPoly.not.1 hHard) k (c + 2)
      set m := mOfLen n
      have hgood : Good n := ⟨hgt, by simpa [sizePoly] using hle⟩
      have hslice_eq : L.slice m = fun y => L'L.slice n (substitute (prefixRestriction m n) y) := by
        funext y
        let w := List.ofFn (substitute (prefixRestriction m n) y)
        have hw_len : w.length = n := List.length_ofFn
        have hw_take : w.take (mOfLen w.length) = List.ofFn y := by
          rw [hw_len, take_ofFn_substitute_prefixRestriction (mOfLen_le n) y]
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff]
        by_cases hy : List.ofFn y ∈ L
        · exact iff_of_true hy (hyes ⟨hw_len.symm ▸ hgood, by rwa [Set.mem_ofPred_eq, hw_take]⟩)
        · exact iff_of_false hy (Set.disjoint_right.1 hno
            ⟨hw_len.symm ▸ hgood, by rwa [Set.mem_ofPred_eq, hw_take]⟩)
      have hsub := hslice_eq ▸ (complexity_substitute_le (prefixRestriction m n) _).trans
        (Nat.add_le_add_right (hL'_size n) 2)
      nlinarith [Nat.one_le_pow k (n + 1) (by omega),
        (Nat.mul_le_mul_right ((n + 1) ^ k) (by omega : c + 3 ≤ n + 1)).trans_eq
          (pow_succ' (n + 1) k).symm]

/-- **Santhanam's theorem for `PromiseMA`** ([Santhanam][Santhanam2007];
[Santhanam][Santhanam2009], Theorem 1): for every fixed `k : ℕ`, there is a promise problem in
`PromiseMA encBits` not solved by any non-uniform De Morgan circuit family of size
`O(n ^ k)`. -/
theorem exists_mem_PromiseMA_notMem_PromiseSIZE (k : ℕ) :
    ∃ Q ∈ PromiseMA encBits, ∀ c : ℕ, Q ∉ PromiseSIZE fun n => c * (n + 1) ^ k :=
  let ⟨_, _, hMA, hNot⟩ := exists_lengthOblivious_PromiseMA_notMem_PromiseSIZE k
  ⟨_, hMA, hNot⟩

/-- **Santhanam's theorem for `MA / 1`** ([Santhanam][Santhanam2007];
[Santhanam][Santhanam2009], Corollary 1): for every fixed `k : ℕ`, there is a language in
`MAWithAdvice (fun _ => 1)` (Merlin–Arthur with one bit of semantic advice) that has no
non-uniform De Morgan circuits of size `O(n ^ k)`. -/
theorem exists_mem_MAWithAdvice_one_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ MAWithAdvice (fun _ => 1) ∧
      ∀ c : ℕ, L ∉ SIZE fun n => c * (n + 1) ^ k := by
  obtain ⟨Good, A, hMA, hNot⟩ := exists_lengthOblivious_PromiseMA_notMem_PromiseSIZE k
  refine ⟨{w | Good w.length ∧ w ∈ A}, mem_MAWithAdvice_one_of_lengthOblivious hMA, fun c hc => ?_⟩
  exact hNot c ⟨{w | Good w.length ∧ w ∈ A}, hc, subset_rfl,
    Set.disjoint_left.2 fun _ h₁ h₂ => h₂.2 h₁.2⟩

end SanthanamTheorems

end Cslib.Complexity
