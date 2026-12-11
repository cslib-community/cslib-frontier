/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.ConditionalPartrec
public import CslibFrontier.Foundations.Data.Nat.Bits
public import Mathlib.Computability.DFA
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import Mathlib.Computability.MyhillNerode

/-!
# Kolmogorov-complexity characterization of regular languages

This module formalizes the Kolmogorov-complexity characterization of regular languages and the
associated incompressibility criterion [Li and Vitányi][LiVitanyi1995] [LiVitanyi2019, Section 6.1],
corresponding to Section 4.4 (*From random to regular languages*) of [CaludeHromkovic1997].

Binary words are enumerated bijectively in length-nondecreasing order via `bitsOfNat n =
(n + 1).bits.dropLast` with inverse `natOfBits w = w.foldr Nat.bit 1 - 1` (`0 ↦ []`, `1 ↦ [false]`,
`2 ↦ [true]`, `3 ↦ [false, false]`, …). For a language `L : Language Bool`, a prefix
`x : List Bool`, and a length `m : ℕ`, define the `m`-bit characteristic prefix of the left
quotient `L.leftQuotient x`:

  `leftQuotientPrefix L x m = (List.range m).map (fun i => decide (x ++ bitsOfNat i ∈ L))`

using `Cslib.Kolmogorov.DescriptionMethod.condUniversal` for conditional plain Kolmogorov
complexity `C(· | m)`:

1. **Exact characterization (`isRegular_iff_exists_condComplexity_leftQuotientPrefix_le`):**
   `L` is regular (`L.IsRegular`) if and only if there is a constant `c : ℕ` such that for every
   prefix `x` and every `m`,
   `(condUniversal m).ecomplexity (encode (leftQuotientPrefix L x m)) ≤ c`.
   * Forward (`⇒`): a finite DFA `M` has finitely many states `q : Q`; for each fixed `q`, the
     characteristic prefix of `M.acceptsFrom q` is primitive recursive in `m`, giving a uniform
     constant bound `c = sup_q c_q` via conditional invariance.
   * Converse (`⇐`): by incompressibility (`encard_setOf_ecomplexity_le_lt`), fewer than
     `2 ^ (c + 1)` strings have conditional complexity `≤ c` given `m`. If `L` had infinitely many
     left quotients, taking `m` above the indices `natOfBits` of pairwise distinguishing suffixes
     of `2 ^ (c + 1)` distinct left quotients would produce `2 ^ (c + 1)` distinct prefixes, a
     contradiction; Myhill–Nerode (`Language.IsRegular.of_finite_range_leftQuotient`) then gives
     regularity.
2. **Incompressibility criterion (`IsRegular.exists_condComplexity_nth_leftQuotient_le`):**
   if `L` is regular, there exists a constant `c : ℕ` such that for every prefix `x` and every `n`,
   if `y` is the `n`-th word (0-indexed in `bitsOfNat` order) in `L.leftQuotient x`, then
   `(condUniversal n).ecomplexity (natOfBits y) ≤ c`.

## Main definitions

* `Cslib.Kolmogorov.bitsOfNat`, `Cslib.Kolmogorov.natOfBits`: bijective length-nondecreasing
  enumeration of binary words `ℕ ≃ List Bool`.
* `Cslib.Kolmogorov.leftQuotientPrefix`: the `m`-bit characteristic prefix of `L.leftQuotient x`
  along `bitsOfNat`.

## Main results

* `Cslib.Kolmogorov.bitsOfNat_natOfBits`, `Cslib.Kolmogorov.natOfBits_bitsOfNat`: bijectivity of
  `bitsOfNat` and `natOfBits`.
* `Cslib.Kolmogorov.isRegular_iff_exists_condComplexity_leftQuotientPrefix_le`: Kolmogorov
  complexity characterization of regular binary languages.
* `Cslib.Kolmogorov.IsRegular.exists_condComplexity_nth_leftQuotient_le`: Li–Vitányi
  incompressibility criterion for regular binary languages.

## References

* [M. Li, P. Vitányi, *A New Approach to Formal Language Theory by Kolmogorov
  Complexity*][LiVitanyi1995]
* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*,
  Section 6.1][LiVitanyi2019]
* [C. S. Calude, J. Hromkovič, *Complexity: A Language-Theoretic Point of View*,
  Section 4.4][CaludeHromkovic1997]
-/

public section

namespace Cslib.Kolmogorov

open Encodable

/-- Length-nondecreasing bijective enumeration of binary words (`0 ↦ []`, `1 ↦ [false]`,
`2 ↦ [true]`, `3 ↦ [false, false]`, …): the binary digits of `n + 1` with the trailing `true`
dropped. -/
def bitsOfNat (n : ℕ) : List Bool :=
  (n + 1).bits.dropLast

/-- Inverse of `bitsOfNat`: fold `Nat.bit` from base `1` and subtract `1`. -/
def natOfBits (w : List Bool) : ℕ :=
  w.foldr Nat.bit 1 - 1

@[simp]
theorem bitsOfNat_natOfBits (w : List Bool) : bitsOfNat (natOfBits w) = w := by
  have hpos : 0 < w.foldr Nat.bit 1 := Nat.pos_of_ne_zero (Nat.foldr_bit_one_ne_zero w)
  simp [bitsOfNat, natOfBits, Nat.sub_add_cancel hpos, Nat.bits_foldr_bit_one]

private lemma bits_eq_dropLast_append_true {m : ℕ} (hm : m ≠ 0) :
    m.bits = m.bits.dropLast ++ [true] := by
  induction m using Nat.binaryRec' with
  | zero => exact absurd rfl hm
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h]
    by_cases hm0 : m = 0
    · subst hm0
      have hb : b = true := by
        by_cases hb : b = true
        · exact hb
        · simp [hb] at h
      subst hb
      simp
    · have hne : m.bits ≠ [] := mt Nat.bits_eq_nil_iff.mp hm0
      rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ih hm0]

@[simp]
theorem natOfBits_bitsOfNat (n : ℕ) : natOfBits (bitsOfNat n) = n := by
  have hbits := bits_eq_dropLast_append_true (Nat.succ_ne_zero n)
  have hfold : (n + 1).bits.dropLast.foldr Nat.bit 1 = n + 1 := by
    calc (n + 1).bits.dropLast.foldr Nat.bit 1
        = ((n + 1).bits.dropLast ++ [true]).foldr Nat.bit 0 := by simp [List.foldr_append]
      _ = (n + 1).bits.foldr Nat.bit 0 := by rw [← hbits]
      _ = n + 1 := Nat.foldr_bit_bits (n + 1)
  simp [natOfBits, bitsOfNat, hfold]

theorem natOfBits_injective : Function.Injective natOfBits :=
  Function.LeftInverse.injective bitsOfNat_natOfBits

private lemma primrec_bitsOfNat : Primrec bitsOfNat :=
  ((Primrec.list_reverse.comp (Primrec.list_tail.comp Primrec.list_reverse)).comp
    (Turing.PartrecToTM2.primrec_bits.comp Primrec.succ)).of_eq fun n => by
    simp [bitsOfNat, List.tail_reverse]

/-- The `m`-bit characteristic prefix of the left quotient `L.leftQuotient x`, listing membership
of `x ++ bitsOfNat i ∈ L` for `i = 0, …, m - 1`. -/
noncomputable def leftQuotientPrefix (L : Language Bool) (x : List Bool) (m : ℕ) : List Bool :=
  open Classical in
  (List.range m).map fun i => decide (x ++ bitsOfNat i ∈ L)

@[simp]
theorem length_leftQuotientPrefix (L : Language Bool) (x : List Bool) (m : ℕ) :
    (leftQuotientPrefix L x m).length = m := by
  simp [leftQuotientPrefix]

theorem getElem_leftQuotientPrefix (L : Language Bool) (x : List Bool) {m i : ℕ} (hi : i < m) :
    (leftQuotientPrefix L x m)[i]'(by rw [length_leftQuotientPrefix]; exact hi) =
      @decide (x ++ bitsOfNat i ∈ L) (Classical.propDecidable _) := by
  simp [leftQuotientPrefix]

/-- Any function from `Fin N` into a `Primcodable` type is primitive recursive via a finite lookup
table. -/
private lemma primrec_of_fin {N : ℕ} {β : Type*} [Primcodable β] (f : Fin N → β) :
    Primrec f := by
  cases N with
  | zero =>
    rw [Primrec]
    exact Nat.Primrec.zero.of_eq fun n => by
      cases h : decode (α := Fin 0) n with
      | none => rfl
      | some x => exact x.elim0
  | succ N =>
    let tbl : List β := (List.finRange (N + 1)).map f
    have hget : ∀ i : Fin (N + 1), tbl.getD i.val (f 0) = f i := by
      intro i
      simp [tbl, List.getD_eq_getElem?_getD, i.isLt]
    exact ((Primrec.list_getD (f 0)).comp (Primrec.const tbl) Primrec.fin_val).of_eq hget

/-- Evaluating a finite-state DFA from a fixed state `q` on a binary word is primitive recursive. -/
private lemma primrec_dfa_acceptsFrom {N : ℕ} (M : DFA Bool (Fin N))
    [DecidablePred (· ∈ M.accept)] (q : Fin N) :
    Primrec fun w : List Bool => decide (M.evalFrom q w ∈ M.accept) := by
  have hstep_prim : Primrec₂ fun (s : Fin N) (b : Bool) => M.step s b := by
    have hf : Primrec fun s : Fin N => M.step s false := primrec_of_fin _
    have ht : Primrec fun s : Fin N => M.step s true := primrec_of_fin _
    exact Primrec₂.mk <|
      (Primrec.cond Primrec.snd (ht.comp Primrec.fst) (hf.comp Primrec.fst)).of_eq
        fun p => by cases p.2 <;> rfl
  have heval : Primrec fun w : List Bool => M.evalFrom q w := by
    have hstep' : Primrec₂ fun (_ : List Bool) (p : Fin N × Bool) => M.step p.1 p.2 :=
      Primrec₂.mk (hstep_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    exact (Primrec.list_foldl Primrec.id (Primrec.const q) hstep').of_eq fun _ => rfl
  exact (primrec_of_fin (fun s : Fin N => decide (s ∈ M.accept))).comp heval

/-- For a finite DFA and fixed state `q`, membership of `bitsOfNat i` in `M.acceptsFrom q` is
primitive recursive in `i`. -/
private lemma primrec_dfa_bitsOfNat {N : ℕ} (M : DFA Bool (Fin N))
    [DecidablePred (· ∈ M.accept)] (q : Fin N) :
    Primrec fun i : ℕ => decide (M.evalFrom q (bitsOfNat i) ∈ M.accept) :=
  (primrec_dfa_acceptsFrom M q).comp primrec_bitsOfNat

/-- Reindex any regular binary language's DFA onto a finite standard state set `Fin N`. -/
private lemma exists_fin_dfa {L : Language Bool} (hL : L.IsRegular) :
    ∃ (N : ℕ) (M : DFA Bool (Fin N)), M.accepts = L := by
  obtain ⟨Q, hQ, M, rfl⟩ := hL
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let M' : DFA Bool (Fin N) :=
    { step := fun s b => e (M.step (e.symm s) b)
      start := e M.start
      accept := {s | e.symm s ∈ M.accept} }
  have heval' : ∀ (s : Q) (w : List Bool), M'.evalFrom (e s) w = e (M.evalFrom s w) := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons b t ih => simp [M', ih]
  refine ⟨N, M', ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
  change M'.evalFrom (e M.start) w ∈ M'.accept ↔ _
  rw [heval']
  simp [M']

/-- **Kolmogorov-complexity characterization of regular languages** [LiVitanyi1995]
[LiVitanyi2019, Section 6.1] [CaludeHromkovic1997, Section 4.4].
A binary language `L` is regular if and only if there is a constant `c` bounding the conditional
Kolmogorov complexity `C(leftQuotientPrefix L x m | m)` uniformly over all prefixes `x` and
prefix lengths `m`. -/
theorem isRegular_iff_exists_condComplexity_leftQuotientPrefix_le (L : Language Bool) :
    L.IsRegular ↔
      ∃ c : ℕ, ∀ (x : List Bool) (m : ℕ),
        (DescriptionMethod.condUniversal m).ecomplexity
          (Encodable.encode (leftQuotientPrefix L x m)) ≤ c := by
  classical
  constructor
  · intro hL
    obtain ⟨N, M', rfl⟩ := exists_fin_dfa hL
    have hq_bound : ∀ q : Fin N, ∃ c : ℕ, ∀ m : ℕ,
        (DescriptionMethod.condUniversal m).ecomplexity
          (Encodable.encode ((List.range m).map fun i =>
            decide (M'.evalFrom q (bitsOfNat i) ∈ M'.accept))) ≤ c := by
      intro q
      let pred : ℕ → Bool := fun i => decide (M'.evalFrom q (bitsOfNat i) ∈ M'.accept)
      have hpred : Primrec pred := primrec_dfa_bitsOfNat M' q
      have hmap : Primrec fun m : ℕ => Encodable.encode ((List.range m).map pred) :=
        Primrec.encode.comp
          (Primrec.list_map Primrec.list_range (Primrec₂.mk (hpred.comp Primrec.snd)))
      have hpart : Partrec₂ fun (m : ℕ) (_ : List Bool) =>
          (Part.some (Encodable.encode ((List.range m).map pred)) : Part ℕ) :=
        (hmap.to_comp.comp Computable.fst).partrec
      obtain ⟨c, hc⟩ := DescriptionMethod.exists_ecomplexity_condUniversal_le_of_partrec₂ hpart
      exact ⟨c, fun m => by simpa using hc m [] _ (Part.mem_some _)⟩
    choose f hf using hq_bound
    refine ⟨Finset.univ.sup f, fun x m => ?_⟩
    have hpref : leftQuotientPrefix M'.accepts x m =
        (List.range m).map fun i =>
          decide (M'.evalFrom (M'.eval x) (bitsOfNat i) ∈ M'.accept) := by
      apply List.ext_getElem (by simp [leftQuotientPrefix])
      intro i hi₁ hi₂
      simp only [leftQuotientPrefix, List.getElem_map, List.getElem_range]
      have hiff : x ++ bitsOfNat i ∈ M'.accepts ↔
          M'.evalFrom (M'.eval x) (bitsOfNat i) ∈ M'.accept := by
        rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
      by_cases h : x ++ bitsOfNat i ∈ M'.accepts
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    rw [hpref]
    exact (hf (M'.eval x) m).trans (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _)))
  · rintro ⟨c, hc⟩
    apply Language.IsRegular.of_finite_range_leftQuotient
    by_contra hinf
    have hInf : (Set.range L.leftQuotient).Infinite := hinf
    obtain ⟨S, hS_sub, hS_card⟩ := hInf.exists_subset_card_eq (2 ^ (c + 1))
    let e : S ≃ Fin (2 ^ (c + 1)) :=
      Fintype.equivFinOfCardEq (show Fintype.card S = 2 ^ (c + 1) by simp [hS_card])
    have hrep_ex : ∀ i : Fin (2 ^ (c + 1)), ∃ x : List Bool, L.leftQuotient x = (e.symm i).val :=
      fun i => hS_sub (e.symm i).property
    choose rep hrep using hrep_ex
    have hdist_ex : ∀ i j : Fin (2 ^ (c + 1)), i ≠ j →
        ∃ w : List Bool, ¬ (rep i ++ w ∈ L ↔ rep j ++ w ∈ L) := by
      intro i j hij
      by_contra hall
      push Not at hall
      have hq : L.leftQuotient (rep i) = L.leftQuotient (rep j) := by
        ext w; exact hall w
      rw [hrep i, hrep j] at hq
      exact hij (e.symm.injective (Subtype.ext hq))
    let wit (p : Fin (2 ^ (c + 1)) × Fin (2 ^ (c + 1))) : List Bool :=
      if h : p.1 ≠ p.2 then (hdist_ex p.1 p.2 h).choose else []
    have hwit : ∀ i j : Fin (2 ^ (c + 1)), i ≠ j →
        ¬ (rep i ++ wit (i, j) ∈ L ↔ rep j ++ wit (i, j) ∈ L) := fun i j hij => by
      dsimp only [wit]
      rw [dite_eq_left hij]
      exact (hdist_ex i j hij).choose_spec
    let m : ℕ := 1 + Finset.univ.sup fun p : Fin (2 ^ (c + 1)) × Fin (2 ^ (c + 1)) =>
      natOfBits (wit p)
    have hinj :
        Function.Injective (fun i : Fin (2 ^ (c + 1)) => leftQuotientPrefix L (rep i) m) := by
      intro i j hij
      by_contra hne
      let k := natOfBits (wit (i, j))
      have hk_lt : k < m := by
        have hle : k ≤ Finset.univ.sup (fun p => natOfBits (wit p)) :=
          Finset.le_sup (f := fun p => natOfBits (wit p)) (Finset.mem_univ (i, j))
        omega
      have hk_len : k < (leftQuotientPrefix L (rep i) m).length := by
        rw [length_leftQuotientPrefix]; exact hk_lt
      have hk_len' : k < (leftQuotientPrefix L (rep j) m).length := by
        rw [length_leftQuotientPrefix]; exact hk_lt
      have hget : (leftQuotientPrefix L (rep i) m)[k]'hk_len =
          (leftQuotientPrefix L (rep j) m)[k]'hk_len' := by
        congr 1
      rw [getElem_leftQuotientPrefix L (rep i) hk_lt,
        getElem_leftQuotientPrefix L (rep j) hk_lt] at hget
      have hk_bits : bitsOfNat k = wit (i, j) := bitsOfNat_natOfBits _
      rw [hk_bits] at hget
      have hiff : rep i ++ wit (i, j) ∈ L ↔ rep j ++ wit (i, j) ∈ L := by
        by_cases h1 : rep i ++ wit (i, j) ∈ L <;> by_cases h2 : rep j ++ wit (i, j) ∈ L <;>
          simp_all
      exact hwit i j hne hiff
    have hcard_lt : {z : List Bool |
        (DescriptionMethod.condUniversal m).ecomplexity (Encodable.encode z) ≤ c}.encard <
        2 ^ (c + 1) :=
      (DescriptionMethod.condUniversal m).encard_setOf_ecomplexity_le_lt
        Encodable.encode_injective c
    have hcard_ge : (2 ^ (c + 1) : ℕ∞) ≤ {z : List Bool |
        (DescriptionMethod.condUniversal m).ecomplexity (Encodable.encode z) ≤ c}.encard := by
      have hsub : Set.range (fun i : Fin (2 ^ (c + 1)) => leftQuotientPrefix L (rep i) m) ⊆
          {z : List Bool |
            (DescriptionMethod.condUniversal m).ecomplexity (Encodable.encode z) ≤ c} := by
        rintro _ ⟨i, rfl⟩
        exact hc (rep i) m
      calc (2 ^ (c + 1) : ℕ∞)
          = (Set.univ : Set (Fin (2 ^ (c + 1)))).encard := by
            simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
        _ = (Set.range fun i : Fin (2 ^ (c + 1)) => leftQuotientPrefix L (rep i) m).encard := by
            rw [← Set.image_univ, hinj.encard_image]
        _ ≤ _ := Set.encard_le_encard hsub
    exact not_le_of_gt hcard_lt hcard_ge

/-- **Li–Vitányi Kolmogorov incompressibility criterion for regular languages** [LiVitanyi1995]
[LiVitanyi2019, Section 6.1] [CaludeHromkovic1997, Section 4.4].
If `L` is a regular binary language, there exists a constant `c : ℕ` such that for every prefix `x`
and every `n`, if `y` is the `n`-th word (0-indexed in `bitsOfNat` order) in the left quotient
`L.leftQuotient x`, then `(condUniversal n).ecomplexity (natOfBits y) ≤ c`. -/
theorem IsRegular.exists_condComplexity_nth_leftQuotient_le {L : Language Bool} (hL : L.IsRegular) :
    ∃ c : ℕ, ∀ (x y : List Bool) (n : ℕ),
      x ++ y ∈ L →
      (open Classical in
        ((Finset.range (natOfBits y)).filter fun j => x ++ bitsOfNat j ∈ L).card = n) →
      (DescriptionMethod.condUniversal n).ecomplexity (natOfBits y) ≤ c := by
  classical
  obtain ⟨N, M', rfl⟩ := exists_fin_dfa hL
  have hq_bound : ∀ q : Fin N, ∃ c : ℕ, ∀ (n k : ℕ),
      M'.evalFrom q (bitsOfNat k) ∈ M'.accept →
      ((Finset.range k).filter fun j => M'.evalFrom q (bitsOfNat j) ∈ M'.accept).card = n →
      (DescriptionMethod.condUniversal n).ecomplexity k ≤ c := by
    intro q
    let pred : ℕ → Bool := fun i => decide (M'.evalFrom q (bitsOfNat i) ∈ M'.accept)
    have hpred : Primrec pred := primrec_dfa_bitsOfNat M' q
    have hcount : Primrec fun i : ℕ => ((Finset.range i).filter fun j => pred j = true).card := by
      have hstep : Primrec₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.1 + (bif pred p.2 then 1 else 0) :=
        Primrec₂.mk <| Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.cond (hpred.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const 1) (Primrec.const 0))
      have hfold : Primrec fun i : ℕ =>
          (List.range i).foldl (fun acc j => acc + (bif pred j then 1 else 0)) 0 :=
        Primrec.list_foldl Primrec.list_range (Primrec.const 0) hstep
      refine hfold.of_eq fun i => ?_
      induction i with
      | zero => simp
      | succ i ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Finset.range_add_one, Finset.filter_insert]
        cases h : pred i
        · simp
        · simp [Finset.card_insert_of_notMem]
    let test (n : ℕ) : ℕ →. Bool := fun i =>
      Part.some (pred i && decide (((Finset.range i).filter fun j => pred j = true).card = n))
    let search : ℕ → List Bool →. ℕ := fun n _ => Nat.rfind (test n)
    have hsearch : Partrec₂ search := by
      have hcond : Primrec fun p : (ℕ × List Bool) × ℕ =>
          pred p.2 && decide (((Finset.range p.2).filter fun j => pred j = true).card = p.1.1) :=
        Primrec.and.comp (hpred.comp Primrec.snd)
          (Primrec.eq.decide.comp (hcount.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      exact Partrec.rfind hcond.to_comp.partrec
    obtain ⟨c, hc⟩ := DescriptionMethod.exists_ecomplexity_condUniversal_le_of_partrec₂ hsearch
    refine ⟨c, fun n k hk hcnt => ?_⟩
    have hmem : k ∈ search n [] := by
      refine Nat.mem_rfind.mpr ⟨?_, fun {j} hjk => ?_⟩
      · dsimp only [test]
        rw [Part.mem_some_iff, eq_comm, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨hk, by simpa [pred] using hcnt⟩
      · dsimp only [test]
        rw [Part.mem_some_iff, eq_comm, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          decide_eq_false_iff_not]
        by_cases hj : pred j = true
        · right
          have hssub : (Finset.range j).filter (fun m => pred m = true) ⊂
              (Finset.range k).filter (fun m => pred m = true) := by
            rw [Finset.ssubset_iff_of_subset (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
              exact ⟨lt_trans hm.1 hjk, hm.2⟩)]
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hj⟩, by simp⟩
          have hlt := Finset.card_lt_card hssub
          have : ((Finset.range k).filter fun m => pred m = true).card = n := by
            simpa [pred] using hcnt
          omega
        · exact Or.inl (by simpa [pred] using hj)
    simpa using hc n [] k hmem
  choose f hf using hq_bound
  refine ⟨Finset.univ.sup f, fun x y n hxy hcnt => ?_⟩
  have hiff : ∀ w : List Bool, x ++ w ∈ M'.accepts ↔
      M'.evalFrom (M'.eval x) w ∈ M'.accept := fun w => by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  have hy' : M'.evalFrom (M'.eval x) (bitsOfNat (natOfBits y)) ∈ M'.accept := by
    rw [bitsOfNat_natOfBits]
    exact (hiff y).mp hxy
  have hcnt' : ((Finset.range (natOfBits y)).filter fun j =>
      M'.evalFrom (M'.eval x) (bitsOfNat j) ∈ M'.accept).card = n := by
    convert hcnt using 2
    ext j
    simp [hiff]
  exact (hf (M'.eval x) n (natOfBits y) hy' hcnt').trans
    (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _)))

-- Concrete boundary witness: `{false^k ++ true^k | k : ℕ}` is not regular via
-- `IsRegular.exists_condComplexity_nth_leftQuotient_le` and incompressibility.
private example :
    let L : Language Bool := {w | ∃ k : ℕ, w = List.replicate k false ++ List.replicate k true}
    ¬ L.IsRegular := by
  classical
  intro L hreg
  obtain ⟨c, hc⟩ := IsRegular.exists_condComplexity_nth_leftQuotient_le hreg
  have hbound : ∀ m : ℕ,
      (DescriptionMethod.condUniversal 0).ecomplexity
        (natOfBits (List.replicate m true)) ≤ c := by
    intro m
    let x := List.replicate (m + 1) false ++ [true]
    let y := List.replicate m true
    have hxy : x ++ y ∈ L := ⟨m + 1, by
      simp [x, y, List.replicate_succ, List.append_assoc]⟩
    have huniq : ∀ z : List Bool, x ++ z ∈ L → z = y := by
      rintro z ⟨k, hk⟩
      have hlen_f : k = m + 1 := by
        have htake : (x ++ z).takeWhile (· == false) =
            (List.replicate k false ++ List.replicate k true).takeWhile (· == false) :=
          congrArg (List.takeWhile (· == false)) hk
        have h1 : (x ++ z).takeWhile (· == false) = List.replicate (m + 1) false := by
          simp [x]
        have h2 : (List.replicate k false ++ List.replicate k true).takeWhile (· == false) =
            List.replicate k false := by
          cases k with
          | zero => simp
          | succ k => simp [List.replicate_succ]
        rw [h1, h2] at htake
        simpa using congrArg List.length htake.symm
      subst hlen_f
      simp only [x, y, List.append_assoc, List.replicate_succ, List.cons_append,
        List.nil_append] at hk ⊢
      exact (List.cons.inj (List.append_cancel_left (List.cons.inj hk).2)).2
    have hcnt : ((Finset.range (natOfBits y)).filter fun j => x ++ bitsOfNat j ∈ L).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hmem
      have heq := huniq _ hmem
      have := congrArg natOfBits heq
      rw [natOfBits_bitsOfNat] at this
      exact (Finset.mem_range.mp hj).ne this
    exact hc x y 0 hxy hcnt
  have hlt := (DescriptionMethod.condUniversal 0).encard_setOf_ecomplexity_le_lt
    natOfBits_injective c
  have hge : (2 ^ (c + 1) : ℕ∞) ≤ {z : List Bool |
      (DescriptionMethod.condUniversal 0).ecomplexity (natOfBits z) ≤ c}.encard := by
    have hinj : Function.Injective (fun m : Fin (2 ^ (c + 1)) => List.replicate m.val true) := by
      intro a b h
      exact Fin.ext (by simpa using congrArg List.length h)
    calc (2 ^ (c + 1) : ℕ∞)
        = (Set.univ : Set (Fin (2 ^ (c + 1)))).encard := by
          simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
      _ = (Set.range fun m : Fin (2 ^ (c + 1)) => List.replicate m.val true).encard := by
          rw [← Set.image_univ, hinj.encard_image]
      _ ≤ _ := Set.encard_le_encard (by rintro _ ⟨m, rfl⟩; exact hbound m.val)
  exact not_le_of_gt hlt hge

end Cslib.Kolmogorov
