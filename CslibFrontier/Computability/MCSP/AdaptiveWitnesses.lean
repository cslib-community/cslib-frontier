/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: local-only (finite adaptive witness bounds for the quadratic MCSP slice)

public import CslibFrontier.Computability.MCSP.Restrictions
import CslibFrontier.Computability.MCSP.SuperTwoN
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.Data.BitString.ParityInterpolation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Adaptive witnesses for quadratic MCSP

We bound the cost of correcting a small set of truth-table entries by sharing address tests.
Averaging over affine probes then permits prescribed values at two free positions after
arbitrary pins. The witness construction is original to this development.

## Main results

* \`exists_yes_agree_on_pins_and_pair_32\`: any pair setting has a YES completion after at
  most 159 arbitrary pins at arity 32. The completions can differ outside the selected pair.
* `liveCollisionRepairs_le`: the sparsity bound pays for every step with a disjoint second
  copy of the surviving YES tables.
* `freeDimension_le_summaryRank_add_descriptionBitBound`: rank bound on an affine summary
  whose zero fiber consists of YES tables.
-/

public section

namespace Cslib.MCSP.AdaptiveWitnesses

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions
open scoped BigOperators

private def literals (n : ℕ) : Set (BooleanFunction n) :=
  inputs n ∪ Set.range fun i : Fin n => fun x : BitString n => !(x i)

private theorem synthesisLiterals (n : ℕ) : Synthesis interpretation (inputs n) (literals n) n := by
  have hn := Synthesis.family (I := interpretation) (s := inputs n)
    (fun i : Fin n => fun x : BitString n => !(x i)) (fun _ => 1)
    (fun i => (Synthesis.of_mem (I := interpretation) (s := inputs n) ⟨i, rfl⟩).not)
  have hu := (Synthesis.of_subset (I := interpretation) (s := inputs n) Set.Subset.rfl).union hn
  simpa [literals] using hu

private def blockMatch {n k : ℕ} (w : Fin k → Fin n) (a : BitString k) :
    BooleanFunction n :=
  fun x => decide ((x ∘ w) = a)

private theorem match_cons_iff {n k : ℕ} (w : Fin (k + 1) → Fin n)
    (a : BitString (k + 1)) (x : BitString n) :
    blockMatch w a x = true ↔
      x (w 0) = a 0 ∧ blockMatch (w ∘ Fin.succ) (Fin.tail a) x = true := by
  simp only [blockMatch, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrArg Fin.tail h⟩
  · rintro ⟨h0, ht⟩
    funext i
    refine Fin.cases h0 (fun j => congrFun ht j) i

private theorem literal_mem {n : ℕ} (i : Fin n) (b : Bool) :
    (fun x : BitString n => decide (x i = b)) ∈ literals n := by
  cases b
  · exact Or.inr ⟨i, funext fun x => by
      change (!(x i)) = decide (x i = false)
      cases x i <;> rfl⟩
  · exact Or.inl ⟨i, funext fun x => by
      change x i = decide (x i = true)
      cases x i <;> rfl⟩

private theorem synth_block_matches {n : ℕ} :
    ∀ (k : ℕ) (w : Fin (k + 1) → Fin n),
      Synthesis interpretation (literals n)
        (Set.range (blockMatch w)) (2 ^ (k + 2)-4)
  | 0, w => by
    apply Synthesis.of_subset
    rintro _ ⟨a, rfl⟩
    have he (x : BitString n) : blockMatch w a x = decide (x (w 0) = a 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [blockMatch, decide_eq_true_eq]
      exact ⟨fun h => congrFun h 0, fun h => funext fun i =>
        (Fin.eq_zero i).symm ▸ h⟩
    rw [funext he]
    exact literal_mem (w 0) (a 0)
  | k + 1, w => by
    let S := literals n
    let tail := blockMatch (w ∘ Fin.succ)
    have hTail : Synthesis interpretation S (Set.range tail) (2 ^ (k + 2)-4) :=
      synth_block_matches k (w ∘ Fin.succ)
    have hNext (a : BitString (k + 2)) :
        Synthesis interpretation (S ∪ Set.range tail) {blockMatch w a} 1 := by
      let literal : BooleanFunction n := fun x => decide (x (w 0) = a 0)
      have h0 : Synthesis interpretation (S ∪ Set.range tail) {literal} 0 :=
        Synthesis.of_mem (Or.inl (literal_mem (w 0) (a 0)))
      have h1 : Synthesis interpretation (S ∪ Set.range tail) {tail (Fin.tail a)} 0 :=
        Synthesis.of_mem (Or.inr ⟨_, rfl⟩)
      exact Synthesis.congr_iff (h0.and h1) (fun x => by
        simpa only [Bool.and_eq_true, literal, decide_eq_true_eq, tail]
          using (match_cons_iff w a x).symm)
    have hAll : Synthesis interpretation
        (S ∪ Set.range tail) (Set.range (blockMatch w)) (2 ^ (k + 2)) := by
      simpa only [Finset.sum_const, smul_eq_mul, Finset.card_univ, BitString.card, Nat.mul_one]
        using Synthesis.family (blockMatch w) (fun _ => 1) hNext
    apply (hTail.trans hAll).mono Set.Subset.rfl Set.Subset.rfl
    have hDouble : 2 ^ (k + 1 + 2) = 2 * (2 ^ (k + 2)) := by
      rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ']
    rw [hDouble]
    have hPow : 4 ≤ 2 ^ (k + 2) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ k + 2)
    omega

private theorem synth_nonempty_and {n : ℕ} {S : Set (BooleanFunction n)} :
    ∀ {k : ℕ} (f : Fin (k + 1) → BooleanFunction n), (∀ i, f i ∈ S) →
      Synthesis interpretation S {fun x => decide (∀ i, f i x = true)} k
  | 0, f, hf =>
    Synthesis.congr_iff (Synthesis.of_mem (hf 0)) (fun x => by
      simp only [decide_eq_true_eq]
      exact ⟨fun h i => (Fin.eq_zero i).symm ▸ h, fun h => h 0⟩)
  | k + 1, f, hf => by
    have h := (Synthesis.of_mem (hf 0)).and (synth_nonempty_and (f ∘ Fin.succ) (fun i => hf i.succ))
    have h' := Synthesis.congr_iff h (g := fun x => decide (∀ i, f i x = true)) (fun x => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.forall_fin_succ, Function.comp_apply])
    simpa only [Nat.zero_add] using h'

variable {m b w : ℕ}

/-- The padded last block reuses input coordinates; all original coordinates
still occur among the block checks. -/
private def chunk (hb : 0 < m) (block : Fin (b + 1)) (offset : Fin (w + 1)) : Fin m :=
  ⟨(finProdFinEquiv (block, offset)).val % m, Nat.mod_lt _ hb⟩

private theorem chunk_surjective (hm : 0 < m) (hCover : m ≤ (b + 1) * (w + 1)) :
    Function.Surjective (fun p : Fin (b + 1) × Fin (w + 1) => chunk hm p.1 p.2) := by
  intro i
  let j : Fin ((b + 1) * (w + 1)) := ⟨i.val, i.isLt.trans_le hCover⟩
  obtain ⟨⟨block, offset⟩, he⟩ := finProdFinEquiv.surjective j
  refine ⟨(block, offset), Fin.ext ?_⟩
  simp only [chunk, he, j, Nat.mod_eq_of_lt i.isLt]

private def blockBank (hm : 0 < m) (block : Fin (b + 1)) : Set (BooleanFunction m) :=
  Set.range (blockMatch (chunk (w := w) hm block))

/-- Shared width-`w + 1` address checks. Each repair point uses `b` binary
AND gates and one OR in the disjunction. -/
private theorem pointIndicatorComplexity_le (hm : 0 < m) (hCover : m ≤ (b + 1) * (w + 1))
    (D : Finset (Fin (2 ^ m))) :
    complexity interpretation (single fun x : BitString m => decide (BitString.equivFin m x ∈ D)) ≤
      m + (b + 1) * (2 ^ (w + 2)-4) + (b + 1)*D.card + 1 := by
  let S := literals m
  let B := ⋃ block : Fin (b + 1), blockBank (w := w) hm block
  have hs : Synthesis interpretation S B ((b + 1) * (2 ^ (w + 2)-4)) := by
    have h := Synthesis.iUnion (blockBank (w := w) hm) (fun _ => 2 ^ (w + 2)-4)
      (fun block : Fin (b + 1) => synth_block_matches w (chunk hm block))
    simpa only [B, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] using h
  let select (block : Fin (b + 1)) : Fin (w + 1) → Fin m := chunk hm block
  let test (u : Fin (2 ^ m)) (block : Fin (b + 1)) :=
    blockMatch (select block) ((BitString.equivFin m).symm u ∘ select block)
  let point (u : Fin (2 ^ m)) (x : BitString m) := decide (∀ block, test u block x = true)
  have hPoint (u : Fin (2 ^ m)) : Synthesis interpretation (S ∪ B) {point u} b := by
    apply synth_nonempty_and
    intro block
    exact Or.inr (Set.mem_iUnion.mpr ⟨block, ⟨_, rfl⟩⟩)
  have hv := Synthesis.exists_mem D point (fun _ => b) (fun u _ => hPoint u)
  have hSpec (x : BitString m) (u : Fin (2 ^ m)) :
      point u x = true ↔ BitString.equivFin m x = u := by
    simp only [point, test, blockMatch, decide_eq_true_eq, ← Equiv.eq_symm_apply]
    constructor
    · intro h
      funext i
      obtain ⟨⟨block, offset⟩, rfl⟩ := chunk_surjective hm hCover i
      exact congrFun (h block) offset
    · intros h block
      rw [h]
  have hv' := Synthesis.congr_iff hv
      (g := fun x => decide (BitString.equivFin m x ∈ D)) (fun x => by
    simp only [decide_eq_true_eq, hSpec]
    exact ⟨fun ⟨u, hu, he⟩ => he.symm ▸ hu, fun hu => ⟨_, hu, rfl⟩⟩)
  have hb := ((synthesisLiterals m).trans
    ((hs.trans hv').mono (by intro f hf; exact Or.inr hf) Set.Subset.rfl le_rfl)).complexity_le
  simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm D.card (b + 1), Nat.add_assoc] using hb

private theorem boolAdd_eq_xor (a b : Bool) : a + b = (a ^^ b) := rfl

private def probe {m : ℕ} (p : BitString m × Bool) (z : BitString m) : Bool :=
  p.2 + z ⬝ᵥ p.1

private def probeTable {m : ℕ} (p : BitString m × Bool) : BitString (2 ^ m) :=
  MCSP.truthTable m (probe p)

private def repair (P : Finset (Fin (2 ^ 32))) (x : BitString (2 ^ 32))
    (p : BitString 32 × Bool) : BitString (2 ^ 32) :=
  P.piecewise x (probeTable p)

private theorem repair_accepted (P : Finset (Fin (2 ^ 32))) (x : BitString (2 ^ 32))
    (p : BitString 32 × Bool) (h : (P.filter fun i => probeTable p i ≠ x i).card ≤ 79) :
    mcspSquare 32 (repair P x p) = true := by
  let D := P.filter fun i => probeTable p i ≠ x i
  let mask : BooleanFunction 32 := fun z => decide (BitString.equivFin 32 z ∈ D)
  have hTable : MCSP.truthTable 32 (fun z => probe p z ^^ mask z) = repair P x p := by
    funext i
    rw [MCSP.truthTable_apply]
    have hIndex := (BitString.equivFin 32).apply_symm_apply i
    simp only [mask, hIndex]
    change (probeTable p i ^^ decide (i ∈ D)) = P.piecewise x (probeTable p) i
    by_cases hi : i ∈ P
    · simp only [Finset.piecewise_eq_of_mem P x (probeTable p) hi, D, Finset.mem_filter,
        hi, true_and]
      cases ha : probeTable p i <;> cases hb : x i <;> decide
    · simp [D, Finset.piecewise, hi]
  rw [← hTable, mcspSquare_eq_true_iff, Equiv.symm_apply_apply]
  have hMask := pointIndicatorComplexity_le (m := 32) (b := 7) (w := 3) (by decide) (by decide) D
  have hProbe : complexity interpretation (single (probe p)) ≤ 129 := by
    have hEq : probe p = (fun z => p.2 ^^ (p.1 ⬝ᵥ z)) := funext fun z => by
      simp only [probe, dotProduct_comm, boolAdd_eq_xor]
    rw [hEq]
    exact SuperTwoN.complexity_affine_dot_le p.1 p.2
  have hSum := complexity_xor_le (probe p) mask
  change complexity interpretation (single mask) ≤ 256 + 8 * D.card + 1 at hMask
  change D.card ≤ 79 at h
  exact hSum.trans (by omega)

private theorem probe_add {m : ℕ} (p q : BitString m × Bool) (z : BitString m) :
    probe (p + q) z = probe p z + probe q z := by
  simp only [probe, Prod.fst_add, Prod.snd_add, dotProduct_add]
  ac_rfl

private theorem probeTable_add {m : ℕ} (p q : BitString m × Bool) (i : Fin (2 ^ m)) :
    probeTable (p + q) i = probeTable p i + probeTable q i := by
  simp only [probeTable, MCSP.truthTable_apply, probe_add]

private theorem add_ne_zero_of_ne {m : ℕ} {x y : BitString m} (h : x ≠ y) : x + y ≠ 0 := by
  intro hzero
  apply h
  funext k
  have hk : x k + y k = 0 := congrFun hzero k
  calc x k = (x k + y k) + y k := by rw [add_assoc, BooleanRing.add_self, add_zero]
       _ = y k := by rw [hk, zero_add]

private theorem exists_probe_values {m : ℕ} (u v w : BitString m) (a b c : Bool)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v = w → b = c) :
    ∃ p, probe p u = a ∧ probe p v = b ∧ probe p w = c := by
  let f (z : BitString m) := if z = v + u then b + a else if z = w + u then c + a else false
  have hf0 : f 0 = false := by
    simp [f, Ne.symm (add_ne_zero_of_ne huv.symm), Ne.symm (add_ne_zero_of_ne huw.symm)]
  obtain ⟨S, hS₁, hS₂⟩ := exists_parityOn_agrees_pair hf0 (v + u) (w + u)
  have h₁ : parityOn S (v + u) = b + a := by simpa [f] using hS₁
  have h₂ : parityOn S (w + u) = c + a := by
    by_cases he : w + u = v + u
    · have hbc := hvw (add_right_cancel he.symm)
      simpa [f, he, hbc] using hS₂
    · simpa [f, he] using hS₂
  let weights : BitString m := fun i => decide (i ∈ S)
  have hdot (z : BitString m) : z ⬝ᵥ weights = parityOn S z := by
    simp [dotProduct_eq_parityOn, weights]
  refine ⟨(weights, a + parityOn S u), ?_, ?_, ?_⟩
  · simp [probe, hdot, add_assoc, BooleanRing.add_self]
  · have hs : parityOn S v + parityOn S u = b + a := by
      simpa only [parityOn_add, ← boolAdd_eq_xor] using h₁
    simp only [probe, hdot]
    rw [add_assoc, add_comm (parityOn S u), hs, add_comm b, ← add_assoc,
      BooleanRing.add_self, zero_add]
  · have hs : parityOn S w + parityOn S u = c + a := by
      simpa only [parityOn_add, ← boolAdd_eq_xor] using h₂
    simp only [probe, hdot]
    rw [add_assoc, add_comm (parityOn S u), hs, add_comm c, ← add_assoc,
      BooleanRing.add_self, zero_add]

private theorem exists_probeTable_values {m : ℕ} (i j k : Fin (2 ^ m)) (a b c : Bool)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j = k → b = c) :
    ∃ p, probeTable p i = a ∧ probeTable p j = b ∧ probeTable p k = c := by
  let e := (BitString.equivFin m).symm
  obtain ⟨p, hp⟩ := exists_probe_values (e i) (e j) (e k) a b c
    (fun h => hij (e.injective h)) (fun h => hik (e.injective h)) (fun h => hjk (e.injective h))
  exact ⟨p, hp⟩

private def probesWithPair {m : ℕ} (i j : Fin (2 ^ m)) (a b : Bool) :
    Finset (BitString m × Bool) :=
  Finset.univ.filter fun p => probeTable p i = a ∧ probeTable p j = b

private theorem twice_card_mismatch {m : ℕ} (i j k : Fin (2 ^ m)) (a b c : Bool)
    (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    2 * ((probesWithPair i j a b).filter fun p => probeTable p k ≠ c).card =
      (probesWithPair i j a b).card := by
  let S := probesWithPair i j a b
  let E := S.filter fun p => probeTable p k ≠ c
  let G := S.filter fun p => ¬ probeTable p k ≠ c
  obtain ⟨q, hqi, hqj, hqk⟩ :=
    exists_probeTable_values i j k false false true hij hik (fun h => (hjk h).elim)
  have hflip (p : BitString m × Bool) : p + q ∈ S ↔ p ∈ S := by
    simp [S, probesWithPair, probeTable_add, hqi, hqj, ← Bool.zero_eq_false]
  have htoggle (p : BitString m × Bool) :
      probeTable (p + q) k ≠ c ↔ ¬ probeTable p k ≠ c := by
    rw [probeTable_add, hqk]
    cases probeTable p k <;> cases c <;> decide
  have hEq : E.card = G.card := by
    apply le_antisymm
    · change E.card ≤ G.card
      apply Finset.card_le_card_of_injOn (fun p : BitString m × Bool => p + q)
      · intro p hp
        obtain ⟨hpS, hp⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(hflip p).mpr hpS, fun h => ((htoggle p).mp h) hp⟩
      · intro p _ r _ h
        exact add_right_cancel h
    · apply Finset.card_le_card_of_injOn (fun p : BitString m × Bool => p + q)
      · intro p hp
        obtain ⟨hpS, hp⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(hflip p).mpr hpS, (htoggle p).mpr hp⟩
      · intro p _ r _ h
        exact add_right_cancel h
  have hsum : E.card + G.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun p => probeTable p k ≠ c)
  change 2 * E.card = S.card
  omega

private theorem exists_probeTable_mismatch_le {m budget : ℕ}
    (P : Finset (Fin (2 ^ m))) (x : BitString (2 ^ m)) (hP : P.card ≤ 2 * budget + 1)
    (i j : Fin (2 ^ m)) (hi : i ∉ P) (hj : j ∉ P) (hij : i ≠ j) (a b : Bool) :
    ∃ p, probeTable p i = a ∧ probeTable p j = b ∧
      (P.filter fun k => probeTable p k ≠ x k).card ≤ budget := by
  let S := probesWithPair i j a b
  let err (p : BitString m × Bool) := (P.filter fun k => probeTable p k ≠ x k).card
  obtain ⟨p₀, hp₀, hpj, _⟩ := exists_probeTable_values i j j a b b hij hij (fun _ => rfl)
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p₀, by simp [S, probesWithPair, hp₀, hpj]⟩
  have hsum : 2 * (∑ p ∈ S, err p) = P.card * S.card := by
    calc
      2 * (∑ p ∈ S, err p) =
          ∑ k ∈ P, 2 * (S.filter fun p => probeTable p k ≠ x k).card := by
        simp_rw [err, Finset.card_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ _ ∈ P, S.card := Finset.sum_congr rfl fun k hk =>
        twice_card_mismatch i j k a b (x k) (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk)) hij
      _ = P.card * S.card := by simp
  obtain ⟨p, hp, herr⟩ : ∃ p ∈ S, err p ≤ budget := by
    by_contra! h
    have hsum' : (budget + 1) * S.card ≤ ∑ p ∈ S, err p := by
      have ht : (∑ _ ∈ S, (budget + 1)) ≤ ∑ p ∈ S, err p :=
        Finset.sum_le_sum fun p hp => h p hp
      rw [Finset.sum_const, nsmul_eq_mul] at ht
      rw [Nat.mul_comm]
      exact ht
    have hbad := Nat.mul_le_mul_left 2 hsum'
    rw [hsum, ← Nat.mul_assoc] at hbad
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (show P.card < 2 * (budget + 1) by omega)
      hpos)) hbad
  obtain ⟨hpi, hpj⟩ := (Finset.mem_filter.mp hp).2
  exact ⟨p, hpi, hpj, herr⟩

/-- After at most 159 arbitrary pins, each setting of a distinct pair of free entries has a
YES completion at the exact 1024-gate De Morgan cutoff. -/
theorem exists_yes_agree_on_pins_and_pair_32 (P : Finset (Fin (2 ^ 32))) (x : BitString (2 ^ 32))
    (hP : P.card ≤ 159) (i j : Fin (2 ^ 32)) (hi : i ∉ P) (hj : j ∉ P) (hij : i ≠ j)
    (a b : Bool) :
    ∃ T : BitString (2 ^ 32), mcspSquare 32 T = true ∧
      (∀ k ∈ P, T k = x k) ∧ T i = a ∧ T j = b := by
  obtain ⟨p, hpi, hpj, herr⟩ :=
    exists_probeTable_mismatch_le (m := 32) (budget := 79) P x hP i j hi hj hij a b
  refine ⟨repair P x p, repair_accepted P x p herr, ?_, ?_, ?_⟩
  · intro k hk
    exact Finset.piecewise_eq_of_mem _ _ _ hk
  · rw [repair, Finset.piecewise_eq_of_notMem _ _ _ hi, hpi]
  · rw [repair, Finset.piecewise_eq_of_notMem _ _ _ hj, hpj]

/-- Each live repair step embeds the surviving YES tables into a second disjoint subset of the
previous stage. At most `descriptionBitBound m` such steps can preserve a YES table. -/
theorem liveCollisionRepairs_le {m steps : ℕ} (stages : ℕ → Finset (BitString (2 ^ m)))
    (hstart : stages 0 ⊆ acceptingTables (mcspSquare m)) (hfinal : (stages steps).Nonempty)
    (hstep : ∀ j < steps, stages (j + 1) ⊆ stages j ∧
      ∃ move : BitString (2 ^ m) ↪ BitString (2 ^ m),
        (stages (j + 1)).map move ⊆ stages j ∧
          Disjoint (stages (j + 1)) ((stages (j + 1)).map move)) :
    steps ≤ descriptionBitBound m := by
  have hdbl (j : ℕ) (hj : j < steps) : 2 * (stages (j + 1)).card ≤ (stages j).card := by
    obtain ⟨hsub, move, hmove, hdisj⟩ := hstep j hj
    have hc := Finset.card_le_card (Finset.union_subset hsub hmove)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hc
    omega
  have chain (j : ℕ) (hj : j ≤ steps) : 2 ^ j * (stages j).card ≤ (stages 0).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (hdbl j (Nat.lt_of_succ_le hj))).trans
        (ih (Nat.le_of_succ_le hj))
  have hpos := Finset.card_pos.mpr hfinal
  have hbound := (Finset.card_le_card hstart).trans (card_accepting_mcspSquare_le m)
  have hpow : 2 ^ steps ≤ 2 ^ descriptionBitBound m := by
    have h := Nat.mul_le_mul_left (2 ^ steps) hpos
    simpa using h.trans ((chain steps le_rfl).trans hbound)
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hpow

/-- A linear summary of free bits whose zero fiber maps injectively to YES tables has
rank at least the number of free bits minus the description bound. -/
theorem freeDimension_le_summaryRank_add_descriptionBitBound {m d : ℕ}
    {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y]
    (summary : (Fin d → ZMod 2) →ₗ[ZMod 2] Y)
    (table : (Fin d → ZMod 2) ↪ BitString (2 ^ m))
    (hyes : ∀ a, summary a = 0 → mcspSquare m (table a) = true) :
    d ≤ Module.finrank (ZMod 2) summary.range + descriptionBitBound m := by
  classical
  let encode (a : summary.ker) : ↑(acceptingTables (mcspSquare m)) :=
    ⟨table a, mem_acceptingTables.mpr (hyes a (LinearMap.mem_ker.mp a.property))⟩
  have hEncode : Function.Injective encode := by
    intro x y heq
    apply Subtype.ext
    apply table.injective
    exact congrArg (fun t : ↑(acceptingTables (mcspSquare m)) => t.val) heq
  let : Fintype summary.ker := Fintype.ofFinite _
  have hn := Fintype.card_le_of_injective encode hEncode
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥summary.ker),
    ZMod.card] at hn
  have hk := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    (hn.trans (card_accepting_mcspSquare_le m))
  have hr := summary.finrank_range_add_finrank_ker
  have hd : Module.finrank (ZMod 2) (Fin d → ZMod 2) = d := by
    rw [Module.finrank_pi_fintype]
    simp
  omega

end Cslib.MCSP.AdaptiveWitnesses
