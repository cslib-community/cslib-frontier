/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.S2P
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.List
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Oblivious symmetric alternation (`O₂P`)

A problem `A` lies in **oblivious symmetric alternation** `O₂P` (`Cslib.Complexity.O2P`) when a
polynomial-time verifier `V (a, y ++ z)` admits, for every input length `n`, a single YES witness
`y` (`|y| = p(n)`) and a single NO witness `z` (`|z| = q(n)`) depending **only on `n`** that are
irrefutable across all instances `a` with `|enc a| = n` [ChakaravarthyRoy2006].

## Main definitions

* `Cslib.Complexity.IsO2PVerifier`: oblivious symmetric-alternation verifier specification.
* `Cslib.Complexity.O2P`: the complexity class `O₂P`.

## Main results

* `Cslib.Complexity.compl_mem_O2P_iff`: `O₂P` is closed under complement.
* `Cslib.Complexity.O2P_subset_S2P`: `O₂P ⊆ S₂P`.
* `Cslib.Complexity.O2P_subset_PPolyOn`: `O₂P ⊆ P/poly`.
* `Cslib.Complexity.P_subset_O2P`: `P ⊆ O₂P`.
* `Cslib.Complexity.PolyTimeReducible.mem_O2P`: `O₂P` is closed under polynomial-time many-one
  reductions.
* `Cslib.Complexity.exists_selfOblivious_of_mem_O2P`: a single input-oblivious witness string can
  serve simultaneously as the YES and NO witness (`O₂P = SO₂P`).

## References

* [V. T. Chakaravarthy and S. Roy, *Oblivious Symmetric Alternation*][ChakaravarthyRoy2006]
* [A. Russell and R. Sundaram, *Symmetric alternation captures BPP*][RussellSundaram1998]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {A : Set α}

/-- `V` is an **oblivious symmetric-alternation (`O₂P`) verifier** for `A` with witness lengths
`p` and `q`: for every input length `n`, there exist a single YES witness `y` (`|y| = p(n)`) and a
single NO witness `z` (`|z| = q(n)`), depending **only on `n`**, that are irrefutable across all
instances `a` with `|enc a| = n` [ChakaravarthyRoy2006]. -/
@[expose] def IsO2PVerifier (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ n : ℕ, ∃ (y z : List Bool), y.length = p.eval n ∧ z.length = q.eval n ∧
    ∀ a : α, (enc a).length = n →
      (a ∈ A → ∀ z' : List Bool, z'.length = q.eval n → V (a, y ++ z') = true) ∧
      (a ∉ A → ∀ y' : List Bool, y'.length = p.eval n → V (a, y' ++ z) = false)

/-- The oblivious symmetric alternation class `O₂P` with respect to the encoding `enc` of instances
[ChakaravarthyRoy2006]. -/
@[expose] def O2P (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧ IsO2PVerifier enc p q V A}

private theorem compl_mem_O2P (hA : A ∈ O2P enc) : Aᶜ ∈ O2P enc := by
  obtain ⟨p, q, V, hV, hO⟩ := hA
  let V' : α × List Bool → Bool := fun x =>
    !V (x.1, x.2.drop (q.eval (enc x.1).length) ++ x.2.take (q.eval (enc x.1).length))
  refine ⟨q, p, V', by polytime, fun n => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hO n
  refine ⟨z, y, hz, hy, fun a ha => ⟨fun hmem y' hy' => ?_, fun hnot z' hz' => ?_⟩⟩
  · dsimp only [V']
    rw [ha, ← hz, List.drop_left, List.take_left, (hspec a ha).2 hmem y' hy']
    rfl
  · rw [Set.mem_compl_iff, not_not] at hnot
    dsimp only [V']
    rw [ha, ← hz', List.drop_left, List.take_left, (hspec a ha).1 hnot z' hz']
    rfl

/-- `O₂P` is closed under complement. -/
theorem compl_mem_O2P_iff : Aᶜ ∈ O2P enc ↔ A ∈ O2P enc :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_O2P h, compl_mem_O2P⟩

/-- **`O₂P ⊆ S₂P`**: specializing the oblivious witnesses to `(enc a).length` yields an `S₂P`
verifier. -/
theorem O2P_subset_S2P : O2P enc ⊆ S2P enc := by
  rintro A ⟨p, q, V, hV, hO⟩
  refine ⟨p, q, V, hV, fun a => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hO (enc a).length
  exact ⟨fun ha => ⟨y, hy, (hspec a rfl).1 ha⟩, fun ha => ⟨z, hz, (hspec a rfl).2 ha⟩⟩

/-- **`O₂P ⊆ P/poly`** [ChakaravarthyRoy2006]: hardwiring the oblivious witness pair `y_n ++ z_n`
as polynomial advice decides `A` in `P/poly`. -/
theorem O2P_subset_PPolyOn : O2P enc ⊆ PPolyOn enc := by
  rintro A ⟨p, q, V, hV, hO⟩
  choose y z hy hz hspec using hO
  let α_adv : ℕ → List Bool := fun n => y n ++ z n
  have hα : PolynomiallyBounded (fun n => (α_adv n).length) := by
    have hlen : (fun n => (α_adv n).length) = fun n => p.eval n + q.eval n :=
      funext fun n => by simp only [α_adv, List.length_append, hy n, hz n]
    rw [hlen]
    fun_prop
  have hg : ComputableInPolyTime (fun x : List Bool × α => V (x.2, x.1))
      (encProd encBits enc) encBool := by polytime
  obtain ⟨M, hM, hgM⟩ := PPoly.exists_of_polyTime hg
  refine ⟨{x : List Bool | delimit (α_adv x.length) ++ x ∈ M},
    PPoly.of_advice hM α_adv hα (fun _ => Iff.rfl), fun a => ?_⟩
  have hgM' := hgM (α_adv (enc a).length, a)
  rw [encProd_apply, encBits_apply] at hgM'
  change a ∈ A ↔ delimit (α_adv (enc a).length) ++ enc a ∈ M
  rw [← hgM']
  refine ⟨fun ha => (hspec (enc a).length a rfl).1 ha _ (hz _), fun htrue => by_contra fun hna =>
    Bool.false_ne_true (((hspec (enc a).length a rfl).2 hna _ (hy _)).symm.trans htrue)⟩

/-- **`P ⊆ O₂P`**: a polynomial-time decider uses empty witnesses. -/
theorem P_subset_O2P : P enc ⊆ O2P enc := by
  rintro A ⟨f, hf, hA⟩
  refine ⟨0, 0, fun x => f x.1, by polytime, fun n => ?_⟩
  refine ⟨[], [], by simp, by simp, fun a _ => ⟨fun ha _ _ => (hA a).1 ha, fun ha _ _ => ?_⟩⟩
  exact Bool.eq_false_iff.2 fun ht => ha ((hA a).2 ht)

/-- Pack `m` variable-length bitstrings (each of length `≤ rowLen`, padded to `rowLen`) into a
flat bitstring of length `m * rowLen`, recovering row `i` via `BitString.listRow`. -/
private theorem pack_padded_rows {m rowLen : ℕ} (w : Fin m → List Bool)
    (hlen : ∀ i, (w i).length ≤ rowLen) :
    ∃ T : List Bool, T.length = m * rowLen ∧
      ∀ i : Fin m, (BitString.listRow rowLen i.val T).take (w i).length = w i := by
  let rows : Fin m → List Bool := fun i => w i ++ List.replicate (rowLen - (w i).length) false
  have hrows (i : Fin m) : (rows i).length = rowLen := by
    simp only [rows, List.length_append, List.length_replicate, Nat.add_sub_of_le (hlen i)]
  refine ⟨(List.ofFn rows).flatten, by
    simp only [List.length_flatten, List.map_ofFn, Function.comp_def, hrows, List.ofFn_const,
      List.sum_replicate, smul_eq_mul], fun i => ?_⟩
  rw [BitString.listRow_flatten_ofFn rows hrows i]
  exact List.take_left' rfl

/-- `O₂P` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_O2P {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hred : PolyTimeReducible encA encB A B) (hB : B ∈ O2P encB) :
    A ∈ O2P encA := by
  obtain ⟨f, hf, hiff⟩ := hred
  obtain ⟨p, q, V, hV, hO⟩ := hB
  obtain ⟨r, hr⟩ := hf.polyBounded_length.exists_polynomial
  let pRow : Polynomial ℕ := p.comp r
  let qRow : Polynomial ℕ := q.comp r
  let P : Polynomial ℕ := (r + 1) * pRow
  let Q : Polynomial ℕ := (r + 1) * qRow
  let V' : α × List Bool → Bool := fun x =>
    let n := (encA x.1).length
    let m := (encB (f x.1)).length
    V (f x.1,
      (BitString.listRow (pRow.eval n) m (x.2.take (P.eval n))).take (p.eval m) ++
      (BitString.listRow (qRow.eval n) m (x.2.drop (P.eval n))).take (q.eval m))
  have hV' : ComputableInPolyTime V' (encProd encA encBits) encBool := by
    have hrowY : ComputableInPolyTime (fun x : α × List Bool =>
        BitString.listRow (pRow.eval (encA x.1).length) (encB (f x.1)).length
          (x.2.take (P.eval (encA x.1).length))) (encProd encA encBits) encBits :=
      ComputableInPolyTime.bitsRowWithInput (by polytime) (by polytime) (by polytime)
    have hrowZ : ComputableInPolyTime (fun x : α × List Bool =>
        BitString.listRow (qRow.eval (encA x.1).length) (encB (f x.1)).length
          (x.2.drop (P.eval (encA x.1).length))) (encProd encA encBits) encBits :=
      ComputableInPolyTime.bitsRowWithInput (by polytime) (by polytime) (by polytime)
    polytime
  refine ⟨P, Q, V', hV', fun n => ?_⟩
  choose yB zB hyB hzB hspecB using hO
  have hle_p (i : ℕ) (hi : i ≤ r.eval n) : p.eval i ≤ pRow.eval n := by
    simpa only [pRow, Polynomial.eval_comp] using p.eval_mono hi
  have hle_q (i : ℕ) (hi : i ≤ r.eval n) : q.eval i ≤ qRow.eval n := by
    simpa only [qRow, Polynomial.eval_comp] using q.eval_mono hi
  obtain ⟨Y, hYlen, hYrow⟩ := pack_padded_rows (m := r.eval n + 1) (rowLen := pRow.eval n)
    (fun i => yB i.val) fun i => (hyB i.val).le.trans (hle_p i.val (Nat.lt_succ_iff.1 i.isLt))
  obtain ⟨Z, hZlen, hZrow⟩ := pack_padded_rows (m := r.eval n + 1) (rowLen := qRow.eval n)
    (fun i => zB i.val) fun i => (hzB i.val).le.trans (hle_q i.val (Nat.lt_succ_iff.1 i.isLt))
  have hP_eval : (r.eval n + 1) * pRow.eval n = P.eval n := by simp [P]
  have hQ_eval : (r.eval n + 1) * qRow.eval n = Q.eval n := by simp [Q]
  refine ⟨Y, Z, hYlen.trans hP_eval, hZlen.trans hQ_eval, fun a ha => ?_⟩
  have hm_le : (encB (f a)).length ≤ r.eval n := ha ▸ hr a
  have hm_lt : (encB (f a)).length < r.eval n + 1 := Nat.lt_succ_of_le hm_le
  refine ⟨fun hmem z' _ => ?_, fun hnot y' hy' => ?_⟩
  · dsimp only [V']
    rw [ha, ← hP_eval, ← hYlen, List.take_left, List.drop_left,
      ← hyB (encB (f a)).length, hYrow ⟨(encB (f a)).length, hm_lt⟩]
    exact (hspecB _ (f a) rfl).1 ((hiff a).1 hmem) _ (by
      rw [List.length_take, BitString.length_listRow, Nat.min_eq_left (hle_q _ hm_le)])
  · dsimp only [V']
    rw [ha, ← hy', List.take_left, List.drop_left,
      ← hzB (encB (f a)).length, hZrow ⟨(encB (f a)).length, hm_lt⟩]
    exact (hspecB _ (f a) rfl).2 (fun h => hnot ((hiff a).2 h)) _ (by
      rw [List.length_take, BitString.length_listRow, Nat.min_eq_left (hle_p _ hm_le)])

/-- **Self-oblivious equivalence (`O₂P = SO₂P`)**: every problem in `O₂P` admits an `O₂P` verifier
for which a single oblivious string `w_n` serves simultaneously as both the YES and NO witness. -/
theorem exists_selfOblivious_of_mem_O2P (hA : A ∈ O2P enc) :
    ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encProd enc encBits) encBool ∧
      ∀ n : ℕ, ∃ w : List Bool, w.length = p.eval n ∧
        ∀ a : α, (enc a).length = n →
          (a ∈ A → ∀ z' : List Bool, z'.length = p.eval n → V (a, w ++ z') = true) ∧
          (a ∉ A → ∀ y' : List Bool, y'.length = p.eval n → V (a, y' ++ w) = false) := by
  obtain ⟨p, q, V, hV, hO⟩ := hA
  let P : Polynomial ℕ := p + q
  let V' : α × List Bool → Bool := fun x =>
    let n := (enc x.1).length
    V (x.1, (x.2.take (P.eval n)).take (p.eval n) ++ (x.2.drop (P.eval n)).drop (p.eval n))
  refine ⟨P, V', by polytime, fun n => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hO n
  have hwlen : (y ++ z).length = P.eval n := by
    simp only [List.length_append, hy, hz, P, Polynomial.eval_add]
  refine ⟨y ++ z, hwlen, fun a ha => ⟨fun hmem z' hz' => ?_, fun hnot y' hy' => ?_⟩⟩
  · dsimp only [V']
    rw [ha, ← hwlen, List.take_left, List.drop_left, List.take_left' hy]
    refine (hspec a ha).1 hmem _ ?_
    rw [List.length_drop, hz']; simp only [P, Polynomial.eval_add]; omega
  · dsimp only [V']
    rw [ha, ← hy', List.take_left, List.drop_left, List.drop_left' hy]
    refine (hspec a ha).2 hnot _ ?_
    rw [List.length_take, hy', Nat.min_eq_left]; simp only [P, Polynomial.eval_add]; omega

end Cslib.Complexity
