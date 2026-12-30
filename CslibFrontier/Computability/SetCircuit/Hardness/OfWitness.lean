/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Basic
public import CslibFrontier.Computability.Reduction.Computable
public import CslibFrontier.Foundations.Computability.KleenePostJump
public import Mathlib.Computability.RE
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.Halting

/-!
# Truth-table hardness of membership from one witness circuit

Following the proof of Theorem 3.1 of [Anonymous][Anonymous2026SetCircuits], we turn a witness
circuit `B` and a computable map `h` with `c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x` (Lemma 3.5 of the
source, taken here as hypotheses) into a computable many-one reduction of every set truth-table
reducible to the halting problem to the membership problem `MCRestricted k ℓ`, where `k` and `ℓ`
bound the complex multiplications and additions of `B`.

The circuit for an input `a` copies `B`, then for each query `c_i` adds the gates of
`T_i = {0} * ((h c_i * ℕ) ∩ I(B))`, which is `{0}` when the answer is positive and `∅` otherwise,
and its complement. Every new multiplication has an input-gate predecessor, so it is not complex,
and no addition is added. The combiner `d (a, ·)` is compiled as the disjunction, over the
accepted bit vectors `v` of length `r a`, of the conjunctions of the literals given by `v`. The
output contains `0` exactly when `a ∈ A`.

As consequences, the halting problem and its complement many-one reduce to `MC` and to
`MCRestricted k ℓ`, so neither problem is computably enumerable or co-computably enumerable.

## Main definitions

* `Cslib.SetCircuit.OfWitness.build`: the circuit of the reduction, from the witness circuit, the
  list of numbers `h c_i` and the list of bit vectors with the combiner's verdicts.

## Main results

* `Cslib.SetCircuit.OfWitness.build_spec`: the circuit of the reduction is well formed, has the
  complex gates of the witness circuit, and its output contains `0` iff the combiner accepts.
* `Cslib.SetCircuit.exists_reduction_of_witness`,
  `Cslib.SetCircuit.exists_reduction_of_witness_spec`: Theorem 3.1's reduction, from Lemma 3.5's
  witness circuit as a hypothesis.
* `Cslib.SetCircuit.manyOneReducible_halting_MCRestricted_of_witness`,
  `Cslib.SetCircuit.manyOneReducible_not_halting_MCRestricted_of_witness`,
  `Cslib.SetCircuit.manyOneReducible_halting_MC_of_witness`,
  `Cslib.SetCircuit.manyOneReducible_not_halting_MC_of_witness`: the halting problem and its
  complement many-one reduce to the membership problems.
* `Cslib.SetCircuit.not_rePred_MCRestricted_of_witness`,
  `Cslib.SetCircuit.not_rePred_not_MCRestricted_of_witness`,
  `Cslib.SetCircuit.not_rePred_MC_of_witness`, `Cslib.SetCircuit.not_rePred_not_MC_of_witness`:
  the membership problems are neither c.e. nor co-c.e.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit

namespace OfWitness

/-! ### The construction -/

/-- The position of the literal of query `i` in the circuit of the reduction, whose first `n` gates
are the witness circuit: the gate `T_i` when `b`, its complement otherwise. -/
@[expose] def litIdx (n i : ℕ) (b : Bool) : ℕ := n + 7 + 5 * i + (bif b then 0 else 1)

/-- The gates `{0}`, `{1}`, `∅ = {0} ∩ {1}` and `ℕ = ∅ᶜ`, at positions `n` to `n + 3`. -/
@[expose] def setupGates (n : ℕ) : List Gate :=
  [.const 0, .const 1, .inter n (n + 1), .compl (n + 2)]

/-- Appends the gates of `T = {0} * ((x * ℕ) ∩ I(B))` and of its complement, where gate `n - 1` is
the output of the witness circuit `B`. -/
@[expose] def queryStep (n : ℕ) (gs : List Gate) (x : ℕ) : List Gate :=
  gs ++ [.const x, .mul gs.length (n + 3), .inter (gs.length + 1) (n - 1),
    .mul n (gs.length + 2), .compl (gs.length + 3)]

/-- One step of a conjunction: intersect the current gate `s.2.1` with the literal of query
`s.2.2` with sign `b`. -/
@[expose] def conjStep (n : ℕ) (s : List Gate × ℕ × ℕ) (b : Bool) : List Gate × ℕ × ℕ :=
  (s.1 ++ [.inter s.2.1 (litIdx n s.2.2 b)], s.1.length, s.2.2 + 1)

/-- The conjunction of the literals given by the bit vector `v`, starting from `ℕ`: the gates and
the position of the conjunction. -/
@[expose] def conj (n : ℕ) (gs : List Gate) (v : List Bool) : List Gate × ℕ × ℕ :=
  v.foldl (conjStep n) (gs, n + 3, 0)

/-- One step of the disjunction: if the combiner accepts `x.1`, add its conjunction to the
current disjunction `s.2`. -/
@[expose] def disjStep (n : ℕ) (s : List Gate × ℕ) (x : List Bool × Bool) : List Gate × ℕ :=
  bif x.2 then
    ((conj n s.1 x.1).1 ++ [.union s.2 (conj n s.1 x.1).2.1], (conj n s.1 x.1).1.length)
  else s

/-- The witness circuit followed by the setup gates and the gates of all queries `hs`. -/
@[expose] def queries (B : Circuit) (hs : List ℕ) : List Gate :=
  hs.foldl (queryStep B.gates.length) (B.gates ++ setupGates B.gates.length)

/-- The gates after compiling the disjunction over `items`, and the position of the
disjunction, which starts from `∅`. -/
@[expose] def disj (B : Circuit) (hs : List ℕ) (items : List (List Bool × Bool)) :
    List Gate × ℕ :=
  items.foldl (disjStep B.gates.length) (queries B hs, B.gates.length + 2)

/-- The circuit of the reduction: the witness circuit `B`, the queries with numbers `hs`, and the
disjunction over the bit vectors `v` with `(v, true) ∈ items`; the output gate copies the
disjunction. -/
@[expose] def build (B : Circuit) (hs : List ℕ) (items : List (List Bool × Bool)) : Circuit :=
  ⟨(disj B hs items).1 ++ [.union (disj B hs items).2 (disj B hs items).2]⟩

/-- All bit vectors of length `m`. -/
@[expose] def allVecs : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allVecs m).flatMap fun v => [v ++ [false], v ++ [true]]

/-! ### Shape of the new gates -/

/-- A gate at position `k` of `gs` that refers only to earlier gates, is not an addition, and is a
multiplication only with an input-gate first predecessor. -/
private def Good (gs : List Gate) (k : ℕ) : Gate → Prop
  | .const _ => True
  | .union i j | .inter i j => i < k ∧ j < k
  | .compl i => i < k
  | .add _ _ => False
  | .mul i j => i < k ∧ j < k ∧ ∃ c, gs[i]? = some (.const c)

/-- `gs'` extends `gs` by good gates. -/
private def Ext (gs gs' : List Gate) : Prop :=
  gs <+: gs' ∧ ∀ k (hk : k < gs'.length), gs.length ≤ k → Good gs' k gs'[k]

private theorem Good.mono {gs gs' : List Gate} {k : ℕ} {g : Gate} (h : Good gs k g)
    (hk : k ≤ gs.length) (hp : gs <+: gs') : Good gs' k g := by
  obtain ⟨t, rfl⟩ := hp
  cases g with
  | mul i j =>
    obtain ⟨hi, hj, c, hc⟩ := h
    exact ⟨hi, hj, c, by rw [List.getElem?_append_left (by omega)]; exact hc⟩
  | _ => exact h

private theorem Ext.refl (gs : List Gate) : Ext gs gs :=
  ⟨List.prefix_refl _, fun _ hk h => absurd hk (by omega)⟩

private theorem Ext.trans {a b c : List Gate} (hab : Ext a b) (hbc : Ext b c) : Ext a c := by
  refine ⟨hab.1.trans hbc.1, fun k hk hak => ?_⟩
  by_cases hkb : k < b.length
  · obtain ⟨t, ht⟩ := hbc.1
    have hc : c[k] = b[k] := by subst ht; exact List.getElem_append_left hkb
    rw [hc]
    exact (hab.2 k hkb hak).mono (by omega) hbc.1
  · exact hbc.2 k hk (by omega)

private theorem Ext.concat {gs : List Gate} {g : Gate} (h : Good gs gs.length g) :
    Ext gs (gs ++ [g]) := by
  refine ⟨List.prefix_append _ _, fun k hk hgk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  obtain rfl : k = gs.length := by omega
  simpa using h.mono le_rfl (List.prefix_append gs [g])

/-- Extending a well-formed circuit by good gates keeps it well formed and adds no complex
gates. -/
private theorem Ext.wellFormed_complexCount {B C : Circuit}
    (hB : B.WellFormed) (h : Ext B.gates C.gates) :
    C.WellFormed ∧ C.complexMulCount = B.complexMulCount ∧
      C.complexAddCount = B.complexAddCount := by
  obtain ⟨⟨rest, hC⟩, hgood⟩ := h
  have hInput : ∀ i, i < B.gates.length → C.IsInputAt i = B.IsInputAt i := fun i hi => by
    simp only [Circuit.IsInputAt, ← hC, List.getElem?_append_left hi]
  have hpreB : ∀ k (hk : k < B.gates.length), C.gates[k]'(by rw [← hC, List.length_append]; omega) =
      B.gates[k] := fun k hk => by simp only [← hC]; exact List.getElem_append_left hk
  -- gates of `B` keep their complexity
  have hBpart : ∀ (p : Circuit → Gate → Bool), (∀ g ∈ B.gates, p C g = p B g) →
      B.gates.countP (p C) = B.gates.countP (p B) := fun p hp =>
    List.countP_congr fun g hg => by rw [hp g hg]
  have hmem : ∀ g ∈ B.gates, ∀ i ∈ g.preds, i < B.gates.length := fun g hg i hi => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    exact (hB.2 k hk i hi).trans hk
  -- new gates are not complex
  have hrest : ∀ g ∈ rest, C.isComplexMul g = false ∧ C.isComplexAdd g = false := by
    intro g hg
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hg
    have hk : B.gates.length + m < C.gates.length := by
      rw [← hC, List.length_append]; omega
    have hg' := hgood _ hk (by omega)
    have hCk : C.gates[B.gates.length + m] = rest[m] := by
      simp only [← hC]; rw [List.getElem_append_right (by omega)]; simp
    rw [hCk] at hg'
    revert hg'
    cases rest[m] with
    | add i j => intro hg'; exact hg'.elim
    | mul i j =>
      rintro ⟨_, _, c, hc⟩
      simp [Circuit.isComplexMul, Circuit.isComplexAdd, Circuit.IsInputAt, hc]
    | _ => intro _; simp [Circuit.isComplexMul, Circuit.isComplexAdd]
  refine ⟨⟨by rw [← hC]; simp [hB.1], fun k hk i hi => ?_⟩, ?_, ?_⟩
  · by_cases hkB : k < B.gates.length
    · rw [hpreB k hkB] at hi; exact hB.2 k hkB i hi
    · have hg := hgood k hk (by omega)
      revert hi hg
      cases C.gates[k] with
      | const _ => simp [Gate.preds]
      | union a b | inter a b =>
        intro hi hg
        simp only [Gate.preds, List.mem_cons, List.not_mem_nil, or_false] at hi
        have := hg.1; have := hg.2; omega
      | compl a =>
        intro hi ha; have : a < k := ha
        simp only [Gate.preds, List.mem_singleton] at hi; omega
      | add a b => intro _ hg; exact hg.elim
      | mul a b =>
        intro hi hg
        simp only [Gate.preds, List.mem_cons, List.not_mem_nil, or_false] at hi
        have := hg.1; have := hg.2.1; omega
  · simp only [Circuit.complexMulCount, ← hC, List.countP_append]
    rw [hBpart Circuit.isComplexMul fun g hg => ?_,
      (List.countP_eq_zero (l := rest)).2 fun g hg => by
        simp [(hrest g hg).1]]
    · simp
    · cases g with
      | mul i j =>
        have := hmem _ hg
        simp only [Gate.preds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at this
        simp [Circuit.isComplexMul, hInput i this.1, hInput j this.2]
      | _ => rfl
  · simp only [Circuit.complexAddCount, ← hC, List.countP_append]
    rw [hBpart Circuit.isComplexAdd fun g hg => ?_,
      (List.countP_eq_zero (l := rest)).2 fun g hg => by
        simp [(hrest g hg).2]]
    · simp
    · cases g with
      | add i j =>
        have := hmem _ hg
        simp only [Gate.preds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at this
        simp [Circuit.isComplexAdd, hInput i this.1, hInput j this.2]
      | _ => rfl

/-! ### Values of the new gates -/

open scoped Pointwise

/-- The value of gate `k` of the circuit with gates `gs`. -/
private def val (gs : List Gate) (k : ℕ) : Set ℕ := (Circuit.mk gs).values.getD k ∅

private theorem eval_union (gs : List Gate) (i j : ℕ) :
    (Gate.union i j).eval (Circuit.mk gs).values = val gs i ∪ val gs j := rfl

private theorem eval_inter (gs : List Gate) (i j : ℕ) :
    (Gate.inter i j).eval (Circuit.mk gs).values = val gs i ∩ val gs j := rfl

private theorem eval_compl (gs : List Gate) (i : ℕ) :
    (Gate.compl i).eval (Circuit.mk gs).values = (val gs i)ᶜ := rfl

private theorem eval_mul (gs : List Gate) (i j : ℕ) :
    (Gate.mul i j).eval (Circuit.mk gs).values = val gs i * val gs j := rfl

private theorem eval_const (gs : List Gate) (x : ℕ) :
    (Gate.const x).eval (Circuit.mk gs).values = {x} := rfl

private theorem val_concat_lt {gs : List Gate} {g : Gate} {k : ℕ} (hk : k < gs.length) :
    val (gs ++ [g]) (k) = val (gs) (k) :=
  Circuit.getD_values_append gs [g] hk

private theorem val_concat_eq {gs : List Gate} {g : Gate} {k : ℕ} (hk : k = gs.length) :
    val (gs ++ [g]) (k) = g.eval (Circuit.mk gs).values := by
  subst hk; ext m; exact Circuit.mem_values_snoc gs g m

private theorem val_of_prefix {gs gs' : List Gate} (h : gs <+: gs') {k : ℕ} (hk : k < gs.length) :
    val (gs') (k) = val (gs) (k) := by
  obtain ⟨t, rfl⟩ := h; exact Circuit.getD_values_append gs t hk

private theorem val_append_lt {gs : List Gate} (l : List Gate) {k : ℕ} (hk : k < gs.length) :
    val (gs ++ l) k = val gs k :=
  Circuit.getD_values_append gs l hk

private theorem val_append_add {gs l : List Gate} {m : ℕ} (hm : m < l.length) :
    val (gs ++ l) (gs.length + m) = l[m].eval (Circuit.mk (gs ++ l.take m)).values := by
  have hl : gs ++ l = gs ++ l.take m ++ [l[m]] ++ l.drop (m + 1) := by
    simp only [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ,
      List.take_append_drop]
  have hlen : (l.take m).length = m := by rw [List.length_take]; omega
  rw [hl, val_append_lt _ (by simp only [List.length_append, List.length_singleton]; omega),
    val_concat_eq (by simp only [List.length_append]; omega)]

private theorem val_append_length {gs l : List Gate} (hl : 0 < l.length) :
    val (gs ++ l) gs.length = l[0].eval (Circuit.mk gs).values := by
  simpa using val_append_add (gs := gs) hl

private theorem eval_eq_val {B : Circuit} (hB : B.gates ≠ []) :
    B.eval = val B.gates (B.gates.length - 1) := by
  obtain ⟨gs⟩ := B
  simp [Circuit.eval, List.getLast?_eq_getElem?, val, List.getD_eq_getElem?_getD]

private theorem setup_spec {B : Circuit} (hB : B.gates ≠ []) :
    Ext B.gates (B.gates ++ setupGates B.gates.length) ∧
    val (B.gates ++ setupGates B.gates.length) (B.gates.length - 1) = B.eval ∧
    val (B.gates ++ setupGates B.gates.length) B.gates.length = {0} ∧
    val (B.gates ++ setupGates B.gates.length) (B.gates.length + 2) = ∅ ∧
    val (B.gates ++ setupGates B.gates.length) (B.gates.length + 3) = Set.univ := by
  have hn : 0 < B.gates.length := List.length_pos_iff.2 hB
  refine ⟨?_, by rw [val_append_lt _ (by omega), eval_eq_val hB], ?_⟩
  · have hs : B.gates ++ setupGates B.gates.length = B.gates ++ [.const 0] ++ [.const 1] ++
        [.inter B.gates.length (B.gates.length + 1)] ++ [.compl (B.gates.length + 2)] := by
      simp [setupGates]
    rw [hs]
    refine (Ext.concat ?_).trans <| (Ext.concat ?_).trans <| (Ext.concat ?_).trans (Ext.concat ?_)
    · trivial
    · trivial
    · simp only [Good, List.length_append, List.length_singleton]; omega
    · simp only [Good, List.length_append, List.length_singleton]; omega
  · simp (disch := simp [setupGates]) only [val_append_add, val_append_length, setupGates,
      List.getElem_cons_zero, List.getElem_cons_succ, List.take_succ_cons, List.take_zero,
      eval_inter, eval_compl, eval_const]
    simp

private theorem zero_mem_query_iff (x : ℕ) (E : Set ℕ) :
    (0 : ℕ) ∈ ({0} : Set ℕ) * ({x} * Set.univ ∩ E) ↔ ∃ y ∈ E, x ∣ y := by
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_univ, true_and,
    exists_eq_left, zero_mul, and_true]
  constructor
  · rintro ⟨y, ⟨m, rfl⟩, hy⟩; exact ⟨_, hy, dvd_mul_right x m⟩
  · rintro ⟨y, hy, m, rfl⟩; exact ⟨_, ⟨m, rfl⟩, hy⟩

private theorem queries_spec {B : Circuit} (hB : B.gates ≠ []) (hs : List ℕ) :
    Ext (B.gates ++ setupGates B.gates.length) (queries B hs) ∧
    (queries B hs).length = B.gates.length + 4 + 5 * hs.length ∧
    ∀ i < hs.length, ∀ b, (0 ∈ val (queries B hs) (litIdx B.gates.length i b) ↔
      (b = true ↔ ∃ y ∈ B.eval, hs.getD i 0 ∣ y)) := by
  have hn : 0 < B.gates.length := List.length_pos_iff.2 hB
  obtain ⟨-, hout, h0, -, hU⟩ := setup_spec hB
  set n := B.gates.length
  induction hs using List.reverseRecOn with
  | nil => exact ⟨Ext.refl _, by simp [queries, setupGates, n], by simp⟩
  | append_singleton hs x ih =>
    obtain ⟨hext, hlen, hlit⟩ := ih
    have hq : queries B (hs ++ [x]) = queryStep n (queries B hs) x := by
      simp [queries, List.foldl_append, n]
    set gs := queries B hs
    have hlen0 : (B.gates ++ setupGates n).length = n + 4 := by simp [setupGates, n]
    have hgs0 : gs[n]? = some (.const 0) := by
      obtain ⟨t, ht⟩ := hext.1
      rw [← ht, List.getElem?_append_left (by omega)]
      simp [setupGates, n]
    have hv : ∀ k < n + 4, ∀ l, val (gs ++ l) k = val (B.gates ++ setupGates n) k :=
      fun k hk l => by rw [val_append_lt _ (by omega), val_of_prefix hext.1 (by omega)]
    rw [hq]
    refine ⟨hext.trans ?_, by
      simp only [queryStep, List.length_append, List.length_cons, List.length_nil]; omega,
      fun i hi b => ?_⟩
    · have hst : queryStep n gs x = gs ++ [.const x] ++ [.mul gs.length (n + 3)] ++
          [.inter (gs.length + 1) (n - 1)] ++ [.mul n (gs.length + 2)] ++
          [.compl (gs.length + 3)] := by simp [queryStep]
      rw [hst]
      refine (Ext.concat ?_).trans <| (Ext.concat ?_).trans <| (Ext.concat ?_).trans <|
        (Ext.concat ?_).trans (Ext.concat ?_)
      · trivial
      · simp only [Good, List.length_append, List.length_singleton]
        exact ⟨by omega, by omega, x, by simp⟩
      · simp only [Good, List.length_append, List.length_singleton]; omega
      · simp only [Good, List.length_append, List.length_singleton]
        refine ⟨by omega, by omega, 0, ?_⟩
        rw [List.getElem?_append_left
            (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem?_append_left
            (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem?_append_left (by omega)]
        exact hgs0
      · simp only [Good, List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < hs.length
      · have hlt : litIdx n i b < gs.length := by
          rw [hlen]; unfold litIdx
          cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
        rw [show queryStep n gs x = gs ++ _ from rfl, val_append_lt _ hlt, hlit i hi' b,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hi']
      · obtain rfl : i = hs.length := by omega
        have hgD : (hs ++ [x]).getD hs.length 0 = x := by simp
        rw [hgD, show queryStep n gs x = gs ++ _ from rfl]
        have hk : litIdx n hs.length b = gs.length + (bif b then 3 else 4) := by
          rw [hlen]; cases b <;> simp only [litIdx, Bool.cond_true, Bool.cond_false] <;> omega
        rw [hk]
        cases b <;>
        simp (disch := first | simp | omega) only [val_append_add, val_append_length,
          List.getElem_cons_zero, List.getElem_cons_succ, List.take_succ_cons, List.take_zero,
          eval_inter, eval_compl, eval_mul, eval_const, Bool.cond_true,
          Bool.cond_false, hv, h0, hU, hout] <;>
        simp only [Set.mem_compl_iff, zero_mem_query_iff] <;> simp

private theorem conj_spec {n r : ℕ} {P : List Gate} {A : ℕ → Prop}
    (hlit : ∀ j < r, ∀ b, litIdx n j b < P.length ∧
      (0 ∈ val (P) (litIdx n j b) ↔ (b = true ↔ A j)))
    (v : List Bool) : ∀ gs c i, P <+: gs → c < gs.length → i + v.length ≤ r →
    Ext gs (v.foldl (conjStep n) (gs, c, i)).1 ∧
    (v.foldl (conjStep n) (gs, c, i)).2.1 < (v.foldl (conjStep n) (gs, c, i)).1.length ∧
    (0 ∈ val ((v.foldl (conjStep n) (gs, c, i)).1) ((v.foldl (conjStep n) (gs, c, i)).2.1) ↔
      0 ∈ val (gs) (c) ∧ ∀ j < v.length, (v.getD j false = true ↔ A (i + j))) := by
  induction v with
  | nil => intro gs c i _ hc _; exact ⟨Ext.refl _, hc, by simp⟩
  | cons b v ih =>
    intro gs c i hP hc hi
    simp only [List.length_cons] at hi
    have hl := hlit i (by omega) b
    have hPl := hP.length_le
    obtain ⟨h1, h2, h3⟩ := ih (gs ++ [.inter c (litIdx n i b)]) gs.length (i + 1)
      (hP.trans (List.prefix_append _ _)) (by simp) (by omega)
    simp only [List.foldl_cons, conjStep]
    refine ⟨(Ext.concat (g := .inter c (litIdx n i b)) ⟨hc, by omega⟩).trans h1, h2, ?_⟩
    rw [h3, val_concat_eq rfl]
    simp only [eval_inter, Set.mem_inter_iff]
    rw [val_of_prefix hP hl.1, hl.2]
    constructor
    · rintro ⟨⟨h0, hb⟩, hv⟩
      refine ⟨h0, fun j hj => ?_⟩
      cases j with
      | zero => simpa using hb
      | succ j =>
        rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]
        exact hv j (by simp only [List.length_cons] at hj; omega)
    · rintro ⟨h0, hv⟩
      refine ⟨⟨h0, by simpa using hv 0 (by simp)⟩, fun j hj => ?_⟩
      have := hv (j + 1) (by simp only [List.length_cons]; omega)
      rwa [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega] at this

private theorem disj_spec {n r : ℕ} {P : List Gate} {A : ℕ → Prop}
    (hlit : ∀ j < r, ∀ b, litIdx n j b < P.length ∧
      (0 ∈ val (P) (litIdx n j b) ↔ (b = true ↔ A j)))
    (hU : n + 3 < P.length ∧ 0 ∈ val (P) (n + 3))
    (items : List (List Bool × Bool)) : ∀ gs o, P <+: gs → o < gs.length →
    (∀ x ∈ items, x.1.length = r) →
    Ext gs (items.foldl (disjStep n) (gs, o)).1 ∧
    (items.foldl (disjStep n) (gs, o)).2 < (items.foldl (disjStep n) (gs, o)).1.length ∧
    (0 ∈ val ((items.foldl (disjStep n) (gs, o)).1) ((items.foldl (disjStep n) (gs, o)).2) ↔
      0 ∈ val (gs) (o) ∨
        ∃ x ∈ items, x.2 = true ∧ ∀ j < r, (x.1.getD j false = true ↔ A j)) := by
  induction items with
  | nil => intro gs o _ ho _; exact ⟨Ext.refl _, ho, by simp⟩
  | cons x items ih =>
    intro gs o hP ho hlen
    have hlen' : ∀ y ∈ items, y.1.length = r := fun y hy => hlen y (by simp [hy])
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    cases hx : x.2
    · simp only [disjStep, hx, Bool.cond_false]
      obtain ⟨h1, h2, h3⟩ := ih gs o hP ho hlen'
      exact ⟨h1, h2, by rw [h3]; simp⟩
    · simp only [disjStep, hx, Bool.cond_true]
      have hPl := hP.length_le
      obtain ⟨c1, c2, c3⟩ := conj_spec hlit x.1 gs (n + 3) 0 hP (by omega)
        (by simp [hlen x (by simp)])
      have hc : conj n gs x.1 = x.1.foldl (conjStep n) (gs, n + 3, 0) := rfl
      rw [hc]
      set t := x.1.foldl (conjStep n) (gs, n + 3, 0)
      have ht := c1.1.length_le
      obtain ⟨h1, h2, h3⟩ := ih (t.1 ++ [.union o t.2.1]) t.1.length
        (hP.trans (c1.1.trans (List.prefix_append _ _))) (by simp) hlen'
      refine ⟨c1.trans ((Ext.concat (g := .union o t.2.1) ⟨by omega, c2⟩).trans h1), h2, ?_⟩
      rw [h3, val_concat_eq rfl]
      simp only [eval_union, Set.mem_union]
      rw [val_of_prefix c1.1 ho, c3, val_of_prefix hP hU.1, hlen x (by simp)]
      simp only [hU.2, true_and, zero_add, or_assoc]

/-- The circuit of the reduction is well formed, has the complex gates of `B` and no others, and
its output contains `0` exactly when some accepted bit vector agrees with the answers
`∃ y ∈ I(B), x ∣ y` for the numbers `x` in `hs`. -/
theorem build_spec {B : Circuit} (hB : B.WellFormed) (hs : List ℕ)
    (items : List (List Bool × Bool)) (hlen : ∀ x ∈ items, x.1.length = hs.length) :
    (build B hs items).WellFormed ∧
    (build B hs items).complexMulCount = B.complexMulCount ∧
    (build B hs items).complexAddCount = B.complexAddCount ∧
    (0 ∈ (build B hs items).eval ↔ ∃ x ∈ items, x.2 = true ∧
      ∀ j < hs.length, (x.1.getD j false = true ↔ ∃ y ∈ B.eval, hs.getD j 0 ∣ y)) := by
  have hn : 0 < B.gates.length := List.length_pos_iff.2 hB.1
  obtain ⟨hsetup, -, -, hE, hU⟩ := setup_spec hB.1
  obtain ⟨hext, hlenQ, hlitQ⟩ := queries_spec hB.1 hs
  have hpre := hext.1
  have hP0len : (B.gates ++ setupGates B.gates.length).length = B.gates.length + 4 := by
    simp [setupGates]
  have hlit : ∀ j < hs.length, ∀ b, litIdx B.gates.length j b < (queries B hs).length ∧
      (0 ∈ val (queries B hs) (litIdx B.gates.length j b) ↔
        (b = true ↔ ∃ y ∈ B.eval, hs.getD j 0 ∣ y)) :=
    fun j hj b => ⟨by
      rw [hlenQ]; unfold litIdx; cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega,
      hlitQ j hj b⟩
  have hUP : B.gates.length + 3 < (queries B hs).length ∧
      0 ∈ val (queries B hs) (B.gates.length + 3) :=
    ⟨by omega, by rw [val_of_prefix hpre (by omega), hU]; trivial⟩
  obtain ⟨d1, d2, d3⟩ := disj_spec hlit hUP items (queries B hs) (B.gates.length + 2)
    (List.prefix_refl _) (by omega) hlen
  have hEP : val (queries B hs) (B.gates.length + 2) = ∅ := by
    rw [val_of_prefix hpre (by omega), hE]
  have hext' : Ext B.gates (build B hs items).gates :=
    hsetup.trans (hext.trans (d1.trans (Ext.concat ⟨d2, d2⟩)))
  obtain ⟨hwf, hmul, hadd⟩ := hext'.wellFormed_complexCount hB
  refine ⟨hwf, hmul, hadd, ?_⟩
  rw [build, Circuit.eval_snoc, eval_union, Set.mem_union, or_self]
  change 0 ∈ val (items.foldl (disjStep B.gates.length) (queries B hs, B.gates.length + 2)).1
    (items.foldl (disjStep B.gates.length) (queries B hs, B.gates.length + 2)).2 ↔ _
  rw [d3, hEP]
  simp

theorem mem_allVecs {m : ℕ} {v : List Bool} : v ∈ allVecs m ↔ v.length = m := by
  induction m generalizing v with
  | zero => simp [allVecs]
  | succ m ih =>
    simp only [allVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro ⟨a, ha, rfl | rfl⟩ <;> simp [ha]
    · intro hv
      rcases List.eq_nil_or_concat v with rfl | ⟨a, b, rfl⟩
      · simp at hv
      · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
          Nat.add_right_cancel_iff] at hv
        cases b
        · exact ⟨a, hv, .inl (List.concat_eq_append ..)⟩
        · exact ⟨a, hv, .inr (List.concat_eq_append ..)⟩

/-! ### Computability of the construction -/

theorem primrec_const : Primrec Gate.const :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp Primrec.sumInl).of_eq fun _ => rfl

theorem primrec_union : Primrec₂ Gate.union :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp
    (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id))).of_eq fun ⟨_, _⟩ => rfl

theorem primrec_inter : Primrec₂ Gate.inter :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id)))).of_eq
    fun ⟨_, _⟩ => rfl

theorem primrec_compl : Primrec Gate.compl :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)))).of_eq fun _ => rfl

theorem primrec_mul : Primrec₂ Gate.mul :=
  ((Primrec.of_equiv_symm (e := Gate.equivSum)).comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.sumInr.comp Primrec.id)))))).of_eq fun ⟨_, _⟩ => rfl

theorem primrec_circuit_mk : Primrec Circuit.mk :=
  (Primrec.of_equiv_symm (e := Circuit.equivList)).of_eq fun _ => rfl

theorem primrec_instance_mk : Primrec₂ Instance.mk :=
  (Primrec.of_equiv_symm (e := Instance.equivProd)).of_eq fun ⟨_, _⟩ => rfl

private theorem primrec_addc {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) (c : ℕ) :
    Primrec fun a => f a + c :=
  Primrec.nat_add.comp hf (Primrec.const c)

theorem primrec_litIdx : Primrec fun t : ℕ × ℕ × Bool => litIdx t.1 t.2.1 t.2.2 :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_addc Primrec.fst 7)
    (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.fst.comp Primrec.snd)))
    (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 0) (Primrec.const 1))).of_eq
    fun _ => rfl

theorem primrec_setupGates : Primrec setupGates :=
  (Primrec.list_cons.comp (Primrec.const (Gate.const 0)) <|
    Primrec.list_cons.comp (Primrec.const (Gate.const 1)) <|
    Primrec.list_cons.comp (primrec_inter.comp Primrec.id (primrec_addc Primrec.id 1)) <|
    Primrec.list_cons.comp (primrec_compl.comp (primrec_addc Primrec.id 2)) <|
    Primrec.const []).of_eq fun _ => rfl

theorem primrec_queryStep : Primrec fun t : ℕ × List Gate × ℕ => queryStep t.1 t.2.1 t.2.2 := by
  have hN : Primrec fun t : ℕ × List Gate × ℕ => t.1 := Primrec.fst
  have hL : Primrec fun t : ℕ × List Gate × ℕ => t.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) <|
    Primrec.list_cons.comp (primrec_const.comp (Primrec.snd.comp Primrec.snd)) <|
    Primrec.list_cons.comp (primrec_mul.comp hL (primrec_addc hN 3)) <|
    Primrec.list_cons.comp (primrec_inter.comp (primrec_addc hL 1)
      (Primrec.nat_sub.comp hN (Primrec.const 1))) <|
    Primrec.list_cons.comp (primrec_mul.comp hN (primrec_addc hL 2)) <|
    Primrec.list_cons.comp (primrec_compl.comp (primrec_addc hL 3)) <|
    Primrec.const []).of_eq fun _ => rfl

theorem primrec_conjStep :
    Primrec fun t : ℕ × (List Gate × ℕ × ℕ) × Bool => conjStep t.1 t.2.1 t.2.2 := by
  have hS : Primrec fun t : ℕ × (List Gate × ℕ × ℕ) × Bool => t.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hG := Primrec.fst.comp hS
  have hI := Primrec.snd.comp (Primrec.snd.comp hS)
  exact (Primrec.pair (Primrec.list_concat.comp hG (primrec_inter.comp
      (Primrec.fst.comp (Primrec.snd.comp hS)) (primrec_litIdx.comp (Primrec.pair Primrec.fst
        (Primrec.pair hI (Primrec.snd.comp Primrec.snd))))))
    (Primrec.pair (Primrec.list_length.comp hG) (primrec_addc hI 1))).of_eq fun _ => rfl

theorem primrec_conj : Primrec fun t : ℕ × List Gate × List Bool => conj t.1 t.2.1 t.2.2 :=
  (Primrec.list_foldl (Primrec.snd.comp Primrec.snd)
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (primrec_addc Primrec.fst 3) (Primrec.const 0)))
    (primrec_conjStep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
    fun _ => rfl

theorem primrec_disjStep :
    Primrec fun t : ℕ × (List Gate × ℕ) × (List Bool × Bool) => disjStep t.1 t.2.1 t.2.2 := by
  have hS : Primrec fun t : ℕ × (List Gate × ℕ) × (List Bool × Bool) => t.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hX : Primrec fun t : ℕ × (List Gate × ℕ) × (List Bool × Bool) => t.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hC := primrec_conj.comp (Primrec.pair Primrec.fst
    (Primrec.pair (Primrec.fst.comp hS) (Primrec.fst.comp hX)))
  exact (Primrec.cond (Primrec.snd.comp hX)
    (Primrec.pair (Primrec.list_concat.comp (Primrec.fst.comp hC)
      (primrec_union.comp (Primrec.snd.comp hS) (Primrec.fst.comp (Primrec.snd.comp hC))))
      (Primrec.list_length.comp (Primrec.fst.comp hC))) hS).of_eq fun _ => rfl

theorem primrec_build (B : Circuit) :
    Primrec fun p : List ℕ × List (List Bool × Bool) => build B p.1 p.2 := by
  have hQ : Primrec fun hs : List ℕ => queries B hs :=
    (Primrec.list_foldl Primrec.id (Primrec.const (B.gates ++ setupGates B.gates.length))
      (primrec_queryStep.comp (Primrec.pair (Primrec.const B.gates.length)
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
      fun _ => rfl
  have hD : Primrec fun p : List ℕ × List (List Bool × Bool) => disj B p.1 p.2 :=
    (Primrec.list_foldl Primrec.snd
      (Primrec.pair (hQ.comp Primrec.fst) (Primrec.const (B.gates.length + 2)))
      (primrec_disjStep.comp (Primrec.pair (Primrec.const B.gates.length)
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
      fun _ => rfl
  exact (primrec_circuit_mk.comp (Primrec.list_concat.comp (Primrec.fst.comp hD)
    (primrec_union.comp (Primrec.snd.comp hD) (Primrec.snd.comp hD)))).of_eq fun _ => rfl

theorem primrec_allVecs : Primrec allVecs := by
  have hstep : Primrec₂ fun (_ : ℕ) (L : List (List Bool)) =>
      L.flatMap fun v => [v ++ [false], v ++ [true]] :=
    Primrec.list_flatMap Primrec.snd
      (Primrec.list_cons.comp (Primrec.list_concat.comp Primrec.snd (Primrec.const false))
        (Primrec.list_cons.comp (Primrec.list_concat.comp Primrec.snd (Primrec.const true))
          (Primrec.const []))).to₂
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq fun m => ?_
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun L => L.flatMap fun v => [v ++ [false], v ++ [true]]) ih

/-- Mapping a computable function over a computable list is computable. -/
theorem computable_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    [Inhabited β] {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have key : ∀ (l : List β) (G : β → σ) (k : ℕ), k ≤ l.length →
      Nat.rec (motive := fun _ => List σ) [] (fun m L => L ++ [G (l.getD m default)]) k =
        (l.take k).map G := by
    intro l G k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      change Nat.rec (motive := fun _ => List σ) [] (fun m L => L ++ [G (l.getD m default)]) k ++
        [G (l.getD k default)] = _
      rw [ih (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < l.length by omega),
        Option.getD_some]
  refine (Computable.nat_rec (f := fun a => (f a).length) (g := fun _ => ([] : List σ))
    (h := fun a p => p.2 ++ [g a ((f a).getD p.1 default)])
    (Computable.list_length.comp hf) (Computable.const [])
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst ((Primrec.list_getD default).to_comp.comp (hf.comp Computable.fst)
        (Computable.fst.comp Computable.snd)))).to₂).of_eq fun a => ?_
  exact (key _ _ _ le_rfl).trans (by rw [List.take_length])

end OfWitness

open Nat.RecursiveIn.KleenePost (halting)
open Cslib.Complexity (TTReducible)

/-- **Theorem 3.1's reduction, with all properties of the circuits**, from Lemma 3.5's witness
circuit `B` as a hypothesis: every set truth-table reducible to the halting problem many-one
reduces to membership of `0`, by well-formed circuits with exactly the complex gates of `B`. -/
theorem exists_reduction_of_witness_spec (B : Circuit) (hB : B.WellFormed) (h : ℕ → ℕ)
    (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x)
    {α : Type*} [Primcodable α] {A : Set α} (hA : TTReducible A halting) :
    ∃ f : α → Circuit, Computable f ∧ ∀ a, (f a).WellFormed ∧
      (f a).complexMulCount = B.complexMulCount ∧ (f a).complexAddCount = B.complexAddCount ∧
      (a ∈ A ↔ 0 ∈ (f a).eval) := by
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hAd⟩ := hA
  let hs : α → List ℕ := fun a => (List.range (r a)).map fun i => h (q (a, i))
  let items : α → List (List Bool × Bool) := fun a =>
    (OfWitness.allVecs (r a)).map fun v => (v, d (a, v))
  have hhs : Computable hs :=
    OfWitness.computable_list_map (Primrec.list_range.to_comp.comp hr) (hh.comp hq)
  have hitems : Computable items :=
    OfWitness.computable_list_map (OfWitness.primrec_allVecs.to_comp.comp hr)
      (Computable.snd.pair hd)
  refine ⟨fun a => OfWitness.build B (hs a) (items a),
    (OfWitness.primrec_build B).to_comp.comp (hhs.pair hitems), fun a => ?_⟩
  have hlen : ∀ x ∈ items a, x.1.length = (hs a).length := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    simpa [hs] using OfWitness.mem_allVecs.1 hv
  obtain ⟨hwf, hmul, hadd, h0⟩ := OfWitness.build_spec hB (hs a) (items a) hlen
  refine ⟨hwf, hmul, hadd, ?_⟩
  rw [h0, hAd a]
  have hsj : ∀ j < r a, ((List.range (r a)).map fun i => h (q (a, i))).getD j 0 =
      h (q (a, j)) := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hj]
  set ans := Cslib.Complexity.truthTableAnswers (q ⁻¹' halting) r a
  have hans : ans.length = r a := Cslib.Complexity.length_truthTableAnswers _ _ _
  have hansj : ∀ j < r a, (ans.getD j false = true ↔ q (a, j) ∈ halting) := fun j hj => by
    simp [ans, Cslib.Complexity.truthTableAnswers, List.getD_eq_getElem?_getD, hj]
  have heq : ∀ v : List Bool, v.length = r a →
      ((∀ j < r a, (v.getD j false = true ↔ q (a, j) ∈ halting)) ↔ v = ans) := by
    intro v hv
    constructor
    · intro H
      refine List.ext_getElem (by omega) fun j h1 h2 => ?_
      have := (H j (by omega)).trans (hansj j (by omega)).symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
      exact Bool.eq_iff_iff.2 this
    · rintro rfl; exact hansj
  simp only [items, List.mem_map, hs, List.length_map, List.length_range]
  constructor
  · intro hdans
    refine ⟨_, ⟨ans, OfWitness.mem_allVecs.2 hans, rfl⟩, hdans, fun j hj => ?_⟩
    rw [hsj j hj, ← hred]; exact hansj j hj
  · rintro ⟨_, ⟨v, hv, rfl⟩, hdv, H⟩
    have hv' := OfWitness.mem_allVecs.1 hv
    have : v = ans := (heq v hv').1 fun j hj => by
      rw [hred, ← hsj j hj]; exact H j hj
    rwa [← this]

/-- **Theorem 3.1's reduction**, from Lemma 3.5's witness circuit as a hypothesis: if a
well-formed circuit `B` with at most `k` complex multiplications and `ℓ` complex additions and a
computable `h` satisfy `c ∈ halting ↔ ∃ x ∈ I(B), h c ∣ x`, then every set truth-table reducible to
the halting problem many-one reduces to `MCRestricted k ℓ`, with queried number `0`. -/
theorem exists_reduction_of_witness {k ℓ : ℕ} (B : Circuit) (hB : B.WellFormed)
    (hmul : B.complexMulCount ≤ k) (hadd : B.complexAddCount ≤ ℓ) (h : ℕ → ℕ)
    (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x)
    {α : Type*} [Primcodable α] {A : Set α} (hA : TTReducible A halting) :
    ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔ (⟨f a, 0⟩ : Instance) ∈ MCRestricted k ℓ := by
  obtain ⟨f, hf, H⟩ := exists_reduction_of_witness_spec B hB h hh hred hA
  refine ⟨f, hf, fun a => ?_⟩
  obtain ⟨hw, hm, ha, hA⟩ := H a
  rw [hA]
  exact ⟨fun h0 => ⟨⟨hw, h0⟩, hm ▸ hmul, ha ▸ hadd⟩, fun hx => hx.1.2⟩

/-! ### Consequences -/

private theorem computable_instance {α : Type*} [Primcodable α] {f : α → Circuit}
    (hf : Computable f) : Computable fun a => (⟨f a, 0⟩ : Instance) :=
  OfWitness.primrec_instance_mk.to_comp.comp hf (Computable.const 0)

private theorem ttReducible_halting : TTReducible halting halting :=
  Cslib.Complexity.TTReducible.of_manyOneReducible (manyOneReducible_refl _)

private theorem ttReducible_compl_halting : TTReducible haltingᶜ halting :=
  Cslib.Complexity.TruthTableReducibleBy.compl_left
    (fun _ _ _ ⟨hr, hq, hd⟩ => ⟨hr, hq, Primrec.not.to_comp.comp hd⟩) ttReducible_halting

/-- The halting problem many-one reduces to `MCRestricted k ℓ`, given Lemma 3.5's witness. -/
theorem manyOneReducible_halting_MCRestricted_of_witness {k ℓ : ℕ} (B : Circuit)
    (hB : B.WellFormed) (hmul : B.complexMulCount ≤ k) (hadd : B.complexAddCount ≤ ℓ)
    (h : ℕ → ℕ) (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x) :
    ManyOneReducible (· ∈ halting) (· ∈ MCRestricted k ℓ) :=
  let ⟨_, hf, H⟩ := exists_reduction_of_witness B hB hmul hadd h hh hred ttReducible_halting
  ⟨_, computable_instance hf, H⟩

/-- The complement of the halting problem many-one reduces to `MCRestricted k ℓ`, given
Lemma 3.5's witness. -/
theorem manyOneReducible_not_halting_MCRestricted_of_witness {k ℓ : ℕ} (B : Circuit)
    (hB : B.WellFormed) (hmul : B.complexMulCount ≤ k) (hadd : B.complexAddCount ≤ ℓ)
    (h : ℕ → ℕ) (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x) :
    ManyOneReducible (· ∉ halting) (· ∈ MCRestricted k ℓ) :=
  let ⟨_, hf, H⟩ :=
    exists_reduction_of_witness B hB hmul hadd h hh hred ttReducible_compl_halting
  ⟨_, computable_instance hf, H⟩

/-- The halting problem many-one reduces to `MC`, given Lemma 3.5's witness. -/
theorem manyOneReducible_halting_MC_of_witness (B : Circuit) (hB : B.WellFormed) (h : ℕ → ℕ)
    (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x) :
    ManyOneReducible (· ∈ halting) (· ∈ MC) :=
  let ⟨_, hf, H⟩ := exists_reduction_of_witness_spec B hB h hh hred ttReducible_halting
  ⟨_, computable_instance hf, fun c => (H c).2.2.2.trans ⟨fun h0 => ⟨(H c).1, h0⟩, And.right⟩⟩

/-- The complement of the halting problem many-one reduces to `MC`, given Lemma 3.5's
witness. -/
theorem manyOneReducible_not_halting_MC_of_witness (B : Circuit) (hB : B.WellFormed)
    (h : ℕ → ℕ) (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x) :
    ManyOneReducible (· ∉ halting) (· ∈ MC) :=
  let ⟨_, hf, H⟩ := exists_reduction_of_witness_spec B hB h hh hred ttReducible_compl_halting
  ⟨_, computable_instance hf, fun c => (H c).2.2.2.trans ⟨fun h0 => ⟨(H c).1, h0⟩, And.right⟩⟩

/-- The halting problem `halting` is not co-c.e.: the complement of the halting problem for
`Nat.Partrec.Code` at input `0` many-one reduces to its complement. -/
private theorem not_rePred_not_mem_halting : ¬REPred (· ∉ halting) := fun hre => by
  obtain ⟨K, hK, hKdom⟩ := Nat.RecursiveIn.KleenePost.exists_primrec_dom_iff_mem_halting
    (F := fun c : Nat.Partrec.Code => c.eval 0)
    (Nat.Partrec.Code.eval_part.comp Computable.id (Computable.const 0))
  exact ComputablePred.halting_problem_not_re 0 <|
    (hre.comp hK.to_comp).of_eq fun c => by rw [hKdom]

private theorem rePred_of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (h : ManyOneReducible p q) (hq : REPred q) : REPred p :=
  let ⟨_, hf, hpq⟩ := h
  (hq.comp hf).of_eq fun a => (hpq a).symm

private theorem manyOneReducible_not {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (h : ManyOneReducible p q) :
    ManyOneReducible (¬p ·) (¬q ·) :=
  let ⟨f, hf, hpq⟩ := h
  ⟨f, hf, fun a => not_congr (hpq a)⟩

/-- `MCRestricted k ℓ` is not computably enumerable, given Lemma 3.5's witness. -/
theorem not_rePred_MCRestricted_of_witness {k ℓ : ℕ} (B : Circuit) (hB : B.WellFormed)
    (hmul : B.complexMulCount ≤ k) (hadd : B.complexAddCount ≤ ℓ) (h : ℕ → ℕ)
    (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x) :
    ¬REPred (· ∈ MCRestricted k ℓ) := fun hre =>
  not_rePred_not_mem_halting <| rePred_of_manyOneReducible
    (manyOneReducible_not_halting_MCRestricted_of_witness B hB hmul hadd h hh hred) hre

/-- The complement of `MCRestricted k ℓ` is not computably enumerable, given Lemma 3.5's
witness. -/
theorem not_rePred_not_MCRestricted_of_witness {k ℓ : ℕ} (B : Circuit) (hB : B.WellFormed)
    (hmul : B.complexMulCount ≤ k) (hadd : B.complexAddCount ≤ ℓ) (h : ℕ → ℕ)
    (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x) :
    ¬REPred (· ∉ MCRestricted k ℓ) := fun hre =>
  not_rePred_not_mem_halting <| rePred_of_manyOneReducible
    (manyOneReducible_not
      (manyOneReducible_halting_MCRestricted_of_witness B hB hmul hadd h hh hred)) hre

/-- `MC` is not computably enumerable, given Lemma 3.5's witness. -/
theorem not_rePred_MC_of_witness (B : Circuit) (hB : B.WellFormed) (h : ℕ → ℕ)
    (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x) :
    ¬REPred (· ∈ MC) := fun hre =>
  not_rePred_not_mem_halting <| rePred_of_manyOneReducible
    (manyOneReducible_not_halting_MC_of_witness B hB h hh hred) hre

/-- The complement of `MC` is not computably enumerable, given Lemma 3.5's witness. -/
theorem not_rePred_not_MC_of_witness (B : Circuit) (hB : B.WellFormed) (h : ℕ → ℕ)
    (hh : Computable h) (hred : ∀ c, c ∈ halting ↔ ∃ x ∈ B.eval, h c ∣ x) :
    ¬REPred (· ∉ MC) := fun hre =>
  not_rePred_not_mem_halting <| rePred_of_manyOneReducible
    (manyOneReducible_not (manyOneReducible_halting_MC_of_witness B hB h hh hred)) hre

end Cslib.SetCircuit

