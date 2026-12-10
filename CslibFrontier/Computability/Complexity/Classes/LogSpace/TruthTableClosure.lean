/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.LogSpaceTruthTable
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace

/-!
# Closure of `NL` under logspace disjunctive and conjunctive truth-table reductions

This module proves that `NL` is closed under logspace disjunctive (`LogSpaceDTTReducible`) and
conjunctive (`LogSpaceCTTReducible`) truth-table reductions, without building a new
nondeterministic machine.

For a disjunctive reduction from `A` to `B ∈ NL` with query count `r` and query generator `q`,
composing `q` with `STCON.logSpaceReducible_of_mem_NL` yields a logspace family of `STCON`
instances `g (a, i)`. Because logspace outputs have polynomial length, all `i < r a` share a
uniform, unary-logspace vertex-count bound `M a`. Placing the `r a` instances in parallel at
uniform stride `M a` between a fresh source `0` and sink `1` produces a single `STCON` instance on
`2 + r a * M a` vertices whose adjacency matrix is emitted in logarithmic space by
`Turing.MultiTapeTM.ComputableInLogSpace.mapToBits_range`; closure under logspace many-one
reductions (`LogSpaceReducible.mem_NL`) and `STCON.mem_NL` then place `A` in `NL`.

Closure under conjunctive reductions follows immediately by De Morgan duality
(`logSpaceDTTReducible_iff_logSpaceCTTReducible_compl`) and the Immerman–Szelepcsényi theorem
(`compl_mem_NL`).

## Main results

* `Cslib.Complexity.LogSpaceDTTReducible.mem_NL`: `NL` is closed under logspace disjunctive
  truth-table reductions.
* `Cslib.Complexity.LogSpaceCTTReducible.mem_NL`: `NL` is closed under logspace conjunctive
  truth-table reductions.

## References

* [R. E. Ladner, N. A. Lynch, A. L. Selman, *A comparison of polynomial time
  reducibilities*][LadnerLynchSelman1975]
* [M. Sipser, *Introduction to the Theory of Computation*, Sections 8.5 and 8.6][Sipser2013]
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988]
* [R. Szelepcsényi, *The Method of Forcing for Nondeterministic Automata*][Szelepcsenyi1987]
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM

/-- Adjacency predicate of the uniform-stride parallel-OR graph: source `0` enters every block's
source, every block's target exits to sink `1`, and each block `i` copies the arcs of `g i` on
offsets `< (g i).n` (leaving padding offsets isolated). -/
private def parallelOrEdge (M : ℕ) (g : ℕ → STCONInstance) (u v : ℕ) : Bool :=
  (decide (u = 0) && decide (2 ≤ v) &&
      decide ((v - 2) % M = (g ((v - 2) / M)).s.val)) ||
    ((decide (2 ≤ u) && decide (v = 1) &&
        decide ((u - 2) % M = (g ((u - 2) / M)).t.val)) ||
      (decide (2 ≤ u) && decide (2 ≤ v) &&
        decide ((u - 2) / M = (v - 2) / M) &&
        decide ((u - 2) % M < (g ((u - 2) / M)).n) &&
        decide ((v - 2) % M < (g ((u - 2) / M)).n) &&
        ((g ((u - 2) / M)).matrix.drop
          ((u - 2) % M * (g ((u - 2) / M)).n + (v - 2) % M)).headD false))

private def parallelOr (r M : ℕ) (g : ℕ → STCONInstance) : STCONInstance where
  n := 2 + r * M
  adj u v := parallelOrEdge M g u.val v.val
  s := ⟨0, by omega⟩
  t := ⟨1, by omega⟩

private theorem exists_of_parallelOr_mem_STCON {r M : ℕ} {g : ℕ → STCONInstance}
    (h : parallelOr r M g ∈ STCON) : ∃ i < r, g i ∈ STCON := by
  have hinv : ∀ w : Fin (2 + r * M),
      Relation.ReflTransGen (parallelOr r M g).Adj (parallelOr r M g).s w →
      w.val = 0 ∨ (w.val = 1 ∧ ∃ i < r, g i ∈ STCON) ∨
        (2 ≤ w.val ∧ ∃ (hi : (w.val - 2) / M < r)
          (hx : (w.val - 2) % M < (g ((w.val - 2) / M)).n),
          Relation.ReflTransGen (g ((w.val - 2) / M)).Adj (g ((w.val - 2) / M)).s ⟨_, hx⟩) := by
    intro w hw
    induction hw with
    | refl => exact .inl rfl
    | @tail y z _ hyz ih =>
      simp only [STCONInstance.Adj, parallelOr, parallelOrEdge, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hyz
      rcases hyz with ⟨⟨-, hz2⟩, hs⟩ | hbc
      · have hi : (z.val - 2) / M < r :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm r M ▸ (Nat.sub_lt_left_of_lt_add hz2 z.isLt))
        have hx : (z.val - 2) % M < (g ((z.val - 2) / M)).n :=
          hs ▸ (g ((z.val - 2) / M)).s.isLt
        exact .inr (.inr ⟨hz2, hi, hx, (Fin.ext hs.symm : (g _).s = ⟨_, hx⟩) ▸ .refl⟩)
      · have hy2 : 2 ≤ y.val := by
          rcases hbc with ⟨⟨h, _⟩, _⟩ | ⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩ <;> exact h
        obtain ⟨-, hi, hx, hpath⟩ := (ih.resolve_left (by omega)).resolve_left (by omega)
        rcases hbc with ⟨⟨-, hz1⟩, ht⟩ | ⟨⟨⟨⟨⟨-, hz2⟩, hblk⟩, _⟩, hzn⟩, hbit⟩
        · exact .inr (.inl ⟨hz1, _, hi,
            mem_STCON.mpr ((Fin.ext ht : (⟨_, hx⟩ : Fin _) = (g _).t) ▸ hpath)⟩)
        · rw [List.headD_eq_head?, List.head?_drop, ← List.getD_eq_getElem?_getD,
            (g ((y.val - 2) / M)).getD_matrix ⟨_, hx⟩ ⟨_, hzn⟩] at hbit
          refine .inr (.inr ⟨hz2, ?_⟩)
          rw [← hblk]
          exact ⟨hi, hzn, hpath.tail hbit⟩
  exact (((hinv (parallelOr r M g).t h).resolve_left (by simp [parallelOr])).resolve_right
    (by simp [parallelOr])).2

private theorem parallelOr_mem_STCON_of_exists {r M : ℕ} {g : ℕ → STCONInstance}
    (hM : ∀ i < r, (g i).n ≤ M) {i : ℕ} (hi : i < r) (hg : g i ∈ STCON) :
    parallelOr r M g ∈ STCON := by
  have hni : (g i).n ≤ M := hM i hi
  let emb (x : Fin (g i).n) : Fin (2 + r * M) :=
    ⟨2 + (i * M + x.val), Nat.add_lt_add_left
      (Nat.mul_comm i M ▸ Nat.mul_add_lt_mul_of_lt_of_lt hi (x.isLt.trans_le hni)) 2⟩
  have hdiv (x : Fin (g i).n) : ((emb x).val - 2) / M = i := by
    simpa only [emb, Nat.add_sub_cancel_left] using Nat.mul_add_div_of_lt i (x.isLt.trans_le hni)
  have hmod (x : Fin (g i).n) : ((emb x).val - 2) % M = x.val := by
    simpa only [emb, Nat.add_sub_cancel_left, Nat.mul_comm i M, Nat.mul_add_mod] using
      Nat.mod_eq_of_lt (x.isLt.trans_le hni)
  have hge (x : Fin (g i).n) : 2 ≤ (emb x).val := Nat.le_add_right 2 _
  have hsrc : (parallelOr r M g).Adj (parallelOr r M g).s (emb (g i).s) := by
    simp only [STCONInstance.Adj, parallelOr, parallelOrEdge, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact .inl ⟨⟨trivial, hge _⟩, by rw [hdiv, hmod]⟩
  have htgt : (parallelOr r M g).Adj (emb (g i).t) (parallelOr r M g).t := by
    simp only [STCONInstance.Adj, parallelOr, parallelOrEdge, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact .inr (.inl ⟨⟨hge _, trivial⟩, by rw [hdiv, hmod]⟩)
  have hmid : Relation.ReflTransGen (parallelOr r M g).Adj (emb (g i).s) (emb (g i).t) := by
    refine Relation.ReflTransGen.lift emb (fun x y hxy => ?_) _ _ hg
    simp only [STCONInstance.Adj, parallelOr, parallelOrEdge, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    refine .inr (.inr ?_)
    rw [hdiv, hdiv, hmod, hmod, List.headD_eq_head?, List.head?_drop,
      ← List.getD_eq_getElem?_getD, (g i).getD_matrix x y]
    exact ⟨⟨⟨⟨⟨hge x, hge y⟩, rfl⟩, x.isLt⟩, y.isLt⟩, hxy⟩
  exact (hmid.head hsrc).tail htgt

private theorem parallelOr_matrix_eq (r M : ℕ) (g : ℕ → STCONInstance) :
    (parallelOr r M g).matrix =
      (List.range ((2 + r * M) * (2 + r * M))).map fun k =>
        parallelOrEdge M g (k / (2 + r * M)) (k % (2 + r * M)) := by
  refine List.ext_getElem (by simp [parallelOr]) fun k hk₁ _ => ?_
  have hk : k < (2 + r * M) * (2 + r * M) := by simpa [parallelOr] using hk₁
  have hdiv : k / (2 + r * M) < 2 + r * M := Nat.div_lt_of_lt_mul hk
  have hmod : k % (2 + r * M) < 2 + r * M := Nat.mod_lt k (by omega)
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ false hk₁]
  have hget := (parallelOr r M g).getD_matrix ⟨_, hdiv⟩ ⟨_, hmod⟩
  simpa only [parallelOr, Nat.div_add_mod'] using hget

private theorem computableInLogSpace_parallelOr {α : Type} {encA : α ↪ List Bool}
    {r M : α → ℕ} {g : α × ℕ → STCONInstance}
    (hr : ComputableInLogSpace r encA encUnary)
    (hM : ComputableInLogSpace M encA encUnary)
    (hg : ComputableInLogSpace g (encProd encA encUnary) encSTCON) :
    ComputableInLogSpace (fun a => parallelOr (r a) (M a) fun i => g (a, i)) encA encSTCON := by
  let N (a : α) : ℕ := 2 + r a * M a
  have hN : ComputableInLogSpace N encA encUnary := by logspace [N]
  have hmat := (hN.unaryMul hN).mapToBits_range
    (f := fun p => parallelOrEdge (M p.1) (fun i => g (p.1, i)) (p.2 / N p.1) (p.2 % N p.1))
    (by
      dsimp only [parallelOrEdge]
      logspace)
  have hword : ComputableInLogSpace
      (fun a => List.replicate (N a) true ++ [false, false, true, false] ++
        (List.range (N a * N a)).map fun k =>
          parallelOrEdge (M a) (fun i => g (a, i)) (k / N a) (k % N a))
      encA encBits := by logspace
  refine hword.congr fun a => ?_
  simp only [encSTCON_apply, STCONInstance.encode, parallelOr, encBits_apply,
    List.replicate_zero, List.replicate_one, List.nil_append,
    List.append_assoc, List.cons_append, N]
  exact congrArg (fun m => List.replicate (2 + r a * M a) true ++
    false :: false :: true :: false :: m) (parallelOr_matrix_eq (r a) (M a) fun i => g (a, i))

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}

/-- **`NL` is closed under logspace disjunctive truth-table reductions**: a polynomial-length
disjunction of logspace-generated queries to `B ∈ NL` reduces many-one in logarithmic space to a
single parallel-OR `STCON` instance. -/
theorem LogSpaceDTTReducible.mem_NL (h : LogSpaceDTTReducible encA encB A B) (hB : B ∈ NL encB) :
    A ∈ NL encA := by
  obtain ⟨r, q, ⟨hr, hq⟩, hA⟩ := h
  obtain ⟨f, hf, hf_iff⟩ := STCON.logSpaceReducible_of_mem_NL hB
  let g : α × ℕ → STCONInstance := f ∘ q
  have hg : ComputableInLogSpace g (encProd encA encUnary) encSTCON := hf.comp hq
  obtain ⟨C, d, hC⟩ := hg.polyBounded_length.exists_le
  let M (a : α) : ℕ := C * (2 * (encA a).length + r a + 2) ^ d
  have hM_comp : ComputableInLogSpace M encA encUnary := by logspace [M]
  have hM_bound (a : α) (i : ℕ) (hi : i < r a) : (g (a, i)).n ≤ M a :=
    calc (g (a, i)).n ≤ (encSTCON (g (a, i))).length := (g (a, i)).n_le_length_encode
      _ ≤ C * ((encProd encA encUnary (a, i)).length + 1) ^ d := hC (a, i)
      _ ≤ M a := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by enc_len) d)
  refine LogSpaceReducible.mem_NL
    ⟨fun a => parallelOr (r a) (M a) fun i => g (a, i),
      computableInLogSpace_parallelOr hr hM_comp hg, fun a => ?_⟩ STCON.mem_NL
  rw [hA a]
  exact ⟨fun ⟨i, hi, hqi⟩ => parallelOr_mem_STCON_of_exists (hM_bound a) hi ((hf_iff _).mp hqi),
    fun hp => let ⟨i, hi, hgi⟩ := exists_of_parallelOr_mem_STCON hp
      ⟨i, hi, (hf_iff _).mpr hgi⟩⟩

/-- **`NL` is closed under logspace conjunctive truth-table reductions**, by De Morgan duality
with `LogSpaceDTTReducible.mem_NL` and the Immerman–Szelepcsényi theorem (`compl_mem_NL`). -/
theorem LogSpaceCTTReducible.mem_NL (h : LogSpaceCTTReducible encA encB A B) (hB : B ∈ NL encB) :
    A ∈ NL encA := by
  have hdtt : LogSpaceDTTReducible encA encB Aᶜ Bᶜ :=
    logSpaceDTTReducible_iff_logSpaceCTTReducible_compl.mpr (by rwa [compl_compl, compl_compl])
  exact compl_mem_NL_iff.mp (hdtt.mem_NL (compl_mem_NL hB))

end Cslib.Complexity
