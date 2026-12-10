/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace

/-!
# Closure of `NL` under polynomial-domain reflexive transitive closure

Given an edge predicate `E ∈ NL` on pairs of unary vertex indices below a logspace-computable
unary bound `N a`, together with logspace-computable unary endpoints `s a` and `t a`, reflexive
transitive reachability from `s a` to `t a` within `{0, …, N a - 1}` belongs to `NL`
(`Cslib.Complexity.reflTransGen_mem_NL`).

The reduction avoids building a new nondeterministic machine. Composing `E` with
`STCON.logSpaceReducible_of_mem_NL` yields a logspace family of `STCON` instances `g (a, u, v)`
for all `u, v < N a`, which share a uniform unary-logspace vertex-count bound `M a`. We stitch
them into a single `STCON` instance on `N a + N a * N a * M a` vertices: vertices `0, …, N a - 1`
are hub vertices, and each ordered pair `(u, v)` receives a private disjoint block of size `M a`
holding `g (a, u, v)` with one entry arc `hub u → (g (a, u, v)).s` and one exit arc
`(g (a, u, v)).t → hub v`. Its adjacency matrix is emitted in logarithmic space via
`Turing.MultiTapeTM.ComputableInLogSpace.mapToBits_range`, and `LogSpaceReducible.mem_NL` with
`STCON.mem_NL` places the reachability problem in `NL`.

## Main results

* `Cslib.Complexity.reflTransGen_mem_NL`: `NL` is closed under reflexive transitive closure on
  polynomially sized vertex domains.

## References

* [N. Immerman, *Languages That Capture Complexity Classes*, Theorem 3.1][Immerman1987]
* [M. Sipser, *Introduction to the Theory of Computation*, Section 8.5][Sipser2013]
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM

/-- Adjacency predicate of the hub-and-gadget graph on `N + N * N * M` vertices:
vertices `0, …, N - 1` are hubs; for each `(u, v) ∈ [0, N) × [0, N)`, the block starting at
`N + (u * N + v) * M` holds `g u v` with entry arc `u → (g u v).s` and exit arc
`(g u v).t → v`. -/
private def stitchEdge (N M : ℕ) (g : ℕ → ℕ → STCONInstance) (x y : ℕ) : Bool :=
  (decide (x < N) && decide (N ≤ y) &&
      decide (x = ((y - N) / M) / N) &&
      decide ((y - N) % M = (g (((y - N) / M) / N) (((y - N) / M) % N)).s.val)) ||
    ((decide (N ≤ x) && decide (y < N) &&
        decide (((x - N) / M) % N = y) &&
        decide ((x - N) % M = (g (((x - N) / M) / N) (((x - N) / M) % N)).t.val)) ||
      (decide (N ≤ x) && decide (N ≤ y) &&
        decide ((x - N) / M = (y - N) / M) &&
        decide ((x - N) % M < (g (((x - N) / M) / N) (((x - N) / M) % N)).n) &&
        decide ((y - N) % M < (g (((x - N) / M) / N) (((x - N) / M) % N)).n) &&
        ((g (((x - N) / M) / N) (((x - N) / M) % N)).matrix.drop
          ((x - N) % M * (g (((x - N) / M) / N) (((x - N) / M) % N)).n +
            (y - N) % M)).headD false))

/-- A fixed non-member `STCON` instance used when an endpoint lies outside `{0, …, N - 1}`. -/
private def noSTCON : STCONInstance where
  n := 2
  adj _ _ := false
  s := ⟨0, by decide⟩
  t := ⟨1, by decide⟩

private theorem noSTCON_not_mem : noSTCON ∉ STCON := by
  intro h
  have hinv : ∀ w : Fin 2, Relation.ReflTransGen noSTCON.Adj noSTCON.s w → w = noSTCON.s := by
    intro w hw
    induction hw with
    | refl => rfl
    | @tail _ _ _ hyz _ => simp [STCONInstance.Adj, noSTCON] at hyz
  exact absurd (congrArg Fin.val (hinv noSTCON.t h)) (by decide)

private def stitchGraph (N M s t : ℕ) (hs : s < N) (ht : t < N) (g : ℕ → ℕ → STCONInstance) :
    STCONInstance where
  n := N + N * N * M
  adj x y := stitchEdge N M g x.val y.val
  s := ⟨s, Nat.lt_of_lt_of_le hs (Nat.le_add_right N _)⟩
  t := ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_add_right N _)⟩

private theorem stitchGraph_matrix_eq (N M s t : ℕ) (hs : s < N) (ht : t < N)
    (g : ℕ → ℕ → STCONInstance) :
    (stitchGraph N M s t hs ht g).matrix =
      (List.range ((N + N * N * M) * (N + N * N * M))).map fun k =>
        stitchEdge N M g (k / (N + N * N * M)) (k % (N + N * N * M)) := by
  refine List.ext_getElem (by simp [stitchGraph]) fun k hk₁ _ => ?_
  have hpos : 0 < N + N * N * M := by omega
  have hk : k < (N + N * N * M) * (N + N * N * M) := by simpa [stitchGraph] using hk₁
  have hdiv : k / (N + N * N * M) < N + N * N * M := Nat.div_lt_of_lt_mul hk
  have hmod : k % (N + N * N * M) < N + N * N * M := Nat.mod_lt k hpos
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ false hk₁]
  have hget := (stitchGraph N M s t hs ht g).getD_matrix ⟨_, hdiv⟩ ⟨_, hmod⟩
  simpa only [stitchGraph, Nat.div_add_mod'] using hget

private theorem reflTransGen_of_stitchGraph_mem_STCON {N M s t : ℕ} {hs : s < N} {ht : t < N}
    {g : ℕ → ℕ → STCONInstance} (h : stitchGraph N M s t hs ht g ∈ STCON) :
    Relation.ReflTransGen (fun u v => u < N ∧ v < N ∧ g u v ∈ STCON) s t := by
  let Reach := Relation.ReflTransGen (fun u v => u < N ∧ v < N ∧ g u v ∈ STCON)
  have hinv : ∀ w : Fin (N + N * N * M),
      Relation.ReflTransGen (stitchGraph N M s t hs ht g).Adj
        (stitchGraph N M s t hs ht g).s w →
      (w.val < N ∧ Reach s w.val) ∨
        (N ≤ w.val ∧ ((w.val - N) / M) / N < N ∧ ((w.val - N) / M) % N < N ∧
          ∃ hr : (w.val - N) % M < (g (((w.val - N) / M) / N) (((w.val - N) / M) % N)).n,
            Reach s (((w.val - N) / M) / N) ∧
            Relation.ReflTransGen (g (((w.val - N) / M) / N) (((w.val - N) / M) % N)).Adj
              (g (((w.val - N) / M) / N) (((w.val - N) / M) % N)).s ⟨_, hr⟩) := by
    intro w hw
    induction hw with
    | refl => exact .inl ⟨hs, .refl⟩
    | @tail y z _ hyz ih =>
      simp only [STCONInstance.Adj, stitchGraph, stitchEdge, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hyz
      rcases hyz with ⟨⟨⟨hyN, hzN⟩, hyeq⟩, hzs⟩ | hbc
      · obtain ⟨-, hsy⟩ := ih.resolve_right (fun h => by omega)
        have hblk : (z.val - N) / M < N * N :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (N * N) M ▸ Nat.sub_lt_left_of_lt_add hzN z.isLt)
        have hu : ((z.val - N) / M) / N < N := Nat.div_lt_of_lt_mul hblk
        have hv : ((z.val - N) / M) % N < N := Nat.mod_lt _ (by omega)
        have hr : (z.val - N) % M < (g _ _).n := hzs ▸ (g _ _).s.isLt
        exact .inr ⟨hzN, hu, hv, hr, hyeq ▸ hsy, (Fin.ext hzs.symm : (g _ _).s = ⟨_, hr⟩) ▸ .refl⟩
      · have hyN : N ≤ y.val := by
          rcases hbc with ⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩ <;> exact h
        obtain ⟨-, hu, hv, hry, hsu, hpath⟩ := ih.resolve_left (fun h => by omega)
        rcases hbc with ⟨⟨⟨-, hzN⟩, hveq⟩, hyt⟩ | ⟨⟨⟨⟨⟨-, hzN⟩, hblk⟩, _⟩, hrz⟩, hbit⟩
        · have hg : g (((y.val - N) / M) / N) (((y.val - N) / M) % N) ∈ STCON :=
            mem_STCON.mpr ((Fin.ext hyt : (⟨_, hry⟩ : Fin _) = (g _ _).t) ▸ hpath)
          exact .inl ⟨hzN, hveq ▸ hsu.tail ⟨hu, hv, hg⟩⟩
        · rw [List.headD_eq_head?, List.head?_drop, ← List.getD_eq_getElem?_getD,
            (g _ _).getD_matrix ⟨_, hry⟩ ⟨_, hrz⟩] at hbit
          refine .inr ⟨hzN, ?_⟩
          rw [← hblk]
          exact ⟨hu, hv, hrz, hsu, hpath.tail hbit⟩
  exact (hinv (stitchGraph N M s t hs ht g).t h).resolve_right
    (fun h => by simp only [stitchGraph] at h; omega) |>.2

private theorem stitchGraph_step {N M s t : ℕ} {hs : s < N} {ht : t < N}
    {g : ℕ → ℕ → STCONInstance} {u v : ℕ} (hu : u < N) (hv : v < N) (hM : (g u v).n ≤ M)
    (hg : g u v ∈ STCON) :
    Relation.ReflTransGen (stitchGraph N M s t hs ht g).Adj
      ⟨u, Nat.lt_of_lt_of_le hu (Nat.le_add_right N _)⟩
      ⟨v, Nat.lt_of_lt_of_le hv (Nat.le_add_right N _)⟩ := by
  have huv : u * N + v < N * N :=
    Nat.mul_comm u N ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hv
  let emb (x : Fin (g u v).n) : Fin (N + N * N * M) :=
    ⟨N + ((u * N + v) * M + x.val), Nat.add_lt_add_left
      (Nat.mul_comm (u * N + v) M ▸ Nat.mul_add_lt_mul_of_lt_of_lt huv (x.isLt.trans_le hM)) N⟩
  have hdiv (x : Fin (g u v).n) : ((emb x).val - N) / M = u * N + v := by
    simpa only [emb, Nat.add_sub_cancel_left] using
      Nat.mul_add_div_of_lt (u * N + v) (x.isLt.trans_le hM)
  have hmod (x : Fin (g u v).n) : ((emb x).val - N) % M = x.val := by
    simpa only [emb, Nat.add_sub_cancel_left, Nat.mul_comm (u * N + v) M, Nat.mul_add_mod] using
      Nat.mod_eq_of_lt (x.isLt.trans_le hM)
  have hdivN (x : Fin (g u v).n) : (((emb x).val - N) / M) / N = u := by
    rw [hdiv]
    exact Nat.mul_add_div_of_lt u hv
  have hmodN (x : Fin (g u v).n) : (((emb x).val - N) / M) % N = v := by
    rw [hdiv, Nat.mul_comm u N, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  have hge (x : Fin (g u v).n) : N ≤ (emb x).val := Nat.le_add_right N _
  have hentry : (stitchGraph N M s t hs ht g).Adj
      ⟨u, Nat.lt_of_lt_of_le hu (Nat.le_add_right N _)⟩ (emb (g u v).s) := by
    simp only [STCONInstance.Adj, stitchGraph, stitchEdge, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact .inl ⟨⟨⟨hu, hge _⟩, (hdivN _).symm⟩, by rw [hdivN, hmodN, hmod]⟩
  have hexit : (stitchGraph N M s t hs ht g).Adj (emb (g u v).t)
      ⟨v, Nat.lt_of_lt_of_le hv (Nat.le_add_right N _)⟩ := by
    simp only [STCONInstance.Adj, stitchGraph, stitchEdge, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact .inr (.inl ⟨⟨⟨hge _, hv⟩, hmodN _⟩, by rw [hdivN, hmodN, hmod]⟩)
  have hmid : Relation.ReflTransGen (stitchGraph N M s t hs ht g).Adj
      (emb (g u v).s) (emb (g u v).t) := by
    refine Relation.ReflTransGen.lift emb (fun x y hxy => ?_) _ _ hg
    simp only [STCONInstance.Adj, stitchGraph, stitchEdge, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    refine .inr (.inr ?_)
    rw [hdiv, hdiv, hmod, hmod, Nat.mul_add_div_of_lt u hv,
      Nat.mul_comm u N, Nat.mul_add_mod, Nat.mod_eq_of_lt hv,
      List.headD_eq_head?, List.head?_drop, ← List.getD_eq_getElem?_getD, (g u v).getD_matrix x y]
    exact ⟨⟨⟨⟨⟨hge x, hge y⟩, rfl⟩, x.isLt⟩, y.isLt⟩, hxy⟩
  exact (hmid.head hentry).tail hexit

private theorem stitchGraph_mem_STCON_of_reflTransGen {N M s t : ℕ} {hs : s < N} {ht : t < N}
    {g : ℕ → ℕ → STCONInstance} (hM : ∀ u < N, ∀ v < N, (g u v).n ≤ M)
    (h : Relation.ReflTransGen (fun u v => u < N ∧ v < N ∧ g u v ∈ STCON) s t) :
    stitchGraph N M s t hs ht g ∈ STCON := by
  have hpath : ∀ v (hv : v < N),
      Relation.ReflTransGen (fun u v => u < N ∧ v < N ∧ g u v ∈ STCON) s v →
      Relation.ReflTransGen (stitchGraph N M s t hs ht g).Adj (stitchGraph N M s t hs ht g).s
        ⟨v, Nat.lt_of_lt_of_le hv (Nat.le_add_right N _)⟩ := by
    intro v hv hsv
    induction hsv with
    | refl => exact .refl
    | @tail u w _ huw ih =>
      obtain ⟨hu, hw, hguw⟩ := huw
      exact (ih hu).trans (stitchGraph_step hu hw (hM u hu w hw) hguw)
  exact hpath t ht h

private def stitchOrNo (N M s t : ℕ) (g : ℕ → ℕ → STCONInstance) : STCONInstance :=
  if h : s < N ∧ t < N then stitchGraph N M s t h.1 h.2 g else noSTCON

private theorem computableInLogSpace_stitchOrNo {α : Type} {encA : α ↪ List Bool}
    {N M s t : α → ℕ} {g : α × ℕ × ℕ → STCONInstance}
    (hN : ComputableInLogSpace N encA encUnary)
    (hM : ComputableInLogSpace M encA encUnary)
    (hs : ComputableInLogSpace s encA encUnary)
    (ht : ComputableInLogSpace t encA encUnary)
    (hg : ComputableInLogSpace g (encProd encA (encProd encUnary encUnary)) encSTCON) :
    ComputableInLogSpace
      (fun a => stitchOrNo (N a) (M a) (s a) (t a) fun u v => g (a, u, v)) encA encSTCON := by
  let total (a : α) : ℕ := N a + N a * N a * M a
  have htotal : ComputableInLogSpace total encA encUnary := by logspace [total]
  have hmat := (htotal.unaryMul htotal).mapToBits_range
    (f := fun p => stitchEdge (N p.1) (M p.1) (fun u v => g (p.1, u, v))
      (p.2 / total p.1) (p.2 % total p.1))
    (by
      dsimp only [stitchEdge]
      logspace)
  have hgraphBits : ComputableInLogSpace
      (fun a => List.replicate (total a) true ++ [false] ++
        List.replicate (s a) true ++ [false] ++ List.replicate (t a) true ++ [false] ++
        (List.range (total a * total a)).map fun k =>
          stitchEdge (N a) (M a) (fun u v => g (a, u, v)) (k / total a) (k % total a))
      encA encBits := by logspace
  have hcond : ComputableInLogSpace
      (fun a => decide (s a < N a) && decide (t a < N a)) encA encBool := by logspace
  have hno : ComputableInLogSpace (fun _ : α => encSTCON noSTCON) encA encBits := .const _
  refine (ComputableInLogSpace.ite hcond hgraphBits hno).congr fun a => ?_
  by_cases hst : s a < N a ∧ t a < N a
  · simp only [stitchOrNo, hst, and_self, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
      ↓reduceIte, encSTCON_apply, STCONInstance.encode, stitchGraph, encBits_apply,
      List.append_assoc, List.cons_append, List.nil_append, total]
    exact congrArg (fun m => List.replicate (N a + N a * N a * M a) true ++
      false :: (List.replicate (s a) true ++ false :: (List.replicate (t a) true ++ false :: m)))
      (stitchGraph_matrix_eq (N a) (M a) (s a) (t a) hst.1 hst.2 fun u v => g (a, u, v))
  · have hfalse : (decide (s a < N a) && decide (t a < N a)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      tauto
    simp only [stitchOrNo, hst, ↓reduceDIte, hfalse, Bool.false_eq_true, ↓reduceIte, encBits_apply]

/-- **`NL` is closed under reflexive transitive closure on polynomially sized vertex domains**:
for a logspace-computable unary domain size `N a`, unary endpoints `s a` and `t a`, and an edge
predicate `E ∈ NL`, reachability from `s a` to `t a` along `E`-edges within `{0, …, N a - 1}`
lies in `NL`. -/
theorem reflTransGen_mem_NL {α : Type} {encA : α ↪ List Bool}
    {N s t : α → ℕ} {E : Set (α × ℕ × ℕ)}
    (hN : ComputableInLogSpace N encA encUnary)
    (hs : ComputableInLogSpace s encA encUnary)
    (ht : ComputableInLogSpace t encA encUnary)
    (hE : E ∈ NL (encProd encA (encProd encUnary encUnary))) :
    {a : α | s a < N a ∧ t a < N a ∧
      Relation.ReflTransGen (fun u v => u < N a ∧ v < N a ∧ (a, u, v) ∈ E) (s a) (t a)} ∈
      NL encA := by
  obtain ⟨g, hg, hg_iff⟩ := STCON.logSpaceReducible_of_mem_NL hE
  obtain ⟨C, d, hC⟩ := hg.polyBounded_length.exists_le
  let M (a : α) : ℕ := C * (2 * (encA a).length + 3 * N a + 3) ^ d + 1
  have hM_comp : ComputableInLogSpace M encA encUnary := by logspace [M]
  have hM_bound (a : α) (u : ℕ) (hu : u < N a) (v : ℕ) (hv : v < N a) : (g (a, u, v)).n ≤ M a :=
    calc (g (a, u, v)).n ≤ (encSTCON (g (a, u, v))).length := (g (a, u, v)).n_le_length_encode
      _ ≤ C * ((encProd encA (encProd encUnary encUnary) (a, u, v)).length + 1) ^ d := hC (a, u, v)
      _ ≤ C * (2 * (encA a).length + 3 * N a + 3) ^ d :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by enc_len) d)
      _ ≤ M a := Nat.le_succ _
  refine LogSpaceReducible.mem_NL
    ⟨fun a => stitchOrNo (N a) (M a) (s a) (t a) fun u v => g (a, u, v),
      computableInLogSpace_stitchOrNo hN hM_comp hs ht hg, fun a => ?_⟩ STCON.mem_NL
  by_cases hst : s a < N a ∧ t a < N a
  · simp only [Set.mem_ofPred_eq, stitchOrNo, hst, ↓reduceDIte, true_and]
    have hedge : (fun u v => u < N a ∧ v < N a ∧ (a, u, v) ∈ E) =
        fun u v => u < N a ∧ v < N a ∧ g (a, u, v) ∈ STCON := by
      funext u v
      exact propext (and_congr_right fun _ => and_congr_right fun _ => hg_iff (a, u, v))
    rw [hedge]
    exact ⟨stitchGraph_mem_STCON_of_reflTransGen (hM_bound a),
      reflTransGen_of_stitchGraph_mem_STCON⟩
  · simp only [Set.mem_ofPred_eq, stitchOrNo, hst, ↓reduceDIte]
    exact iff_of_false (fun h => hst ⟨h.1, h.2.1⟩) noSTCON_not_mem

end Cslib.Complexity
