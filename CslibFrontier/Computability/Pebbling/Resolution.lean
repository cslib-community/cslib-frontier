/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.LiftedCNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Computability.Communication.Lifting.IndexBlock
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Short Resolution refutations of index-lifted pebbling

The proof follows the digraph in topological order. At each vertex it derives
a family of clauses forcing its block to read true. Only the vertex and its
parents are queried in this local derivation. Previously derived clauses are
reused without charging for a copy of their derivations.

## Main result

* `Cslib.Pebbling.refutableInSize_lifted_pebblingCNF` gives a linear bound on the
  number of Resolution lines for fixed indegree and fixed pointer length.
-/

namespace Cslib.Pebbling

open Logic.PL Communication.Lifting Finset

section Local

variable {X : Type*} [DecidableEq X] {φ : CNF X} {ls : List (Clause X)}

private def Blocks (c : Clause X) (S : Finset X) (σ : X → Bool) : Prop :=
  ∀ l ∈ c, l.1 ∈ S ∧ σ l.1 = !l.2

private theorem drop_pivot {S : Finset X} {σ : X → Bool} {v : X}
    {c : Clause X} {b : Bool} (h : Blocks c (insert v S) (Function.update σ v b))
    (l : Literal X) (hl : l ∈ c) (hne : l ≠ (v, !b)) : l.1 ∈ S ∧ σ l.1 = !l.2 := by
  obtain ⟨u, e⟩ := l
  obtain ⟨hm, he⟩ := h _ hl
  change u ∈ insert v S at hm
  change Function.update σ v b u = !e at he
  have hu : u ≠ v := by
    rintro rfl
    rw [Function.update_self] at he
    apply hne
    simp [he]
  rw [Function.update_of_ne hu] at he
  exact ⟨(mem_insert.mp hm).resolve_left hu, he⟩

/-- Branch on the remaining variables `T`, deriving a subclause of the pattern
excluding `σ` on `S`. When a pivot is absent we simply retain the stronger clause. -/
private theorem block_pattern (T S : Finset X) (σ : X → Bool)
    (hls : φ.IsProof ls) (hd : Disjoint T S)
    (h : ∀ τ : X → Bool, (∀ v ∈ S, τ v = σ v) →
      ∃ c, (c ∈ φ ∨ c ∈ ls) ∧ Blocks c (T ∪ S) τ) :
    ∃ ls', φ.IsProof ls' ∧ ls ⊆ ls' ∧ ls'.length + 1 ≤ ls.length + 2 ^ (T.card + 1) ∧
      ∃ c ∈ ls', Blocks c S σ := by
  induction T using Finset.induction_on generalizing S σ ls with
  | empty =>
    obtain ⟨c, hc, hb⟩ := h σ (fun _ _ => rfl)
    rw [empty_union] at hb
    rcases hc with hc | hc
    · exact ⟨c :: ls, hls.mem hc, fun _ h => List.mem_cons_of_mem _ h,
        by simp, c, List.mem_cons_self, hb⟩
    · exact ⟨ls, hls, fun _ h => h, by simp, c, hc, hb⟩
  | @insert v T hv ih =>
    obtain ⟨hvs, hds⟩ := disjoint_insert_left.mp hd
    have hdis : Disjoint T (insert v S) := disjoint_insert_right.mpr ⟨hv, hds⟩
    have aux (b : Bool) (L : List (Clause X)) (hl : ls ⊆ L) (hp : φ.IsProof L) :=
      ih (insert v S) (Function.update σ v b) hp hdis (by
        intro τ hτ
        obtain ⟨c, hc, hb⟩ := h τ fun x hx =>
          (hτ x (mem_insert_of_mem hx)).trans
            (Function.update_of_ne (show x ≠ v from fun e => hvs (e ▸ hx)) _ _)
        rw [insert_union, ← union_insert] at hb
        exact ⟨c, hc.imp_right (fun h => hl h), hb⟩)
    obtain ⟨L, hL, hsub, hlen, a, ha, h₀⟩ := aux false ls (fun _ h => h) hls
    obtain ⟨R, hR, hsub', hlen', b, hb, h₁⟩ := aux true L hsub hL
    rw [card_insert_of_notMem hv, pow_succ _ (T.card + 1)]
    have hsubR := List.Subset.trans hsub hsub'
    by_cases hpos : (v, true) ∈ a
    · by_cases hneg : (v, false) ∈ b
      · refine ⟨a.resolvent b v :: R, hR.resolvent v (hsub' ha) hb hpos hneg,
          fun _ h => List.mem_cons_of_mem _ (hsubR h), by rw [List.length_cons]; omega,
          _, List.mem_cons_self, ?_⟩
        intro l hl
        rcases Clause.mem_resolvent.mp hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
        · exact drop_pivot h₀ l hl hne
        · exact drop_pivot h₁ l hl hne
      · exact ⟨R, hR, hsubR, by omega, b, hb,
          fun l h => drop_pivot h₁ l h (fun he => hneg (he ▸ h))⟩
    · exact ⟨R, hR, hsubR, by omega, a, hsub' ha,
        fun l h => drop_pivot h₀ l h (fun he => hpos (he ▸ h))⟩

/-- Derive clauses on `S` covering all inputs where `g` is false. -/
private theorem block_all (T S : Finset X) (g : (X → Bool) → Bool)
    (hls : φ.IsProof ls)
    (hlocal : ∀ σ τ, (∀ v ∈ S, σ v = τ v) → g σ = g τ)
    (h : ∀ τ, g τ = false → ∃ c, (c ∈ φ ∨ c ∈ ls) ∧ Blocks c (T ∪ S) τ) :
    ∃ L, φ.IsProof L ∧ ls ⊆ L ∧ L.length ≤ ls.length + 2 ^ (S.card + (T.card + 1)) ∧
      ∀ τ, g τ = false → ∃ c ∈ L, Blocks c S τ := by
  let extend (x : S → Bool) (v : X) : Bool := if hv : v ∈ S then x ⟨v, hv⟩ else false
  have aux (U : Finset (S → Bool)) :
      ∃ L, φ.IsProof L ∧ ls ⊆ L ∧ L.length ≤ ls.length + U.card * 2 ^ (T.card + 1) ∧
        ∀ x ∈ U, g (extend x) = false → ∃ c ∈ L, Blocks c S (extend x) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨ls, hls, fun _ h => h, by simp, by simp⟩
    | @insert x U hx ih =>
      obtain ⟨L, hL, hs, hl, hall⟩ := ih
      rw [card_insert_of_notMem hx, Nat.add_mul, one_mul]
      by_cases he : g (extend x) = false
      · obtain ⟨M, hM, hs', hm, c, hc, hb⟩ := block_pattern (T \ S) S (extend x) hL
          sdiff_disjoint (by
            intro τ hτ
            obtain ⟨d, hd, hblock⟩ := h τ ((hlocal _ _ hτ).trans he)
            rw [sdiff_union_self_eq_union]
            exact ⟨d, hd.imp_right (fun h => hs h), hblock⟩)
        have hcard : 2 ^ ((T \ S).card + 1) ≤ 2 ^ (T.card + 1) :=
          Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (card_le_card sdiff_subset))
        refine ⟨M, hM, List.Subset.trans hs hs', by omega, fun y hy hy' => ?_⟩
        rcases mem_insert.mp hy with rfl | hy
        · exact ⟨c, hc, hb⟩
        · obtain ⟨d, hd, hd'⟩ := hall y hy hy'
          exact ⟨d, hs' hd, hd'⟩
      · refine ⟨L, hL, hs, hl.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _),
          fun y hy hy' => ?_⟩
        rcases mem_insert.mp hy with rfl | hy
        · exact (he hy').elim
        · exact hall y hy hy'
  obtain ⟨L, hL, hs, hl, hall⟩ := aux univ
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, ← pow_add] at hl
  refine ⟨L, hL, hs, hl, fun τ hτ => ?_⟩
  let x : S → Bool := fun v => τ v.val
  have hx (v) (hv : v ∈ S) : extend x v = τ v := by simp [extend, hv, x]
  obtain ⟨c, hc, hb⟩ := hall x (mem_univ _) ((hlocal _ _ hx).trans hτ)
  refine ⟨c, hc, fun l h => ?_⟩
  obtain ⟨hm, he⟩ := hb l h
  exact ⟨hm, (hx _ hm).symm.trans he⟩

end Local

variable {V : Type*} [Fintype V] {n k : ℕ} (G : Digraph V) (t : V) (e : V ≃ Fin n)
    (b : ℕ)

private def Forced (ls : List (Clause (liftedVar n b))) (v : V) : Prop :=
  ∀ σ, read b σ (e v) = false → ∃ c ∈ ls, Blocks c (block b (e v)) σ

private theorem force_vertex (hk : ∀ v, {u | G.Adj u v}.ncard ≤ k)
    (v : V) {ls : List (Clause (liftedVar n b))}
    (hp : (liftedCNF (pebblingCNF G t e) b).IsProof ls)
    (hprev : ∀ u, G.Adj u v → Forced e b ls u) :
    ∃ L, (liftedCNF (pebblingCNF G t e) b).IsProof L ∧ ls ⊆ L ∧
      L.length ≤ ls.length + 2 ^ ((k + 1) * (b + 2 ^ b) + 1) ∧ Forced e b L v := by
  classical
  let P := {u | G.Adj u v}.toFinset
  let T := P.biUnion fun u => block b (e u)
  have hP : #P ≤ k := by
    unfold P
    rw [Set.toFinset_card]
    simpa only [Set.ncard_ofPred, Nat.card_eq_fintype_card] using! hk v
  have ht : #T ≤ k * (b + 2 ^ b) := by
    refine card_biUnion_le.trans ?_
    simp only [card_block, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hP
  have h (σ) (hσ : read b σ (e v) = false) :
      ∃ c, (c ∈ liftedCNF (pebblingCNF G t e) b ∨ c ∈ ls) ∧
        Blocks c (T ∪ block b (e v)) σ := by
    by_cases hall : ∀ u, G.Adj u v → read b σ (e u) = true
    · have he := (pebblingRule_eval G t e (some v) (read b σ)).mpr ⟨hσ, hall⟩
      obtain ⟨d, hd, hv, hs⟩ := local_falsified _
        ((mem_pebblingCNF G t e _).mpr ⟨some v, rfl⟩) σ he
      refine ⟨d, .inl hd, fun l hl => ⟨?_, (Clause.eval_eq_false_iff _ _).mp hv l hl⟩⟩
      obtain ⟨i, hi, hli⟩ := mem_biUnion.mp (hs l hl)
      simp only [pebblingRule, List.map_cons, List.mem_toFinset, List.mem_cons,
        List.map_map, List.mem_map, Function.comp_apply, mem_toList] at hi
      rcases hi with rfl | ⟨u, hu, rfl⟩
      · exact mem_union_right _ hli
      · exact mem_union_left _ (mem_biUnion.mpr ⟨u, hu, hli⟩)
    · push Not at hall
      obtain ⟨u, hu, hfalse⟩ := hall
      obtain ⟨c, hc, hblock⟩ := hprev u hu σ (Bool.eq_false_iff.mpr hfalse)
      refine ⟨c, .inr hc, fun l hl => ?_⟩
      obtain ⟨hm, he⟩ := hblock _ hl
      exact ⟨mem_union_left _ (mem_biUnion.mpr ⟨u, by simpa [P] using hu, hm⟩), he⟩
  obtain ⟨L, hL, hsub, hlen, hforce⟩ := block_all T (block b (e v)) (fun σ => read b σ (e v))
    hp (fun _ _ => read_eq_of_agree b (e v)) h
  refine ⟨L, hL, hsub, hlen.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) ?_) _),
    hforce⟩
  rw [card_block, Nat.add_mul, one_mul]
  omega

/-- Every index-lifted pebbling CNF on an acyclic graph of indegree at most `k`
has a Resolution refutation with at most `2 ^ ((k+1) * (b+2^b) + 1)` lines per
original clause. The proof uses no weakening and no auxiliary variables. -/
public theorem refutableInSize_lifted_pebblingCNF (hw : WellFounded G.Adj)
    (hk : ∀ v, {u | G.Adj u v}.ncard ≤ k) (b : ℕ) :
    (liftedCNF (pebblingCNF G t e) b).RefutableInSize
      ((n + 1) * 2 ^ ((k + 1) * (b + 2 ^ b) + 1)) := by
  classical
  let φ := liftedCNF (pebblingCNF G t e) b
  let C := 2 ^ ((k + 1) * (b + 2 ^ b) + 1)
  have aux (m : ℕ) (U : Finset V) (hu : U.card = m) (ls : List (Clause (liftedVar n b)))
      (hp : φ.IsProof ls) (hd : ∀ v ∉ U, Forced e b ls v) :
      ∃ L, φ.IsProof L ∧ L.length ≤ ls.length + m * C ∧ ∀ v, Forced e b L v := by
    induction m generalizing U ls with
    | zero =>
      rw [card_eq_zero.mp hu] at hd
      exact ⟨ls, hp, by simp, fun v => hd v (notMem_empty _)⟩
    | succ m ih =>
      have hne : (U : Set V).Nonempty := (card_pos.mp (by omega : 0 < U.card)).to_set
      obtain ⟨v, hv, hmin⟩ := hw.has_min (U : Set V) hne
      obtain ⟨L, hL, hsub, hl, hforce⟩ := force_vertex G t e b hk v hp
        (fun u huv => hd u (fun hu => hmin u hu huv))
      obtain ⟨M, hM, hm, hall⟩ := ih (U.erase v)
        (by rw [card_erase_of_mem hv]; omega) L hL (by
          intro u h
          by_cases he : u = v
          · exact he.symm ▸ hforce
          · intro σ hσ
            obtain ⟨c, hc, hb⟩ := hd u (fun p => h (mem_erase.mpr ⟨he, p⟩)) σ hσ
            exact ⟨c, hsub hc, hb⟩)
      refine ⟨M, hM, ?_, hall⟩
      change L.length ≤ ls.length + C at hl
      rw [Nat.succ_mul]
      omega
  obtain ⟨L, hL, hl, hall⟩ := aux n univ
    (by rw [card_univ, Fintype.card_congr e, Fintype.card_fin]) [] .nil (by simp)
  obtain ⟨M, hM, _, hm, c, hc, hb⟩ := block_pattern (block b (e t)) ∅ (fun _ => false) hL
    (by simp) (by
      intro σ _
      rw [union_empty]
      cases hσ : read b σ (e t) with
      | false =>
        obtain ⟨d, hd, hblock⟩ := hall t σ hσ
        exact ⟨d, .inr hd, hblock⟩
      | true =>
        have he := (pebblingRule_eval G t e none (read b σ)).mpr hσ
        obtain ⟨d, hd, hv, hs⟩ := local_falsified _
          ((mem_pebblingCNF G t e _).mpr ⟨none, rfl⟩) σ he
        refine ⟨d, .inl hd, fun l hl => ⟨?_, (Clause.eval_eq_false_iff _ _).mp hv l hl⟩⟩
        simpa [pebblingRule] using hs l hl)
  have hc' : c = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun _ h => notMem_empty _ (hb _ h).1
  refine ⟨M, hM, hc' ▸ hc, ?_⟩
  have hs : 2 ^ ((block b (e t)).card + 1) ≤ C := by
    unfold C
    rw [card_block]
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.le_mul_of_pos_left _ (by omega)))
  change M.length ≤ (n + 1) * C
  rw [Nat.succ_mul]
  simp only [List.length_nil, zero_add] at hl
  omega

end Cslib.Pebbling
