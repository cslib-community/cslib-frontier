/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BergeRedei

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

/-!
# Camion's Theorem and Moon's Vertex-Pancyclicity Theorem for Tournaments

Zero-`Real` formalization of Camion's (1959) characterization of strongly connected finite
tournaments by directed Hamiltonian cycles and Moon's (1966) theorem that every strongly connected
tournament on `n ≥ 3` vertices is vertex-pancyclic (every vertex lies on a simple directed cycle
of every length `3 ≤ ℓ ≤ n`).

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.IsStronglyConnDigraph`: mutual reachability under
  `Relation.ReflTransGen`.
* `Cslib.Combinatorics.HamiltonianAndGallai.HasDirCycleOfLength`: existence of a nonempty simple
  directed cycle of length `ℓ`.
* `Cslib.Combinatorics.HamiltonianAndGallai.HasDirCycleThrough`: existence of a simple directed
  cycle of length `ℓ` containing a designated vertex `v`.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.camion_and_moon_tournament_iff`: combined statement of
  Camion's strong-connectivity characterization and Moon's vertex-pancyclicity theorem.

## Implementation notes

Moon's vertex-pancyclicity induction keeps the target vertex `v0` pinned at index `0` of a simple
directed `m`-cycle `C` (`m = d + 3`). Starting from a `3`-cycle built via two applications of
`exists_arc_out_of_subset`, each inductive step either inserts a mixed external vertex `x` between
an in-neighbor and out-neighbor along `C`, or (when every external vertex uniformly dominates or is
dominated by `C`) uses strong connectivity to find an arc `b → a` from the dominated class `B` to
the dominating class `A` and replaces `C[1]` by `[b, a]` while keeping `C[0] = v0`.

## References

* P. Camion, *Chemins et circuits hamiltoniens des graphes complets*, C. R. Acad. Sci. Paris
  **249** (1959), 2151–2152.
* J. W. Moon, *On subtournaments of a tournament*, Canad. Math. Bull. **9** (1966), no. 3,
  297–301.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

universe u

/-- Strong connectivity of a directed relation `T`: every vertex reaches every vertex. -/
@[expose] def IsStronglyConnDigraph {V : Type u} (T : V → V → Prop) : Prop :=
  ∀ u v : V, Relation.ReflTransGen T u v

/-- Existence of a nonempty simple directed cycle of length `ℓ` in `T`. -/
@[expose] def HasDirCycleOfLength {V : Type u} (T : V → V → Prop) (ℓ : ℕ) : Prop :=
  ∃ (l : List V) (hlen : l.length = ℓ), l ≠ [] ∧ l.Nodup ∧
    ∀ i : Fin ℓ, T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (l[(i.val + 1) % ℓ]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

/-- Existence of a simple directed cycle of length `ℓ` passing through vertex `v` in `T`. -/
@[expose] def HasDirCycleThrough {V : Type u} (T : V → V → Prop) (v : V) (ℓ : ℕ) : Prop :=
  ∃ (l : List V) (hlen : l.length = ℓ), v ∈ l ∧ l.Nodup ∧
    ∀ i : Fin ℓ, T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      (l[(i.val + 1) % ℓ]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm))

private lemma exists_arc_out_of_subset {V : Type u} (T : V → V → Prop)
    (hconn : IsStronglyConnDigraph T) {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ v, v ∉ S ∧ T u v := by
  have hreach := hconn a b
  induction hreach with
  | refl => exact False.elim (hb ha)
  | @tail y z _ hyz ih =>
    by_cases hy : y ∈ S
    · exact ⟨y, hy, z, hb, hyz⟩
    · exact ih hy

/-- **Camion's theorem and Moon's vertex-pancyclicity theorem** (Camion 1959; Moon 1966,
Theorem 1; exact locators not verified offline): a finite tournament on at least `3` vertices is
strongly connected iff it has a directed Hamiltonian cycle, and in that case every vertex `v`
belongs to a simple directed cycle of every length `3 ≤ ℓ ≤ Fintype.card V`. -/
theorem camion_and_moon_tournament_iff {V : Type u} [Fintype V]
    (T : V → V → Prop) (hT : IsTournament T) (hcard : 3 ≤ Fintype.card V) :
    (IsStronglyConnDigraph T ↔ HasDirCycleOfLength T (Fintype.card V)) ∧
      (IsStronglyConnDigraph T →
        ∀ (v : V) (ℓ : ℕ), 3 ≤ ℓ → ℓ ≤ Fintype.card V → HasDirCycleThrough T v ℓ) := by
  classical
  -- Phase 1: prove Moon's vertex-pancyclicity by induction on `d = ℓ - 3`, pinning `v0` at index 0.
  have hmoon : IsStronglyConnDigraph T →
      ∀ (v0 : V) (ℓ : ℕ), 3 ≤ ℓ → ℓ ≤ Fintype.card V → HasDirCycleThrough T v0 ℓ := by
    intro hconn v0 ℓ h3 hle
    suffices h : ∀ d : ℕ, d + 3 ≤ Fintype.card V →
        ∃ (l : List V) (hlen : l.length = d + 3),
          l[0]'(by omega) = v0 ∧ l.Nodup ∧
            ∀ i : Fin (d + 3), T (l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
              (l[(i.val + 1) % (d + 3)]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)) by
      obtain ⟨l, hlen, hl0, hnd, hadj⟩ := h (ℓ - 3) (by omega)
      have heq : ℓ - 3 + 3 = ℓ := by omega
      rw [← heq]
      exact ⟨l, hlen, hl0 ▸ List.getElem_mem (by omega), hnd, hadj⟩
    intro d
    induction d with
    | zero =>
      intro _
      -- Base case `ℓ = 3`: extract a directed triangle `[v0, x, y]` via two cut-leaving arcs.
      have hw_ex : ∃ w0 : V, w0 ≠ v0 := by
        have hpos : 0 < ((Finset.univ : Finset V).erase v0).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]
          omega
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hpos
        exact ⟨w0, (Finset.mem_erase.mp hw0).left⟩
      obtain ⟨w0, hw0⟩ := hw_ex
      obtain ⟨u1, hu1, x0, hx0, hux0⟩ :=
        exists_arc_out_of_subset T hconn (S := {v0}) (Set.mem_singleton v0) hw0
      rw [Set.mem_singleton_iff] at hu1
      rw [hu1] at hux0
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        exists_arc_out_of_subset T hconn (S := {z : V | T v0 z}) hux0 (hT.irrefl v0)
      have hyne : y ≠ v0 := fun heq => by
        rw [heq] at hxy
        exact ((hT.complete v0 x (fun h => hT.irrefl v0 (h ▸ hx))).mp hx) hxy
      have hyv0 : T y v0 := (hT.complete y v0 hyne).mpr hy
      have hxv0 : x ≠ v0 := fun h => hT.irrefl v0 (h ▸ hx)
      have hxyne : x ≠ y := fun h => hT.irrefl x (h ▸ hxy)
      refine ⟨[v0, x, y], rfl, rfl, ?_, fun i => ?_⟩
      · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨hxv0.symm, hyne.symm⟩, hxyne⟩
      · fin_cases i
        · exact hx
        · exact hxy
        · exact hyv0
    | succ d ih =>
      intro hle
      obtain ⟨C, hClen, hC0v, hCnd, hCadj⟩ := ih (by omega)
      set m := d + 3 with hm
      have h3m : 3 ≤ m := by omega
      have hCadj_wrap : T (C[m - 1]'(by omega)) (C[0]'(by omega)) := by
        have h := hCadj ⟨m - 1, by omega⟩
        have hmodm : (m - 1 + 1) % m = 0 := by
          have hsum : m - 1 + 1 = m := by omega
          rw [hsum, Nat.mod_self]
        simpa only [← hm, hmodm] using h
      have hCadj_step : ∀ j (hj : j + 1 < m), T (C[j]'(by omega)) (C[j + 1]'(by omega)) := by
        intro j hj
        have h := hCadj ⟨j, by omega⟩
        have hmodm : (j + 1) % m = j + 1 := Nat.mod_eq_of_lt hj
        simpa only [← hm, hmodm] using h
      have hC'_tail_adj : ∀ (C' : List V) (hC'len : C'.length = m + 1) (t0 : ℕ),
          1 ≤ t0 →
          C'[0]'(by omega) = C[0]'(by omega) →
          (∀ t (ht1 : t0 ≤ t) (ht2 : t < m + 1), C'[t]'(by omega) = C[t - 1]'(by omega)) →
          ∀ i : Fin (m + 1), t0 ≤ i.val →
            T (C'[i.val]'(by omega))
              (C'[(i.val + 1) % (m + 1)]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega))
                hC'len.symm)) := by
        intro C' hC'len t0 ht0 hC'0_eq hshift i hi0
        have hilt := i.isLt
        by_cases hlast : i.val = m
        · have hmod : (i.val + 1) % (m + 1) = 0 := by
            have hsum : i.val + 1 = m + 1 := by omega
            rw [hsum, Nat.mod_self]
          have g1 : C'[i.val]'(by omega) = C[m - 1]'(by omega) := by
            rw [hshift i.val hi0 hilt]
            congr 1
            omega
          have g2 : C'[(i.val + 1) % (m + 1)]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega))
              hC'len.symm) = C[0]'(by omega) := by
            simpa only [hmod] using hC'0_eq
          rw [g1, g2]
          exact hCadj_wrap
        · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have g1 : C'[i.val]'(by omega) = C[i.val - 1]'(by omega) := hshift i.val hi0 hilt
          have g2 : C'[(i.val + 1) % (m + 1)]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega))
              hC'len.symm) = C[i.val]'(by omega) := by
            simp only [hmod]
            exact hshift (i.val + 1) (by omega) (by omega)
          rw [g1, g2]
          simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] using
            hCadj_step (i.val - 1) (by omega)
      have hex_out : ∃ x : V, x ∉ C := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ C.toFinset := fun x _ =>
          List.mem_toFinset.mpr (hall x)
        have hle' := Finset.card_le_card hsub
        rw [Finset.card_univ, List.toFinset_card_of_nodup hCnd, hClen] at hle'
        omega
      by_cases hmixed : ∃ x : V, x ∉ C ∧
          (∃ i : Fin m, T (C[i.val]'(by omega)) x) ∧
          (∃ j : Fin m, T x (C[j.val]'(by omega)))
      · -- Case 1: some outside vertex `x` has both an in-neighbor and an out-neighbor on `C`.
        obtain ⟨x, hxC, ⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := hmixed
        have hex_k : ∃ k : Fin m,
            T (C[k.val]'(by omega)) x ∧
            T x (C[(k.val + 1) % m]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hClen.symm)) := by
          by_contra hnone
          push Not at hnone
          have hall : ∀ t : ℕ, T (C[(i0.val + t) % m]'(Nat.lt_of_lt_of_eq
              (Nat.mod_lt _ (by omega)) hClen.symm)) x := by
            intro t
            induction t with
            | zero =>
              have hmod : (i0.val + 0) % m = i0.val := by
                rw [Nat.add_zero, Nat.mod_eq_of_lt i0.isLt]
              convert hi0 using 2
            | succ t iht =>
              have hnot := hnone ⟨(i0.val + t) % m, Nat.mod_lt _ (by omega)⟩
              have hnot_next : ¬ T x (C[((i0.val + t) % m + 1) % m]'(Nat.lt_of_lt_of_eq
                  (Nat.mod_lt _ (by omega)) hClen.symm)) :=
                fun h => hnot iht h
              have hne_cx : C[((i0.val + t) % m + 1) % m]'(Nat.lt_of_lt_of_eq
                  (Nat.mod_lt _ (by omega)) hClen.symm) ≠ x :=
                fun h => hxC (h ▸ List.getElem_mem _)
              have hTnext := (hT.complete _ x hne_cx).mpr hnot_next
              have hmod : (i0.val + (t + 1)) % m = ((i0.val + t) % m + 1) % m := by
                symm
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              convert hTnext using 2
          have hstep := hall (m - i0.val + j0.val)
          have hmod : (i0.val + (m - i0.val + j0.val)) % m = j0.val := by
            have hi0lt := i0.isLt
            have hsum : i0.val + (m - i0.val + j0.val) = m + j0.val := by omega
            rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt j0.isLt]
          have hTjx : T (C[j0.val]'(by omega)) x := by
            have heq : C[(i0.val + (m - i0.val + j0.val)) % m]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (by omega)) hClen.symm) = C[j0.val]'(by omega) := by
              congr 1
            rwa [heq] at hstep
          have hne_jx : C[j0.val]'(by omega) ≠ x := fun h => hxC (h ▸ List.getElem_mem _)
          exact ((hT.complete _ x hne_jx).mp hTjx) hj0
        obtain ⟨k, hk1, hk2⟩ := hex_k
        let C' : List V := C.take (k.val + 1) ++ x :: C.drop (k.val + 1)
        have hC'len : C'.length = m + 1 := by
          have hklt := k.isLt
          simp only [C', List.length_append, List.length_cons, List.length_take, List.length_drop,
            hClen]
          omega
        have hC'nd : C'.Nodup := by
          have hsplit : C = C.take (k.val + 1) ++ C.drop (k.val + 1) :=
            (List.take_append_drop (k.val + 1) C).symm
          have hCnd' := hCnd
          rw [hsplit, List.nodup_append] at hCnd'
          rw [List.nodup_append]
          refine ⟨hCnd'.left, List.nodup_cons.mpr ⟨fun hx => hxC (List.mem_of_mem_drop hx),
            hCnd'.right.left⟩, fun a ha b hb hab => ?_⟩
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact hxC (hab ▸ List.mem_of_mem_take ha)
          · exact hCnd'.right.right a ha b hb hab
        have hC'0 : C'[0]'(by omega) = v0 := by
          simp only [C']
          have hpos : 0 < (C.take (k.val + 1)).length := by
            rw [List.length_take, hClen]
            omega
          rw [List.getElem_append_left hpos, List.getElem_take]
          exact hC0v
        refine ⟨C', hC'len, hC'0, hC'nd, fun i => ?_⟩
        have hilt := i.isLt
        have hklt := k.isLt
        have htlen : (C.take (k.val + 1)).length = k.val + 1 := by
          rw [List.length_take, hClen]
          omega
        by_cases h1 : i.val < k.val
        · have hmod : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have g1 : C'[i.val]'(by omega) = C[i.val]'(by omega) := by
            simp only [C']
            rw [List.getElem_append_left (by omega), List.getElem_take]
          have g2 : C'[(i.val + 1) % (m + 1)]'(by omega) = C[i.val + 1]'(by omega) := by
            simp only [C', hmod]
            rw [List.getElem_append_left (by omega), List.getElem_take]
          rw [g1, g2]
          have h := hCadj ⟨i.val, by omega⟩
          dsimp only at h
          have hmodm : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simpa only [← hm, hmodm] using h
        · by_cases h2 : i.val = k.val
          · have hmod : (i.val + 1) % (m + 1) = k.val + 1 := by
              rw [h2, Nat.mod_eq_of_lt (by omega)]
            have g1 : C'[i.val]'(by omega) = C[k.val]'(by omega) := by
              simp only [C']
              rw [List.getElem_append_left (by omega), List.getElem_take]
              congr 1
            have g2 : C'[(i.val + 1) % (m + 1)]'(by omega) = x := by
              simp only [C', hmod]
              rw [List.getElem_append_right (by omega)]
              have hsub : k.val + 1 - (C.take (k.val + 1)).length = 0 := by omega
              simp only [hsub, List.getElem_cons_zero]
            rw [g1, g2]
            exact hk1
          · by_cases h3 : i.val = k.val + 1
            · have g1 : C'[i.val]'(by omega) = x := by
                simp only [C']
                rw [List.getElem_append_right (by omega)]
                have hsub : i.val - (C.take (k.val + 1)).length = 0 := by omega
                simp only [hsub, List.getElem_cons_zero]
              by_cases hlast : k.val + 1 = m
              · have hmod : (i.val + 1) % (m + 1) = 0 := by
                  have hsum : i.val + 1 = m + 1 := by omega
                  rw [hsum, Nat.mod_self]
                have g2 : C'[(i.val + 1) % (m + 1)]'(by omega) = C[0]'(by omega) := by
                  simp only [C', hmod]
                  rw [List.getElem_append_left (by omega), List.getElem_take]
                rw [g1, g2]
                have hmodm : (k.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
                simpa only [hmodm] using hk2
              · have hmod : (i.val + 1) % (m + 1) = k.val + 2 := by
                  have hsum : i.val + 1 = k.val + 2 := by omega
                  rw [hsum, Nat.mod_eq_of_lt (by omega)]
                have g2 : C'[(i.val + 1) % (m + 1)]'(by omega) = C[k.val + 1]'(by omega) := by
                  simp only [C', hmod]
                  rw [List.getElem_append_right (by omega)]
                  have hsub : k.val + 2 - (C.take (k.val + 1)).length = 1 := by omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
                rw [g1, g2]
                have hmodm : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
                simpa only [hmodm] using hk2
            · refine hC'_tail_adj C' hC'len (k.val + 2) (by omega) (hC'0.trans hC0v.symm)
                (fun t ht1 ht2 => by
                  simp only [C']
                  rw [List.getElem_append_right (by omega)]
                  have hsub : t - (C.take (k.val + 1)).length = (t - 1 - (k.val + 1)) + 1 := by
                    omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
                  congr 1
                  omega)
                i (by omega)
      · -- Case 2: outside vertices partition into dominators `A` and dominated vertices `B`.
        let A : Set V := {x : V | x ∉ C ∧ ∀ c ∈ C, T x c}
        let B : Set V := {x : V | x ∉ C ∧ ∀ c ∈ C, T c x}
        have hpart : ∀ x : V, x ∉ C → x ∈ A ∨ x ∈ B := by
          intro x hxC
          by_cases hex : ∃ i : Fin m, T (C[i.val]'(by omega)) x
          · right
            refine ⟨hxC, fun c hc => ?_⟩
            obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hc
            have hnot : ¬ T x (C[j]'hjlt) := fun htx =>
              hmixed ⟨x, hxC, hex, ⟨⟨j, by omega⟩, htx⟩⟩
            have hne : C[j]'hjlt ≠ x := fun h => hxC (h ▸ List.getElem_mem hjlt)
            exact (hT.complete _ x hne).mpr hnot
          · left
            refine ⟨hxC, fun c hc => ?_⟩
            obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hc
            have hnot : ¬ T (C[j]'hjlt) x := fun h => hex ⟨⟨j, by omega⟩, h⟩
            have hne : x ≠ C[j]'hjlt := fun h => hxC (h.symm ▸ List.getElem_mem hjlt)
            exact (hT.complete x _ hne).mpr hnot
        obtain ⟨x0, hx0⟩ := hex_out
        have hC0 : C[0]'(by omega) ∈ C := List.getElem_mem (by omega)
        obtain ⟨c1, hc1, b0, hb0C, hc1b0⟩ :=
          exists_arc_out_of_subset T hconn (S := {v : V | v ∈ C}) hC0 hx0
        have hb0B : b0 ∈ B := by
          rcases hpart b0 hb0C with hA | hB
          · exfalso
            have hne : b0 ≠ c1 := fun h => hb0C (h ▸ hc1)
            exact ((hT.complete b0 c1 hne).mp (hA.right c1 hc1)) hc1b0
          · exact hB
        have hC0notB : C[0]'(by omega) ∉ B := fun h => h.left hC0
        obtain ⟨b, hbB, a, haNotB, hba⟩ :=
          exists_arc_out_of_subset T hconn (S := B) hb0B hC0notB
        have haNotC : a ∉ C := fun haC => by
          have hne : a ≠ b := fun h => hbB.left (h ▸ haC)
          exact ((hT.complete a b hne).mp (hbB.right a haC)) hba
        have haA : a ∈ A := (hpart a haNotC).resolve_right haNotB
        have hne_ba : b ≠ a := fun h => hT.irrefl b (h ▸ hba)
        -- Splice `b → a` in place of `C[1]`, producing `[C[0], b, a] ++ C.drop 2`.
        let C' : List V := C[0]'(by omega) :: b :: a :: C.drop 2
        have hC'len : C'.length = m + 1 := by
          simp only [C', List.length_cons, List.length_drop, hClen]
          omega
        have hC'nd : C'.Nodup := by
          have hdrop_nd : (C.drop 2).Nodup := hCnd.drop
          have hc0_not_drop : C[0]'(by omega) ∉ C.drop 2 := by
            intro hmem
            obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp hmem
            rw [List.getElem_drop] at hjEq
            have hinj := List.nodup_iff_injective_getElem.mp hCnd
            have hltC : 2 + j < C.length := by
              rw [List.length_drop] at hjlt
              omega
            have heq := congrArg Fin.val (hinj (a₁ := ⟨2 + j, hltC⟩) (a₂ := ⟨0, by omega⟩) hjEq)
            dsimp only at heq
            omega
          simp only [C', List.nodup_cons, List.mem_cons, not_or]
          refine ⟨⟨fun h => hbB.left (h ▸ hC0), fun h => haA.left (h ▸ hC0), hc0_not_drop⟩,
            ⟨hne_ba, fun h => hbB.left (List.mem_of_mem_drop h)⟩,
            ⟨fun h => haA.left (List.mem_of_mem_drop h), hdrop_nd⟩⟩
        refine ⟨C', hC'len, hC0v, hC'nd, fun i => ?_⟩
        have hilt := i.isLt
        by_cases h0 : i.val = 0
        · have g1 : C'[i.val]'(by omega) = C[0]'(by omega) := by
            simp only [C', h0, List.getElem_cons_zero]
          have g2 : C'[(i.val + 1) % (m + 1)]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega))
              hC'len.symm) = b := by
            have hmod : (i.val + 1) % (m + 1) = 1 := by
              rw [h0]
              exact Nat.mod_eq_of_lt (by omega)
            simp only [C', hmod, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [g1, g2]
          exact hbB.right _ hC0
        · by_cases h1 : i.val = 1
          · have g1 : C'[i.val]'(by omega) = b := by
              simp only [C', h1, List.getElem_cons_succ, List.getElem_cons_zero]
            have g2 : C'[(i.val + 1) % (m + 1)]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega))
                hC'len.symm) = a := by
              have hmod : (i.val + 1) % (m + 1) = 2 := by
                rw [h1]
                exact Nat.mod_eq_of_lt (by omega)
              simp only [C', hmod, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [g1, g2]
            exact hba
          · by_cases h2 : i.val = 2
            · have g1 : C'[i.val]'(by omega) = a := by
                simp only [C', h2, List.getElem_cons_succ, List.getElem_cons_zero]
              have g2 : C'[(i.val + 1) % (m + 1)]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega))
                  hC'len.symm) = C[2]'(by omega) := by
                have hmod : (i.val + 1) % (m + 1) = 3 := by
                  rw [h2]
                  exact Nat.mod_eq_of_lt (by omega)
                simp only [C', hmod, List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
              rw [g1, g2]
              exact haA.right _ (List.getElem_mem (by omega))
            · refine hC'_tail_adj C' hC'len 3 (by omega) rfl
                (fun t ht1 ht2 => by
                  have hidx : C'[t]'(by omega) = C'[(t - 3) + 3]'(by omega) := by
                    congr 1
                    omega
                  rw [hidx]
                  simp only [C', List.getElem_cons_succ, List.getElem_drop]
                  congr 1
                  omega)
                i (by omega)
  -- Phase 2: deduce Camion's equivalence from Moon's theorem and cyclic reachability.
  refine ⟨⟨fun hconn => ?_, fun hham => ?_⟩, hmoon⟩
  · obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨l, hlen, hv0, hnd, hadj⟩ := hmoon hconn v0 (Fintype.card V) hcard le_rfl
    exact ⟨l, hlen, List.ne_nil_of_mem hv0, hnd, hadj⟩
  obtain ⟨l, hlen, _, hnd, hadj⟩ := hham
  have hmem : ∀ v : V, v ∈ l := by
    have htoF : l.toFinset = Finset.univ :=
      Finset.eq_univ_of_card l.toFinset ((List.toFinset_card_of_nodup hnd).trans hlen)
    intro v
    exact List.mem_toFinset.mp (htoF ▸ Finset.mem_univ v)
  intro u v
  obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp (hmem u)
  obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp (hmem v)
  set n := Fintype.card V with hn
  have hsteps : ∀ t : ℕ, Relation.ReflTransGen T (l[i]'hilt)
      (l[(i + t) % n]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hlen.symm)) := by
    intro t
    induction t with
    | zero =>
      have hmod : (i + 0) % n = i := by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      have heq : l[(i + 0) % n]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hlen.symm) =
          l[i]'hilt := by
        congr 1
      rw [heq]
    | succ t iht =>
      have hstep := hadj ⟨(i + t) % n, Nat.mod_lt _ (by omega)⟩
      dsimp only at hstep
      have hmod : ((i + t) % n + 1) % n = (i + (t + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      refine iht.tail ?_
      have heq : l[(i + (t + 1)) % n]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hlen.symm) =
          l[((i + t) % n + 1) % n]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hlen.symm) := by
        congr 1
        exact hmod.symm
      rw [heq]
      exact hstep
  have hreach := hsteps (n - i + j)
  have hmod : (i + (n - i + j)) % n = j := by
    have hsum : i + (n - i + j) = n + j := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have heq : l[(i + (n - i + j)) % n]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hlen.symm) =
      l[j]'hjlt := by
    congr 1
  rwa [heq] at hreach

end Cslib.Combinatorics.HamiltonianAndGallai
