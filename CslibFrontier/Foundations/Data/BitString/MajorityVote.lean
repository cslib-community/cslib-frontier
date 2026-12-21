/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Threshold

/-!
# Majority votes with faulty voters

Two facts about the strict majority `BitString.strictMajorityOn s vote` of the votes in a finite
set `s`, used by majority-vote arguments such as Byzantine agreement: it depends only on the votes
in `s` (`BitString.strictMajorityOn_congr`), and it is `v` when every vote outside a set `F` of
faulty voters is `v` and the voters in `s` outside `F` are more than half of `s`
(`BitString.strictMajorityOn_eq_of_forall_notMem`). The faulty set `F` need not lie in `s`.

## Main results

* `Cslib.BitString.strictMajorityOn_congr`: the majority depends only on the votes in `s`.
* `Cslib.BitString.strictMajorityOn_eq_of_forall_notMem`: a strict majority of correct voters
  determines the outcome.
* `Cslib.BitString.pow_mul_card_strictMajority_ne_le`: pure-`ℕ` binomial tail bound for
  `strictMajority` error amplification over `m` independent samples.
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*}

/-- `strictMajorityOn` depends only on the votes in `s`. -/
theorem strictMajorityOn_congr {s : Finset ι} {f g : ι → Bool} (h : ∀ i ∈ s, f i = g i) :
    strictMajorityOn s f = strictMajorityOn s g := by
  unfold strictMajorityOn
  rw [Finset.filter_congr fun i hi => by rw [h i hi]]

/-- The strict majority of `s` is `v` if every vote in `s` outside `F` is `v` and these votes are
more than half of `s`. -/
theorem strictMajorityOn_eq_of_forall_notMem {s F : Finset ι} {vote : ι → Bool} {v : Bool}
    (hv : ∀ j ∈ s, j ∉ F → vote j = v) (h : s.card / 2 < s.card - F.card) :
    strictMajorityOn s vote = v := by
  classical
  by_contra hne
  have h₁ := card_filter_eq_le_half_of_strictMajorityOn_ne s vote v hne
  have h₂ : s \ F ⊆ s.filter fun j => vote j = v := fun j hj =>
    Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hj).1, hv j (Finset.mem_sdiff.1 hj).1
      (Finset.mem_sdiff.1 hj).2⟩
  have h₃ := Finset.card_le_card h₂
  have h₄ := Finset.le_card_sdiff F s
  omega

/-- **Pure-`ℕ` strict-majority error amplification**: if `g : V → Bool` disagrees with `b` on at
most a `1 / c` fraction of `V`, then `strictMajority m` over `m` independent samples disagrees
with `b` on at most `m.choose (m - m / 2) / c ^ (m - m / 2)` of `V ^ m`. -/
theorem pow_mul_card_strictMajority_ne_le {V : Type*} [Fintype V]
    (g : V → Bool) (b : Bool) {c : ℕ} (hg : c * #{v | g v ≠ b} ≤ Fintype.card V) (m : ℕ) :
    c ^ (m - m / 2) * #{vs : Fin m → V | strictMajority m (fun s => g (vs s)) ≠ b} ≤
      m.choose (m - m / 2) * (Fintype.card V) ^ m := by
  classical
  set r := m - m / 2
  let B : Finset V := univ.filter fun v => g v ≠ b
  let sets : Finset (Finset (Fin m)) := powersetCard r (univ : Finset (Fin m))
  have hsub : (univ.filter fun vs : Fin m → V => strictMajority m (fun s => g (vs s)) ≠ b) ⊆
      sets.biUnion fun S => Fintype.piFinset fun s : Fin m => if s ∈ S then B else univ := by
    intro vs hvs
    have hmaj : r ≤ #{s : Fin m | vs s ∈ B} := by
      simpa only [B, mem_filter, mem_univ, true_and] using
        le_card_ne_of_strictMajority_ne (mem_filter.1 hvs).2
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hmaj
    refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ S, hScard⟩,
      Fintype.mem_piFinset.2 fun s => ?_⟩
    split_ifs with hs
    · exact (mem_filter.1 (hSsub hs)).2
    · exact mem_univ _
  have hpi_card (S : Finset (Fin m)) (hS : S ∈ sets) :
      #(Fintype.piFinset fun s : Fin m => if s ∈ S then B else univ) =
        (#B) ^ r * (Fintype.card V) ^ (m - r) := by
    have hScard : #S = r := (mem_powersetCard.1 hS).2
    rw [Fintype.card_piFinset, ← prod_mul_prod_compl S]
    have h1 : ∏ s ∈ S, #(if s ∈ S then B else (univ : Finset V)) = (#B) ^ r :=
      (prod_congr (g := fun _ => #B) rfl fun s hs => by simp only [hs, ↓reduceIte]).trans
        (by rw [prod_const, hScard])
    have h2 : ∏ s ∈ Sᶜ, #(if s ∈ S then B else (univ : Finset V)) = (Fintype.card V) ^ (m - r) :=
      (prod_congr (g := fun _ => Fintype.card V) rfl fun s hs => by
          simp only [mem_compl.1 hs, ↓reduceIte, card_univ]).trans <| by
        rw [prod_const, card_compl, Fintype.card_fin, hScard]
    rw [h1, h2]
  have hBad : #{vs : Fin m → V | strictMajority m (fun s => g (vs s)) ≠ b} ≤
      m.choose r * ((#B) ^ r * (Fintype.card V) ^ (m - r)) :=
    ((card_le_card hsub).trans card_biUnion_le).trans_eq <|
      (sum_congr rfl hpi_card).trans <| by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  calc c ^ r * #{vs : Fin m → V | strictMajority m (fun s => g (vs s)) ≠ b}
      ≤ c ^ r * (m.choose r * ((#B) ^ r * (Fintype.card V) ^ (m - r))) :=
        Nat.mul_le_mul_left _ hBad
    _ = m.choose r * ((c * #B) ^ r * (Fintype.card V) ^ (m - r)) := by
        rw [mul_pow, mul_left_comm, mul_assoc]
    _ ≤ m.choose r * ((Fintype.card V) ^ r * (Fintype.card V) ^ (m - r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg r))
    _ = m.choose r * (Fintype.card V) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.sub_le m (m / 2))]

end Cslib.BitString
