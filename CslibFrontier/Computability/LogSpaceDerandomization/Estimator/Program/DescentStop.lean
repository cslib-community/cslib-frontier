/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentVisit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStep
import CslibFrontier.Foundations.Data.List.GetD

/-!
# The stop test of a visit of the descent tour as a procedure

A restoring visit of the descent tour stops right after the close of the record it opened: the
first pop node `pop rs ℓ n` with `m` records (`PositionDescent.stopAt`). The procedure `stopBody`
decides this from the packed node in the node register (`PositionDescent.pk`): the node is not a
start (its packing is not `0` modulo the radix), its tag is that of `pop`, and its numbers after
the tag, the group code and the number are exactly the `3 * m` numbers of `m` records, which two
drops of the encoded numbers check.

## Main definitions

* `PositionDescent.stopBody`: the stop test on the argument `[m]`.

## Main results

* `PositionDescent.stop_triple`: the stop test returns `stopAt m` of the node in the node
  register and leaves the global registers as they are.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls

attribute [-simp] List.getD_eq_getElem?_getD

namespace PositionDescent

/-- The value of the stop test from the residue `a` of the packing, the tag `t` and the encoded
numbers `d₁` after `3 + 3 * m` and `d₀` after `2 + 3 * m`: one if `a` is positive, `t = 5`,
`d₁ = 0` and `d₀` is positive, else zero. -/
def stopVal (a t d₁ d₀ : ℕ) : ℕ :=
  (1 - (1 - a)) * ((1 - (5 - t)) * (1 - (t - 5))) * ((1 - d₁) * (1 - (1 - d₀)))

/-- The stop test on the argument `[m]`, with the node register `node`, the radix `B` and the
primitives `nth` and `drop` of encoded lists. -/
def stopBody (node B nth drop : ℕ) : Stmt :=
  .seq (.load 1 node) <| .seq (.assign 2 (.mod (.reg 1) (.const B))) <|
  .seq (.assign 3 (.div (.reg 1) (.const (2 * B * B * B)))) <|
  .seq (.prim 4 nth [.const 0, .reg 3]) <|
  .seq (.prim 5 drop [.add (.const 3) (.mul (.const 3) (.reg 0)), .reg 3]) <|
  .seq (.prim 6 drop [.add (.const 2) (.mul (.const 3) (.reg 0)), .reg 3]) <|
  .assign 0 (.mul (.mul (.sub (.const 1) (.sub (.const 1) (.reg 2)))
    (.mul (.sub (.const 1) (.sub (.const 5) (.reg 4)))
      (.sub (.const 1) (.sub (.reg 4) (.const 5)))))
    (.mul (.sub (.const 1) (.reg 5)) (.sub (.const 1) (.sub (.const 1) (.reg 6)))))

theorem length_recNums (rs : List Record) : (recNums rs).length = 3 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [recNums, List.length_cons, ih]
    omega

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}

/-- **The value of the stop test** at a packed node is `stopAt m` of the node. -/
theorem stopVal_pk {B : ℕ} (hB : 7 ≤ B) (k : Node) (m : ℕ) :
    let E := D.pk root B k / (2 * B * B * B)
    stopVal (D.pk root B k % B) (Nums.nth 0 E) (Nums.drop (3 + 3 * m) E)
      (Nums.drop (2 + 3 * m) E) = (stopAt m k).toNat := by
  intro E
  by_cases hs : ∃ i, k = .start i
  · obtain ⟨i, rfl⟩ := hs
    simp [stopVal, pk_start_mod, stopAt]
  have hk : ∀ j, k ≠ .start j := fun j h => hs ⟨j, h⟩
  obtain ⟨hmod, hdiv⟩ := pk_mod_div (D := D) (root := root) hB hk
  simp only [E, hdiv, hmod, Nums.drop_enc, stopVal]
  rw [show 1 - (1 - (nc k + 1)) = 1 by omega, one_mul,
    Nums.nth_enc 0 _ (by cases k <;> simp [Node.nums])]
  cases k with
  | pop rs ℓ n =>
    have hl := length_recNums rs
    simp only [Node.nums, List.getElem_cons_zero, Nat.sub_self, stopAt]
    have k₁ : Nums.enc ((5 :: ℓ :: n :: recNums rs).drop (3 + 3 * m)) = 0 ↔ rs.length ≤ m := by
      rw [Nums.enc_eq_zero, List.drop_eq_nil_iff]
      simp only [List.length_cons, hl]
      omega
    have k₀ : Nums.enc ((5 :: ℓ :: n :: recNums rs).drop (2 + 3 * m)) = 0 ↔ rs.length < m := by
      rw [Nums.enc_eq_zero, List.drop_eq_nil_iff]
      simp only [List.length_cons, hl]
      omega
    generalize Nums.enc ((5 :: ℓ :: n :: recNums rs).drop (3 + 3 * m)) = d₁ at k₁
    generalize Nums.enc ((5 :: ℓ :: n :: recNums rs).drop (2 + 3 * m)) = d₀ at k₀
    by_cases h : rs.length = m
    · have h₁ : d₁ = 0 := k₁.mpr h.le
      have h₀ : 1 - (1 - d₀) = 1 := by
        have : d₀ ≠ 0 := fun e => absurd (k₀.mp e) (by omega)
        omega
      simp [h, h₁, h₀]
    · have hne := beq_eq_false_iff_ne.mpr h
      rcases Nat.lt_or_gt_of_ne h with h' | h'
      · have : 1 - (1 - d₀) = 0 := by
          have := k₀.mpr h'
          omega
        simp [this, hne]
      · have : 1 - d₁ = 0 := by
          have : d₁ ≠ 0 := fun e => absurd (k₁.mp e) (by omega)
          omega
        simp [this, hne]
  | start i => exact absurd rfl (hk i)
  | _ => simp [Node.nums, stopAt]

variable {P : WithCalls} {w : List Bool} {W G n s : ℕ} {g : List ℕ}

/-- **The stop test** on `[m]` returns `stopAt m` of the node packed in the node register and
leaves the global registers as they are, if the packing and `m` have at most `s` digits. -/
theorem stop_triple {B node inth idrop m : ℕ} {k : Node} (hB : 7 ≤ B)
    (hnth : PrimComputes P inth Nums.nth) (hdrop : PrimComputes P idrop Nums.drop)
    (hW : 8 * (2 * s + 1) ≤ W) (hg : width g ≤ G) (hnode : g.getD node 0 = D.pk root B k)
    (hpk : D.pk root B k < 2 ^ s) (hm : m < 2 ^ s) (hs : 0 < s) :
    P.Triple w W G n (· = (g, [m])) (stopBody node B inth idrop) fun x =>
      x.1 = g ∧ x.2.getD 0 0 = (stopAt m k).toNat := by
  set pk := D.pk root B k
  set E := pk / (2 * B * B * B)
  have hE : E ≤ pk := Nat.div_le_self _ _
  have hr₀ : Small 8 s [m] := ⟨by simp, by simp [hm]⟩
  refine Triple.load_seq_of_small (i := 1) (j := node) hW hg hr₀ (by omega)
    (by rw [hnode]; exact hpk) fun hr₁ => ?_
  rw [hnode] at hr₁ ⊢
  refine Triple.assign_seq_of_small hW hg hr₁ (i := 2) (by omega)
    (by simp only [Expr.eval, getD_write_self]; exact (Nat.mod_le _ _).trans_lt hpk)
    fun hr₂ => ?_
  refine Triple.assign_seq_of_small hW hg hr₂ (i := 3) (by omega)
    (by simpa [Expr.eval, getD_write_self, getD_write_ne] using hE.trans_lt hpk) fun hr₃ => ?_
  refine Triple.prim_seq_of_small hW hg hr₃ (i := 4) (by omega)
    (by simpa [hnth, Expr.eval, getD_write_self, getD_write_ne, List.getD_cons_zero,
        List.getD_cons_succ, E] using
        ((Nums.nth_le _ _).trans hE).trans_lt hpk) fun hr₄ => ?_
  refine Triple.prim_seq_of_small hW hg hr₄ (i := 5) (by omega)
    (by simpa [hdrop, Expr.eval, getD_write_self, getD_write_ne, List.getD_cons_zero,
        List.getD_cons_succ, E] using
        ((Nums.drop_le _ _).trans hE).trans_lt hpk) fun hr₅ => ?_
  refine Triple.prim_seq_of_small hW hg hr₅ (i := 6) (by omega)
    (by simpa [hdrop, Expr.eval, getD_write_self, getD_write_ne, List.getD_cons_zero,
        List.getD_cons_succ, E] using
        ((Nums.drop_le _ _).trans hE).trans_lt hpk) fun hr₆ => ?_
  have hval := stopVal_pk (D := D) (root := root) hB k m
  simp only [stopVal] at hval
  have hev : ∀ r : List ℕ, r.getD 0 0 = m → r.getD 2 0 = pk % B → r.getD 4 0 = Nums.nth 0 E →
      r.getD 5 0 = Nums.drop (3 + 3 * m) E → r.getD 6 0 = Nums.drop (2 + 3 * m) E →
      Expr.eval r (.mul (.mul (.sub (.const 1) (.sub (.const 1) (.reg 2)))
        (.mul (.sub (.const 1) (.sub (.const 5) (.reg 4)))
          (.sub (.const 1) (.sub (.reg 4) (.const 5)))))
        (.mul (.sub (.const 1) (.reg 5)) (.sub (.const 1) (.sub (.const 1) (.reg 6))))) =
        (stopAt m k).toNat := by
    intro r h0 h2 h4 h5 h6
    simp only [Expr.eval, h2, h4, h5, h6]
    exact hval
  refine Triple.assign_of_small hW hg hr₆ (i := 0) (by omega) ?_ fun _ => ⟨rfl, ?_⟩
  · rw [hev]
    · exact (Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow_iff.mpr hs.ne')
    all_goals simp [getD_write_ne, getD_write_self, hnth, hdrop, Expr.eval, List.getD_cons_zero,
      List.getD_cons_succ, E]
  · rw [getD_write_self, hev]
    all_goals simp [getD_write_ne, getD_write_self, hnth, hdrop, Expr.eval, List.getD_cons_zero,
      List.getD_cons_succ, E]

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
