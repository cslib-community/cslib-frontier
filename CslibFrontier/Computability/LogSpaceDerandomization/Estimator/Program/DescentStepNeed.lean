/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStep

/-!
# The need of the step of the descent tour

The step procedure of the descent tour (`PositionDescent.stepBody`) keeps no record in the frame
of a row call: the records stay in the node register, and the frame holds only the numbers that
name the group and line of the call, a tag and a token (`PositionDescent.sCall`). With the budgets
of the rows (`PositionDescent.Budgeted`), those numbers have at most `α` times the slack of the
group in digits (`PositionDescent.call_data`). So if the row procedure at a row needs at most `A`
times its budget plus a constant, less `β ≥ 32 α` times the slack of its group, the step needs at
most `A` times the budget of the root plus a constant (`PositionDescent.step_need_le`).

The calls nest: a row procedure may call the step again, at the same budget but a larger group
(the route of a group visits the next group through the tour), or at a lower budget (a child row).
`PositionDescent.need_le_of_calls` shows that such a nest of frames, each linear in the slack of
its group, has need `α·M − β·2^ℓ` plus a constant: the slacks of the same-budget chain double, so
they telescope, and a lower call has paid the slack of its group out of the budget.

The packing of a node bounds the width of the step (`PositionDescent.len_pk_le`,
`PositionDescent.len_enc_nums_le`), but not its budget.

## Main results

* `PositionDescent.len_pk_le`, `PositionDescent.len_enc_nums_le`: the digits of a packed node.
* `PositionDescent.call_data`: the row and group of the call at a legal node, and the digits of
  the numbers that the step passes.
* `PositionDescent.step_need_le`: the need of the step, by the budget of the root.
* `PositionDescent.need_le_of_calls`: the need of nested calls with frames linear in the slack.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls

namespace PositionDescent

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}
variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- The digits of the packing of a node: those of its encoded numbers, and three digits of `B`. -/
theorem len_pk_le {B : ℕ} (hB : 7 ≤ B) (k : Node) :
    Nums.len (D.pk root B k) ≤ Nums.len (Nums.enc k.nums) + 3 * Nums.len B + 1 := by
  refine Nums.len_le_of_lt_two_pow (lt_of_lt_of_le (pk_lt hB k) ?_)
  have hE := Nums.lt_two_pow_len (Nums.enc k.nums)
  have hBl := Nums.lt_two_pow_len B
  have h1 : B * B * B ≤ (2 ^ Nums.len B) ^ 3 := by
    rw [pow_three, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul hBl.le hBl.le) hBl.le
  calc 2 * B * B * B * (Nums.enc k.nums + 1)
      = 2 * (B * B * B) * (Nums.enc k.nums + 1) := by ring
    _ ≤ 2 * (2 ^ Nums.len B) ^ 3 * 2 ^ Nums.len (Nums.enc k.nums) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) (Nat.succ_le_of_lt hE)
    _ = 2 ^ (Nums.len (Nums.enc k.nums) + 3 * Nums.len B + 1) := by ring

theorem sum_len_recNums (rs : List Record) :
    ((recNums rs).map Nums.len).sum = (rs.map Record.bits).sum ∧
      (recNums rs).length = 3 * rs.length := by
  induction rs with
  | nil => simp [recNums]
  | cons r rs ih =>
    simp only [recNums, List.map_cons, List.sum_cons, List.length_cons, Record.bits,
      Nums.len_eq_size] at ih ⊢
    omega

/-- The digits of the numbers of a node: its binary digits and those of its tag. -/
theorem len_enc_nums_le (k : Node) :
    Nums.len (Nums.enc k.nums) ≤ 2 * k.bits + 9 * k.records.length + 18 := by
  refine (Nums.len_enc_le _).trans ?_
  have tag : ∀ t ≤ 5, Nums.len t ≤ 3 := fun t ht => Nums.len_le_of_lt_two_pow (by omega)
  cases k with
  | start i => simp [Node.nums, Node.bits, Node.own, Node.records, Nums.len_eq_size]
  | walk rs ℓ o | chosen rs ℓ o | pop rs ℓ o =>
    obtain ⟨h1, h2⟩ := sum_len_recNums rs
    simp only [Node.nums, List.map_cons, List.sum_cons, List.length_cons, h1, h2, Node.bits,
      Node.records, Node.own, Nums.len_eq_size] at tag ⊢
    have := tag 1; have := tag 2; have := tag 5
    omega
  | arrived rs r =>
    obtain ⟨h1, h2⟩ := sum_len_recNums rs
    simp only [Node.nums, List.map_cons, List.sum_cons, List.length_cons, h1, h2, Node.bits,
      Node.records, Node.own, Record.bits, Nums.len_eq_size] at tag ⊢
    have := tag 3
    omega
  | done rs =>
    obtain ⟨h1, h2⟩ := sum_len_recNums rs
    simp only [Node.nums, List.map_cons, List.sum_cons, List.length_cons, h1, h2, Node.bits,
      Node.records, Node.own, Nums.len_eq_size] at tag ⊢
    have := tag 4
    omega


/-- The row and the group code of the row procedure that the step calls at a legal node (or of
the row of its records), with the digits of the numbers that the step passes to it: at most `α`
times the slack of that group, or the digits of the ports at a start. -/
theorem call_data (hBud : D.Budgeted budget slack α) {nRow : List Record → ℕ → ℕ} {k : Node}
    (hk : D.NodeLegal root k) :
    ∃ rs c ℓ, D.row root rs = some c ∧ (stepNeed nRow k = nRow rs ℓ ∨ stepNeed nRow k = 0) ∧
      k.callBits ≤ α * slack c ℓ + Nat.size D.ports ∧ budget c ≤ budget root := by
  have hb : ∀ {rs c}, D.row root rs = some c → budget c ≤ budget root := fun hc => by
    have := length_add_budget_le (D := D) (root := root) hBud hc
    omega
  cases k with
  | start i =>
    exact ⟨[], root, 0, rfl, Or.inl rfl,
      (Nat.size_le_size (le_of_lt hk)).trans (Nat.le_add_left _ _), le_rfl⟩
  | walk rs ℓ o =>
    obtain ⟨-, c, hc, hℓ, ho⟩ := hk
    exact ⟨rs, c, ℓ, hc, Or.inl rfl, (hBud.walk_le hℓ ho).trans (Nat.le_add_right _ _), hb hc⟩
  | chosen rs ℓ e =>
    obtain ⟨-, c, hc, hℓ, he⟩ := hk
    exact ⟨rs, c, ℓ, hc, Or.inl rfl, (hBud.term_le hℓ he).trans (Nat.le_add_right _ _), hb hc⟩
  | arrived rs r =>
    obtain ⟨-, c, hc, hr⟩ := hk
    exact ⟨rs, c, r.code, hc, Or.inl rfl, (hBud.record_le hr).trans (Nat.le_add_right _ _),
      hb hc⟩
  | pop rs ℓ n =>
    obtain ⟨-, c, hc, hℓ, -, hn⟩ := hk
    exact ⟨rs, c, ℓ, hc, Or.inr rfl, (hBud.pop_le hℓ hn).trans (Nat.le_add_right _ _), hb hc⟩
  | done rs =>
    cases rs with
    | nil => exact ⟨[], root, 0, rfl, Or.inr rfl, Nat.zero_le _, le_rfl⟩
    | cons r rs =>
      obtain ⟨hs, hrow'⟩ := hk
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hrow'
      obtain ⟨l, hl, -⟩ := row_cons_eq_some.mp hc'
      obtain ⟨c, hc, -⟩ := lineAt_eq_some.mp hl
      exact ⟨rs, c, r.code, hc, Or.inl rfl,
        (hBud.record_le (hs.2 c hc)).trans (Nat.le_add_right _ _), hb hc⟩

/-- **The need of the step procedure**: if the row procedure at a row `c` and group code `ℓ` needs
at most `A` times the budget of `c` plus `cR`, less `β ≥ 32 α` times the slack of `ℓ`, then the
step at every legal node needs at most `A` times the budget of the root, plus a constant in the
digits of the ports and the tokens. The frame of a call is linear in the digits of the numbers
that the step passes, which the slack of the group pays; no record enters it. -/
theorem step_need_le (hBud : D.Budgeted budget slack α) {nRow : List Record → ℕ → ℕ}
    {β A cR : ℕ} (hnRow : ∀ {rs c ℓ}, D.row root rs = some c →
      nRow rs ℓ + β * slack c ℓ ≤ A * budget c + cR)
    (hβ : 32 * α ≤ β) {k : Node} (hk : D.NodeLegal root k) :
    16 * (2 * D.sCall k + 1) + 1 + stepNeed nRow k ≤
      A * budget root + cR + 32 * Nat.size D.ports + 32 * Nums.len D.tokens + 145 := by
  obtain ⟨rs, c, ℓ, hc, hst, hbits, hMc⟩ := call_data (nRow := nRow) hBud hk
  have hrow := hnRow (ℓ := ℓ) hc
  have hS : 32 * α * slack c ℓ ≤ β * slack c ℓ := Nat.mul_le_mul_right _ hβ
  have hA : A * budget c ≤ A * budget root := Nat.mul_le_mul_left A hMc
  have e : 32 * α * slack c ℓ = 32 * (α * slack c ℓ) := by ring
  simp only [sCall]
  rcases hst with h | h <;> rw [h] <;> omega

/-- **The need of nested calls.** Let `need M ℓ` be the need of a procedure at budget `M` and a
group with slack `2 ^ ℓ ≤ M`. Suppose that it holds a frame of at most `a·2^ℓ' + b` across a call
at the same budget and a larger group `ℓ' > ℓ` (`Same`: the route of a group, which visits the
next group through the tour and steps there), and a frame of at most `a·2^ℓ + b` across a call at
a budget `M' ≤ M − 2^ℓ` (`Low`: a child row, whose budget pays the slack of the group). Then
`need M ℓ + β·2^ℓ ≤ α·M + C`, if `β ≥ 2a + b`, `α ≥ β + a + b` and `C ≥ b`: the slacks of the
same-budget chain double, so its frames telescope, and the budget pays the lower calls. -/
theorem need_le_of_calls {α β a b C : ℕ} (need : ℕ → ℕ → ℕ) (Same : ℕ → ℕ → ℕ → Prop)
    (Low : ℕ → ℕ → ℕ → ℕ → Prop)
    (hsame : ∀ {M ℓ ℓ'}, Same M ℓ ℓ' → ℓ < ℓ' ∧ 2 ^ ℓ' ≤ M)
    (hlow : ∀ {M ℓ M' ℓ'}, Low M ℓ M' ℓ' → M' + 2 ^ ℓ ≤ M ∧ 2 ^ ℓ' ≤ M')
    (hneed : ∀ {M ℓ X}, 2 ^ ℓ ≤ M → b ≤ X →
      (∀ ℓ', Same M ℓ ℓ' → a * 2 ^ ℓ' + b + need M ℓ' ≤ X) →
      (∀ M' ℓ', Low M ℓ M' ℓ' → a * 2 ^ ℓ + b + need M' ℓ' ≤ X) → need M ℓ ≤ X)
    (hβ : 2 * a + b ≤ β) (hα : β + a + b ≤ α) (hC : b ≤ C) :
    ∀ M ℓ, 2 ^ ℓ ≤ M → need M ℓ + β * 2 ^ ℓ ≤ α * M + C := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro ℓ
  induction h : M - ℓ using Nat.strong_induction_on generalizing ℓ with
  | _ k ihk =>
  intro hℓ
  have hp : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hβM : β * 2 ^ ℓ ≤ α * M := Nat.mul_le_mul (by omega) hℓ
  have key := hneed (X := α * M + C - β * 2 ^ ℓ) hℓ (by omega)
    (fun ℓ' hs => by
      obtain ⟨hlt, hq⟩ := hsame hs
      have hlt' : ℓ' < M := lt_of_lt_of_le Nat.lt_two_pow_self hq
      have ih := ihk (M - ℓ') (by omega) ℓ' rfl hq
      have h2 : 2 * 2 ^ ℓ ≤ 2 ^ ℓ' := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hlt
      have : a * 2 ^ ℓ' + b + β * 2 ^ ℓ ≤ β * 2 ^ ℓ' := by nlinarith
      omega)
    (fun M' ℓ' hl => by
      obtain ⟨hM', hq⟩ := hlow hl
      have ih := ihM M' (by omega) ℓ' hq
      have : a * 2 ^ ℓ + b + α * M' + β * 2 ^ ℓ ≤ α * M := by nlinarith
      omega)
  omega

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
