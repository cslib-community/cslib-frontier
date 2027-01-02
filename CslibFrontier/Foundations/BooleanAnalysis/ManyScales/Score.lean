/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.SupportGrowth.Growth

/-!
# Lifetimes, durability and unions of supports of derivatives

Set the variables of a real multilinear polynomial `P` to `0` in rounds. Each variable has a
*lifetime*, the number of rounds that it survives. In round `j` only the variables of lifetime at
least `j` are left (`Cslib.BitString.Multilinear.atRound`), and the lifetimes that remain are
`Cslib.BitString.afterRounds j life`. Nothing in this file is random.

**Most rounds are good (Section 5.1).** Think of a staircase with room for `κ` variables on each
step, on which a variable may stand no higher than its lifetime. The *durability* of a set of
variables bounds the number of them that fit (`Cslib.BitString.durability`, equation (5.1)), and a
monomial *scores* its size plus its durability. The best score never rises from one round to the
next, and it falls by at least `κ` in every round that is not *good*
(`Cslib.BitString.IsGoodRound`, Definition 5.2), so at most `2 d / κ` of the rounds are not good
(`Cslib.BitString.card_not_isGoodRound_le`, Lemma 5.3).

**Unions of supports of derivatives (Section 5.2).** The derivatives by the variables of a durable
monomial are undone in steps, in order of lifetime. Step `b` may look only at the lifetimes that
exceed `b`, so it takes a union over all sets that could be what is left of the monomial
(`Cslib.BitString.derivUnion`, equation (5.2)). Each union lies in the cylinder of the next one
along the variables of lifetime exactly `b + 1`, and the last one lies in the support of the
polynomial (Lemma 5.4). The guesses of the durability that step `b` has to provide for are the
*admissible* ones (`Cslib.BitString.Admissible`, Definition 5.5), and there are at most `2 κ b`
of their unions (`Cslib.BitString.card_admissibleUnions_le`).

This is Sections 5.1 and 5.2 of [AnthropicCryptoNotes2026OrProbabilisticDegree].

## Main definitions

* `Cslib.BitString.afterRounds`, `Cslib.BitString.durability`, `Cslib.BitString.score`,
  `Cslib.BitString.bestScore`, `Cslib.BitString.IsGoodRound`,
  `Cslib.BitString.Multilinear.atRound`.
* `Cslib.BitString.candidates`, `Cslib.BitString.derivUnion`, `Cslib.BitString.Admissible`,
  `Cslib.BitString.admissibleUnions`.

## Main results

* `Cslib.BitString.card_not_isGoodRound_le`: **Lemma 5.3**.
* `Cslib.BitString.derivUnion_subset_cylinder`, `Cslib.BitString.derivUnion_subset_support`:
  **Lemma 5.4**.
* `Cslib.BitString.card_admissibleUnions_le`: few unions are admissible.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Sections 5.1 and 5.2][AnthropicCryptoNotes2026OrProbabilisticDegree]
-/

public section

namespace Cslib.BitString

open Finset Function

variable {ι : Type*} {κ D b : ℕ} {life life' : ι → ℕ} {S W : Finset ι}

/-- The lifetimes that remain after `j` rounds. Lifetimes of `j` or less all become `0`. -/
@[expose] def afterRounds (j : ℕ) (life : ι → ℕ) : ι → ℕ :=
  fun i => life i - j

theorem afterRounds_afterRounds (b j : ℕ) (life : ι → ℕ) :
    afterRounds b (afterRounds j life) = afterRounds (j + b) life :=
  funext fun _ => Nat.sub_sub _ _ _

theorem afterRounds_le (j : ℕ) (life : ι → ℕ) : afterRounds j life ≤ life :=
  fun _ => Nat.sub_le _ _

/-! ### Durability and scores -/

/-- **Equation (5.1).** The durability of `S`: for each height `c`, count the variables of `S`
whose lifetime exceeds `c`, plus `κ` for each of the `c` steps below. -/
@[expose] noncomputable def durability (κ : ℕ) (life : ι → ℕ) (S : Finset ι) : ℕ :=
  ⨅ c, #{i ∈ S | c < life i} + κ * c

theorem durability_le (κ : ℕ) (life : ι → ℕ) (S : Finset ι) (c : ℕ) :
    durability κ life S ≤ #{i ∈ S | c < life i} + κ * c :=
  Nat.sInf_le ⟨c, rfl⟩

theorem le_durability (h : ∀ c, D ≤ #{i ∈ S | c < life i} + κ * c) : D ≤ durability κ life S :=
  le_ciInf h

theorem durability_le_card (κ : ℕ) (life : ι → ℕ) (S : Finset ι) : durability κ life S ≤ #S :=
  (durability_le κ life S 0).trans (card_filter_le _ _)

theorem durability_mono (κ : ℕ) (hlife : life' ≤ life) (hW : W ⊆ S) :
    durability κ life' W ≤ durability κ life S :=
  le_durability fun c => (durability_le κ life' W c).trans <| Nat.add_le_add_right
    (card_le_card fun i hi =>
      mem_filter.2 ⟨hW (mem_filter.1 hi).1, (mem_filter.1 hi).2.trans_le (hlife i)⟩) _

/-- In `b` rounds, durability falls by at most `κ b`. -/
theorem durability_sub_le (κ : ℕ) (life : ι → ℕ) (S : Finset ι) (b : ℕ) :
    durability κ life S - κ * b ≤ durability κ (afterRounds b life) {i ∈ S | b < life i} := by
  refine le_durability fun c => ?_
  have same : {i ∈ {i ∈ S | b < life i} | c < afterRounds b life i} =
      {i ∈ S | c + b < life i} := by
    rw [filter_filter]
    exact filter_congr fun i _ => by rw [afterRounds]; omega
  rw [same, Nat.sub_le_iff_le_add, add_assoc, ← mul_add]
  exact durability_le κ life S (c + b)

/-- One round earlier every variable could stand one step higher, which left room for `κ`
more. -/
theorem min_le_durability (κ : ℕ) (alive : ∀ i ∈ S, 0 < life i) :
    min #S (durability κ (afterRounds 1 life) S + κ) ≤ durability κ life S := by
  refine le_durability fun c => ?_
  cases c with
  | zero => simp [filter_true_of_mem alive]
  | succ c =>
    have same : {i ∈ S | c + 1 < life i} = {i ∈ S | c < afterRounds 1 life i} :=
      filter_congr fun i _ => by rw [afterRounds]; omega
    rw [same, Nat.mul_succ, ← add_assoc]
    exact (min_le_right _ _).trans (Nat.add_le_add_right (durability_le _ _ _ _) κ)

/-- The score of a monomial rewards it both for being large and for being long-lived. -/
@[expose] noncomputable def score (κ : ℕ) (life : ι → ℕ) (S : Finset ι) : ℕ :=
  #S + durability κ life S

variable [Fintype ι]

/-- The best score `Φ` of a monomial of `Q`. -/
@[expose] noncomputable def bestScore (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) : ℕ :=
  Q.monomials.sup (score κ life)

/-- **Definition 5.2.** A round is *good* if some monomial with the best score is durable, except
for fewer than `κ` of its variables. -/
@[expose] def IsGoodRound (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) : Prop :=
  ∃ S ∈ Q.monomials, score κ life S = bestScore κ Q life ∧ #S < durability κ life S + κ

variable [DecidableEq ι] {P Q : Multilinear ι}

/-- The polynomial `Pⱼ` of round `j`, in which only the variables of lifetime at least `j` are
left. -/
@[expose] def Multilinear.atRound (P : Multilinear ι) (life : ι → ℕ) (j : ℕ) : Multilinear ι :=
  P.restrict {i | j ≤ life i}

theorem mem_monomials_atRound {j : ℕ} :
    S ∈ (P.atRound life j).monomials ↔ (∀ i ∈ S, j ≤ life i) ∧ S ∈ P.monomials := by
  simp [Multilinear.atRound, Multilinear.mem_monomials_restrict, subset_iff]

open Classical in
/-- The best score never rises, and it falls by at least `κ` on entering a round that is not
good. -/
theorem bestScore_succ (h0 : ∅ ∈ P.monomials) (κ : ℕ) (life : ι → ℕ) (j : ℕ) :
    bestScore κ (P.atRound life (j + 1)) (afterRounds (j + 1) life) +
        (if ¬IsGoodRound κ (P.atRound life (j + 1)) (afterRounds (j + 1) life) then κ else 0) ≤
      bestScore κ (P.atRound life j) (afterRounds j life) := by
  obtain ⟨S, hS, best⟩ := exists_mem_eq_sup (P.atRound life (j + 1)).monomials
    ⟨∅, mem_monomials_atRound.2 ⟨by simp, h0⟩⟩ (score κ (afterRounds (j + 1) life))
  obtain ⟨alive, monomial⟩ := mem_monomials_atRound.1 hS
  have earlier : score κ (afterRounds j life) S ≤
      bestScore κ (P.atRound life j) (afterRounds j life) :=
    le_sup (mem_monomials_atRound.2 ⟨fun i hi => Nat.le_of_succ_le (alive i hi), monomial⟩)
  have room := min_le_durability κ (life := afterRounds j life) fun i hi =>
    Nat.sub_pos_of_lt (alive i hi)
  rw [afterRounds_afterRounds] at room
  have := durability_le_card κ (afterRounds (j + 1) life) S
  rw [bestScore, best, score]
  rw [score] at earlier
  split_ifs with good
  · omega
  · have : ¬#S < durability κ (afterRounds (j + 1) life) S + κ :=
      fun h => good ⟨S, hS, best.symm, h⟩
    omega

open Classical in
/-- **Lemma 5.3.** For a polynomial of degree `d` that is nonzero at the origin, at most `2 d / κ`
of the rounds `1, …, m` are not good. -/
theorem card_not_isGoodRound_le {d : ℕ} (h0 : ∅ ∈ P.monomials)
    (degree : ∀ S ∈ P.monomials, #S ≤ d) (κ : ℕ) (life : ι → ℕ) (m : ℕ) :
    #{j ∈ range m | ¬IsGoodRound κ (P.atRound life (j + 1)) (afterRounds (j + 1) life)} * κ ≤
      2 * d := by
  refine (Nat.le_add_right _ (bestScore κ (P.atRound life m) (afterRounds m life))).trans ?_
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  induction m with
  | zero =>
    rw [sum_range_zero, zero_add]
    refine Finset.sup_le fun S hS => ?_
    have := degree S (mem_monomials_atRound.1 hS).2
    have := durability_le_card κ (afterRounds 0 life) S
    rw [score]
    omega
  | succ m ih =>
    have := bestScore_succ h0 κ life m
    rw [sum_range_succ]
    omega

/-! ### Unions of supports of derivatives -/

/-- **Equation (5.2).** The sets of surviving variables that have durability at least `D`. -/
@[expose] noncomputable def candidates (κ : ℕ) (life : ι → ℕ) (D : ℕ) : Finset (Finset ι) :=
  open Classical in {W | (∀ i ∈ W, 0 < life i) ∧ D ≤ durability κ life W}

theorem mem_candidates :
    W ∈ candidates κ life D ↔ (∀ i ∈ W, 0 < life i) ∧ D ≤ durability κ life W := by
  simp [candidates]

/-- What is left of a durable set after `b` rounds is a candidate. -/
theorem filter_mem_candidates (h : D ≤ durability κ life S) (b : ℕ) :
    {i ∈ S | b < life i} ∈ candidates κ (afterRounds b life) (D - κ * b) :=
  mem_candidates.2 ⟨fun _ hi => Nat.sub_pos_of_lt (mem_filter.1 hi).2,
    (Nat.sub_le_sub_right h _).trans (durability_sub_le κ life S b)⟩

/-- The union of the supports of `∂_W Q` over all candidates `W`. -/
@[expose] def derivUnion (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (D : ℕ) : Set (ι → Bool) :=
  {x | ∃ W ∈ candidates κ life D, x ∈ support (Q.deriv W)}

/-- **Lemma 5.4, first part.** Each union lies in the cylinder of the next one along the
variables of lifetime exactly `b + 1`. -/
theorem derivUnion_subset_cylinder (κ : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (D b : ℕ) :
    derivUnion κ Q (afterRounds b life) (D - κ * b) ⊆
      cylinder (derivUnion κ Q (afterRounds (b + 1) life) (D - κ * (b + 1)))
        {i | life i = b + 1} := by
  rintro x ⟨W, hW, hx⟩
  obtain ⟨alive, durable⟩ := mem_candidates.1 hW
  have next := filter_mem_candidates durable 1
  rw [afterRounds_afterRounds, Nat.sub_sub, ← mul_add] at next
  rw [← filter_union_filter_not_eq (fun i => 1 < afterRounds b life i) W, union_comm] at hx
  refine cylinder_mono (fun y hy => by exact ⟨_, next, hy⟩) (fun i hi => ?_)
    (Q.support_deriv_union _ _ hx)
  have := alive i (mem_filter.1 hi).1
  have := (mem_filter.1 hi).2
  simp only [afterRounds] at *
  exact mem_filter.2 ⟨mem_univ i, by omega⟩

/-- **Lemma 5.4, second part.** When no variable survives, no derivative is left, and the union
lies in the support of `Q`. -/
theorem derivUnion_subset_support (dead : ∀ i, life i ≤ b) :
    derivUnion κ Q (afterRounds b life) D ⊆ support Q.eval := by
  rintro x ⟨W, hW, hx⟩
  obtain rfl : W = ∅ := eq_empty_of_forall_notMem fun i hi =>
    ((mem_candidates.1 hW).1 i hi).ne' (Nat.sub_eq_zero_of_le (dead i))
  rwa [Q.deriv_empty] at hx

/-- **Definition 5.5.** The guess `D` is admissible in step `b` if its union is nonempty, it is
within `2 κ b` of every guess with a nonempty union, and its union is a support of degree
`3 κ b`. -/
structure Admissible (κ b : ℕ) (Q : Multilinear ι) (life : ι → ℕ) (D : ℕ) : Prop where
  /-- The union of the guess is nonempty. -/
  nonempty : (derivUnion κ Q life D).Nonempty
  /-- Every guess with a nonempty union is less than `D + 2 κ b`. -/
  near_largest : ∀ D', (derivUnion κ Q life D').Nonempty → D' < D + 2 * (κ * b)
  /-- The union is a support of degree `3 κ b`. -/
  low_degree : IsSupport (3 * (κ * b)) (derivUnion κ Q life D)

open Classical in
/-- The unions that step `b` has to provide for. -/
@[expose] noncomputable def admissibleUnions (κ b : ℕ) (Q : Multilinear ι) (life : ι → ℕ) :
    Finset (Set (ι → Bool)) :=
  {B | ∃ D, Admissible κ b Q life D ∧ derivUnion κ Q life D = B}

theorem mem_admissibleUnions {B : Set (ι → Bool)} :
    B ∈ admissibleUnions κ b Q life ↔
      ∃ D, Admissible κ b Q life D ∧ derivUnion κ Q life D = B := by
  simp [admissibleUnions]

/-- At most `2 κ b` unions are admissible in step `b`. -/
theorem card_admissibleUnions_le (κ b : ℕ) (Q : Multilinear ι) (life : ι → ℕ) :
    #(admissibleUnions κ b Q life) ≤ 2 * (κ * b) := by
  classical
  let least := sInf {D | Admissible κ b Q life D}
  have window : admissibleUnions κ b Q life ⊆
      (Ico least (least + 2 * (κ * b))).image (derivUnion κ Q life) := by
    intro B hB
    obtain ⟨D, hD, rfl⟩ := mem_admissibleUnions.1 hB
    have admissible : Admissible κ b Q life least :=
      Nat.sInf_mem (s := {D | Admissible κ b Q life D}) ⟨D, hD⟩
    exact mem_image_of_mem _ (mem_Ico.2 ⟨Nat.sInf_le hD, admissible.near_largest D hD.nonempty⟩)
  simpa using (card_le_card window).trans card_image_le

end Cslib.BitString
