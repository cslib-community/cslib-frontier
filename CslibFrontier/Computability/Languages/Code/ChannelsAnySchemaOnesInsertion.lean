/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaDeletion

/-!
# A channel inserting `1`s whose delay depends on the trailing `1`s

Remark 4.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, p. 538] concerns
P-channels in the sense of Definition 3.3 (p. 524), which act on the instances of all word
schemata (`FullChannel`). This file defines a channel over `Bool` on all word schemata whose
relation depends on the times of input and output, and proves the conditions of Definition 3.3
other than `𝒫₁` for it. The channel and all proofs are original; the source does not consider
this channel.

The channel `FullChannel.insertOnesEvenTail` inserts finitely many `1`s into a nonempty input.
At any time difference it may do so if the input does not end with `0`; if the input ends with
`0`, then the output ends with `0 1^k`, and the output may be received at the time of sending,
or at any time if `k = 0`, or one time unit late if `k` is even. The time difference is that of
the origins of the two instances (p. 517). For an input ending with `0` (finite or
left-infinite) the origins are determined by the instances.

* `FullChannel.InsertsOnes F F'`: the partial map `F'` arises from `F` by inserting finitely many
  `1`s, that is, `F` arises from `F'` by deleting finitely many positions holding `1`
  (`FullChannel.IsDeletionOf`). Insertions glue along concatenations
  (`FullChannel.InsertsOnes.append`).
* `FullChannel.LastLetterAt F p a`: `F` ends with the letter `a` at position `p`;
  `FullChannel.EndsWithZeroOnes F k`: `F` ends with `0 1^k`.
* `FullChannel.TailTimeOk F F' d`: the timing condition of the channel for the time difference
  `d`.
* `FullChannel.insertOnesEvenTail`: the channel.

## Main results

* `FullChannel.insertOnesEvenTail_atTime_iff`: the relation on instances of word schemata.
* `FullChannel.isStationary_insertOnesEvenTail`,
  `FullChannel.preservesFiniteness_insertOnesEvenTail`,
  `FullChannel.isContextIndependent_insertOnesEvenTail`,
  `FullChannel.emptyToEmpty_insertOnesEvenTail`: the channel is stationary and satisfies `𝒫₀`,
  `𝒫₂` and `𝒫₃`; `FullChannel.insertOnesEvenTail_self`: it accepts every input.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§2–4.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

namespace FullChannel

open AnySchema

/-! ### Insertions of `1`s -/

/-- `F'` arises from `F` by inserting finitely many `1`s (`true`): `F` arises from `F'` by
deleting the positions of a finite set `D` of positions not holding `0`. -/
def InsertsOnes (F F' : ℤ → Option Bool) : Prop :=
  ∃ D : Set ℤ, D.Finite ∧ (∀ j ∈ D, F' j ≠ some false) ∧ ∃ g, IsDeletionOf D g F F'

theorem InsertsOnes.refl (F : ℤ → Option Bool) : InsertsOnes F F :=
  ⟨∅, Set.finite_empty, fun _ h => absurd h (Set.notMem_empty _), id, IsDeletionOf.refl F⟩

theorem InsertsOnes.shift {F F' : ℤ → Option Bool} (h : InsertsOnes F F') (a b : ℤ) :
    InsertsOnes (fun i => F (i + a)) (fun j => F' (j + b)) := by
  obtain ⟨D, hD, h₁, g, hg⟩ := h
  exact ⟨_, hD.preimage fun x _ y _ hxy => add_right_cancel hxy, fun j hj => h₁ _ hj, _,
    hg.shift a b⟩

/-- Insertions into the two parts of an ordered union glue. -/
theorem InsertsOnes.ordSum {f f' f₁ f₁' f₂ f₂' : ℤ → Option Bool} (h₁ : InsertsOnes f₁' f₁)
    (h₂ : InsertsOnes f₂' f₂) (hf : IsOrdSum f f₁ f₂) (hf' : IsOrdSum f' f₁' f₂') :
    InsertsOnes f' f := by
  obtain ⟨D₁, hD₁, h₁₁, g₁, hg₁⟩ := h₁
  obtain ⟨D₂, hD₂, h₂₁, g₂, hg₂⟩ := h₂
  refine ⟨_, (hD₁.union hD₂).subset fun j hj => ?_, fun j hj => ?_, _, hg₁.ordSum hg₂ hf hf'⟩
  · rcases hj with ⟨hj, -⟩ | ⟨hj, -⟩
    exacts [.inl hj, .inr hj]
  · rcases hj with ⟨hj, hs⟩ | ⟨hj, hs⟩
    · rw [hf.apply_of_left hs]
      exact h₁₁ j hj
    · rw [hf.apply_of_right hs]
      exact h₂₁ j hj

/-- Insertions into two word schemata glue to an insertion into their concatenation. -/
theorem InsertsOnes.append {u₁ u₂ v₁ v₂ x₁ x₂ : AnySchema Bool}
    (hu : InsertsOnes (u₁.toInst 0) (u₂.toInst 0)) (hv : InsertsOnes (v₁.toInst 0) (v₂.toInst 0))
    (hx₁ : u₁.append v₁ = some x₁) (hx₂ : u₂.append v₂ = some x₂) :
    InsertsOnes (x₁.toInst 0) (x₂.toInst 0) := by
  obtain ⟨a₁, b₁, hf₁⟩ := exists_isOrdSum_of_append hx₁ 0
  obtain ⟨a₂, b₂, hf₂⟩ := exists_isOrdSum_of_append hx₂ 0
  have hu' := hu.shift (-a₁) (-a₂)
  have hv' := hv.shift (-b₁) (-b₂)
  rw [toInst_zero_shift, toInst_zero_shift] at hu' hv'
  exact hu'.ordSum hv' hf₂ hf₁

/-- An insertion of finitely many `1`s keeps the type of the index set: it is a deletion from the
output at a windowed set of positions (`preservesFiniteness_deletion`). -/
theorem InsertsOnes.sameIndex {y y' : AnySchema Bool} (h : InsertsOnes (y.toInst 0) (y'.toInst 0)) :
    SameIndex y' y := by
  obtain ⟨D, hD, -, g, hg⟩ := h
  have hw : IsWindowedInt D.ncard (D.ncard + 1) D := fun _ =>
    Set.ncard_le_ncard Set.inter_subset_left hD
  obtain ⟨h₁, h₂⟩ := sameIndex_iff.mp (preservesFiniteness_deletion (α := Bool)
    (Nat.lt_succ_self D.ncard) y' y (mem_outputs_deletion.mpr ⟨D, hw, g, hg⟩))
  exact sameIndex_iff.mpr ⟨h₁.symm, h₂.symm⟩

/-! ### The ends of a partial map -/

/-- The partial map `F` ends with the letter `a` at position `p`. -/
def LastLetterAt (F : ℤ → Option α) (p : ℤ) (a : α) : Prop :=
  F p = some a ∧ ∀ q, p < q → F q = none

/-- The partial map `F` ends with `0 1^k`: its last `0` is followed by exactly `k` positions,
all holding `1`. -/
def EndsWithZeroOnes (F : ℤ → Option Bool) (k : ℕ) : Prop :=
  ∃ q, F q = some false ∧ (∀ t : ℕ, t < k → F (q + 1 + t) = some true) ∧
    ∀ r, q + k < r → F r = none

theorem lastLetterAt_shift {F : ℤ → Option α} {s p : ℤ} {a : α} :
    LastLetterAt (fun i => F (i + s)) p a ↔ LastLetterAt F (p + s) a := by
  refine ⟨fun h => ⟨h.1, fun q hq => ?_⟩, fun h => ⟨h.1, fun q hq => h.2 _ (by omega)⟩⟩
  simpa using h.2 (q - s) (by omega)

theorem endsWithZeroOnes_shift {F : ℤ → Option Bool} {s : ℤ} {k : ℕ} :
    EndsWithZeroOnes (fun i => F (i + s)) k ↔ EndsWithZeroOnes F k := by
  constructor
  · rintro ⟨q, h₀, h₁, h₂⟩
    refine ⟨q + s, h₀, fun t ht => ?_, fun r hr => by simpa using h₂ (r - s) (by omega)⟩
    rw [show q + s + 1 + t = q + 1 + t + s by omega]
    exact h₁ t ht
  · rintro ⟨q, h₀, h₁, h₂⟩
    refine ⟨q - s, by simpa using h₀, fun t ht => ?_, fun r hr => h₂ _ (by omega)⟩
    change F (q - s + 1 + t + s) = some true
    rw [show q - s + 1 + t + s = q + 1 + t by omega]
    exact h₁ t ht

theorem endsWithZeroOnes_zero {F : ℤ → Option Bool} :
    EndsWithZeroOnes F 0 ↔ ∃ q, LastLetterAt F q false := by
  simp only [EndsWithZeroOnes, LastLetterAt, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
    Nat.cast_zero, add_zero, true_and]

/-- The number of trailing `1`s is determined. -/
theorem EndsWithZeroOnes.unique {F : ℤ → Option Bool} {k k' : ℕ} (h : EndsWithZeroOnes F k)
    (h' : EndsWithZeroOnes F k') : k = k' := by
  obtain ⟨q, h₀, h₁, h₂⟩ := h
  obtain ⟨q', h₀', h₁', h₂'⟩ := h'
  have key : ∀ {q q' : ℤ} {k k' : ℕ}, F q = some false → (∀ t : ℕ, t < k → F (q + 1 + t) =
      some true) → (∀ r, q + k < r → F r = none) → F q' = some false → q' ≤ q := by
    intro q q' k k' h₀ h₁ h₂ h₀'
    by_contra hlt
    by_cases hk : q' ≤ q + k
    · have := h₁ (q' - q - 1).toNat (by omega)
      rw [show q + 1 + ((q' - q - 1).toNat : ℤ) = q' by omega, h₀'] at this
      simp at this
    · rw [h₂ q' (by omega)] at h₀'
      simp at h₀'
  obtain rfl : q' = q := le_antisymm (key (k' := k') h₀ h₁ h₂ h₀') (key (k' := k) h₀' h₁' h₂' h₀)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h₁' k hlt
    rw [h₂ _ (by omega)] at this
    simp at this
  · have := h₁ k' hlt
    rw [h₂' _ (by omega)] at this
    simp at this

theorem EndsWithZeroOnes.exists_lastLetterAt {F : ℤ → Option Bool} {k : ℕ}
    (h : EndsWithZeroOnes F k) : ∃ p a, LastLetterAt F p a := by
  obtain ⟨q, h₀, h₁, h₂⟩ := h
  rcases k with _ | k
  · exact ⟨q, false, h₀, fun r hr => h₂ r (by simpa using hr)⟩
  · refine ⟨q + 1 + k, true, h₁ k (by omega), fun r hr => h₂ r (by push_cast; omega)⟩

theorem IsOrdSum.lastLetterAt_of_right {f f₁ f₂ : ℤ → Option α} (hf : IsOrdSum f f₁ f₂) {p : ℤ}
    {a : α} (h : LastLetterAt f₂ p a) : LastLetterAt f p a := by
  have hp : (f₂ p).isSome := by rw [h.1]; rfl
  refine ⟨by rw [hf.apply_of_right hp, h.1], fun q hq => ?_⟩
  rw [hf.2 q, hf.eq_none_left hp hq.le, h.2 q hq]
  rfl

theorem IsOrdSum.lastLetterAt_right {f f₁ f₂ : ℤ → Option α} (hf : IsOrdSum f f₁ f₂) {j : ℤ}
    (hj : (f₂ j).isSome) {p : ℤ} {a : α} (h : LastLetterAt f p a) : LastLetterAt f₂ p a := by
  have hf₁ : f₁ p = none := Option.not_isSome_iff_eq_none.mp fun hp => by
    have hfj : f j = f₂ j := hf.apply_of_right hj
    have := h.2 j (hf.1 p j hp hj)
    rw [hfj] at this
    simp [this] at hj
  refine ⟨by rw [← h.1, hf.2 p, hf₁, Option.none_or], fun q hq => ?_⟩
  have := h.2 q hq
  rw [hf.2 q] at this
  cases h₁ : f₁ q <;> simp_all

theorem IsOrdSum.endsWithZeroOnes_of_right {f f₁ f₂ : ℤ → Option Bool} (hf : IsOrdSum f f₁ f₂)
    {k : ℕ} (h : EndsWithZeroOnes f₂ k) : EndsWithZeroOnes f k := by
  obtain ⟨q, h₀, h₁, h₂⟩ := h
  have hq : (f₂ q).isSome := by rw [h₀]; rfl
  refine ⟨q, by rw [hf.apply_of_right hq, h₀], fun t ht => ?_, fun r hr => ?_⟩
  · have hs : (f₂ (q + 1 + t)).isSome := by rw [h₁ t ht]; rfl
    rw [hf.apply_of_right hs, h₁ t ht]
  · rw [hf.2 r, hf.eq_none_left hq (by omega), h₂ r hr]
    rfl

/-! ### The channel -/

/-- The timing condition of `insertOnesEvenTail` for the output `F'` on the input `F` received
`d` time units after the input: `d = 0`, or, if `F` ends with `0`, then `F'` ends with `0 1^k`
where `k = 0`, or `d = 1` and `k` is even. -/
def TailTimeOk (F F' : ℤ → Option Bool) (d : ℤ) : Prop :=
  d = 0 ∨ ∀ p, LastLetterAt F p false → ∃ k, EndsWithZeroOnes F' k ∧ (k = 0 ∨ d = 1 ∧ Even k)

theorem tailTimeOk_shift {F F' : ℤ → Option Bool} {a b d : ℤ} :
    TailTimeOk (fun i => F (i + a)) (fun i => F' (i + b)) d ↔ TailTimeOk F F' d := by
  simp only [TailTimeOk, endsWithZeroOnes_shift]
  refine or_congr_right ⟨fun h p hp => h (p - a) (lastLetterAt_shift.mpr (by simpa using hp)),
    fun h p hp => h (p + a) (lastLetterAt_shift.mp hp)⟩

private theorem tailTimeOk_toInst {y y' : AnySchema Bool} {n n' d : ℤ} :
    TailTimeOk (y.toInst n) (y'.toInst n') d ↔ TailTimeOk (y.toInst 0) (y'.toInst 0) d := by
  rw [← toInst_zero_shift y n, ← toInst_zero_shift y' n', tailTimeOk_shift]

/-- The channel over `Bool` that inserts finitely many `1`s into a nonempty input, with outputs
received at the time differences allowed by `TailTimeOk`: at any time difference if the input
does not end with `0`; if it ends with `0`, and the output thus with `0 1^k`, at the time of
sending, at any time if `k = 0`, and one time unit late if `k` is even. The time difference is
that of the origins of the instances; when the condition depends on it, the instances determine
it (`insertOnesEvenTail_atTime_iff`). -/
def insertOnesEvenTail : FullChannel Bool := fun f' f =>
  InsertsOnes f.val f'.val ∧ ((∀ i, f.val i = none) → ∀ i, f'.val i = none) ∧
    ∀ (y y' : AnySchema Bool) (n n' : ℤ), f = y.atTime n → f' = y'.atTime n' →
      TailTimeOk f.val f'.val (n' - n)

/-- An instance of a word schema with a last position determines the word schema and the
time. -/
theorem eq_of_atTime_eq {y z : AnySchema α} {n m : ℤ} (h : y.atTime n = z.atTime m) {p : ℤ}
    {a : α} (hp : LastLetterAt (y.toInst 0) p a) : z = y ∧ m = n := by
  have hv : y.toInst n = z.toInst m := congrArg Subtype.val h
  obtain rfl : y = z := by
    refine (equiv_iff_eq fun y₀ hy₀ => ?_).mp (equiv_of_toInst_eq hv)
    subst hy₀
    simpa [toInst] using hp.2 (p + 1) (by omega)
  have key : ∀ {n m : ℤ}, y.toInst n = y.toInst m → m ≤ n := fun {n m} hv => by
    by_contra hlt
    have h₁ := congrFun hv (p + m)
    rw [toInst_eq_toInst_zero y n, toInst_eq_toInst_zero y m, add_sub_cancel_right, hp.1,
      hp.2 (p + m - n) (by omega)] at h₁
    simp at h₁
  exact ⟨rfl, le_antisymm (key hv) (key hv.symm)⟩

theorem LastLetterAt.hasRightEnd {y : AnySchema α} {p : ℤ} {a : α}
    (h : LastLetterAt (y.toInst 0) p a) : y.HasRightEnd := by
  rcases y with (w | s) | s | y
  · trivial
  · simpa [toInst, show (0 : ℤ) ≤ max p 0 + 1 by omega] using h.2 (max p 0 + 1) (by omega)
  · trivial
  · simpa [toInst] using h.2 (p + 1) (by omega)

theorem exists_lastLetterAt {y : AnySchema α} (hy : y.HasRightEnd) (hne : y ≠ nil) :
    ∃ p a, LastLetterAt (y.toInst 0) p a := by
  rcases y with ((_ | ⟨a, w⟩) | s) | s | y
  · exact absurd rfl hne
  · refine ⟨w.length, (a :: w)[w.length]'(by simp), by simp [toInst], fun q hq => ?_⟩
    simp only [toInst, sub_zero, show (0 : ℤ) ≤ q by omega, ite_true]
    exact List.getElem?_eq_none (by simp; omega)
  · exact absurd hy id
  · exact ⟨0, s 0, by simp [toInst], fun q hq => by simp [toInst]; omega⟩
  · exact absurd hy id

/-- An insertion into an input with a last position has a last position. -/
private theorem InsertsOnes.exists_lastLetterAt {y y' : AnySchema Bool}
    (h : InsertsOnes (y.toInst 0) (y'.toInst 0)) {p : ℤ} {a : Bool}
    (hp : LastLetterAt (y.toInst 0) p a) : ∃ p' a', LastLetterAt (y'.toInst 0) p' a' := by
  refine FullChannel.exists_lastLetterAt ((sameIndex_iff.mp h.sameIndex).1.mpr hp.hasRightEnd)
    fun hy' => ?_
  obtain ⟨D, -, -, g, hg⟩ := h
  have := (hg.2.1 p (by rw [hp.1]; rfl)).1
  rw [hp.1, toInst_eq_none_iff.mpr hy'] at this
  simp at this

/-- The relation of `insertOnesEvenTail` on instances of word schemata: an insertion of `1`s,
nothing inserted into the empty word, and the timing condition for the difference of the
times. -/
theorem insertOnesEvenTail_atTime_iff {y y' : AnySchema Bool} {n n' : ℤ} :
    insertOnesEvenTail (y'.atTime n') (y.atTime n) ↔
      InsertsOnes (y.toInst 0) (y'.toInst 0) ∧ (y = nil → y' = nil) ∧
        TailTimeOk (y.toInst 0) (y'.toInst 0) (n' - n) := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have h₁ : InsertsOnes (y.toInst n) (y'.toInst n') := h₁
    have h₁' := h₁.shift n n'
    rw [toInst_shift_self, toInst_shift_self] at h₁'
    exact ⟨h₁', fun hy => toInst_eq_none_iff.mp (h₂ (toInst_eq_none_iff.mpr hy)),
      tailTimeOk_toInst.mp (h₃ y y' n n' rfl rfl)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have h₁' := h₁.shift (-n) (-n')
    rw [toInst_zero_shift, toInst_zero_shift] at h₁'
    refine ⟨h₁', fun hy => toInst_eq_none_iff.mpr (h₂ (toInst_eq_none_iff.mp hy)),
      fun z z' m m' hz hz' => tailTimeOk_toInst.mpr ?_⟩
    by_cases hp : ∃ p, LastLetterAt (y.toInst 0) p false
    · obtain ⟨p, hp⟩ := hp
      obtain ⟨-, rfl⟩ := eq_of_atTime_eq hz hp
      obtain ⟨p', a', hp'⟩ := h₁.exists_lastLetterAt hp
      obtain ⟨-, rfl⟩ := eq_of_atTime_eq hz' hp'
      exact h₃
    · exact .inr fun p hp' => absurd ⟨p, hp'⟩ hp

/-- The channel can output every input unchanged at the time of sending. -/
theorem insertOnesEvenTail_self (f : AnyInstance Bool) : insertOnesEvenTail f f :=
  ⟨InsertsOnes.refl _, id, fun _ _ _ _ _ _ => .inr fun p hp =>
    ⟨0, endsWithZeroOnes_zero.mpr ⟨p, hp⟩, .inl rfl⟩⟩

theorem isStationary_insertOnesEvenTail : insertOnesEvenTail.IsStationary := fun y y' n n' => by
  simp only [insertOnesEvenTail_atTime_iff, sub_zero]

/-- `insertOnesEvenTail` satisfies `𝒫₀`. -/
theorem preservesFiniteness_insertOnesEvenTail : insertOnesEvenTail.PreservesFiniteness :=
  fun _ _ ⟨_, _, h⟩ => (insertOnesEvenTail_atTime_iff.mp h).1.sameIndex

/-- `insertOnesEvenTail` satisfies `𝒫₃`. -/
theorem emptyToEmpty_insertOnesEvenTail : insertOnesEvenTail.EmptyToEmpty := fun n n' => by
  rw [atTime_nil n' n]
  exact insertOnesEvenTail_self _

/-- The end of `u v w` when `v` is nonempty: if `u v w` ends with `0`, then so does `w`, or `w`
is empty and `v` ends with `0`. -/
private theorem tailTimeOk_append₃ {u v v' w x x' : AnySchema Bool} {d : ℤ}
    (hx : append₃ u v w = some x) (hx' : append₃ u v' w = some x') (hv : v ≠ nil)
    (h : TailTimeOk (v.toInst 0) (v'.toInst 0) d) : TailTimeOk (x.toInst 0) (x'.toInst 0) d := by
  rcases h with h | h
  · exact .inl h
  refine .inr fun p hp => ?_
  obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨y', hy', hx'⟩ := Option.bind_eq_some_iff.mp hx'
  have hne : ∀ {z : AnySchema Bool} (b : ℤ), z ≠ nil → ∃ j, (z.toInst b j).isSome := fun b hz => by
    by_contra hc
    push Not at hc
    exact hz (toInst_eq_none_iff.mp fun i => Option.not_isSome_iff_eq_none.mp (hc i))
  by_cases hw : w = nil
  · subst hw
    rw [append_nil_right, Option.some.injEq] at hx hx'
    subst hx hx'
    obtain ⟨a, b, hf⟩ := exists_isOrdSum_of_append hy 0
    obtain ⟨a', b', hf'⟩ := exists_isOrdSum_of_append hy' 0
    obtain ⟨j, hj⟩ := hne b hv
    have hp' := hf.lastLetterAt_right hj hp
    rw [← toInst_zero_shift, lastLetterAt_shift] at hp'
    obtain ⟨k, hk, hc⟩ := h _ hp'
    rw [← endsWithZeroOnes_shift (s := -b'), toInst_zero_shift] at hk
    exact ⟨k, hf'.endsWithZeroOnes_of_right hk, hc⟩
  · obtain ⟨a, b, hf⟩ := exists_isOrdSum_of_append hx 0
    obtain ⟨a', b', hf'⟩ := exists_isOrdSum_of_append hx' 0
    obtain ⟨j, hj⟩ := hne b hw
    have hp' := hf.lastLetterAt_right hj hp
    rw [← toInst_zero_shift, lastLetterAt_shift] at hp'
    have hq : LastLetterAt (w.toInst b') (p + -b + b') false := by
      rw [← toInst_zero_shift, lastLetterAt_shift]
      simpa using hp'
    exact ⟨0, endsWithZeroOnes_zero.mpr ⟨_, hf'.lastLetterAt_of_right hq⟩, .inl rfl⟩

/-- `insertOnesEvenTail` satisfies `𝒫₂`: an insertion into `v` is an insertion into `u v w`, and
the end of `u v w` is that of `w` or, if `w` is empty, that of `v`. -/
theorem isContextIndependent_insertOnesEvenTail : insertOnesEvenTail.IsContextIndependent := by
  intro u v v' w x x' n n' hx hx' hv
  rw [insertOnesEvenTail_atTime_iff] at hv ⊢
  obtain ⟨h₁, h₂, h₃⟩ := hv
  by_cases hv0 : v = nil
  · subst hv0
    obtain rfl := h₂ rfl
    rw [hx, Option.some.injEq] at hx'
    subst hx'
    exact ⟨InsertsOnes.refl _, id, .inr fun p hp => ⟨0, endsWithZeroOnes_zero.mpr ⟨p, hp⟩,
      .inl rfl⟩⟩
  refine ⟨?_, fun hx0 => ?_, tailTimeOk_append₃ hx hx' hv0 h₃⟩
  · obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨y', hy', hx'⟩ := Option.bind_eq_some_iff.mp hx'
    exact ((InsertsOnes.refl _).append h₁ hy hy').append (InsertsOnes.refl _) hx hx'
  · subst hx0
    obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨rfl, -⟩ := append_eq_nil hx
    exact absurd (append_eq_nil hy).2 hv0

end FullChannel

end Cslib.Language
