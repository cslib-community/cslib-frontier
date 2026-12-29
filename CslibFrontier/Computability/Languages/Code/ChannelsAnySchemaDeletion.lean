/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaPChannel
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest

/-!
# The deletion channels on word schemata of all index sets

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 4.1, p. 535] state, citing
their reference [59], that every SID channel is a P-channel. Module ChannelsDeletionPChannel
proves this for the deletion channels `δ(m, l)` on finite and right-infinite word schemata. This
file defines `δ(m, l)` on the instances of all word schemata (`FullChannel.deletion`) and proves
all conditions of Definition 3.3 except `𝒫₁`, so also for left-infinite and bi-infinite
schemata. The proofs are ours; [59] was not consulted.

* `IsWindowedInt m l D`: every `l` consecutive integers contain at most `m` elements of `D`;
  `isWindowedInt_iff` relates it to the form used by `ZetaChannel.deletion`.
* `FullChannel.IsDeletionOf D g f' f`: the partial map `f'` lists the letters of `f` at the
  positions outside `D` in order, `g` mapping the positions of `f'` increasingly onto them.
* `FullChannel.deletion m l`: `δ(m, l)`, deleting at a windowed set of positions. It ignores the
  times of input and output (`FullChannel.isTimeInvariant_deletion`), as the channels with
  deletions of p. 524.
* `FullChannel.IsOrdSum`: a partial map as the union of two partial maps, the positions of the
  first before those of the second. An instance of a concatenation is such a union
  (`FullChannel.exists_isOrdSum_of_append`), and deletions from the two parts glue
  (`FullChannel.IsDeletionOf.ordSum`).

## Main results

* `FullChannel.preservesFiniteness_deletion`: for `m < l`, `δ(m, l)` satisfies `𝒫₀`;
  `FullChannel.not_preservesFiniteness_deletion`: for `l ≤ m` it does not.
* `FullChannel.isContextIndependent_deletion`, `FullChannel.emptyToEmpty_deletion`: `δ(m, l)`
  satisfies `𝒫₂` and `𝒫₃`.
* `FullChannel.isPChannel_deletion_iff`: Theorem 4.1 for `δ(m, l)` on all word schemata, reduced
  to `𝒫₁`: for `m < l`, `δ(m, l)` is a P-channel exactly when it satisfies `𝒫₁`.
* `FullChannel.mirror_deletion`: `δ(m, l)` is its own dual channel, and
  `FullChannel.toZetaChannel_deletion`: its part on bi-infinite instances is
  `ZetaChannel.deletion`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§3–4.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α : Type*}

/-- Every `l` consecutive integers contain at most `m` elements of `D`. -/
def IsWindowedInt (m l : ℕ) (D : Set ℤ) : Prop :=
  ∀ a : ℤ, (D ∩ Set.Ico a (a + l)).ncard ≤ m

private theorem ncard_window (D : Set ℤ) (c a : ℤ) (l : ℕ) :
    ({j : ℕ | c + j ∈ D} ∩ Set.Ico (a.toNat) (a.toNat + l)).ncard =
      (D ∩ Set.Ico (c + a.toNat) (c + a.toNat + l)).ncard := by
  rw [← Set.ncard_image_of_injective ({j : ℕ | c + j ∈ D} ∩ _)
    (fun x y (h : c + (x : ℤ) = c + y) => by omega)]
  refine congrArg _ (Set.ext fun x => ?_)
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
  constructor
  · rintro ⟨j, ⟨hj, hj₁, hj₂⟩, rfl⟩
    exact ⟨hj, by omega, by omega⟩
  · rintro ⟨hx, hx₁, hx₂⟩
    exact ⟨(x - c).toNat, ⟨by rwa [show c + ((x - c).toNat : ℤ) = x by omega], by omega,
      by omega⟩, by omega⟩

/-- The windowed sets of positions of `ZetaChannel.deletion` are the windowed sets of integers. -/
theorem isWindowedInt_iff {m l : ℕ} {D : Set ℤ} :
    IsWindowedInt m l D ↔ ∀ c : ℤ, IsWindowed m l {j : ℕ | c + j ∈ D} := by
  constructor
  · intro h c a
    have := ncard_window D c a l
    simp only [Int.toNat_natCast] at this
    exact this ▸ h _
  · intro h a
    have := ncard_window D a 0 l
    have h0 := h a 0
    simp only [Int.toNat_zero, Nat.cast_zero, add_zero, zero_add] at this h0
    exact this ▸ h0

theorem IsWindowedInt.mono {m l : ℕ} {D D' : Set ℤ} (h : IsWindowedInt m l D) (hD : D' ⊆ D) :
    IsWindowedInt m l D' := fun a =>
  (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hD)
    ((Set.finite_Ico _ _).subset Set.inter_subset_right)).trans (h a)

theorem IsWindowedInt.preimage_add {m l : ℕ} {D : Set ℤ} (h : IsWindowedInt m l D) (b : ℤ) :
    IsWindowedInt m l ((· + b) ⁻¹' D) := fun a => by
  have hs : (· + b) ⁻¹' D ∩ Set.Ico a (a + l) = (· + b) ⁻¹' (D ∩ Set.Ico (a + b) (a + b + l)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact and_congr_right fun _ => by omega
  rw [hs, Set.ncard_preimage_of_injective_subset_range (add_left_injective b)
    fun x _ => ⟨x - b, by simp⟩]
  exact h _

theorem IsWindowedInt.preimage_neg {m l : ℕ} {D : Set ℤ} (h : IsWindowedInt m l D) :
    IsWindowedInt m l (Neg.neg ⁻¹' D) := fun a => by
  have hs : Neg.neg ⁻¹' D ∩ Set.Ico a (a + l) =
      Neg.neg ⁻¹' (D ∩ Set.Ico (-a - l + 1) (-a - l + 1 + l)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact and_congr_right fun _ => by omega
  rw [hs, Set.ncard_preimage_of_injective_subset_range neg_injective fun x _ => ⟨-x, by simp⟩]
  exact h _

/-- If `m < l`, every `l` consecutive integers contain one outside `D`. -/
theorem IsWindowedInt.exists_notMem {m l : ℕ} {D : Set ℤ} (h : IsWindowedInt m l D)
    (hml : m < l) (a : ℤ) : ∃ j, a ≤ j ∧ j < a + l ∧ j ∉ D := by
  by_contra hc
  push Not at hc
  have hs : D ∩ Set.Ico a (a + l) = Set.Ico a (a + l) :=
    Set.inter_eq_right.mpr fun j hj => hc j hj.1 hj.2
  have := h a
  rw [hs, ← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico] at this
  omega

namespace FullChannel

/-- `f'` is `f` with the letters at the positions in `D` deleted, `g` mapping the positions of
`f'` increasingly onto the positions of `f` outside `D`. -/
def IsDeletionOf (D : Set ℤ) (g : ℤ → ℤ) (f' f : ℤ → Option α) : Prop :=
  StrictMonoOn g {i | (f' i).isSome} ∧ (∀ i, (f' i).isSome → f' i = f (g i) ∧ g i ∉ D) ∧
    ∀ j, (f j).isSome → j ∉ D → ∃ i, (f' i).isSome ∧ g i = j

/-- The deletion channel `δ(m, l)` on all word schemata: the output lists the letters of the
input at the positions outside a set `D`, in order, where any `l` consecutive positions contain
at most `m` positions of `D` [JurgensenKonstantinidis1997, p. 534]. As for `Channel.deletion`
and `ZetaChannel.deletion`, this formalization of the informal description is our own. -/
def deletion (m l : ℕ) : FullChannel α := fun f' f =>
  ∃ D : Set ℤ, IsWindowedInt m l D ∧ ∃ g : ℤ → ℤ, IsDeletionOf D g f'.val f.val

theorem IsDeletionOf.shift {D : Set ℤ} {g : ℤ → ℤ} {f' f : ℤ → Option α}
    (h : IsDeletionOf D g f' f) (a b : ℤ) :
    IsDeletionOf ((· + b) ⁻¹' D) (fun i => g (i + a) - b) (fun i => f' (i + a))
      (fun j => f (j + b)) := by
  obtain ⟨hg, h₁, h₂⟩ := h
  refine ⟨fun i hi j hj hij => ?_, fun i hi => ?_, fun j hj hjD => ?_⟩
  · dsimp only
    have := hg hi hj (by omega : i + a < j + a)
    omega
  · simpa only [Set.mem_preimage, sub_add_cancel] using h₁ _ hi
  · obtain ⟨i, hi, hgi⟩ := h₂ _ hj hjD
    exact ⟨i - a, by simpa using hi, by simp [hgi]⟩

theorem IsDeletionOf.mirror {D : Set ℤ} {g : ℤ → ℤ} {f' f : ℤ → Option α}
    (h : IsDeletionOf D g f' f) :
    IsDeletionOf (Neg.neg ⁻¹' D) (fun i => -g (-i)) (fun i => f' (-i)) (fun j => f (-j)) := by
  obtain ⟨hg, h₁, h₂⟩ := h
  refine ⟨fun i hi j hj hij => ?_, fun i hi => ?_, fun j hj hjD => ?_⟩
  · exact neg_lt_neg (hg hj hi (neg_lt_neg hij))
  · simpa only [Set.mem_preimage, neg_neg] using h₁ _ hi
  · obtain ⟨i, hi, hgi⟩ := h₂ (-j) hj hjD
    exact ⟨-i, by simpa using hi, by simp [hgi]⟩

end FullChannel

namespace FullChannel

open AnySchema

theorem IsDeletionOf.refl (f : ℤ → Option α) : IsDeletionOf ∅ id f f :=
  ⟨strictMono_id.strictMonoOn _, fun _ _ => ⟨rfl, Set.notMem_empty _⟩, fun j hj _ => ⟨j, hj, rfl⟩⟩

private theorem shift_toInst (y : AnySchema α) (n : ℤ) :
    (fun i => y.toInst n (i + n)) = y.toInst 0 :=
  funext fun i => by rw [toInst_eq_toInst_zero, add_sub_cancel_right]

private theorem shift_toInst_zero (y : AnySchema α) (n : ℤ) :
    (fun i => y.toInst 0 (i + -n)) = y.toInst n :=
  funext fun i => by rw [toInst_eq_toInst_zero y n, sub_eq_add_neg]

/-- `δ(m, l)` relates the instances of two word schemata independently of the times. -/
theorem deletion_atTime_iff {m l : ℕ} {y y' : AnySchema α} {n n' : ℤ} :
    deletion m l (y'.atTime n') (y.atTime n) ↔
      ∃ D, IsWindowedInt m l D ∧ ∃ g, IsDeletionOf D g (y'.toInst 0) (y.toInst 0) := by
  constructor
  · rintro ⟨D, hD, g, hg⟩
    change IsDeletionOf D g (y'.toInst n') (y.toInst n) at hg
    have := hg.shift n' n
    rw [shift_toInst, shift_toInst] at this
    exact ⟨_, hD.preimage_add n, _, this⟩
  · rintro ⟨D, hD, g, hg⟩
    have := hg.shift (-n') (-n)
    rw [shift_toInst_zero, shift_toInst_zero] at this
    exact ⟨_, hD.preimage_add (-n), _, this⟩

theorem mem_outputs_deletion {m l : ℕ} {y y' : AnySchema α} :
    y' ∈ (deletion m l).outputs y ↔
      ∃ D, IsWindowedInt m l D ∧ ∃ g, IsDeletionOf D g (y'.toInst 0) (y.toInst 0) :=
  ⟨fun ⟨_, _, h⟩ => deletion_atTime_iff.mp h, fun h => ⟨0, 0, deletion_atTime_iff.mpr h⟩⟩

theorem isTimeInvariant_deletion (m l : ℕ) : (deletion m l : FullChannel α).IsTimeInvariant :=
  fun _ _ _ _ => by rw [deletion_atTime_iff, deletion_atTime_iff]

theorem forall_exists_output_deletion (m l : ℕ) (y : AnyInstance α) :
    ∃ y', deletion m l y' y :=
  ⟨y, ∅, fun a => by simp, id, IsDeletionOf.refl _⟩

/-- `δ(m, l)` satisfies `𝒫₃`. -/
theorem emptyToEmpty_deletion (m l : ℕ) : (deletion m l : FullChannel α).EmptyToEmpty :=
  fun _ _ => deletion_atTime_iff.mpr ⟨∅, fun a => by simp, id, IsDeletionOf.refl _⟩

/-- `δ(m, l)` is its own dual channel: deleting from the reversed word is deleting from the
word. -/
theorem mirror_deletion (m l : ℕ) : (deletion m l : FullChannel α).mirror = deletion m l := by
  have key : ∀ f' f : AnyInstance α, deletion m l f' f → deletion m l f'.mirror f.mirror :=
    fun f' f ⟨D, hD, g, hg⟩ => ⟨_, hD.preimage_neg, _, hg.mirror⟩
  funext f' f
  exact propext ⟨fun h => by simpa using key _ _ h, key f' f⟩

/-- The part of `δ(m, l)` on bi-infinite instances is `ZetaChannel.deletion`. -/
theorem toZetaChannel_deletion (m l : ℕ) :
    (deletion m l : FullChannel α).toZetaChannel = ZetaChannel.deletion m l := by
  funext y' y
  simp only [toZetaChannel, deletion_atTime_iff, ZetaChannel.deletion, ← isWindowedInt_iff,
    IsDeletionOf, toInst, sub_zero, Option.isSome_some, Set.ofPred_true, strictMonoOn_univ,
    forall_const, Option.some.injEq, true_and]
  refine propext (exists_congr fun D => and_congr_right fun _ => exists_congr fun g => ?_)
  constructor
  · rintro ⟨hg, h₁, h₂⟩
    refine ⟨hg, Set.ext fun j => ⟨?_, fun hj => h₂ j hj⟩, fun k => (h₁ k).1⟩
    rintro ⟨i, rfl⟩
    exact (h₁ i).2
  · rintro ⟨hg, hr, hy⟩
    exact ⟨hg, fun i => ⟨hy i, hr.subset ⟨i, rfl⟩⟩, fun j hj => hr.symm.subset hj⟩

/-! ### Condition `𝒫₀` -/

/-- A strictly monotone map on a convex set of integers grows at least as fast as the
identity. -/
theorem add_sub_le_of_strictMonoOn {g : ℤ → ℤ} {S : Set ℤ} (hS : S.OrdConnected)
    (hg : StrictMonoOn g S) {i j : ℤ} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≤ j) :
    g i + (j - i) ≤ g j := by
  have key : ∀ k : ℕ, i + k ∈ S → g i + k ≤ g (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have e : i + ((k + 1 : ℕ) : ℤ) = i + k + 1 := by omega
      rw [e] at hk ⊢
      have hk' : i + k ∈ S := hS.out hi hk ⟨by omega, by omega⟩
      have := hg hk' hk (by omega)
      have := ih hk'
      omega
  have := key (j - i).toNat (by rwa [show i + ((j - i).toNat : ℤ) = j by omega])
  rw [show i + ((j - i).toNat : ℤ) = j by omega] at this
  omega

/-- With `m < l`, deleting keeps a last position exactly when there is one. -/
private theorem bddAbove_iff_of_isDeletionOf {m l : ℕ} (hml : m < l) {D : Set ℤ}
    (hD : IsWindowedInt m l D) {g : ℤ → ℤ} {f' f : ℤ → Option α} (h : IsDeletionOf D g f' f)
    (hS' : {i | (f' i).isSome}.OrdConnected) (hS : {j | (f j).isSome}.OrdConnected) :
    BddAbove {i | (f' i).isSome} ↔ BddAbove {j | (f j).isSome} := by
  obtain ⟨hg, h₁, h₂⟩ := h
  constructor
  · intro hb
    obtain ⟨b, hb⟩ : ∃ b, ∀ j, (f j).isSome → j ∉ D → j ≤ b := by
      by_cases hne : {i | (f' i).isSome}.Nonempty
      · obtain ⟨M, hM, hMg⟩ := Int.exists_greatest_of_bdd (P := fun i => (f' i).isSome)
          (let ⟨b, hb⟩ := hb; ⟨b, fun _ hz => hb hz⟩) hne
        refine ⟨g M, fun j hj hjD => ?_⟩
        obtain ⟨i, hi, rfl⟩ := h₂ j hj hjD
        exact hg.monotoneOn hi hM (hMg i hi)
      · exact ⟨0, fun j hj hjD => absurd ⟨_, (h₂ j hj hjD).choose_spec.1⟩ hne⟩
    by_contra hnb
    rw [not_bddAbove_iff] at hnb
    obtain ⟨s₀, hs₀, -⟩ := hnb 0
    obtain ⟨j₁, hj₁, hj₁'⟩ := hnb (max (b + 1) s₀ + l)
    obtain ⟨j, hj, hj', hjD⟩ := hD.exists_notMem hml (max (b + 1) s₀)
    have := hb j (hS.out hs₀ hj₁ ⟨by omega, by omega⟩) hjD
    omega
  · rintro ⟨B, hB⟩
    by_contra hnb
    rw [not_bddAbove_iff] at hnb
    obtain ⟨i₀, hi₀, -⟩ := hnb 0
    obtain ⟨i, hi, hi'⟩ := hnb (max i₀ (i₀ + (B - g i₀)))
    have hle := add_sub_le_of_strictMonoOn hS' hg hi₀ hi (by omega)
    have hgi : g i ∈ {j | (f j).isSome} := by
      simpa only [Set.mem_ofPred_eq, ← (h₁ i hi).1] using hi
    have := hB hgi
    omega

private theorem bddAbove_preimage_neg {S : Set ℤ} : BddAbove (Neg.neg ⁻¹' S) ↔ BddBelow S :=
  ⟨fun ⟨B, hB⟩ => ⟨-B, fun x hx => by
    have : -x ≤ B := hB (show -(-x) ∈ S by simpa using hx)
    omega⟩, fun ⟨B, hB⟩ => ⟨-B, fun x hx => by
    have := hB hx
    omega⟩⟩

private theorem ordConnected_preimage_neg {S : Set ℤ} (h : S.OrdConnected) :
    (Neg.neg ⁻¹' S).OrdConnected :=
  ⟨fun _ ha _ hb _ hx => h.out hb ha ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩⟩

/-- `δ(m, l)` satisfies `𝒫₀` when `m < l`. -/
theorem preservesFiniteness_deletion {m l : ℕ} (hml : m < l) :
    (deletion m l : FullChannel α).PreservesFiniteness := by
  intro y y' hy
  obtain ⟨D, hD, g, hg⟩ := mem_outputs_deletion.mp hy
  have hset : ∀ z : AnySchema α, {i | (z.toInst 0 i).isSome} = {i | z.InDom 0 i} :=
    fun z => Set.ext fun i => isSome_toInst z 0 i
  have hm := hg.mirror
  refine sameIndex_iff.mpr ⟨?_, ?_⟩
  · rw [← bddAbove_inDom_iff y' 0, ← bddAbove_inDom_iff y 0, ← hset, ← hset]
    exact bddAbove_iff_of_isDeletionOf hml hD hg (by rw [hset]; exact ordConnected_inDom _ _)
      (by rw [hset]; exact ordConnected_inDom _ _)
  · rw [← bddBelow_inDom_iff y' 0, ← bddBelow_inDom_iff y 0, ← hset, ← hset,
      ← bddAbove_preimage_neg, ← bddAbove_preimage_neg]
    exact bddAbove_iff_of_isDeletionOf hml hD.preimage_neg hm
      (ordConnected_preimage_neg (S := {i | (y'.toInst 0 i).isSome})
        (by rw [hset]; exact ordConnected_inDom _ _))
      (ordConnected_preimage_neg (S := {i | (y.toInst 0 i).isSome})
        (by rw [hset]; exact ordConnected_inDom _ _))

/-! ### Condition `𝒫₂` -/

/-- `f` is the union of `f₁` and `f₂`, all positions of `f₁` lying before those of `f₂`. -/
def IsOrdSum (f f₁ f₂ : ℤ → Option α) : Prop :=
  (∀ i j, (f₁ i).isSome → (f₂ j).isSome → i < j) ∧ ∀ i, f i = (f₁ i).or (f₂ i)

private theorem or_of_isSome_left {o o' : Option α} (h : o.isSome) : o.or o' = o := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp h
  rfl

private theorem eq_none_of_isSome_left {f₁ f₂ : ℤ → Option α}
    (h : ∀ i j, (f₁ i).isSome → (f₂ j).isSome → i < j) {i : ℤ} (hi : (f₁ i).isSome) :
    f₂ i = none :=
  Option.not_isSome_iff_eq_none.mp fun h' => lt_irrefl i (h i i hi h')

private theorem eq_none_of_isSome_right {f₁ f₂ : ℤ → Option α}
    (h : ∀ i j, (f₁ i).isSome → (f₂ j).isSome → i < j) {i : ℤ} (hi : (f₂ i).isSome) :
    f₁ i = none :=
  Option.not_isSome_iff_eq_none.mp fun h' => lt_irrefl i (h i i h' hi)

private theorem isSome_or {o o' : Option α} : (o.or o').isSome ↔ o.isSome ∨ o'.isSome := by
  cases o <;> simp

/-- Deletions from the two parts of an ordered union glue to a deletion from the union. -/
theorem IsDeletionOf.ordSum {D₁ D₂ : Set ℤ} {g₁ g₂ : ℤ → ℤ} {f f' f₁ f₁' f₂ f₂' : ℤ → Option α}
    (h₁ : IsDeletionOf D₁ g₁ f₁' f₁) (h₂ : IsDeletionOf D₂ g₂ f₂' f₂) (hf : IsOrdSum f f₁ f₂)
    (hf' : IsOrdSum f' f₁' f₂') :
    IsDeletionOf ({j ∈ D₁ | (f₁ j).isSome} ∪ {j ∈ D₂ | (f₂ j).isSome})
      (fun i => if (f₁' i).isSome then g₁ i else g₂ i) f' f := by
  obtain ⟨hg₁, h₁₁, h₁₂⟩ := h₁
  obtain ⟨hg₂, h₂₁, h₂₂⟩ := h₂
  obtain ⟨hfo, hfe⟩ := hf
  obtain ⟨hfo', hfe'⟩ := hf'
  have hs₁ : ∀ i, (f₁' i).isSome → (f₁ (g₁ i)).isSome := fun i hi => (h₁₁ i hi).1 ▸ hi
  have hs₂ : ∀ i, (f₂' i).isSome → (f₂ (g₂ i)).isSome := fun i hi => (h₂₁ i hi).1 ▸ hi
  refine ⟨fun i hi j hj hij => ?_, fun i hi => ?_, fun j hj hjD => ?_⟩
  · simp only [Set.mem_ofPred_eq, hfe', isSome_or] at hi hj
    by_cases hi₁ : (f₁' i).isSome <;> by_cases hj₁ : (f₁' j).isSome <;>
      simp only [hi₁, hj₁, ite_true, ite_false, Bool.false_eq_true, false_or] at hi hj ⊢
    · exact hg₁ hi₁ hj₁ hij
    · exact hfo _ _ (hs₁ i hi₁) (hs₂ j hj)
    · exact absurd (hfo' j i hj₁ hi) (not_lt.mpr hij.le)
    · exact hg₂ hi hj hij
  · rw [hfe', isSome_or] at hi
    by_cases hi₁ : (f₁' i).isSome
    · have hn := eq_none_of_isSome_left hfo (hs₁ i hi₁)
      simp only [hi₁, ite_true, hfe', or_of_isSome_left hi₁, hfe, or_of_isSome_left (hs₁ i hi₁),
        Set.mem_union, Set.mem_sep_iff, hn, Option.isSome_none, Bool.false_eq_true, and_false,
        or_false]
      exact ⟨(h₁₁ i hi₁).1, fun h => (h₁₁ i hi₁).2 h.1⟩
    · have hi₂ : (f₂' i).isSome := by simpa [hi₁] using hi
      have hn := eq_none_of_isSome_right hfo (hs₂ i hi₂)
      simp only [Bool.false_eq_true, ite_false, hfe', Option.not_isSome_iff_eq_none.mp hi₁,
        Option.none_or, hfe, hn, Set.mem_union, Set.mem_sep_iff, Option.isSome_none, and_false,
        false_or]
      exact ⟨(h₂₁ i hi₂).1, fun h => (h₂₁ i hi₂).2 h.1⟩
  · rw [hfe, isSome_or] at hj
    simp only [Set.mem_union, Set.mem_sep_iff, not_or, not_and] at hjD
    rcases hj with hj | hj
    · obtain ⟨i, hi, rfl⟩ := h₁₂ _ hj fun h => hjD.1 h hj
      exact ⟨i, by rw [hfe', isSome_or]; exact .inl hi, by simp only [hi, ite_true]⟩
    · obtain ⟨i, hi, rfl⟩ := h₂₂ _ hj fun h => hjD.2 h hj
      have hi₁ := eq_none_of_isSome_right hfo' hi
      exact ⟨i, by rw [hfe', isSome_or]; exact .inr hi, by simp [hi₁]⟩

private theorem isOrdSum_of_inDom {f : ℤ → Option α} {u v : AnySchema α} {a b : ℤ}
    (ho : ∀ i j, u.InDom a i → v.InDom b j → i < j)
    (he : ∀ i, f i = (u.toInst a i).or (v.toInst b i)) : IsOrdSum f (u.toInst a) (v.toInst b) :=
  ⟨fun i j hi hj => ho i j ((isSome_toInst _ _ _).mp hi) ((isSome_toInst _ _ _).mp hj), he⟩

private theorem isOrdSum_nil_left (y : AnySchema α) (n : ℤ) :
    IsOrdSum (y.toInst n) (nil.toInst n) (y.toInst n) :=
  isOrdSum_of_inDom (fun i _ hi => by simp [InDom] at hi; omega) fun i => by
    simp [toInst]

private theorem isOrdSum_nil_right (y : AnySchema α) (n : ℤ) :
    IsOrdSum (y.toInst n) (y.toInst n) (nil.toInst n) :=
  isOrdSum_of_inDom (fun _ j _ hj => by simp [InDom] at hj; omega) fun i => by
    simp [toInst]

private theorem isOrdSum_fin_fin (U V : List α) (n : ℤ) : ∃ a b,
    IsOrdSum ((ofSchema (.fin (U ++ V))).toInst n) ((ofSchema (.fin U)).toInst a)
      ((ofSchema (.fin V)).toInst b) := by
  refine ⟨n, n + U.length, isOrdSum_of_inDom (fun i j hi hj => by
    simp only [InDom] at hi hj; omega) fun i => ?_⟩
  simp only [toInst]
  by_cases h₁ : n ≤ i
  · by_cases h₂ : i < n + U.length
    · rw [List.getElem?_append_left (by omega)]
      simp only [h₁, ite_true, show ¬(n + U.length ≤ i) by omega, ite_false, Option.or_none]
    · rw [List.getElem?_append_right (by omega)]
      simp only [h₁, ite_true, show n + U.length ≤ i by omega,
        List.getElem?_eq_none (show U.length ≤ (i - n).toNat by omega), Option.none_or,
        show (i - n).toNat - U.length = (i - (n + U.length)).toNat by omega]
  · simp only [h₁, show ¬(n + U.length ≤ i) by omega, ite_false, Option.none_or]

private theorem isOrdSum_fin_inf (U : List α) (t : ωSequence α) (n : ℤ) : ∃ a b,
    IsOrdSum ((ofSchema (.inf (U ++ω t))).toInst n) ((ofSchema (.fin U)).toInst a)
      ((ofSchema (.inf t)).toInst b) := by
  refine ⟨n, n + U.length, isOrdSum_of_inDom (fun i j hi hj => by
    simp only [InDom] at hi hj; omega) fun i => ?_⟩
  simp only [toInst]
  by_cases h₁ : n ≤ i
  · by_cases h₂ : i < n + U.length
    · simp only [h₁, ite_true, show ¬(n + U.length ≤ i) by omega, ite_false,
        get_append_left (h := show (i - n).toNat < U.length by omega),
        List.getElem?_eq_getElem (show (i - n).toNat < U.length by omega), Option.or_none]
    · simp only [h₁, ite_true, show n + U.length ≤ i by omega,
        get_append_right' (show U.length ≤ (i - n).toNat by omega),
        List.getElem?_eq_none (show U.length ≤ (i - n).toNat by omega), Option.none_or,
        show (i - n).toNat - U.length = (i - (n + U.length)).toNat by omega]
  · simp only [h₁, show ¬(n + U.length ≤ i) by omega, ite_false, Option.none_or]

/-- An instance of a concatenation is the ordered union of instances of the factors. -/
theorem exists_isOrdSum_of_append {u v x : AnySchema α} (h : append u v = some x) (n : ℤ) :
    ∃ a b, IsOrdSum (x.toInst n) (u.toInst a) (v.toInst b) := by
  rcases u with ((_ | ⟨c, u⟩) | s) | s | y <;> rcases v with ((_ | ⟨d, v⟩) | t) | t | z <;>
    simp only [append, Option.some.injEq, reduceCtorEq, List.nil_append, List.append_nil,
      WordSchema.fin_append_fin, WordSchema.fin_append_inf] at h <;> subst h
  all_goals try first
    | exact ⟨n, n, isOrdSum_nil_left _ n⟩
    | exact ⟨n, n, isOrdSum_nil_right _ n⟩
  · exact isOrdSum_fin_fin _ _ n
  · exact isOrdSum_fin_inf _ _ n
  · generalize d :: v = V
    refine ⟨n - V.length, n - V.length + 1, isOrdSum_of_inDom (fun i j hi hj => by
      simp only [InDom] at hi hj; omega) fun i => ?_⟩
    simp only [toInst]
    by_cases h₁ : i ≤ n
    · by_cases h₂ : n - V.length < i
      · simp only [h₁, ite_true, show ¬(i ≤ n - V.length) by omega, ite_false,
          show n - V.length + 1 ≤ i by omega, Option.none_or,
          get_append_left (h := show (n - i).toNat < V.reverse.length by
            rw [List.length_reverse]; omega), List.getElem_reverse]
        rw [List.getElem?_eq_getElem (by omega)]
        congr 2
        omega
      · simp only [h₁, ite_true, show i ≤ n - V.length by omega,
          show ¬(n - V.length + 1 ≤ i) by omega, ite_false, Option.or_none,
          get_append_right' (show V.reverse.length ≤ (n - i).toNat by
            rw [List.length_reverse]; omega), List.length_reverse, Option.some.injEq]
        congr 1
        omega
    · simp only [h₁, show ¬(i ≤ n - V.length) by omega, ite_false, Option.none_or,
        show n - V.length + 1 ≤ i by omega, ite_true,
        List.getElem?_eq_none (show V.length ≤ (i - (n - V.length + 1)).toNat by omega)]
  · refine ⟨n - 1, n, isOrdSum_of_inDom (fun i j hi hj => by
      simp only [InDom] at hi hj; omega) fun i => ?_⟩
    simp only [toInst]
    by_cases h₁ : n ≤ i
    · simp only [show 0 ≤ i - n by omega, ite_true, h₁, show ¬(i ≤ n - 1) by omega, ite_false,
        Option.none_or]
    · simp only [show ¬(0 ≤ i - n) by omega, ite_false, h₁, show i ≤ n - 1 by omega, ite_true,
        Option.or_none, Option.some.injEq]
      congr 1
      omega

private theorem exists_isDeletionOf_toInst (u : AnySchema α) (a a' : ℤ) :
    ∃ g, IsDeletionOf ∅ g (u.toInst a') (u.toInst a) := by
  have := (IsDeletionOf.refl (u.toInst 0)).shift (-a') (-a)
  rw [shift_toInst_zero, shift_toInst_zero, Set.preimage_empty] at this
  exact ⟨_, this⟩

private theorem exists_shift {m l : ℕ} {D : Set ℤ} (hD : IsWindowedInt m l D) {g : ℤ → ℤ}
    {v v' : AnySchema α} (h : IsDeletionOf D g (v'.toInst 0) (v.toInst 0)) (b b' : ℤ) :
    ∃ D', IsWindowedInt m l D' ∧ ∃ g', IsDeletionOf D' g' (v'.toInst b') (v.toInst b) := by
  have := h.shift (-b') (-b)
  rw [shift_toInst_zero, shift_toInst_zero] at this
  exact ⟨_, hD.preimage_add _, _, this⟩

/-- Deleting inside a word schema with a left context. -/
private theorem deletion_append_left {m l : ℕ} {D : Set ℤ} (hD : IsWindowedInt m l D)
    {g : ℤ → ℤ} {u v v' x x' : AnySchema α} (h : IsDeletionOf D g (v'.toInst 0) (v.toInst 0))
    (hx : append u v = some x) (hx' : append u v' = some x') :
    ∃ D', IsWindowedInt m l D' ∧ ∃ g', IsDeletionOf D' g' (x'.toInst 0) (x.toInst 0) := by
  obtain ⟨a, b, hf⟩ := exists_isOrdSum_of_append hx 0
  obtain ⟨a', b', hf'⟩ := exists_isOrdSum_of_append hx' 0
  obtain ⟨D₂, hD₂, g₂, h₂⟩ := exists_shift hD h b b'
  obtain ⟨g₁, h₁⟩ := exists_isDeletionOf_toInst u a a'
  refine ⟨_, hD₂.mono fun j hj => ?_, _, h₁.ordSum h₂ hf hf'⟩
  rcases hj with ⟨hj, -⟩ | ⟨hj, -⟩
  exacts [absurd hj (Set.notMem_empty j), hj]

/-- Deleting inside a word schema with a right context. -/
private theorem deletion_append_right {m l : ℕ} {D : Set ℤ} (hD : IsWindowedInt m l D)
    {g : ℤ → ℤ} {v v' w x x' : AnySchema α} (h : IsDeletionOf D g (v'.toInst 0) (v.toInst 0))
    (hx : append v w = some x) (hx' : append v' w = some x') :
    ∃ D', IsWindowedInt m l D' ∧ ∃ g', IsDeletionOf D' g' (x'.toInst 0) (x.toInst 0) := by
  obtain ⟨a, b, hf⟩ := exists_isOrdSum_of_append hx 0
  obtain ⟨a', b', hf'⟩ := exists_isOrdSum_of_append hx' 0
  obtain ⟨D₁, hD₁, g₁, h₁⟩ := exists_shift hD h a a'
  obtain ⟨g₂, h₂⟩ := exists_isDeletionOf_toInst w b b'
  refine ⟨_, hD₁.mono fun j hj => ?_, _, h₁.ordSum h₂ hf hf'⟩
  rcases hj with ⟨hj, -⟩ | ⟨hj, -⟩
  exacts [hj, absurd hj (Set.notMem_empty j)]

/-- `δ(m, l)` satisfies the consequence of `𝒫₂` for output sets: a deletion inside a context is
a deletion from the whole word schema. -/
theorem hasContextIndependentOutputs_deletion (m l : ℕ) :
    (deletion m l : FullChannel α).HasContextIndependentOutputs := by
  intro u v v' w x x' hx hx' hv
  obtain ⟨D, hD, g, hg⟩ := mem_outputs_deletion.mp hv
  obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨y', hy', hx'⟩ := Option.bind_eq_some_iff.mp hx'
  obtain ⟨D₁, hD₁, g₁, h₁⟩ := deletion_append_left hD hg hy hy'
  exact mem_outputs_deletion.mpr (deletion_append_right hD₁ h₁ hx hx')

/-- `δ(m, l)` satisfies `𝒫₂`. -/
theorem isContextIndependent_deletion (m l : ℕ) :
    (deletion m l : FullChannel α).IsContextIndependent :=
  (isTimeInvariant_deletion m l).isContextIndependent_iff.mpr
    (hasContextIndependentOutputs_deletion m l)

/-- For `l ≤ m`, `δ(m, l)` violates `𝒫₀`: it can delete a bi-infinite word completely. -/
theorem not_preservesFiniteness_deletion [Nonempty α] {m l : ℕ} (h : l ≤ m) :
    ¬(deletion m l : FullChannel α).PreservesFiniteness := by
  inhabit α
  intro hP
  have hw : IsWindowedInt m l Set.univ := fun a => by
    rw [Set.univ_inter, ← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]
    omega
  have hy : nil ∈ (deletion m l).outputs (bi fun _ => (default : α)) :=
    mem_outputs_deletion.mpr ⟨_, hw, id, fun i hi => by simp [toInst] at hi,
      fun i hi => by simp [toInst] at hi, fun _ _ hj => absurd (Set.mem_univ _) hj⟩
  exact hP _ _ hy

/-- **Theorem 4.1 for `δ(m, l)` on all word schemata, reduced to `𝒫₁`**
[JurgensenKonstantinidis1997, p. 535]: for `m < l`, `δ(m, l)` is stationary, accepts every input
and satisfies `𝒫₀`, `𝒫₂` and `𝒫₃`, so it is a P-channel exactly when it satisfies `𝒫₁`. -/
theorem isPChannel_deletion_iff [Inhabited α] {m l : ℕ} (hml : m < l) :
    (deletion m l : FullChannel α).IsPChannel ↔
      (deletion m l : FullChannel α).HasAdmissibleFactorizations :=
  ⟨fun h => h.hasAdmissibleFactorizations, fun h =>
    { isStationary := (isTimeInvariant_deletion m l).isStationary
      forall_exists_output := forall_exists_output_deletion m l
      preservesFiniteness := preservesFiniteness_deletion hml
      hasAdmissibleFactorizations := h
      isContextIndependent := isContextIndependent_deletion m l
      emptyToEmpty := emptyToEmpty_deletion m l }⟩

end FullChannel

end Cslib.Language
