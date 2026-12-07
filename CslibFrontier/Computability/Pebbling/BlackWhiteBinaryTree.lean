/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.BlackWhite
public import CslibFrontier.Computability.Pebbling.BinaryTree

/-!
# Black-white pebbling of complete binary trees

This file determines the exact visiting and persistent black-white pebbling prices of every
vertex of the complete binary tree `T_h` (`Cslib.Pebbling.completeBinaryTree h`) in Nordström's
game without sliding, following Meyer auf der Heide [MeyerAufDerHeide1981] and Nordström
[Nordstrom2015Survey].

For every non-leaf vertex `v` at depth `d < h`, writing `k = h - d ≥ 1` for its subtree height:

* `blackWhitePebblingPrice (completeBinaryTree h) v = (h - d + 1) / 2 + 2`
  (`3, 3, 4, 4, 5, 5, …` for `k = 1, 2, 3, 4, 5, 6, …`);
* `persistentBlackWhitePebblingPrice (completeBinaryTree h) v = (h - d) / 2 + 3`
  (`3, 4, 4, 5, 5, 6, …` for `k = 1, 2, 3, 4, 5, 6, …`).

In particular, for every `h ≥ 1`:

* The root has visiting price `(h + 1) / 2 + 2` and persistent price `h / 2 + 3`, compared to
  black pebbling price `h + 2` (`Cslib.Pebbling.blackPebblingPrice_completeBinaryTree_root`),
  giving an unconditional factor-2 separation between black and black-white pebbling.
* At every even height `h ≥ 2` (starting at `T_2`, where visiting is `3` and persistent is `4`),
  the persistent price strictly exceeds the visiting price by `1`, showing that
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_le_blackWhitePebblingPrice_add_one` is tight.

## Main results

* `Cslib.Pebbling.persistentBlackWhitePebblable_completeBinaryTree`,
  `Cslib.Pebbling.blackWhitePebblable_completeBinaryTree`: matching upper bounds.
* `Cslib.Pebbling.blackWhitePebblingPrice_completeBinaryTree`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_completeBinaryTree`: exact prices for every
  non-leaf vertex.
* `Cslib.Pebbling.blackWhitePebblingPrice_completeBinaryTree_root`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_completeBinaryTree_root`: exact prices for
  the root of `T_h` (`h ≠ 0`).
* `Cslib.Pebbling.persistentBlackWhitePebblingPrice_completeBinaryTree_root_eq_add_one`: sharp
  `+1` visiting-vs-persistent gap on even-height trees `T_{2(m + 1)}`.
* `Cslib.Pebbling.two_mul_blackWhitePebblingPrice_completeBinaryTree_root_le`,
  `Cslib.Pebbling.two_mul_persistentBlackWhitePebblingPrice_completeBinaryTree_root_le`: factor-2
  separation between black and black-white pebbling on `T_h`.

## References

* [F. Meyer auf der Heide, *A comparison of two variations of a pebble game on
  graphs*][MeyerAufDerHeide1981].
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey].
-/

public section

namespace Cslib.Pebbling

/-! ## Basic tree helpers -/

private def BinaryTreeVertex.child {h : ℕ} (v : BinaryTreeVertex h) (hv : v.path.length < h)
    (b : Bool) : BinaryTreeVertex h :=
  ⟨v.path ++ [b], by simpa using Nat.succ_le_of_lt hv⟩

private theorem BinaryTreeVertex.child_length {h : ℕ} (v : BinaryTreeVertex h)
    (hv : v.path.length < h) (b : Bool) : (v.child hv b).path.length = v.path.length + 1 := by
  simp [BinaryTreeVertex.child]

private theorem BinaryTreeVertex.adj_child {h : ℕ} (v : BinaryTreeVertex h)
    (hv : v.path.length < h) (b : Bool) : (completeBinaryTree h).Adj (v.child hv b) v :=
  completeBinaryTree_adj.2 ⟨b, rfl⟩

private theorem BinaryTreeVertex.adj_eq_child_or {h : ℕ} (v : BinaryTreeVertex h)
    {u : BinaryTreeVertex h} (hv : v.path.length < h) (hadj : (completeBinaryTree h).Adj u v) :
    u = v.child hv false ∨ u = v.child hv true := by
  obtain ⟨b, hb⟩ := completeBinaryTree_adj.1 hadj
  cases b with
  | false => exact .inl (BinaryTreeVertex.ext hb)
  | true => exact .inr (BinaryTreeVertex.ext hb)

private theorem binaryTree_below_disjoint {h : ℕ} {v : BinaryTreeVertex h} {b₁ b₂ : Bool}
    (hne : b₁ ≠ b₂) {u₁ u₂ : BinaryTreeVertex h}
    (h₁ : u₁.path = v.path ++ [b₁]) (h₂ : u₂.path = v.path ++ [b₂])
    {w : BinaryTreeVertex h} (hw₁ : w ∈ u₁.below) (hw₂ : w ∈ u₂.below) : False := by
  obtain ⟨r₁, hr₁⟩ := BinaryTreeVertex.mem_below.1 hw₁
  obtain ⟨r₂, hr₂⟩ := BinaryTreeVertex.mem_below.1 hw₂
  rw [h₁] at hr₁
  rw [h₂] at hr₂
  have heq : v.path ++ (b₁ :: r₁) = v.path ++ (b₂ :: r₂) := by
    simpa [List.append_assoc] using hr₁.trans hr₂.symm
  exact hne (List.cons.inj (List.append_cancel_left heq)).1

private theorem binaryTree_not_mem_child_below {h : ℕ} {v c : BinaryTreeVertex h} {b : Bool}
    (hc : c.path = v.path ++ [b]) : v ∉ c.below := fun hv => by
  have hlen := (hc ▸ BinaryTreeVertex.mem_below.1 hv).length_le
  simp only [List.length_append, List.length_singleton] at hlen
  omega

private theorem binaryTree_child_below_subset {h : ℕ} {v c : BinaryTreeVertex h} {b : Bool}
    (hc : c.path = v.path ++ [b]) {w : BinaryTreeVertex h} (hw : w ∈ c.below) :
    w ∈ v.below :=
  BinaryTreeVertex.mem_below.2
    ((List.prefix_append _ _).trans (hc ▸ BinaryTreeVertex.mem_below.1 hw))

/-! ## Upper bounds -/

private theorem completeBinaryTree_graded_succ {h : ℕ} (u : BinaryTreeVertex h) (k : ℕ)
    (huk : h - u.path.length = k + 1) :
    ∃ y z, h - y.path.length = k ∧ h - z.path.length = k ∧
      ∀ w, (completeBinaryTree h).Adj w u → w = y ∨ w = z :=
  ⟨u.child (by omega) false, u.child (by omega) true,
    by
      rw [BinaryTreeVertex.child_length]
      omega,
    by
      rw [BinaryTreeVertex.child_length]
      omega,
    fun _ => u.adj_eq_child_or (by omega)⟩

private theorem completeBinaryTree_leaf_of_sub_zero {h : ℕ} (u : BinaryTreeVertex h)
    (hu : h - u.path.length = 0) : ∀ w, ¬ (completeBinaryTree h).Adj w u := fun _ =>
  completeBinaryTree_not_adj_of_length_eq (Nat.le_antisymm u.length_le (Nat.le_of_sub_eq_zero hu))

/-- Every non-leaf vertex `v` of `T_h` at depth `d < h` is persistently black-white pebblable with
`(h - d) / 2 + 3` pebbles. -/
theorem persistentBlackWhitePebblable_completeBinaryTree {h : ℕ} (v : BinaryTreeVertex h)
    (hv : v.path.length < h) :
    PersistentBlackWhitePebblable (completeBinaryTree h) ((h - v.path.length) / 2 + 3) v :=
  persistentBlackWhitePebblable_of_graded_two_pred (fun u => h - u.path.length)
    (fun u hu _ => completeBinaryTree_leaf_of_sub_zero u hu _)
    completeBinaryTree_graded_succ (by omega)

/-- Every non-leaf vertex `v` of `T_h` at depth `d < h` is (visiting) black-white pebblable with
`(h - d + 1) / 2 + 2` pebbles. -/
theorem blackWhitePebblable_completeBinaryTree {h : ℕ} (v : BinaryTreeVertex h)
    (hv : v.path.length < h) :
    BlackWhitePebblable (completeBinaryTree h) ((h - v.path.length + 1) / 2 + 2) v :=
  blackWhitePebblable_of_graded_two_pred (fun u => h - u.path.length)
    (fun u hu _ => completeBinaryTree_leaf_of_sub_zero u hu _)
    completeBinaryTree_graded_succ (by omega)

/-! ## Lower bounds via nested empty-to-empty intervals -/

/-- A valid unbudgeted trace `C 0, …, C N` of black-white moves on `G`. -/
private def IsBWTrace {V : Type*} [DecidableEq V] (G : Digraph V) (N : ℕ)
    (C : ℕ → BWConfig V) : Prop :=
  ∀ i < N, ∃ m, BlackWhiteStep G (C i) m (C (i + 1))

/-- Region `R` carries no pebble in configuration `C`. -/
private def RegionEmpty {V : Type*} [DecidableEq V] (R : Set V) (C : BWConfig V) : Prop :=
  ∀ w ∈ C.pebbles, w ∉ R

/-- Every black-white trace starting and ending with `R` empty that pebbles `v` must at some
step hold at least `n` pebbles inside `R`. -/
private def ForcesBWPebbles {V : Type*} [DecidableEq V] (G : Digraph V) (R : Set V)
    (v : V) (n : ℕ) : Prop :=
  ∀ (N : ℕ) (C : ℕ → BWConfig V), IsBWTrace G N C →
    RegionEmpty R (C 0) → RegionEmpty R (C N) →
    (∃ t ≤ N, v ∈ (C t).pebbles) →
    ∃ t ≤ N, ∃ S : Finset V, S ⊆ (C t).pebbles ∧ (∀ w ∈ S, w ∈ R) ∧ n ≤ S.card

/-- Convert an `LTS.MTr` run into an indexed trace with uniform cardinality bound `s`. -/
private theorem mTr_to_trace {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    {C₀ D : BWConfig V} {ms : List (BWMove V)} (h : (blackWhitePebbleGame G s).MTr C₀ ms D)
    (hC₀ : C₀.card ≤ s) :
    ∃ (N : ℕ) (C : ℕ → BWConfig V), C 0 = C₀ ∧ C N = D ∧ IsBWTrace G N C ∧
      ∀ t ≤ N, (C t).card ≤ s := by
  induction h with
  | @refl C₁ =>
    exact ⟨0, fun _ => C₁, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ => hC₀⟩
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    obtain ⟨N, C, h0, hN, htrC, hcard⟩ := ih htr.2
    refine ⟨N + 1, fun i => match i with | 0 => C₁ | j + 1 => C j, rfl, hN, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        dsimp only
        rw [h0]
        exact ⟨m, htr.1⟩
      | succ j => exact htrC j (Nat.lt_of_succ_lt_succ hi)
    · intro t ht
      cases t with
      | zero => exact hC₀
      | succ j => exact hcard j (Nat.le_of_succ_le_succ ht)

/-- Convert two composed `LTS.MTr` runs into a single indexed trace hitting the midpoint. -/
private theorem mTr_comp_to_trace {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    {C₀ D E : BWConfig V} {ms₁ ms₂ : List (BWMove V)}
    (h₁ : (blackWhitePebbleGame G s).MTr C₀ ms₁ D) (h₂ : (blackWhitePebbleGame G s).MTr D ms₂ E)
    (hC₀ : C₀.card ≤ s) :
    ∃ (N t₀ : ℕ) (C : ℕ → BWConfig V), C 0 = C₀ ∧ C t₀ = D ∧ C N = E ∧ t₀ ≤ N ∧
      IsBWTrace G N C ∧ ∀ t ≤ N, (C t).card ≤ s := by
  obtain ⟨N₁, C₁, h0₁, hN₁, htr₁, hcard₁⟩ := mTr_to_trace h₁ hC₀
  have hD : D.card ≤ s := hN₁ ▸ hcard₁ N₁ le_rfl
  obtain ⟨N₂, C₂, h0₂, hN₂, htr₂, hcard₂⟩ := mTr_to_trace h₂ hD
  refine ⟨N₁ + N₂, N₁, fun i => if i ≤ N₁ then C₁ i else C₂ (i - N₁), ?_, ?_, ?_,
    Nat.le_add_right N₁ N₂, ?_, ?_⟩
  · simp [h0₁]
  · simp [hN₁]
  · by_cases h2 : N₂ = 0
    · subst h2
      simpa [hN₁, ← h0₂] using hN₂
    · have hgt : ¬ N₁ + N₂ ≤ N₁ := by omega
      simp [hgt, hN₂]
  · intro i hi
    by_cases hlt : i < N₁
    · have h1 : i ≤ N₁ := Nat.le_of_lt hlt
      have h2 : i + 1 ≤ N₁ := hlt
      simpa [h1, h2] using htr₁ i hlt
    · by_cases heq : i = N₁
      · subst i
        have hgt : ¬ N₁ + 1 ≤ N₁ := by omega
        have hsub : N₁ + 1 - N₁ = 1 := by omega
        simpa [hgt, hsub, hN₁, ← h0₂] using htr₂ 0 (by omega)
      · have hgt1 : ¬ i ≤ N₁ := by omega
        have hgt2 : ¬ i + 1 ≤ N₁ := by omega
        have hsub : i + 1 - N₁ = i - N₁ + 1 := by omega
        simpa [hgt1, hgt2, hsub] using htr₂ (i - N₁) (by omega)
  · intro t ht
    by_cases hle : t ≤ N₁
    · simpa [hle] using hcard₁ t hle
    · simpa [hle] using hcard₂ (t - N₁) (by omega)

/-- Restrict a trace `C` to a subinterval `[a, b]` (`a ≤ b ≤ N`). -/
private theorem forcesBWPebbles_subinterval {V : Type*} [DecidableEq V] {G : Digraph V}
    {R : Set V} {v : V} {n : ℕ} (hF : ForcesBWPebbles G R v n) (hn : 1 ≤ n)
    {N a b s₀ : ℕ} {C : ℕ → BWConfig V} (hC : IsBWTrace G N C)
    (hab : a ≤ b) (hbN : b ≤ N) (ha : RegionEmpty R (C a)) (hb : RegionEmpty R (C b))
    (hs₀a : a ≤ s₀) (hs₀b : s₀ ≤ b) (hv : v ∈ (C s₀).pebbles) :
    ∃ t, a < t ∧ t < b ∧ ∃ S : Finset V, S ⊆ (C t).pebbles ∧ (∀ w ∈ S, w ∈ R) ∧ n ≤ S.card := by
  have hsub : IsBWTrace G (b - a) (fun i => C (a + i)) := fun i hi => hC (a + i) (by omega)
  have hb' : RegionEmpty R (C (a + (b - a))) := by rwa [Nat.add_sub_cancel' hab]
  obtain ⟨j, hj, S, hSsub, hSR, hScard⟩ :=
    hF (b - a) (fun i => C (a + i)) hsub ha hb'
      ⟨s₀ - a, by omega, by rwa [Nat.add_sub_cancel' hs₀a]⟩
  have hneS : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨w, hwS⟩ := hneS
  have hj0 : j ≠ 0 := by
    intro h0
    have hw' : w ∈ (C a).pebbles := by simpa [h0] using hSsub hwS
    exact ha w hw' (hSR w hwS)
  have hjb : j ≠ b - a := by
    intro hba
    have hw' : w ∈ (C b).pebbles := by
      simpa [hba, Nat.add_sub_cancel' hab] using hSsub hwS
    exact hb w hw' (hSR w hwS)
  exact ⟨a + j, by omega, by omega, S, hSsub, hSR, hScard⟩

/-- Last index `i ∈ [a, s₀)` satisfying `P`, when `P a` holds and `P s₀` fails. -/
private theorem exists_last_lt {P : ℕ → Prop} {a s₀ : ℕ} (has : a ≤ s₀)
    (ha : P a) (hs : ¬ P s₀) :
    ∃ i, a ≤ i ∧ i < s₀ ∧ P i ∧ ∀ t, i < t → t ≤ s₀ → ¬ P t := by
  classical
  let bad : Finset ℕ := (Finset.Icc a s₀).filter P
  have hne : bad.Nonempty := ⟨a, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, has⟩, ha⟩⟩
  let i := bad.max' hne
  have hi_mem := Finset.mem_filter.1 (Finset.max'_mem bad hne)
  have hai : a ≤ i := (Finset.mem_Icc.1 hi_mem.1).1
  have hi_lt : i < s₀ := lt_of_le_of_ne (Finset.mem_Icc.1 hi_mem.1).2 fun h => hs (h ▸ hi_mem.2)
  refine ⟨i, hai, hi_lt, hi_mem.2, fun t hit hts htP => ?_⟩
  have ht_mem : t ∈ bad := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hts⟩, htP⟩
  exact absurd (Finset.le_max' bad t ht_mem) (not_le_of_gt hit)

/-- First index `j ∈ (s₀, b]` satisfying `P`, when `P s₀` fails and `P b` holds. -/
private theorem exists_first_gt {P : ℕ → Prop} {s₀ b : ℕ} (hsb : s₀ ≤ b)
    (hs : ¬ P s₀) (hb : P b) :
    ∃ j, s₀ < j ∧ j ≤ b ∧ P j ∧ ∀ t, s₀ ≤ t → t < j → ¬ P t := by
  obtain ⟨k, _, hlt, hkP, hmax⟩ :=
    exists_last_lt (P := fun k => P (b - k)) (Nat.zero_le (b - s₀))
      (by simpa using hb) (by rwa [Nat.sub_sub_self hsb])
  refine ⟨b - k, by omega, Nat.sub_le b k, hkP, fun t hst htj htP => ?_⟩
  exact hmax (b - t) (by omega) (by omega) (by rwa [Nat.sub_sub_self (by omega)])

/-- Last index `a ≤ s₀` where `R` is empty, and first index `b ≥ s₀` (`b ≤ b₀`) where `R` is
empty, given that `R` is empty at `a₀ ≤ s₀` and `b₀ ≥ s₀` and nonempty at `s₀`. -/
private theorem exists_empty_interval {V : Type*} [DecidableEq V] {R : Set V}
    {C : ℕ → BWConfig V} {a₀ s₀ b₀ : ℕ} (ha₀ : a₀ ≤ s₀) (hb₀ : s₀ ≤ b₀)
    (he_a₀ : RegionEmpty R (C a₀)) (he_b₀ : RegionEmpty R (C b₀))
    (hne : ¬ RegionEmpty R (C s₀)) :
    ∃ a b, a₀ ≤ a ∧ a < s₀ ∧ s₀ < b ∧ b ≤ b₀ ∧
      RegionEmpty R (C a) ∧ RegionEmpty R (C b) ∧
      ∀ t, a < t → t < b → ∃ w ∈ (C t).pebbles, w ∈ R := by
  obtain ⟨a, ha_le, ha_s₀, hea, hleft⟩ :=
    exists_last_lt (P := fun t => RegionEmpty R (C t)) ha₀ he_a₀ hne
  obtain ⟨b, hs₀_b, hb_le, heb, hright⟩ :=
    exists_first_gt (P := fun t => RegionEmpty R (C t)) hb₀ hne he_b₀
  refine ⟨a, b, ha_le, ha_s₀, hs₀_b, hb_le, hea, heb, fun t hat htb => ?_⟩
  by_contra hcon
  push Not at hcon
  by_cases hts : t ≤ s₀
  · exact hleft t hat hts hcon
  · exact hright t (by omega) htb hcon

/-- Last time `i` in `[a, s₀)` before a black pebble on `v` at `s₀` where `v` is placed black. -/
private theorem exists_last_placeBlack {V : Type*} [DecidableEq V] {G : Digraph V} {N a s₀ : ℕ}
    {C : ℕ → BWConfig V} (hC : IsBWTrace G N C) (has : a ≤ s₀) (hsN : s₀ ≤ N)
    {v : V} (hva : v ∉ (C a).black) (hvs : v ∈ (C s₀).black) :
    ∃ i, a ≤ i ∧ i < s₀ ∧ v ∉ (C i).black ∧ (∀ u, G.Adj u v → u ∈ (C i).pebbles) ∧
      ∀ t, i < t → t ≤ s₀ → v ∈ (C t).black := by
  obtain ⟨i, hai, hi_lt, hi_not, hmax⟩ :=
    exists_last_lt (P := fun t => v ∉ (C t).black) has hva (not_not.2 hvs)
  have hkeep : ∀ t, i < t → t ≤ s₀ → v ∈ (C t).black :=
    fun t hit hts => not_not.1 (hmax t hit hts)
  have hv_next : v ∈ (C (i + 1)).black := hkeep (i + 1) (Nat.lt_succ_self i) hi_lt
  obtain ⟨m, hm⟩ := hC i (by omega)
  refine ⟨i, hai, hi_lt, hi_not, ?_, hkeep⟩
  generalize C (i + 1) = D at hm hv_next
  cases hm with
  | @placeBlack w hw =>
    exact (Finset.mem_insert.1 hv_next).elim (fun h => h ▸ hw) (fun h => absurd h hi_not)
  | removeBlack => exact absurd (Finset.mem_of_mem_erase hv_next) hi_not
  | placeWhite | removeWhite => exact absurd hv_next hi_not

/-- First time `i` in `[s₀, b)` after a white pebble on `v` at `s₀` where `v` is removed white. -/
private theorem exists_first_removeWhite {V : Type*} [DecidableEq V] {G : Digraph V} {N s₀ b : ℕ}
    {C : ℕ → BWConfig V} (hC : IsBWTrace G N C) (hsb : s₀ ≤ b) (hbN : b ≤ N)
    {v : V} (hvs : v ∈ (C s₀).white) (hvb : v ∉ (C b).white) :
    ∃ i, s₀ ≤ i ∧ i < b ∧ (∀ u, G.Adj u v → u ∈ (C i).pebbles) ∧
      ∀ t, s₀ ≤ t → t ≤ i → v ∈ (C t).white := by
  obtain ⟨j, hs_lt, hjb, hnotj, hmin⟩ :=
    exists_first_gt (P := fun t => v ∉ (C t).white) hsb (not_not.2 hvs) hvb
  have hkeep : ∀ t, s₀ ≤ t → t < j → v ∈ (C t).white :=
    fun t hst htj => not_not.1 (hmin t hst htj)
  have hprev : v ∈ (C (j - 1)).white := hkeep (j - 1) (by omega) (by omega)
  obtain ⟨m, hm⟩ := hC (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hm
  refine ⟨j - 1, by omega, by omega, ?_, fun t hst hti => hkeep t hst (by omega)⟩
  generalize C j = D at hm hnotj
  cases hm with
  | placeBlack | removeBlack => exact absurd hprev hnotj
  | placeWhite => exact absurd (Finset.mem_insert_of_mem hprev) hnotj
  | @removeWhite w hw =>
    by_cases hvw : v = w
    · subst hvw
      exact hw
    · exact absurd (Finset.mem_erase.2 ⟨hvw, hprev⟩) hnotj

/-- At some time `s ≤ N` in a trace starting and ending with `R` empty that pebbles `v ∈ R`,
`v` and all of its predecessors simultaneously carry pebbles. -/
private theorem exists_step_with_preds {V : Type*} [DecidableEq V] {G : Digraph V} {N t₀ : ℕ}
    {C : ℕ → BWConfig V} (hC : IsBWTrace G N C) {R : Set V}
    (h0 : RegionEmpty R (C 0)) (hN : RegionEmpty R (C N)) (ht₀N : t₀ ≤ N)
    {v : V} (hvR : v ∈ R) (hvt₀ : v ∈ (C t₀).pebbles) :
    ∃ s ≤ N, v ∈ (C s).pebbles ∧ ∀ u, G.Adj u v → u ∈ (C s).pebbles := by
  rcases Finset.mem_union.1 hvt₀ with hvb | hvw
  · obtain ⟨i, _, hit, hvnot, hpred, hkeep⟩ :=
      exists_last_placeBlack hC (Nat.zero_le t₀) ht₀N
        (fun h => h0 v (Finset.mem_union_left _ h) hvR) hvb
    obtain ⟨m, hm⟩ := hC i (by omega)
    have hvi1 : v ∈ (C (i + 1)).black := hkeep (i + 1) (Nat.lt_succ_self i) hit
    refine ⟨i + 1, by omega, Finset.mem_union_left _ hvi1, ?_⟩
    generalize C (i + 1) = D at hm hvi1
    cases hm with
    | placeBlack =>
      exact fun u hu =>
        Finset.union_subset_union (Finset.subset_insert _ _) Finset.Subset.rfl (hpred u hu)
    | removeBlack => exact absurd (Finset.mem_of_mem_erase hvi1) hvnot
    | placeWhite | removeWhite => exact absurd hvi1 hvnot
  · obtain ⟨i, _, hiN, hpred, hkeep⟩ :=
      exists_first_removeWhite hC ht₀N le_rfl hvw
        (fun h => hN v (Finset.mem_union_right _ h) hvR)
    exact ⟨i, by omega, Finset.mem_union_right _ (hkeep i (by omega) le_rfl), hpred⟩

/-- Base case: every non-leaf vertex of `T_h` forces `3` pebbles in its subtree. -/
private theorem forcesBWPebbles_completeBinaryTree_three {h : ℕ} (v : BinaryTreeVertex h)
    (hv : v.path.length < h) :
    ForcesBWPebbles (completeBinaryTree h) v.below v 3 := by
  intro N C hC h0 hN ⟨t, htN, hvt⟩
  let y := v.child hv false
  let z := v.child hv true
  have hv_mem : v ∈ v.below := BinaryTreeVertex.mem_below.2 (List.prefix_refl _)
  obtain ⟨s, hsN, hvs, hpred⟩ := exists_step_with_preds hC h0 hN htN hv_mem hvt
  have hyz : y ≠ z := fun e => by simpa [y, z, BinaryTreeVertex.child] using congrArg (·.path) e
  have hyv : v ≠ y := fun e => by simpa [y, BinaryTreeVertex.child] using congrArg (·.path.length) e
  have hzv : v ≠ z := fun e => by simpa [z, BinaryTreeVertex.child] using congrArg (·.path.length) e
  refine ⟨s, hsN, {v, y, z}, ?_, ?_, (Finset.card_eq_three.2 ⟨v, y, z, hyv, hzv, hyz, rfl⟩).ge⟩
  · simp [Finset.insert_subset_iff, hvs, hpred y (v.adj_child hv false),
      hpred z (v.adj_child hv true)]
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hv_mem
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact binaryTree_child_below_subset rfl (BinaryTreeVertex.mem_below.2 (List.prefix_refl _))
      · exact Finset.mem_singleton.1 hw ▸
          binaryTree_child_below_subset rfl (BinaryTreeVertex.mem_below.2 (List.prefix_refl _))

private theorem insert_witness_sub {V : Type*} {P S : Finset V} {R R' : Set V}
    {m : ℕ} (hSsub : S ⊆ P) (hSR' : ∀ x ∈ S, x ∈ R') (hR'R : ∀ x ∈ R', x ∈ R)
    (hScard : m ≤ S.card) {w : V} (hwP : w ∈ P) (hwR : w ∈ R) (hwnot : w ∉ R') :
    ∃ T : Finset V, T ⊆ P ∧ (∀ x ∈ T, x ∈ R) ∧ m + 1 ≤ T.card := by
  classical
  refine ⟨insert w S, Finset.insert_subset hwP hSsub,
    (Finset.forall_mem_insert _ _ _).2 ⟨hwR, fun x hx => hR'R x (hSR' x hx)⟩, ?_⟩
  rw [Finset.card_insert_of_notMem fun h => hwnot (hSR' w h)]
  omega

private theorem exists_child_empty_interval {h a₀ sc b₀ : ℕ}
    {C : ℕ → BWConfig (BinaryTreeVertex h)} {u : BinaryTreeVertex h} (hu : u.path.length < h)
    (b : Bool) (ha : a₀ ≤ sc) (hb : sc ≤ b₀)
    (he_a : RegionEmpty u.below (C a₀)) (he_b : RegionEmpty u.below (C b₀))
    (hmem : u.child hu b ∈ (C sc).pebbles) :
    ∃ c d, a₀ ≤ c ∧ c < sc ∧ sc < d ∧ d ≤ b₀ ∧
      RegionEmpty (u.child hu b).below (C c) ∧ RegionEmpty (u.child hu b).below (C d) ∧
      ∀ t, c < t → t < d → ∃ w ∈ (C t).pebbles, w ∈ (u.child hu b).below :=
  exists_empty_interval ha hb
    (fun w hw hsub => he_a w hw (binaryTree_child_below_subset rfl hsub))
    (fun w hw hsub => he_b w hw (binaryTree_child_below_subset rfl hsub))
    (fun h => h _ hmem (BinaryTreeVertex.mem_below.2 (List.prefix_refl _)))

/-- Common subinterval-plus-extra-pebble lift: given a child `r₂` that forces `m` pebbles on an
empty-to-empty interval `(cl, dl)` containing `sc` and an extra pebble in `R \ r₂.below` at every
interior time `t ∈ (cl, dl)`, produce `m + 1` pebbles inside `R`. -/
private theorem exists_child_witness_add_one {h N cl sc dl m : ℕ}
    {C : ℕ → BWConfig (BinaryTreeVertex h)} (hC : IsBWTrace (completeBinaryTree h) N C)
    {R : Set (BinaryTreeVertex h)} {r₂ : BinaryTreeVertex h}
    (hF : ForcesBWPebbles (completeBinaryTree h) r₂.below r₂ m) (hm : 1 ≤ m)
    (hcl : cl < sc) (hdl : sc < dl) (hdlN : dl ≤ N)
    (he_cl : RegionEmpty r₂.below (C cl)) (he_dl : RegionEmpty r₂.below (C dl))
    (hr₂_sc : r₂ ∈ (C sc).pebbles) (hsub : ∀ x ∈ r₂.below, x ∈ R)
    (hextra : ∀ t, cl < t → t < dl → ∃ w ∈ (C t).pebbles, w ∈ R ∧ w ∉ r₂.below) :
    ∃ t ≤ N, ∃ T : Finset (BinaryTreeVertex h),
      T ⊆ (C t).pebbles ∧ (∀ w ∈ T, w ∈ R) ∧ m + 1 ≤ T.card := by
  obtain ⟨t, hclt, htdl, S, hSsub, hSr₂, hScard⟩ :=
    forcesBWPebbles_subinterval hF hm hC (by omega) hdlN he_cl he_dl (by omega) (by omega) hr₂_sc
  obtain ⟨w, hwC, hwR, hwnot⟩ := hextra t hclt htdl
  exact ⟨t, by omega, insert_witness_sub hSsub hSr₂ hsub hScard hwC hwR hwnot⟩

/-- Given both children of `u` empty at `a₀` and `b₀` and pebbled at `sc ∈ [a₀, b₀]`, return the
two distinct branches ordered so `br₂` enters no earlier than `br₁` (`cl₁ ≤ cl₂`). -/
private theorem exists_child_intervals_le_left {h a₀ sc b₀ : ℕ}
    {C : ℕ → BWConfig (BinaryTreeVertex h)} {u : BinaryTreeVertex h} (hu : u.path.length < h)
    (ha : a₀ ≤ sc) (hb : sc ≤ b₀)
    (he_a : ∀ b, RegionEmpty (u.child hu b).below (C a₀))
    (he_b : ∀ b, RegionEmpty (u.child hu b).below (C b₀))
    (hpred : ∀ b, u.child hu b ∈ (C sc).pebbles) :
    ∃ (br₁ br₂ : Bool) (cl₁ dl₁ cl₂ dl₂ : ℕ), br₁ ≠ br₂ ∧
      a₀ ≤ cl₁ ∧ cl₁ ≤ cl₂ ∧ cl₂ < sc ∧ sc < dl₁ ∧ sc < dl₂ ∧ dl₂ ≤ b₀ ∧
      RegionEmpty (u.child hu br₂).below (C cl₂) ∧ RegionEmpty (u.child hu br₂).below (C dl₂) ∧
      ∀ t, cl₁ < t → t < dl₁ → ∃ w ∈ (C t).pebbles, w ∈ (u.child hu br₁).below := by
  have he (b : Bool) := exists_empty_interval ha hb (he_a b) (he_b b)
    (fun h => h _ (hpred b) (BinaryTreeVertex.mem_below.2 (List.prefix_refl _)))
  obtain ⟨c₁, d₁, hac₁, hc₁s, hsd₁, hd₁b, he_c₁, he_d₁, hnon₁⟩ := he false
  obtain ⟨c₂, d₂, hac₂, hc₂s, hsd₂, hd₂b, he_c₂, he_d₂, hnon₂⟩ := he true
  by_cases hcc : c₁ ≤ c₂
  · exact ⟨false, true, c₁, d₁, c₂, d₂, by decide, hac₁, hcc, hc₂s, hsd₁, hsd₂, hd₂b,
      he_c₂, he_d₂, hnon₁⟩
  · exact ⟨true, false, c₂, d₂, c₁, d₁, by decide, hac₂, by omega, hc₁s, hsd₂, hsd₁, hd₁b,
      he_c₁, he_d₁, hnon₂⟩

/-- Dual branch ordering: `br₂` exits no later than `br₁` (`dl₂ ≤ dl₁`). -/
private theorem exists_child_intervals_le_right {h a₀ sc b₀ : ℕ}
    {C : ℕ → BWConfig (BinaryTreeVertex h)} {u : BinaryTreeVertex h} (hu : u.path.length < h)
    (ha : a₀ ≤ sc) (hb : sc ≤ b₀)
    (he_a : ∀ b, RegionEmpty (u.child hu b).below (C a₀))
    (he_b : ∀ b, RegionEmpty (u.child hu b).below (C b₀))
    (hpred : ∀ b, u.child hu b ∈ (C sc).pebbles) :
    ∃ (br₁ br₂ : Bool) (cl₁ dl₁ cl₂ dl₂ : ℕ), br₁ ≠ br₂ ∧
      a₀ ≤ cl₂ ∧ cl₁ < sc ∧ cl₂ < sc ∧ sc < dl₂ ∧ dl₂ ≤ dl₁ ∧ dl₂ ≤ b₀ ∧
      RegionEmpty (u.child hu br₂).below (C cl₂) ∧ RegionEmpty (u.child hu br₂).below (C dl₂) ∧
      ∀ t, cl₁ < t → t < dl₁ → ∃ w ∈ (C t).pebbles, w ∈ (u.child hu br₁).below := by
  have he (b : Bool) := exists_empty_interval ha hb (he_a b) (he_b b)
    (fun h => h _ (hpred b) (BinaryTreeVertex.mem_below.2 (List.prefix_refl _)))
  obtain ⟨c₁, d₁, hac₁, hc₁s, hsd₁, hd₁b, he_c₁, he_d₁, hnon₁⟩ := he false
  obtain ⟨c₂, d₂, hac₂, hc₂s, hsd₂, hd₂b, he_c₂, he_d₂, hnon₂⟩ := he true
  by_cases hdd : d₂ ≤ d₁
  · exact ⟨false, true, c₁, d₁, c₂, d₂, by decide, hac₂, hc₁s, hc₂s, hsd₂, hdd, hd₂b,
      he_c₂, he_d₂, hnon₁⟩
  · exact ⟨true, false, c₂, d₂, c₁, d₁, by decide, hac₁, hc₂s, hc₁s, hsd₁, by omega, hd₁b,
      he_c₁, he_d₁, hnon₂⟩

/-- Overlap case 1 (`p` carries a black pebble at `s₀`): run IH on whichever child of `p` has the
later left endpoint. -/
private theorem forcesBWPebbles_overlap_black_p {h N s₀ a_p b_p a_q b_q m : ℕ}
    {C : ℕ → BWConfig (BinaryTreeVertex h)} (hC : IsBWTrace (completeBinaryTree h) N C)
    {v p q : BinaryTreeVertex h} {bp bq : Bool}
    (hp_path : p.path = v.path ++ [bp]) (hq_path : q.path = v.path ++ [bq]) (hbpq : bp ≠ bq)
    (hp_lt : p.path.length < h)
    (hIH : ∀ u : BinaryTreeVertex h, u.path.length = v.path.length + 2 →
      ForcesBWPebbles (completeBinaryTree h) u.below u m)
    (hm : 1 ≤ m)
    (hap : a_p < a_q) (has : a_q < s₀) (hsb : s₀ < b_p) (hbpq_lt : b_p < b_q) (hbN : b_q ≤ N)
    (he_ap : RegionEmpty p.below (C a_p)) (he_bp : RegionEmpty p.below (C b_p))
    (hnon_q : ∀ t, a_q < t → t < b_q → ∃ w ∈ (C t).pebbles, w ∈ q.below)
    (hp_black : p ∈ (C s₀).black) :
    ∃ t ≤ N, ∃ S : Finset (BinaryTreeVertex h),
      S ⊆ (C t).pebbles ∧ (∀ w ∈ S, w ∈ v.below) ∧ m + 1 ≤ S.card := by
  have hp_below : p ∈ p.below := BinaryTreeVertex.mem_below.2 (List.prefix_refl _)
  obtain ⟨sp, hasp, hsps₀, _, hpred_p, hkeep_p⟩ :=
    exists_last_placeBlack hC (by omega) (by omega)
      (fun h => he_ap p (Finset.mem_union_left _ h) hp_below) hp_black
  obtain ⟨br₁, br₂, cl₁, dl₁, cl₂, dl₂, hbr, _, hcl, hcl₂, hsp_dl₁, hsp_dl₂, hdl₂,
      he_cl₂, he_dl₂, hnon_r₁⟩ :=
    exists_child_intervals_le_left hp_lt hasp (by omega)
      (fun _ _ hw hs => he_ap _ hw (binaryTree_child_below_subset rfl hs))
      (fun _ _ hw hs => he_bp _ hw (binaryTree_child_below_subset rfl hs))
      (fun b => hpred_p _ (p.adj_child hp_lt b))
  refine exists_child_witness_add_one hC
    (hIH (p.child hp_lt br₂) (by simp [BinaryTreeVertex.child, hp_path])) hm hcl₂ hsp_dl₂
    (by omega) he_cl₂ he_dl₂ (hpred_p _ (p.adj_child hp_lt br₂))
    (fun _ hx => binaryTree_child_below_subset hp_path (binaryTree_child_below_subset rfl hx))
    fun t hcl₂t htdl₂ => ?_
  by_cases ht1 : t ≤ sp
  · obtain ⟨w, hwC, hwr₁⟩ := hnon_r₁ t (by omega) (by omega)
    exact ⟨w, hwC,
      binaryTree_child_below_subset hp_path (binaryTree_child_below_subset rfl hwr₁),
      fun hwr₂ => binaryTree_below_disjoint hbr rfl rfl hwr₁ hwr₂⟩
  · by_cases ht2 : t ≤ s₀
    · exact ⟨p, Finset.mem_union_left _ (hkeep_p t (by omega) ht2),
        binaryTree_child_below_subset hp_path hp_below, binaryTree_not_mem_child_below rfl⟩
    · obtain ⟨w, hwC, hwq⟩ := hnon_q t (by omega) (by omega)
      exact ⟨w, hwC, binaryTree_child_below_subset hq_path hwq, fun hwr₂ =>
        binaryTree_below_disjoint hbpq hp_path hq_path
          (binaryTree_child_below_subset rfl hwr₂) hwq⟩

/-- Any pebbled vertex `q` at `s₀ ∈ (a_q, b_p)` yields a time `sq ∈ [a_q, b_q)` where all
predecessors of `q` carry pebbles and `q` itself stays pebbled throughout `[b_p, sq]`. -/
private theorem exists_pebble_step_holding_after {h N s₀ a_q b_p b_q : ℕ}
    {C : ℕ → BWConfig (BinaryTreeVertex h)} (hC : IsBWTrace (completeBinaryTree h) N C)
    {q : BinaryTreeVertex h} (has : a_q < s₀) (hsb : s₀ < b_p) (hbpq_lt : b_p < b_q) (hbN : b_q ≤ N)
    (he_aq : RegionEmpty q.below (C a_q)) (he_bq : RegionEmpty q.below (C b_q))
    (hq_s₀ : q ∈ (C s₀).pebbles) :
    ∃ sq, a_q ≤ sq ∧ sq < b_q ∧
      (∀ u, (completeBinaryTree h).Adj u q → u ∈ (C sq).pebbles) ∧
      ∀ t, b_p ≤ t → t ≤ sq → q ∈ (C t).pebbles := by
  have hq_below : q ∈ q.below := BinaryTreeVertex.mem_below.2 (List.prefix_refl _)
  rcases Finset.mem_union.1 hq_s₀ with hq_black | hq_white
  · obtain ⟨sq, hasq, hsqs₀, _, hpred_q, _⟩ :=
      exists_last_placeBlack hC (by omega) (by omega)
        (fun h => he_aq q (Finset.mem_union_left _ h) hq_below) hq_black
    exact ⟨sq, hasq, by omega, hpred_q, fun _ h1 h2 => by omega⟩
  · obtain ⟨sq, hs₀sq, hsqbq, hpred_q, hkeep_q⟩ :=
      exists_first_removeWhite hC (by omega) hbN hq_white
        (fun h => he_bq q (Finset.mem_union_right _ h) hq_below)
    exact ⟨sq, by omega, hsqbq, hpred_q,
      fun t h1 h2 => Finset.mem_union_right _ (hkeep_q t (by omega) h2)⟩

/-- Overlap case 2: run IH on whichever child of `q` has the earlier right endpoint. -/
private theorem forcesBWPebbles_overlap_not_black_p {h N s₀ a_p b_p a_q b_q m : ℕ}
    {C : ℕ → BWConfig (BinaryTreeVertex h)} (hC : IsBWTrace (completeBinaryTree h) N C)
    {v p q : BinaryTreeVertex h} {bp bq : Bool}
    (hp_path : p.path = v.path ++ [bp]) (hq_path : q.path = v.path ++ [bq]) (hbpq : bp ≠ bq)
    (hq_lt : q.path.length < h)
    (hIH : ∀ u : BinaryTreeVertex h, u.path.length = v.path.length + 2 →
      ForcesBWPebbles (completeBinaryTree h) u.below u m)
    (hm : 1 ≤ m)
    (hap : a_p < a_q) (has : a_q < s₀) (hsb : s₀ < b_p) (hbpq_lt : b_p < b_q) (hbN : b_q ≤ N)
    (he_aq : RegionEmpty q.below (C a_q)) (he_bq : RegionEmpty q.below (C b_q))
    (hnon_p : ∀ t, a_p < t → t < b_p → ∃ w ∈ (C t).pebbles, w ∈ p.below)
    (hq_s₀ : q ∈ (C s₀).pebbles) :
    ∃ t ≤ N, ∃ S : Finset (BinaryTreeVertex h),
      S ⊆ (C t).pebbles ∧ (∀ w ∈ S, w ∈ v.below) ∧ m + 1 ≤ S.card := by
  have hq_below : q ∈ q.below := BinaryTreeVertex.mem_below.2 (List.prefix_refl _)
  obtain ⟨sq, hasq, hsqbq, hpred_q, hkeep_q⟩ :=
    exists_pebble_step_holding_after hC has hsb hbpq_lt hbN he_aq he_bq hq_s₀
  obtain ⟨br₁, br₂, cl₁, dl₁, cl₂, dl₂, hbr, hcl₂, hcl₁, hcl₂s, hsq_dl₂, hdl, hdl₂b,
      he_cl₂, he_dl₂, hnon_r₁⟩ :=
    exists_child_intervals_le_right hq_lt hasq (by omega)
      (fun _ _ hw hs => he_aq _ hw (binaryTree_child_below_subset rfl hs))
      (fun _ _ hw hs => he_bq _ hw (binaryTree_child_below_subset rfl hs))
      (fun b => hpred_q _ (q.adj_child hq_lt b))
  refine exists_child_witness_add_one hC
    (hIH (q.child hq_lt br₂) (by simp [BinaryTreeVertex.child, hq_path])) hm hcl₂s hsq_dl₂
    (by omega) he_cl₂ he_dl₂ (hpred_q _ (q.adj_child hq_lt br₂))
    (fun _ hx => binaryTree_child_below_subset hq_path (binaryTree_child_below_subset rfl hx))
    fun t hcl₂t htdl₂ => ?_
  by_cases ht1 : t < b_p
  · obtain ⟨w, hwC, hwp⟩ := hnon_p t (by omega) ht1
    exact ⟨w, hwC, binaryTree_child_below_subset hp_path hwp, fun hwr₂ =>
      binaryTree_below_disjoint hbpq hp_path hq_path hwp
        (binaryTree_child_below_subset rfl hwr₂)⟩
  · by_cases ht2 : t ≤ sq
    · exact ⟨q, hkeep_q t (by omega) ht2,
        binaryTree_child_below_subset hq_path hq_below, binaryTree_not_mem_child_below rfl⟩
    · obtain ⟨w, hwC, hwr₁⟩ := hnon_r₁ t (by omega) (by omega)
      exact ⟨w, hwC,
        binaryTree_child_below_subset hq_path (binaryTree_child_below_subset rfl hwr₁),
        fun hwr₂ => binaryTree_below_disjoint hbr rfl rfl hwr₁ hwr₂⟩

/-- Helper for the overlapping-interval case (`a_p < a_q < s₀ < b_p < b_q`) of the two-step
binary-tree lower bound (`V(k + 2) ≥ V(k) + 1`). -/
private theorem forcesBWPebbles_overlap_case {h N s₀ a_p b_p a_q b_q m : ℕ}
    {C : ℕ → BWConfig (BinaryTreeVertex h)} (hC : IsBWTrace (completeBinaryTree h) N C)
    {v p q : BinaryTreeVertex h} {bp bq : Bool}
    (hp_path : p.path = v.path ++ [bp]) (hq_path : q.path = v.path ++ [bq]) (hbpq : bp ≠ bq)
    (hp_lt : p.path.length < h) (hq_lt : q.path.length < h)
    (hIH : ∀ u : BinaryTreeVertex h, u.path.length = v.path.length + 2 →
      ForcesBWPebbles (completeBinaryTree h) u.below u m)
    (hm : 1 ≤ m)
    (hap : a_p < a_q) (has : a_q < s₀) (hsb : s₀ < b_p) (hbpq_lt : b_p < b_q) (hbN : b_q ≤ N)
    (he_ap : RegionEmpty p.below (C a_p)) (he_bp : RegionEmpty p.below (C b_p))
    (he_aq : RegionEmpty q.below (C a_q)) (he_bq : RegionEmpty q.below (C b_q))
    (hnon_p : ∀ t, a_p < t → t < b_p → ∃ w ∈ (C t).pebbles, w ∈ p.below)
    (hnon_q : ∀ t, a_q < t → t < b_q → ∃ w ∈ (C t).pebbles, w ∈ q.below)
    (hq_s₀ : q ∈ (C s₀).pebbles) :
    ∃ t ≤ N, ∃ S : Finset (BinaryTreeVertex h),
      S ⊆ (C t).pebbles ∧ (∀ w ∈ S, w ∈ v.below) ∧ m + 1 ≤ S.card := by
  by_cases hp_black : p ∈ (C s₀).black
  · exact forcesBWPebbles_overlap_black_p hC hp_path hq_path hbpq hp_lt hIH hm hap has hsb hbpq_lt
      hbN he_ap he_bp hnon_q hp_black
  · exact forcesBWPebbles_overlap_not_black_p hC hp_path hq_path hbpq hq_lt hIH hm hap has hsb
      hbpq_lt hbN he_aq he_bq hnon_p hq_s₀

private theorem forcesBWPebbles_completeBinaryTree_aux {h : ℕ} :
    ∀ k : ℕ, ∀ v : BinaryTreeVertex h, v.path.length + k = h → k ≠ 0 →
      ForcesBWPebbles (completeBinaryTree h) v.below v ((k + 1) / 2 + 2)
  | 0, _, _, hk => absurd rfl hk
  | 1, v, hv, _ => forcesBWPebbles_completeBinaryTree_three v (by omega)
  | 2, v, hv, _ => forcesBWPebbles_completeBinaryTree_three v (by omega)
  | k + 3, v, hv, _ => by
    intro N C hC h0 hN ⟨t₀, ht₀N, hvt₀⟩
    have hv_lt : v.path.length < h := by omega
    have hv_mem : v ∈ v.below := BinaryTreeVertex.mem_below.2 (List.prefix_refl _)
    obtain ⟨s₀, hs₀N, _, hpred⟩ := exists_step_with_preds hC h0 hN ht₀N hv_mem hvt₀
    obtain ⟨ay, by_, _, hays₀, hs₀by, hbyN, he_ay, he_by, hnon_y⟩ :=
      exists_child_empty_interval hv_lt false (Nat.zero_le s₀) hs₀N h0 hN
        (hpred _ (v.adj_child hv_lt false))
    obtain ⟨az, bz, _, hazs₀, hs₀bz, hbzN, he_az, he_bz, hnon_z⟩ :=
      exists_child_empty_interval hv_lt true (Nat.zero_le s₀) hs₀N h0 hN
        (hpred _ (v.adj_child hv_lt true))
    have hIH_k : ∀ u : BinaryTreeVertex h, u.path.length = v.path.length + 2 →
        ForcesBWPebbles (completeBinaryTree h) u.below u ((k + 1 + 1) / 2 + 2) :=
      fun u hu => forcesBWPebbles_completeBinaryTree_aux (k + 1) u (by omega) (by omega)
    have hchild_lt (b : Bool) : (v.child hv_lt b).path.length < h := by
      rw [BinaryTreeVertex.child_length]
      omega
    rw [show (k + 3 + 1) / 2 + 2 = ((k + 1 + 1) / 2 + 2) + 1 by omega]
    have hnest (b₁ b₂ : Bool) (hne : b₁ ≠ b₂) {a₁ b₁_ a₂ b₂_ : ℕ}
        (ha : a₂ ≤ a₁) (hb : b₁_ ≤ b₂_) (ha₁s : a₁ < s₀) (hsb₁ : s₀ < b₁_) (hb₁N : b₁_ ≤ N)
        (he_a₁ : RegionEmpty (v.child hv_lt b₁).below (C a₁))
        (he_b₁ : RegionEmpty (v.child hv_lt b₁).below (C b₁_))
        (hnon₂ : ∀ t, a₂ < t → t < b₂_ → ∃ w ∈ (C t).pebbles, w ∈ (v.child hv_lt b₂).below) :
        ∃ t ≤ N, ∃ S : Finset (BinaryTreeVertex h),
          S ⊆ (C t).pebbles ∧ (∀ w ∈ S, w ∈ v.below) ∧ ((k + 1 + 1) / 2 + 2) + 1 ≤ S.card := by
      have hFc := forcesBWPebbles_completeBinaryTree_aux (k + 2) (v.child hv_lt b₁)
        (by
          rw [BinaryTreeVertex.child_length]
          omega) (by omega)
      obtain ⟨t, htN, T, hTsub, hTv, hTcard⟩ := exists_child_witness_add_one hC hFc (by omega)
        ha₁s hsb₁ hb₁N he_a₁ he_b₁ (hpred _ (v.adj_child hv_lt b₁))
        (fun _ => binaryTree_child_below_subset rfl)
        fun t ha₁t htb₁ => by
          obtain ⟨w, hwC, hwc₂⟩ := hnon₂ t (by omega) (by omega)
          exact ⟨w, hwC, binaryTree_child_below_subset rfl hwc₂,
            fun hwc₁ => binaryTree_below_disjoint hne rfl rfl hwc₁ hwc₂⟩
      exact ⟨t, htN, T, hTsub, hTv, by omega⟩
    by_cases hnest₁ : az ≤ ay ∧ by_ ≤ bz
    · exact hnest false true (by decide) hnest₁.1 hnest₁.2 hays₀ hs₀by hbyN he_ay he_by hnon_z
    · by_cases hnest₂ : ay ≤ az ∧ bz ≤ by_
      · exact hnest true false (by decide) hnest₂.1 hnest₂.2 hazs₀ hs₀bz hbzN he_az he_bz hnon_y
      · by_cases hayz : ay < az
        · exact forcesBWPebbles_overlap_case hC (bp := false) (bq := true) rfl rfl (by decide)
            (hchild_lt false) (hchild_lt true)
            hIH_k (by omega) hayz hazs₀ hs₀by (by omega) hbzN he_ay he_by he_az he_bz hnon_y hnon_z
            (hpred _ (v.adj_child hv_lt true))
        · exact forcesBWPebbles_overlap_case hC (bp := true) (bq := false) rfl rfl (by decide)
            (hchild_lt true) (hchild_lt false)
            hIH_k (by omega) (by omega) hays₀ hs₀bz (by omega) hbyN he_az he_bz he_ay he_by
            hnon_z hnon_y (hpred _ (v.adj_child hv_lt false))

/-- Every non-leaf vertex `v` of `T_h` at depth `d < h` needs at least `(h - d + 1) / 2 + 2`
pebbles in any visiting black-white run. -/
theorem BinaryTreeVertex.le_of_blackWhitePebblable {h s : ℕ} {v : BinaryTreeVertex h}
    (hv : v.path.length < h) (hs : BlackWhitePebblable (completeBinaryTree h) s v) :
    (h - v.path.length + 1) / 2 + 2 ≤ s := by
  obtain ⟨ms₁, ms₂, D, h₁, hvD, h₂⟩ := hs
  obtain ⟨N, t₀, C, h0, ht₀, hN, ht₀N, htr, hcard⟩ := mTr_comp_to_trace h₁ h₂ (by simp)
  have hF := forcesBWPebbles_completeBinaryTree_aux (h - v.path.length) v (by omega) (by omega)
  obtain ⟨t, htN, S, hSsub, _, hScard⟩ := hF N C htr (by simp [RegionEmpty, h0])
    (by simp [RegionEmpty, hN]) ⟨t₀, ht₀N, ht₀.symm ▸ hvD⟩
  exact hScard.trans ((Finset.card_le_card hSsub).trans ((C t).card_pebbles_le.trans (hcard t htN)))

/-- Every non-leaf vertex `v` of `T_h` at depth `d < h` needs at least `(h - d) / 2 + 3` pebbles
in any persistent black-white run. -/
theorem BinaryTreeVertex.le_of_persistentBlackWhitePebblable {h s : ℕ} {v : BinaryTreeVertex h}
    (hv : v.path.length < h) (hs : PersistentBlackWhitePebblable (completeBinaryTree h) s v) :
    (h - v.path.length) / 2 + 3 ≤ s := by
  by_cases h1 : h - v.path.length = 1
  · have := BinaryTreeVertex.le_of_blackWhitePebblable hv hs.blackWhitePebblable
    omega
  · obtain ⟨ms, hms⟩ := hs
    obtain ⟨N, C, h0, hN, htr, hcard⟩ := mTr_to_trace hms (by simp)
    obtain ⟨s', _, hs'N, _, hpred, hkeep⟩ :=
      exists_last_placeBlack htr (v := v) (Nat.zero_le N) le_rfl (by simp [h0]) (by simp [hN])
    have heN (b : Bool) : RegionEmpty (v.child hv b).below (C N) := by
      intro w hw
      rw [hN] at hw
      simp only [BWConfig.pebbles, Finset.union_empty, Finset.mem_singleton] at hw
      subst hw
      exact binaryTree_not_mem_child_below rfl
    obtain ⟨br₁, br₂, cl₁, dl₁, cl₂, dl₂, hbr, _, hcl, hcl₂s, hs'dl₁, hs'dl₂, hdl₂N,
        he_cl₂, he_dl₂, hnon_r₁⟩ :=
      exists_child_intervals_le_left hv (Nat.zero_le s') (by omega)
        (fun _ => by simp [RegionEmpty, h0]) heN (fun b => hpred _ (v.adj_child hv b))
    let r₂ := v.child hv br₂
    have hr₂_len : r₂.path.length = v.path.length + 1 := BinaryTreeVertex.child_length v hv br₂
    have hFr₂ := forcesBWPebbles_completeBinaryTree_aux (h - r₂.path.length) r₂
      (by omega) (by omega)
    obtain ⟨t, htN, T, hTsub, _, hTcard⟩ := exists_child_witness_add_one htr hFr₂ (by omega)
      hcl₂s hs'dl₂ hdl₂N he_cl₂ he_dl₂ (hpred r₂ (v.adj_child hv br₂))
      (fun _ _ => trivial) (R := Set.univ) fun t hcl₂t htdl₂ => by
        by_cases ht : t ≤ s'
        · obtain ⟨w, hwC, hwr₁⟩ := hnon_r₁ t (by omega) (by omega)
          exact ⟨w, hwC, trivial, fun hwr₂ => binaryTree_below_disjoint hbr rfl rfl hwr₁ hwr₂⟩
        · exact ⟨v, Finset.mem_union_left _ (hkeep t (by omega) (by omega)), trivial,
            binaryTree_not_mem_child_below rfl⟩
    have hgoal : (h - v.path.length) / 2 + 3 ≤ T.card := by omega
    exact hgoal.trans ((Finset.card_le_card hTsub).trans ((C t).card_pebbles_le.trans
      (hcard t htN)))

/-! ## Exact prices and separations -/

/-- Every leaf of `T_h` has visiting black-white pebbling price `1`. -/
theorem blackWhitePebblingPrice_completeBinaryTree_leaf {h : ℕ} (v : BinaryTreeVertex h)
    (hv : v.path.length = h) :
    blackWhitePebblingPrice (completeBinaryTree h) v = 1 :=
  blackWhitePebblingPrice_eq_one_of_source fun _ => completeBinaryTree_not_adj_of_length_eq hv

/-- Every leaf of `T_h` has persistent black-white pebbling price `1`. -/
theorem persistentBlackWhitePebblingPrice_completeBinaryTree_leaf {h : ℕ} (v : BinaryTreeVertex h)
    (hv : v.path.length = h) :
    persistentBlackWhitePebblingPrice (completeBinaryTree h) v = 1 :=
  persistentBlackWhitePebblingPrice_eq_one_of_source fun _ =>
    completeBinaryTree_not_adj_of_length_eq hv

/-- **Meyer auf der Heide's theorem (visiting form).** Every non-leaf vertex `v` of `T_h` at depth
`d < h` has visiting black-white pebbling price `(h - d + 1) / 2 + 2`. -/
theorem blackWhitePebblingPrice_completeBinaryTree {h : ℕ} (v : BinaryTreeVertex h)
    (hv : v.path.length < h) :
    blackWhitePebblingPrice (completeBinaryTree h) v = (h - v.path.length + 1) / 2 + 2 :=
  blackWhitePebblingPrice_eq (blackWhitePebblable_completeBinaryTree v hv)
    fun _ => BinaryTreeVertex.le_of_blackWhitePebblable hv

/-- **Meyer auf der Heide's theorem (persistent form).** Every non-leaf vertex `v` of `T_h` at
depth `d < h` has persistent black-white pebbling price `(h - d) / 2 + 3`. -/
theorem persistentBlackWhitePebblingPrice_completeBinaryTree {h : ℕ} (v : BinaryTreeVertex h)
    (hv : v.path.length < h) :
    persistentBlackWhitePebblingPrice (completeBinaryTree h) v = (h - v.path.length) / 2 + 3 :=
  persistentBlackWhitePebblingPrice_eq (persistentBlackWhitePebblable_completeBinaryTree v hv)
    fun _ => BinaryTreeVertex.le_of_persistentBlackWhitePebblable hv

/-- The complete binary tree of height `h ≥ 1` has visiting black-white pebbling price
`(h + 1) / 2 + 2`. -/
theorem blackWhitePebblingPrice_completeBinaryTree_root {h : ℕ} (hh : h ≠ 0) :
    blackWhitePebblingPrice (completeBinaryTree h) (BinaryTreeVertex.root h) = (h + 1) / 2 + 2 := by
  rw [blackWhitePebblingPrice_completeBinaryTree _ (by simpa using Nat.pos_of_ne_zero hh),
    BinaryTreeVertex.root_path, List.length_nil, Nat.sub_zero]

/-- The complete binary tree of height `h ≥ 1` has persistent black-white pebbling price
`h / 2 + 3`. -/
theorem persistentBlackWhitePebblingPrice_completeBinaryTree_root {h : ℕ} (hh : h ≠ 0) :
    persistentBlackWhitePebblingPrice (completeBinaryTree h) (BinaryTreeVertex.root h) =
      h / 2 + 3 := by
  rw [persistentBlackWhitePebblingPrice_completeBinaryTree _ (by simpa using Nat.pos_of_ne_zero hh),
    BinaryTreeVertex.root_path, List.length_nil, Nat.sub_zero]

/-- On every complete binary tree of positive even height `2 * (m + 1)`, the persistent
black-white pebbling price strictly exceeds the visiting price by `1`. -/
theorem persistentBlackWhitePebblingPrice_completeBinaryTree_root_eq_add_one (m : ℕ) :
    persistentBlackWhitePebblingPrice (completeBinaryTree (2 * (m + 1)))
        (BinaryTreeVertex.root (2 * (m + 1))) =
      blackWhitePebblingPrice (completeBinaryTree (2 * (m + 1)))
        (BinaryTreeVertex.root (2 * (m + 1))) + 1 := by
  rw [persistentBlackWhitePebblingPrice_completeBinaryTree_root (by omega),
    blackWhitePebblingPrice_completeBinaryTree_root (by omega)]
  omega

/-- **Black vs. black-white separation on complete binary trees.** For every `h ≥ 1`, twice the
visiting black-white price of `T_h` exceeds the black pebbling price by at most `3`
(`2 · V(T_h) ≤ B(T_h) + 3`, and `2 · P(T_h) ≤ B(T_h) + 4`). -/
theorem two_mul_blackWhitePebblingPrice_completeBinaryTree_root_le {h : ℕ} (hh : h ≠ 0) :
    2 * blackWhitePebblingPrice (completeBinaryTree h) (BinaryTreeVertex.root h) ≤
      blackPebblingPrice (completeBinaryTree h) (BinaryTreeVertex.root h) + 3 := by
  rw [blackWhitePebblingPrice_completeBinaryTree_root hh,
    blackPebblingPrice_completeBinaryTree_root hh]
  omega

/-- Persistent form of the factor-2 black vs. black-white separation on `T_h`. -/
theorem two_mul_persistentBlackWhitePebblingPrice_completeBinaryTree_root_le {h : ℕ} (hh : h ≠ 0) :
    2 * persistentBlackWhitePebblingPrice (completeBinaryTree h) (BinaryTreeVertex.root h) ≤
      blackPebblingPrice (completeBinaryTree h) (BinaryTreeVertex.root h) + 4 := by
  rw [persistentBlackWhitePebblingPrice_completeBinaryTree_root hh,
    blackPebblingPrice_completeBinaryTree_root hh]
  omega

end Cslib.Pebbling
