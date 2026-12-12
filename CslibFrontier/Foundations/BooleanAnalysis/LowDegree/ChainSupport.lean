/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Hitting polynomial supports with maximal chains

A permutation of the coordinates gives the increasing chain of its prefixes.
For a nonzero polynomial of degree at most `k` a uniform chain hits its support with
probability at least the reciprocal of `k.choose (k / 2)`. These are original results.

## Main definitions

* `Cslib.BitString.chainHits` counts orders, with both endpoints of the chain included.

## Main results

* `factorial_le_choose_mul_card_chainHits` gives the lower bound without division.
* `sum_le_of_incomparable_supports` handles families with different degree caps.
* `card_le_choose_of_incomparable_supports` specializes to a common degree.
* `card_le_choose_of_monotone_selector` bounds the number of selectable inputs.
* `card_le_choose_of_coordDiff_coordDiff_eq_zero` bounds noninteracting relevant bits
  directly from a degree bound on the monotone Boolean function.
* `exists_card_chainHits_eq` attains the bound in every ambient dimension.

## Proof

Induct on twice the dimension minus the degree cap. If two varying bits are always
opposite on the support, split the polynomial by a literal. The pieces have disjoint
hit events, and the next middle binomial coefficient is at most twice the old one.
Otherwise condition on the predecessor of a varying bit and identify the two bits.
When the bit is first, set it to true. Either operation deletes one coordinate while
preserving a witness. The smaller chain lifts into the original one.
-/

public section

namespace Cslib.BitString

open List
open Function (update)

variable {ι R : Type*}

/-! ### Counting disjoint sets of orders -/

/-- Counting without division. An explicit list witnesses at least a/b outcomes.
The denominator will always be positive in the applications below. -/
private def Count {α : Type*} (a b : ℕ) (Q : α → Prop) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ w ∈ l, Q w) ∧ a ≤ b * l.length

variable {α β : Type*} {a b c : ℕ} {Q : α → Prop}

private theorem Count.map {T : β → Prop} (h : Count a b Q) (f : α → β)
    (hm : ∀ w, Q w → T (f w))
    (hin : ∀ w z, Q w → Q z → f w = f z → w = z) : Count a b T := by
  obtain ⟨l, hl, hq, ha⟩ := h
  refine ⟨l.map f, ?_, ?_, by simpa using ha⟩
  · apply pairwise_map.mpr
    exact Pairwise.imp_of_mem (fun {x y} hx hy hn he =>
      hn (hin x y (hq x hx) (hq y hy) he)) hl
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
    exact hm w (hq w hw)

private theorem Count.add {U V : α → Prop} (h : Count a b Q) (g : Count c b U)
    (hq : ∀ w, Q w → V w) (hu : ∀ w, U w → V w)
    (hd : ∀ w, Q w → U w → False) : Count (a + c) b V := by
  obtain ⟨l, hl, hlq, hla⟩ := h
  obtain ⟨r, hr, hru, hrc⟩ := g
  refine ⟨l ++ r, nodup_append.mpr ⟨hl, hr, ?_⟩, ?_, ?_⟩
  · intro x hx y hy he
    subst y
    exact hd x (hlq x hx) (hru x hy)
  · intro w hw
    exact (mem_append.mp hw).elim (fun h => hq w (hlq w h)) (fun h => hu w (hru w h))
  · rw [length_append, Nat.mul_add]
    exact Nat.add_le_add hla hrc

private theorem Count.bundle (l : List β) (hl : l.Nodup) (T : β → α → Prop)
    (h : ∀ i ∈ l, Count a b (T i))
    (hm : ∀ i ∈ l, ∀ w, T i w → Q w)
    (hd : ∀ i ∈ l, ∀ j ∈ l, ∀ w, T i w → T j w → i = j) :
    Count (l.length * a) b Q := by
  have aux (r : List β) (hs : ∀ i ∈ r, i ∈ l) (hn : r.Nodup) :
      Count (r.length * a) b (fun w => ∃ i ∈ r, T i w) := by
    induction r with
    | nil => exact ⟨[], nodup_nil, by simp, by simp⟩
    | cons j r ih =>
      have hj : j ∈ l := hs j (by simp)
      have hr : ∀ i ∈ r, i ∈ l := fun i hi => hs i (mem_cons.mpr (.inr hi))
      obtain ⟨nj, nr⟩ := nodup_cons.mp hn
      rw [length_cons, Nat.succ_mul]
      apply (ih hr nr).add (h j hj)
      · intro w hw
        obtain ⟨i, hi, ht⟩ := hw
        exact ⟨i, mem_cons.mpr (.inr hi), ht⟩
      · exact fun w ht => ⟨j, by simp, ht⟩
      · intro w hw ht
        obtain ⟨i, hi, hw⟩ := hw
        exact nj ((hd i (hr i hi) j hj w hw ht) ▸ hi)
  obtain ⟨r, hr, hw, hc⟩ := aux l (fun _ h => h) hl
  refine ⟨r, hr, ?_, hc⟩
  intro w hx
  obtain ⟨i, hi, ht⟩ := hw w hx
  exact hm i hi w ht

private theorem all_orders {s : List ι} (hs : s.Nodup) :
    Count (Nat.factorial s.length) 1 (fun l : List ι => l.Perm s ∧ True) :=
  ⟨s.permutations, nodup_permutations s hs,
    fun _ h => ⟨mem_permutations.mp h, trivial⟩, by simp [length_permutations]⟩

private theorem concatOrders {p q : List ι} (hp : p.Nodup) (hq : q.Nodup) :
    Count (Nat.factorial p.length * Nat.factorial q.length) 1
      (fun l : List ι => ∃ a b : List ι, a.Perm p ∧ b.Perm q ∧ l = a ++ b) := by
  obtain ⟨ws, hn, hw, hs⟩ := all_orders hp
  let T := fun (a l : List ι) => ∃ b : List ι, b.Perm q ∧ l = a ++ b
  have aux : Count (ws.length * Nat.factorial q.length) 1
      (fun l : List ι => ∃ a b : List ι, a.Perm p ∧ b.Perm q ∧ l = a ++ b) := by
    apply Count.bundle ws hn T
    · intro a _
      apply (all_orders hq).map (fun b => a ++ b)
      · exact fun b hb => ⟨b, hb.1, rfl⟩
      · exact fun b c _ _ he => append_inj_right he rfl
    · intro a ha l ht
      obtain ⟨b, hb, hb'⟩ := ht
      exact ⟨a, b, (hw a ha).1, hb, hb'⟩
    · intro a ha b hb l ht hu
      obtain ⟨x, _, hx⟩ := ht
      obtain ⟨y, _, hy⟩ := hu
      exact append_inj_left (hx.symm.trans hy)
        ((hw a ha).1.length_eq.trans (hw b hb).1.length_eq.symm)
  obtain ⟨l, hd, he, hl⟩ := aux
  rw [Nat.one_mul] at hs
  exact ⟨l, hd, he, Nat.le_trans (Nat.mul_le_mul_right _ hs) hl⟩

/-! ### Inserting a coordinate after its specified predecessor -/

variable [DecidableEq ι]

private def post (u v : ι) : List ι → List ι
  | [] => []
  | a :: r => if a = v then a :: u :: r else a :: post u v r

/-- The predecessor u itself denotes the first position. -/
private def extend (u v : ι) (l : List ι) := if u = v then u :: l else post u v l

private def predOf (u prev : ι) : List ι → ι
  | [] => prev
  | a :: l => if a = u then prev else predOf u a l

private theorem post_spec {u v : ι} {l : List ι} (h : v ∈ l) (hu : u ∉ l) :
    (post u v l).Perm (u :: l) ∧ (post u v l).erase u = l ∧
      ∀ prev, predOf u prev (post u v l) = v := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    have ha : a ≠ u := fun e => hu (mem_cons.mpr (.inl e.symm))
    have hlu : u ∉ l := fun hh => hu (mem_cons.mpr (.inr hh))
    by_cases hv : a = v
    · subst a
      rw [post, ite_eq_left rfl]
      refine ⟨.swap _ _ _, ?_, ?_⟩
      · simp [ha]
      · intro p
        simp [predOf, ha]
    · obtain ⟨hp, he, hd⟩ := ih ((mem_cons.mp h).resolve_left (Ne.symm hv)) hlu
      rw [post, ite_eq_right hv]
      refine ⟨(hp.cons a).trans (.swap _ _ _), ?_, ?_⟩
      · simp [ha, he]
      · intro p
        simp [predOf, ha, hd]

private theorem extend_spec {u v : ι} {s l : List ι} (h : v ∈ u :: s) (hu : u ∉ s)
    (hl : l.Perm s) :
    (extend u v l).Perm (u :: s) ∧ (extend u v l).erase u = l ∧ predOf u u (extend u v l) = v := by
  rcases mem_cons.mp h with hv | hv
  · subst v
    exact ⟨by simpa [extend] using hl.cons u, by simp [extend],
      by simp [extend, predOf]⟩
  · have hn : u ≠ v := fun e => hu (e.symm ▸ hv)
    obtain ⟨hp, he, hd⟩ := post_spec (hl.mem_iff.mpr hv) (fun hx => hu (hl.mem_iff.mp hx))
    rw [extend, ite_eq_right hn]
    exact ⟨hp.trans (hl.cons u), he, hd u⟩

private theorem count_extend {u : ι} {s : List ι} (hn : (u :: s).Nodup)
    (Q : List ι → Prop) (F : ι → List ι → Prop)
    (h : ∀ v ∈ u :: s, Count a b (fun l => l.Perm s ∧ F v l))
    (hg : ∀ v ∈ u :: s, ∀ l, l.Perm s → F v l → Q (extend u v l)) :
    Count ((u :: s).length * a) b (fun l => l.Perm (u :: s) ∧ Q l) := by
  let T := fun v (w : List ι) => (w.Perm (u :: s) ∧ Q w) ∧ predOf u u w = v
  apply Count.bundle _ hn T
  · intro v hv
    have hu := (nodup_cons.mp hn).1
    apply (h v hv).map (extend u v)
    · intro l hl
      have hs := extend_spec hv hu hl.1
      exact ⟨⟨hs.1, hg v hv l hl.1 hl.2⟩, hs.2.2⟩
    · intro l r hl hr he
      exact (extend_spec hv hu hl.1).2.1.symm.trans
        ((congrArg (fun x : List ι => x.erase u) he).trans (extend_spec hv hu hr.1).2.1)
  · exact fun _ _ _ ht => ht.1
  · exact fun _ _ _ _ _ hi hj => hi.2.symm.trans hj.2

/-! ### The chains that hit a support -/

private def bits (l : List ι) : ι → Bool := fun i => decide (i ∈ l)

private def OnCube (s : List ι) (x : ι → Bool) : Prop :=
  ∀ i, x i = true → i ∈ s

variable {s w : List ι} {u v : ι} {k : ℕ} {f : (ι → Bool) → R}

section Zero

variable [Zero R]

private def Live (s : List ι) (f : (ι → Bool) → R) (x : ι → Bool) : Prop :=
  OnCube s x ∧ f x ≠ 0

private def Hit (f : (ι → Bool) → R) (w : List ι) : Prop :=
  ∃ l r, w = l ++ r ∧ f (bits l) ≠ 0

omit [Zero R] in
private theorem bits_mem {l : List ι} {i : ι} : bits l i = true ↔ i ∈ l := by simp [bits]

omit [Zero R] in
private theorem bits_cube {l r s : List ι} (hp : (l ++ r).Perm s) : OnCube s (bits l) :=
  fun _ h => hp.mem_iff.mp (mem_append.mpr (.inl (bits_mem.mp h)))

open scoped Classical in
/-- Orders of `s` whose maximal chain meets the support of `f`. A prefix is read as
the indicator of its elements. The empty and complete prefixes are allowed. -/
noncomputable def chainHits (s : List ι) (f : (ι → Bool) → R) : Finset (List ι) :=
  s.permutations.toFinset.filter (Hit f)

/-- Membership in the hit event, expressed directly using a split of the order. -/
theorem mem_chainHits : w ∈ chainHits s f ↔ w.Perm s ∧
    ∃ l r, w = l ++ r ∧ f (fun i => decide (i ∈ l)) ≠ 0 := by
  classical
  rw [chainHits, Finset.mem_filter, mem_toFinset, mem_permutations]
  rfl

omit [Zero R] in
private theorem eq_bits {x : ι → Bool} (hx : OnCube s x) (h : w.Perm (s.filter x)) :
    bits w = x := by
  funext i
  rw [Bool.eq_iff_iff, bits_mem, h.mem_iff, mem_filter]
  exact ⟨And.right, fun hi => ⟨hx i hi, hi⟩⟩

private def Lower (s : List ι) (d : ℕ) (f : (ι → Bool) → R) : Prop :=
  Count (Nat.factorial s.length) (d.choose (d / 2)) (fun w : List ι => w.Perm s ∧ Hit f w)

private theorem base (hs : s.Nodup) {x : ι → Bool} (hx : Live s f x) : Lower s s.length f := by
  let p := s.filter x
  let q := s.filter (fun i => !x i)
  have hp : (p ++ q).Perm s := filter_append_perm x s
  have hn := nodup_append.mp (hp.symm.nodup hs)
  obtain ⟨l, hl, hw, hc⟩ := concatOrders hn.1 hn.2.1
  refine ⟨l, hl, ?_, ?_⟩
  · intro w hv
    obtain ⟨a, b, ha, hb, rfl⟩ := hw w hv
    refine ⟨(ha.append hb).trans hp, a, b, rfl, ?_⟩
    rw [eq_bits hx.1 ha]
    exact hx.2
  · rw [Nat.one_mul] at hc
    have he := hp.length_eq
    rw [length_append] at he
    rw [← he]
    calc
      _ = (p.length + q.length).choose q.length *
          (p.length.factorial * q.length.factorial) := by
        rw [← Nat.mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
      _ ≤ _ := Nat.mul_le_mul (Nat.choose_le_middle _ _) hc

private def pull (u v : ι) (x : ι → Bool) : ι → Bool :=
  update x u (if u = v then true else x v)

private theorem pull_live {x : ι → Bool} (hx : Live (u :: s) f x)
    (he : x u = if u = v then true else x v) :
    ∃ z, Live s (fun x => f (pull u v x)) z := by
  let z := update x u false
  have hh : pull u v z = x := by
    have hc : (if u = v then true else z v) = x u := by
      by_cases e : u = v
      · simpa [e] using he.symm
      · simpa [e, z, Ne.symm e] using he.symm
    rw [pull, hc]
    simp [z]
  refine ⟨z, ?_, ?_⟩
  · intro j hj
    by_cases e : j = u
    · simp [z, e] at hj
    · exact (mem_cons.mp (hx.1 j (by simpa [z, e] using hj))).resolve_left e
  · change f (pull u v z) ≠ 0
    rw [hh]
    exact hx.2

omit [Zero R] in
private theorem post_pre (u v : ι) (l r : List ι) :
    post u v (l ++ r) = post u v l ++ (if v ∈ l then r else post u v r) := by
  induction l with
  | nil => simp [post]
  | cons a l ih =>
    by_cases h : a = v
    · simp [h, post]
    · simp [post, h, Ne.symm h, ih]

omit [Zero R] in
private theorem mem_post {i u v : ι} {l : List ι} :
    i ∈ post u v l ↔ i ∈ l ∨ i = u ∧ v ∈ l := by
  induction l with
  | nil => simp [post]
  | cons a l ih =>
    by_cases h : a = v
    · simp [h, post, or_comm, or_left_comm]
    · simp [post, h, Ne.symm h, ih, or_assoc]

private theorem extend_hit (hu : u ∉ w) (hv : Hit (fun x => f (pull u v x)) w) :
    Hit f (extend u v w) := by
  obtain ⟨l, r, rfl, hn⟩ := hv
  have hlu : u ∉ l := fun h => hu (mem_append.mpr (.inl h))
  have hh : bits (extend u v l) = pull u v (bits l) := by
    funext j
    by_cases h : u = v
    · subst v
      by_cases h' : j = u <;> simp [bits, extend, pull, h']
    · rcases Classical.em (j = u) with h' | h'
      · subst j
        simp [bits, extend, pull, h, hlu, mem_post]
      · simp [bits, extend, pull, h, h', mem_post]
  refine ⟨extend u v l, if u = v ∨ v ∈ l then r else post u v r, ?_, ?_⟩
  · rcases Classical.em (u = v) with h | h <;> simp [extend, h, post_pre]
  · rw [hh]
    exact hn

private theorem split_hit (u : ι) (b : Bool) (h : Hit (fun x => if x u = b then f x else 0) w) :
    ∃ l r, w = l ++ r ∧ f (bits l) ≠ 0 ∧ bits l u = b := by
  obtain ⟨l, r, he, hne⟩ := h
  by_cases hh : bits l u = b
  · exact ⟨l, r, he, by simpa [hh] using hne, hh⟩
  · simp [hh] at hne

private theorem disjoint_hits (hw : w.Perm s)
    (ho : ∀ x, Live s f x → x u ≠ x v)
    (ht : Hit (fun x => if x u = true then f x else 0) w)
    (hf : Hit (fun x => if x u = false then f x else 0) w) : False := by
  obtain ⟨a, b, he, ha, hu⟩ := split_hit u true ht
  obtain ⟨c, d, he', hc, hz⟩ := split_hit u false hf
  have hnv := ho _ ⟨bits_cube (he ▸ hw), ha⟩
  have hv := ho _ ⟨bits_cube (he' ▸ hw), hc⟩
  rw [hu] at hnv
  rw [hz] at hv
  rcases append_eq_append_iff.mp (he.symm.trans he') with ⟨l, hl, _⟩ | ⟨l, hl, _⟩
  · have hx : u ∈ c := hl.symm ▸ (mem_append.mpr (.inl (bits_mem.mp hu)) : u ∈ a ++ l)
    exact (show false ≠ true from by decide) (hz.symm.trans (bits_mem.mpr hx))
  · have hvc : v ∈ c := bits_mem.mp (Bool.eq_true_of_not_eq_false (Ne.symm hv))
    have hx : v ∈ a := hl.symm ▸ (mem_append.mpr (.inl hvc) : v ∈ c ++ l)
    exact hnv (bits_mem.mpr hx).symm

private theorem combine {v : ι} (ho : ∀ x, Live s f x → x u ≠ x v)
    (h : ∀ b : Bool, Lower s (k + 1) (fun x => if x u = b then f x else 0)) :
    Lower s k f := by
  have lift (b : Bool) (w : List ι)
      (hw : w.Perm s ∧ Hit (fun x => if x u = b then f x else 0) w) :
      w.Perm s ∧ Hit f w := by
    obtain ⟨l, r, he, hf, _⟩ := split_hit u b hw.2
    exact ⟨hw.1, l, r, he, hf⟩
  have hh := Count.add (h true) (h false) (lift true) (lift false)
    (fun w ht hf => disjoint_hits ht.1 ho ht.2 hf.2)
  obtain ⟨l, hl, hm, hb⟩ := hh
  refine ⟨l, hl, hm, ?_⟩
  have bound (j : ℕ) : (k + 1).choose j ≤ 2 * k.choose (k / 2) := by
    cases j with
    | zero =>
      rw [Nat.choose_zero_right, two_mul]
      have := Nat.choose_le_middle 0 k
      rw [Nat.choose_zero_right] at this
      omega
    | succ j =>
      rw [Nat.choose_succ_succ, two_mul]
      exact Nat.add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← Nat.mul_assoc, two_mul s.length.factorial]
  exact hb.trans (Nat.mul_le_mul_right _ (bound _))

private theorem merge (hs : (u :: s).Nodup)
    (h : ∀ v ∈ u :: s, Lower s k (fun x => f (pull u v x))) :
    Lower (u :: s) k f := by
  unfold Lower
  rw [length_cons, Nat.factorial_succ]
  apply count_extend hs (Hit f) (fun v => Hit (fun x => f (pull u v x))) h
  intro v _ l hl hhit
  exact extend_hit (fun h => (nodup_cons.mp hs).1 (hl.mem_iff.mp h)) hhit

private theorem reindex {t : List ι} (e : s.Perm (u :: t)) (h : Lower (u :: t) k f) :
    Lower s k f := by
  obtain ⟨w, hw, hm, hb⟩ := h
  exact ⟨w, hw, fun l hl => ⟨(hm l hl).1.trans e.symm, (hm l hl).2⟩,
    by simpa only [e.length_eq] using hb⟩

omit [DecidableEq ι] in
private theorem live_perm {t : List ι} (e : s.Perm t) {x : ι → Bool} (h : Live s f x) :
    Live t f x := ⟨fun i hi => e.mem_iff.mp (h.1 i hi), h.2⟩

end Zero

/-! ### Induction on twice the dimension minus the degree cap -/

variable [CommRing R]

private theorem pull_poly (h : f ∈ lowDegree R ι k) (u v : ι) :
    (fun x => f (pull u v x)) ∈ lowDegree R ι k := by
  apply subst_mem_lowDegree h (pull u v)
  intro j
  by_cases hj : j = u
  · by_cases he : u = v
    · exact .inl ⟨true, fun x => by simp [pull, hj, he]⟩
    · exact .inr ⟨v, fun x => by simp [pull, hj, he]⟩
  · exact .inr ⟨j, fun x => by simp [pull, hj]⟩

omit [DecidableEq ι] in
private theorem varying (hs : s.Nodup) (hk : k < s.length)
    (hp : f ∈ lowDegree R ι k) {x : ι → Bool} (hx : Live s f x) :
    ∃ u ∈ s, ∀ b : Bool, ∃ z, Live s f z ∧ z u = b := by
  apply Classical.byContradiction
  intro hn
  have he (y : ι → Bool) (hy : Live s f y) : y = x := by
    funext j
    cases hxj : x j <;> cases hyj : y j
    · rfl
    · apply False.elim
      apply hn
      refine ⟨j, hy.1 j hyj, ?_⟩
      intro b
      cases b with
      | false => exact ⟨x, hx, hxj⟩
      | true => exact ⟨y, hy, hyj⟩
    · apply False.elim
      apply hn
      refine ⟨j, hx.1 j hxj, ?_⟩
      intro b
      cases b with
      | false => exact ⟨y, hy, hyj⟩
      | true => exact ⟨x, hx, hxj⟩
    · rfl
  exact Nat.not_lt_of_le (length_le_of_unique_support hs hp hx he) hk

private theorem chain_bound (hs : s.Nodup) (hk : k ≤ s.length)
    (hp : f ∈ lowDegree R ι k) (hne : ∃ x, Live s f x) : Lower s k f := by
  suffices aux : ∀ m : ℕ, ∀ (s : List ι) (k : ℕ) (f : (ι → Bool) → R),
      s.Nodup → k ≤ s.length → f ∈ lowDegree R ι k → (∃ x, Live s f x) →
      2 * s.length - k ≤ m → Lower s k f from
    aux _ s k f hs hk hp hne (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro s k f hs hk _ hne hm
    obtain ⟨x, hx⟩ := hne
    rw [show k = s.length by omega]
    exact base hs hx
  | succ m ih =>
    intro s k f hs hk hp hne hm
    obtain ⟨x, hx⟩ := hne
    by_cases he : k = s.length
    · rw [he]
      exact base hs hx
    have hl : k < s.length := by omega
    obtain ⟨u, hu, huv⟩ := varying hs hl hp hx
    by_cases h : ∃ v ∈ s, ∀ y, Live s f y → y u ≠ y v
    · obtain ⟨v, _, ho⟩ := h
      apply combine ho
      intro b
      refine ih s (k + 1) _ hs hl (literal_mul_mem_lowDegree hp u b) ?_ (by omega)
      obtain ⟨z, hz, hzu⟩ := huv b
      exact ⟨z, hz.1, by simpa [hzu] using hz.2⟩
    · let t := s.erase u
      have e : s.Perm (u :: t) := perm_cons_erase hu
      have ht := e.nodup hs
      have heq := e.length_eq
      rw [length_cons] at heq
      apply reindex e
      apply merge ht
      intro v hv
      refine ih t k _ (nodup_cons.mp ht).2 (by omega) (pull_poly hp u v) ?_ (by omega)
      by_cases he : u = v
      · obtain ⟨z, hz, hzu⟩ := huv true
        exact pull_live (live_perm e hz) (by simpa [he] using hzu)
      · have hex : ∃ y, Live s f y ∧ y u = y v := by
          apply Classical.byContradiction
          intro hn
          exact h ⟨v, e.mem_iff.mpr hv, fun y hy hy' => hn ⟨y, hy, hy'⟩⟩
        obtain ⟨z, hz, hzv⟩ := hex
        exact pull_live (live_perm e hz) (by simpa [he] using hzv)

/-- A nonzero polynomial of degree at most `k` is hit by at least a fraction
`1 / k.choose (k / 2)` of the orders of the free coordinates. Bits off `s` are zero.
The statement also covers empty lists and bounds above the dimension. -/
theorem factorial_le_choose_mul_card_chainHits (hs : s.Nodup) (hp : f ∈ lowDegree R ι k)
    (hne : ∃ x, (∀ i, x i = true → i ∈ s) ∧ f x ≠ 0) :
    s.length.factorial ≤ k.choose (k / 2) * (chainHits s f).card := by
  have h : Lower s k f := by
    rcases le_total k s.length with hk | hk
    · exact chain_bound hs hk hp hne
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨l, hn, hw, hb⟩ := base hs (f := f) hx
      exact ⟨l, hn, hw, hb.trans (Nat.mul_le_mul_right _
        ((Nat.choose_le_choose _ hk).trans (Nat.choose_le_middle _ _)))⟩
  obtain ⟨l, hn, hw, hb⟩ := h
  apply hb.trans
  apply Nat.mul_le_mul_left
  rw [← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_card fun w hw' =>
    mem_chainHits.mpr (hw _ (List.mem_toFinset.mp hw'))

/-! ### Disjoint supports and attainment -/

variable {I : Type*} {A : Finset I} {P : I → (ι → Bool) → R}

private theorem sum_hits_le (s : List ι)
    (hc : ∀ i ∈ A, ∀ j ∈ A, ∀ x y, P i x ≠ 0 → P j y ≠ 0 → x ≤ y → i = j) :
    ∑ i ∈ A, (chainHits s (P i)).card ≤ s.length.factorial := by
  classical
  let H := fun i => chainHits s (P i)
  have disj : (A : Set I).PairwiseDisjoint H := by
    intro i hi j hj hne
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨_, a, b, ha, hia⟩ := mem_chainHits.mp hw
    obtain ⟨_, c, d, hb, hjc⟩ := mem_chainHits.mp hw'
    have mono (p q : List ι) : bits p ≤ bits (p ++ q) := by
      intro t
      by_cases ht : t ∈ p <;> simp [bits, ht]
    apply hne
    rcases append_eq_append_iff.mp (ha.symm.trans hb) with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
    · apply hc i hi j hj (bits a) (bits c) hia hjc
      rw [hr]
      exact mono _ _
    · apply Eq.symm
      apply hc j hj i hi (bits c) (bits a) hjc hia
      rw [hr]
      exact mono _ _
  have sub : A.biUnion H ⊆ s.permutations.toFinset := by
    intro w hw
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hw
    exact List.mem_toFinset.mpr (mem_permutations.mpr (mem_chainHits.mp hi).1)
  rw [← Finset.card_biUnion disj]
  exact (Finset.card_le_card sub).trans (by
    rw [← length_permutations]
    exact List.toFinset_card_le _)

omit [DecidableEq ι] in
/-- Packing bound for polynomial supports of different degrees. If points in different
supports are incomparable, the sum of the reciprocals of the middle binomial coefficients
is at most one. We clear denominators using an arbitrary common scale `m` and allow any
integer weights below the scaled reciprocals. -/
theorem sum_le_of_incomparable_supports {d w : I → ℕ} {m : ℕ}
    (hd : ∀ i ∈ A, P i ∈ lowDegree R ι (d i)) (hn : ∀ i ∈ A, ∃ x, P i x ≠ 0)
    (hc : ∀ i ∈ A, ∀ j ∈ A, ∀ x y, P i x ≠ 0 → P j y ≠ 0 → x ≤ y → i = j)
    (hw : ∀ i ∈ A, w i * (d i).choose (d i / 2) ≤ m) : ∑ i ∈ A, w i ≤ m := by
  classical
  obtain ⟨t, _, ht⟩ := exists_finset_dependsOn_lowDegree hd ∅
  let s := t.toList
  have h (i : I) (hi : i ∈ A) :
      w i * s.length.factorial ≤ m * (chainHits s (P i)).card := by
    obtain ⟨x, hx⟩ := hn i hi
    let z := fun j => if j ∈ t then x j else false
    have hz : P i z = P i x := ht i hi fun _ hj => ite_eq_left hj
    have hon (j : ι) (hj : z j = true) : j ∈ s := by
      by_contra he
      have : j ∉ t := by simpa [s] using he
      simp [z, this] at hj
    have low := factorial_le_choose_mul_card_chainHits (s := s) (Finset.nodup_toList _)
      (hd i hi) ⟨z, hon, hz ▸ hx⟩
    apply (Nat.mul_le_mul_left (w i) low).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hw i hi)
  have he := Finset.sum_le_sum h
  rw [← Finset.sum_mul, ← Finset.mul_sum] at he
  exact Nat.le_of_mul_le_mul_right (he.trans (Nat.mul_le_mul_left _ (sum_hits_le s hc)))
    (Nat.factorial_pos _)

omit [DecidableEq ι] in
/-- A family of nonzero polynomials of degree at most `k` with incomparable supports
has at most the size of a middle layer on `k` coordinates. Comparability between two
points in the same support is allowed. -/
theorem card_le_choose_of_incomparable_supports
    (hd : ∀ i ∈ A, P i ∈ lowDegree R ι k) (hn : ∀ i ∈ A, ∃ x, P i x ≠ 0)
    (hc : ∀ i ∈ A, ∀ j ∈ A, ∀ x y, P i x ≠ 0 → P j y ≠ 0 → x ≤ y → i = j) :
    A.card ≤ k.choose (k / 2) := by
  simpa using sum_le_of_incomparable_supports (d := fun _ => k) (w := fun _ => 1)
    (m := k.choose (k / 2)) hd hn hc (fun _ _ => by simp)

omit [DecidableEq ι] in
/-- A monotone selector can route at most a middle layer's worth of distinct data bits
if each has a nonempty control region witnessed by a degree-`k` polynomial. Only
monotonicity in the controls is needed. Outside the regions the output is unrestricted
apart from this monotonicity. -/
theorem card_le_choose_of_monotone_selector
    {F : (ι → Bool) → (I → Bool) → Bool} (hm : Monotone F)
    (hd : ∀ i ∈ A, P i ∈ lowDegree R ι k) (hn : ∀ i ∈ A, ∃ x, P i x ≠ 0)
    (hr : ∀ i ∈ A, ∀ x, P i x ≠ 0 → ∀ data, F x data = data i) :
    A.card ≤ k.choose (k / 2) := by
  classical
  apply card_le_choose_of_incomparable_supports hd hn
  intro i hi j hj x y hx hy hxy
  let data := fun t => decide (i = t)
  have ht := hm hxy data
  rw [hr i hi x hx, hr j hj y hy] at ht
  simpa [data, Bool.le_iff_imp] using ht

private theorem pivotal {g : (ι → Bool) → Bool} [Nontrivial R] (hg : Monotone g)
    {x : ι → Bool} {i : ι} (hx : coordDiff i (bitVal R ∘ g) x ≠ 0) :
    g (update x i true) = true ∧ g (update x i false) = false := by
  have he := coordDiff_bitVal_ne_zero_iff.mp hx
  have h := hg (show update x i false ≤ update x i true from
    update_le_update_iff'.mpr (by decide))
  cases ht : g (update x i true) <;> cases hf : g (update x i false) <;>
    simp [ht, hf, Bool.le_iff_imp] at he h ⊢

/-- A monotone Boolean function of degree at most `k + 1` has at most
`k.choose (k / 2)` relevant coordinates with pairwise vanishing mixed differences.
This hypothesis holds for a data block when no monomial involves two data bits.

Indeed, if `i` is pivotal at `x` and `j` at `y ≥ x`, set `i` true and `j` false at
both inputs. Vanishing mixed differences preserve the two pivotalities, contradicting
monotonicity for distinct `i` and `j`. -/
theorem card_le_choose_of_coordDiff_coordDiff_eq_zero [Nontrivial R]
    {g : (ι → Bool) → Bool} (hg : Monotone g)
    (hd : bitVal R ∘ g ∈ lowDegree R ι (k + 1)) {T : Finset ι}
    (ha : ∀ i ∈ T, ∃ x, g (update x i true) ≠ g (update x i false))
    (hm : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → coordDiff j (coordDiff i (bitVal R ∘ g)) = 0) :
    T.card ≤ k.choose (k / 2) := by
  let P := fun i => coordDiff i (bitVal R ∘ g)
  apply card_le_choose_of_incomparable_supports (P := P)
  · exact fun i _ => (coordDiff_mem_lowDegree hd i).2
  · intro i hi
    obtain ⟨x, hx⟩ := ha i hi
    exact ⟨x, coordDiff_bitVal_ne_zero_iff.mpr hx⟩
  intro i hi j hj x y hx hy hxy
  by_contra h
  have hx' : P i (update x j false) ≠ 0 :=
    (update_eq_of_coordDiff_eq_zero (hm i hi j hj h) x false).trans_ne hx
  have hy' : P j (update y i true) ≠ 0 :=
    (update_eq_of_coordDiff_eq_zero (hm j hj i hi (Ne.symm h)) y true).trans_ne hy
  have hu : update x j false ≤ update y j false :=
    update_le_update_iff.mpr ⟨le_rfl, fun t _ => hxy t⟩
  have hv := hg (show update (update x j false) i true ≤ update (update y j false) i true from
    update_le_update_iff.mpr ⟨le_rfl, fun t _ => hu t⟩)
  rw [(pivotal hg hx').1, Function.update_comm (Ne.symm h), (pivotal hg hy').2] at hv
  exact (by decide : ¬true ≤ false) hv

private def pattern (R : Type*) [CommRing R] (a : Finset ι) : List ι → (ι → Bool) → R
  | [], _ => 1
  | i :: l, x => if x i = decide (i ∈ a) then pattern R a l x else 0

private theorem pattern_mem (a : Finset ι) (l : List ι) :
    pattern R a l ∈ lowDegree R ι l.length := by
  induction l with
  | nil => exact const_mem_lowDegree _ _
  | cons i l ih => exact literal_mul_mem_lowDegree ih i _

private theorem pattern_ne [Nontrivial R] (a : Finset ι) (l : List ι) (x : ι → Bool) :
    pattern R a l x ≠ 0 ↔ ∀ i ∈ l, x i = decide (i ∈ a) := by
  induction l with
  | nil => simp [pattern]
  | cons i l ih =>
    by_cases h : x i = decide (i ∈ a) <;> simp [pattern, h, ih]

/-- A middle-layer pattern on any `k` of the coordinates attains the lower bound,
even with extra coordinates interleaved in the order. -/
theorem exists_card_chainHits_eq (R : Type*) [CommRing R] [Nontrivial R]
    (hs : s.Nodup) (hk : k ≤ s.length) :
    ∃ f : (ι → Bool) → R, f ∈ lowDegree R ι k ∧
      (∃ x, (∀ i, x i = true → i ∈ s) ∧ f x ≠ 0) ∧
      s.length.factorial = k.choose (k / 2) * (chainHits s f).card := by
  let t := s.take k
  let U := t.toFinset.powersetCard (k / 2)
  let Q := fun a => pattern R a t
  have ht : t.length = k := by simp [t, min_eq_left hk]
  have count : U.card = k.choose (k / 2) := by
    have hn : t.Nodup := hs.take
    rw [Finset.card_powersetCard, List.toFinset_card_of_nodup hn, ht]
  have deg (a : Finset ι) : Q a ∈ lowDegree R ι k := ht ▸ pattern_mem a t
  have witness (a : Finset ι) (ha : a ∈ U) : ∃ x, (∀ i, x i = true → i ∈ s) ∧ Q a x ≠ 0 := by
    refine ⟨fun i => decide (i ∈ a), ?_, (pattern_ne _ _ _).mpr fun _ _ => rfl⟩
    intro i hi
    have hit := (Finset.mem_powersetCard.mp ha).1 (of_decide_eq_true hi)
    exact (take_sublist k s).subset (List.mem_toFinset.mp hit)
  have hc : ∀ a ∈ U, ∀ b ∈ U, ∀ x y, Q a x ≠ 0 → Q b y ≠ 0 → x ≤ y → a = b := by
    intro a ha b hb x y hx hy hxy
    obtain ⟨sub, size⟩ := Finset.mem_powersetCard.mp ha
    apply Finset.eq_of_subset_of_card_le _ ((Finset.mem_powersetCard.mp hb).2.trans size.symm).le
    intro i hi
    have hit := List.mem_toFinset.mp (sub hi)
    have le := hxy i
    rw [(pattern_ne (R := R) a t x).mp hx i hit,
      (pattern_ne (R := R) b t y).mp hy i hit] at le
    simpa [hi, Bool.le_iff_imp] using le
  have lo (a : Finset ι) (ha : a ∈ U) :=
    factorial_le_choose_mul_card_chainHits hs (deg a) (witness a ha)
  have up := Nat.mul_le_mul_left (k.choose (k / 2)) (sum_hits_le s hc)
  rw [Finset.mul_sum] at up
  have e := (Finset.sum_le_sum lo).antisymm (up.trans (by
    rw [Finset.sum_const, smul_eq_mul, count]))
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < U.card by
    rw [count]
    exact Nat.choose_pos (by omega))
  exact ⟨Q a, deg a, witness a ha, (Finset.sum_eq_sum_iff_of_le lo).mp e a ha⟩

end Cslib.BitString
