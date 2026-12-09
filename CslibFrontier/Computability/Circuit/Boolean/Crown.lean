/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChrisMythos, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
import CslibFrontier.Computability.Circuit.Boolean.GateElimination
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# A circuit lower bound for the crown graph

The crown graph on two indexed blocks has all off-diagonal edges. A circuit for it
tests disequality when exactly one index is selected from each block. Its values elsewhere are
arbitrary. We formalize OpenGoat result L-meta-17187 [OpenGoat2026Crown] using native
acyclic circuits (`Circuit Boolean.signature`) with typed wires and explicit constant gates.
Every gate counts once. Block coordinates are chosen in any ambient input space
with disjoint ranges.

The proof restricts two essential coordinates of a common index and counts gates that become
constant or copy one of their arguments. A private truth-table search checks the nine promised
inputs in the three-index base. Simultaneous relabeling of the two blocks, and
swapping them, reduce the search to five possible first tables.

## Main result

* `two_mul_le_size_of_computes_crown` gives the lower bound `2 * n` for every `n ≥ 3`.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Function BitString GateElimination

namespace Crown

variable {m n g : ℕ}

private abbrev value (p : Program signature m g) (ρ : PartialAssignment (Fin m)) :=
  restricted interpretation p ρ

private def DiffersFromArguments (line : Line signature m g)
    (f : Wire m g → BooleanFunction m) (output : BooleanFunction m) : Prop :=
  ∀ s, output ≠ f (line.wires s)

private def KeyGate (p : Program signature m g) (ρ : PartialAssignment (Fin m)) (k : Fin g) :
    Prop :=
  ¬IsConst (value p ρ (.gate k)) ∧
    DiffersFromArguments (p.lines k) (value p ρ) (value p ρ (.gate k))

open scoped Classical in
private noncomputable def keyGates (p : Program signature m g) (ρ : PartialAssignment (Fin m)) :
    Finset (Fin g) :=
  {k | KeyGate p ρ k}

private theorem mem_keyGates {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {k : Fin g} : k ∈ keyGates p ρ ↔ KeyGate p ρ k := by
  classical
  simp [keyGates]

private theorem keyGates_update_subset (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (b : Bool) :
    keyGates p (update ρ i (some b)) ⊆ keyGates p ρ := by
  intro k hk
  obtain ⟨hconst, hcopy⟩ := mem_keyGates.mp hk
  refine mem_keyGates.mpr ⟨fun hc => hconst ?_, fun s hs => hcopy s ?_⟩
  · simp only [value, restricted_update interpretation hi b]
    exact fun x y => hc _ _
  · simp only [value, restricted_update interpretation hi b, hs]

/-- Following dependence backwards either arrives directly at the input (through copies), or
finds the first gate reading it. In the second case we also keep the next gate on that path,
if there is one before the output. -/
private theorem reader_path (p : Program signature m g) (ρ : PartialAssignment (Fin m))
    (i : Fin m) (o : Wire m g) (h : ¬DependsOn (value p ρ o) {i}ᶜ) :
    value p ρ o = (· i) ∨
      ∃ k, KeyGate p ρ k ∧
        (∃ s, value p ρ ((p.lines k).wires s) = (· i)) ∧
        (value p ρ o = value p ρ (.gate k) ∨
          ∃ j, KeyGate p ρ j ∧ ∃ t,
            value p ρ ((p.lines j).wires t) = value p ρ (.gate k)) := by
  classical
  induction o using p.wire_induction with
  | input j =>
    left
    by_cases e : j = i
    · subst j
      have hi : ρ i = none := by
        cases hv : ρ i with
        | none => rfl
        | some b =>
          apply (h ?_).elim
          exact fun x y _ => by simp [value, restricted, PartialAssignment.fill_of_eq_some hv]
      funext x
      simp [value, restricted, PartialAssignment.fill_of_eq_none hi]
    · exact (h fun x y hxy => by
        cases hv : ρ j with
        | none =>
          have eq := hxy j (show j ∈ ({i} : Set (Fin m))ᶜ by simpa using e)
          simpa [value, restricted, PartialAssignment.fill_of_eq_none hv] using eq
        | some b => simp [value, restricted, PartialAssignment.fill_of_eq_some hv]).elim
  | gate k ih =>
    have hconst : ¬IsConst (value p ρ (.gate k)) :=
      fun hc => h (fun x y _ => hc x y)
    by_cases hcopy : ∃ s, value p ρ (.gate k) = value p ρ ((p.lines k).wires s)
    · obtain ⟨s, hs⟩ := hcopy
      rw [hs] at h ⊢
      exact ih s h
    · have hk : KeyGate p ρ k := ⟨hconst, fun s hs => hcopy ⟨s, hs⟩⟩
      obtain ⟨s, hs⟩ : ∃ s, ¬DependsOn (value p ρ ((p.lines k).wires s)) {i}ᶜ := by
        by_contra! hall
        apply h
        rw [show value p ρ (.gate k) = lineFunction interpretation (p.lines k) (value p ρ)
          from restricted_gate interpretation p ρ k]
        exact dependsOn_of_forall_dependsOn interpretation _ _ hall
      rcases ih s hs with he | ⟨j, hj, hread, hp⟩
      · exact Or.inr ⟨k, hk, ⟨s, he⟩, Or.inl rfl⟩
      · exact Or.inr ⟨j, hj, hread, Or.inr (hp.elim (fun eq => ⟨k, hk, s, eq⟩) id)⟩

private theorem not_keyGate_of_const_arg (p : Program signature m g)
    (ρ : PartialAssignment (Fin m)) (k : Fin g) (s : Fin (signature.Arity (p.lines k).op))
    (hs : IsConst (value p ρ ((p.lines k).wires s))) : ¬KeyGate p ρ k := by
  intro ⟨hnc, hcopy⟩
  obtain ⟨b, hb⟩ := isConst_iff_exists_forall_eq.mp hs
  have he := restricted_gate interpretation p ρ k
  generalize hline : p.lines k = line at s hb hcopy he
  obtain ⟨op, wires⟩ := line
  cases op with
  | const _ => exact Fin.elim0 s
  | not =>
    have es : s = 0 := Subsingleton.elim _ _
    subst s
    exact hnc fun x y => by simp [he, lineFunction, interpretation, hb]
  | and =>
    obtain e | e : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · subst s
      cases b
      · exact hnc fun x y => by simp [he, lineFunction, interpretation, hb]
      · exact hcopy 1 (funext fun x => by simp [he, lineFunction, interpretation, hb])
    · subst s
      cases b
      · exact hnc fun x y => by simp [he, lineFunction, interpretation, hb]
      · exact hcopy 0 (funext fun x => by simp [he, lineFunction, interpretation, hb])
  | or =>
    obtain e | e : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · subst s
      cases b
      · exact hcopy 1 (funext fun x => by simp [he, lineFunction, interpretation, hb])
      · exact hnc fun x y => by simp [he, lineFunction, interpretation, hb]
    · subst s
      cases b
      · exact hcopy 0 (funext fun x => by simp [he, lineFunction, interpretation, hb])
      · exact hnc fun x y => by simp [he, lineFunction, interpretation, hb]

private theorem const_arg_input_update (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (b : Bool)
    {w : Wire m g} (hw : value p ρ w = (· i)) :
    ∀ x, value p (update ρ i (some b)) w x = b := by
  intro x
  simp only [value, restricted_update interpretation hi b, comp_apply] at hw ⊢
  rw [hw]
  exact PartialAssignment.fill_of_eq_some (update_self i (some b) ρ) x

private theorem canalyzing_value (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (k : Fin g)
    (s : Fin (signature.Arity (p.lines k).op)) (hs : value p ρ ((p.lines k).wires s) = (· i)) :
    ∃ b : Bool, IsConst (value p (update ρ i (some b)) (.gate k)) := by
  have he (b : Bool) := restricted_gate interpretation p (update ρ i (some b)) k
  have hc (b : Bool) := const_arg_input_update p hi b hs
  generalize hline : p.lines k = line at s he hc
  obtain ⟨op, wires⟩ := line
  cases op with
  | const _ => exact Fin.elim0 s
  | not =>
    have es : s = 0 := Subsingleton.elim _ _
    subst s
    exact ⟨false, fun x y => by simp [he, lineFunction, interpretation, hc]⟩
  | and =>
    obtain e | e : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · subst s
      exact ⟨false, fun x y => by simp [he, lineFunction, interpretation, hc]⟩
    · subst s
      exact ⟨false, fun x y => by simp [he, lineFunction, interpretation, hc]⟩
  | or =>
    obtain e | e : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · subst s
      exact ⟨true, fun x y => by simp [he, lineFunction, interpretation, hc]⟩
    · subst s
      exact ⟨true, fun x y => by simp [he, lineFunction, interpretation, hc]⟩

private theorem one_gate_saved (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (o : Wire m g)
    (h : ¬DependsOn (value p ρ o) {i}ᶜ) (b : Bool)
    (hout : ¬IsConst (value p (update ρ i (some b)) o)) :
    #(keyGates p (update ρ i (some b))) + 1 ≤ #(keyGates p ρ) := by
  rcases reader_path p ρ i o h with eq | ⟨k, hk, ⟨s, hs⟩, _⟩
  · exact (hout fun x y =>
      (const_arg_input_update p hi b eq x).trans (const_arg_input_update p hi b eq y).symm).elim
  have hne : k ∉ keyGates p (update ρ i (some b)) := fun hmem =>
    not_keyGate_of_const_arg p _ k s (fun x y => (const_arg_input_update p hi b hs x).trans
      (const_arg_input_update p hi b hs y).symm) (mem_keyGates.mp hmem)
  exact Finset.card_lt_card
    ⟨keyGates_update_subset p hi b, fun hsub => hne (hsub (mem_keyGates.mpr hk))⟩

private theorem two_gates_saved (p : Program signature m g)
    {ρ : PartialAssignment (Fin m)} {i : Fin m} (hi : ρ i = none) (o : Wire m g)
    (h : ¬DependsOn (value p ρ o) {i}ᶜ)
    (hout : ∀ b, ¬IsConst (value p (update ρ i (some b)) o)) :
    ∃ b : Bool, #(keyGates p (update ρ i (some b))) + 2 ≤ #(keyGates p ρ) := by
  classical
  rcases reader_path p ρ i o h with eq | ⟨k, hk, ⟨s, hs⟩, hp⟩
  · exact (hout false fun x y =>
      (const_arg_input_update p hi false eq x).trans
        (const_arg_input_update p hi false eq y).symm).elim
  obtain ⟨b, hb⟩ := canalyzing_value p hi k s hs
  have copy (w w' : Wire m g) (e : value p ρ w = value p ρ w') :
      value p (update ρ i (some b)) w = value p (update ρ i (some b)) w' := by
    simp only [value, restricted_update interpretation hi b, e]
  rcases hp with ho | ⟨j, hj, t, ht⟩
  · exact (hout b (copy o (.gate k) ho ▸ hb)).elim
  have hjk : j ≠ k := fun e => hk.2 (e ▸ t) (by subst j; exact ht.symm)
  have hnotk : k ∉ keyGates p (update ρ i (some b)) :=
    fun hmem => (mem_keyGates.mp hmem).1 hb
  have hnotj : j ∉ keyGates p (update ρ i (some b)) := fun hmem =>
    not_keyGate_of_const_arg p _ j t (copy _ _ ht ▸ hb) (mem_keyGates.mp hmem)
  refine ⟨b, ?_⟩
  have hsub : insert j (insert k (keyGates p (update ρ i (some b)))) ⊆ keyGates p ρ :=
    insert_subset (mem_keyGates.mpr hj)
      (insert_subset (mem_keyGates.mpr hk) (keyGates_update_subset p hi b))
  have hj' : j ∉ insert k (keyGates p (update ρ i (some b))) := by
    simpa only [Finset.mem_insert, not_or] using And.intro hjk hnotj
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hj', card_insert_of_notMem hnotk, Nat.add_assoc] at hcard
  exact hcard

private def point (i j : Fin m) : BitString m := fun t => decide (t = i ∨ t = j)

private theorem update_point (i j k : Fin m) (hki : k ≠ i) (hkj : k ≠ j) :
    update (point i j) k false = point i j := by
  rw [← show point i j k = false by simp [point, hki, hkj], update_eq_self]

private theorem update_point_left (i j : Fin m) (hij : i ≠ j) :
    update (point i j) i false = fun t => decide (t = j) := by
  funext t
  by_cases ht : t = i
  · subst t
    simp [hij]
  · simp [point, ht]

private theorem update_point_right (i j : Fin m) (hij : i ≠ j) :
    update (point i j) j false = fun t => decide (t = i) := by
  rw [show point i j = point j i by funext t; simp [point, or_comm]]
  exact update_point_left j i hij.symm

private theorem update_one (i j : Fin m) :
    update (fun t => decide (t = j)) i true = point i j := by
  funext t
  by_cases ht : t = i
  · subst t
    simp [point]
  · simp [point, ht]

private theorem eq_of_dependsOn_compl {F : BooleanFunction m} {i : Fin m}
    (h : DependsOn F {i}ᶜ) (x : BitString m) (b : Bool) : F (update x i b) = F x :=
  h fun t ht => update_of_ne (by simpa using ht) b x

private theorem value_update_apply {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {i : Fin m} (hi : ρ i = none) (b : Bool) (w : Wire m g) (x : BitString m) :
    value p (update ρ i (some b)) w x = value p ρ w (update x i b) := by
  simp only [value, restricted, comp_apply, PartialAssignment.fill_update,
    PartialAssignment.fill_update_of_eq_none hi]

private structure Represents (p : Program signature m g) (ρ : PartialAssignment (Fin m))
    (o : Wire m g) (a b : Fin n → Fin m) : Prop where
  correct : ∀ u v, value p ρ o (point (a u) (b v)) = decide (u ≠ v)
  disjoint : ∀ u v, a u ≠ b v
  freeLeft : ∀ u, ρ (a u) = none
  freeRight : ∀ v, ρ (b v) = none

private theorem Represents.left_ne {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin n → Fin m} (h : Represents p ρ o a b)
    {u v : Fin n} (hne : u ≠ v) : a u ≠ a v := by
  intro eq
  have hu := h.correct u u
  rw [eq, h.correct] at hu
  simp [hne.symm] at hu

private theorem Represents.right_ne {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin n → Fin m} (h : Represents p ρ o a b)
    {u v : Fin n} (hne : u ≠ v) : b u ≠ b v := by
  intro eq
  have hu := h.correct u u
  rw [eq, h.correct] at hu
  simp [hne] at hu

private theorem Represents.exists_essential_pair {p : Program signature m g}
    {ρ : PartialAssignment (Fin m)} {o : Wire m g} {a b : Fin n → Fin m}
    (h : Represents p ρ o a b) (hn : 3 ≤ n) :
    ∃ u, ¬DependsOn (value p ρ o) {a u}ᶜ ∧ ¬DependsOn (value p ρ o) {b u}ᶜ := by
  classical
  have hleft u v (hne : u ≠ v) :
      ¬DependsOn (value p ρ o) {a u}ᶜ ∨ ¬DependsOn (value p ρ o) {a v}ᶜ := by
    by_contra! hn
    have hu := eq_of_dependsOn_compl hn.1 (point (a u) (b u)) false
    have hv := eq_of_dependsOn_compl hn.2 (point (a v) (b u)) false
    rw [update_point_left _ _ (h.disjoint _ _), h.correct] at hu
    rw [update_point_left _ _ (h.disjoint _ _), h.correct, hu] at hv
    simp [hne.symm] at hv
  have hright u v (hne : u ≠ v) :
      ¬DependsOn (value p ρ o) {b u}ᶜ ∨ ¬DependsOn (value p ρ o) {b v}ᶜ := by
    by_contra! hn
    have hu := eq_of_dependsOn_compl hn.1 (point (a u) (b u)) false
    have hv := eq_of_dependsOn_compl hn.2 (point (a u) (b v)) false
    rw [update_point_right _ _ (h.disjoint _ _), h.correct] at hu
    rw [update_point_right _ _ (h.disjoint _ _), h.correct, hu] at hv
    simp [hne] at hv
  let first : Fin n := ⟨0, by lia⟩
  let second : Fin n := ⟨1, by lia⟩
  let third : Fin n := ⟨2, by lia⟩
  have h01 : first ≠ second := by simp [first, second]
  have h02 : first ≠ third := by simp [first, third]
  have h12 : second ≠ third := by simp [second, third]
  have ex :
      (¬DependsOn (value p ρ o) {a first}ᶜ ∧ ¬DependsOn (value p ρ o) {b first}ᶜ) ∨
      (¬DependsOn (value p ρ o) {a second}ᶜ ∧ ¬DependsOn (value p ρ o) {b second}ᶜ) ∨
      (¬DependsOn (value p ρ o) {a third}ᶜ ∧ ¬DependsOn (value p ρ o) {b third}ᶜ) := by
    have := hleft first second h01
    have := hleft first third h02
    have := hleft second third h12
    have := hright first second h01
    have := hright first third h02
    have := hright second third h12
    tauto
  rcases ex with e | e | e
  · exact ⟨first, e⟩
  · exact ⟨second, e⟩
  · exact ⟨third, e⟩

private theorem restrict_pair (p : Program signature m g) (ρ : PartialAssignment (Fin m))
    (o : Wire m g) (i j : Fin m) (hij : i ≠ j) (hi : ρ i = none) (hj : ρ j = none)
    (hdi : ¬DependsOn (value p ρ o) {i}ᶜ) (hdj : ¬DependsOn (value p ρ o) {j}ᶜ)
    (hnci : ∀ b, ¬IsConst (value p (update ρ i (some b)) o))
    (hncj : ¬IsConst (value p (update ρ j (some false)) o))
    (hncij : ¬IsConst (value p (update (update ρ i (some false)) j (some false)) o)) :
    ∃ b : Bool,
      #(keyGates p (update (update ρ i (some b)) j (some false))) + 2 ≤ #(keyGates p ρ) ∧
      ∀ x, value p (update (update ρ i (some b)) j (some false)) o x =
        value p (update (update ρ i (some false)) j (some false)) o x := by
  have hfreej (b : Bool) : update ρ i (some b) j = none := by simp [update_of_ne hij.symm, hj]
  have hfreei : update ρ j (some false) i = none := by simp [update_of_ne hij, hi]
  by_cases hdj' : DependsOn (value p (update ρ i (some false)) o) {j}ᶜ
  · by_cases hdi' : DependsOn (value p (update ρ j (some false)) o) {i}ᶜ
    · obtain ⟨b, hsave⟩ := two_gates_saved p hi o hdi hnci
      refine ⟨b, (Nat.add_le_add_right (card_le_card
        (keyGates_update_subset p (hfreej b) false)) 2).trans hsave, fun x => ?_⟩
      rw [update_comm hij, update_comm hij, value_update_apply hfreei, value_update_apply hfreei,
        eq_of_dependsOn_compl hdi', eq_of_dependsOn_compl hdi']
    · have h₁ := one_gate_saved p hj o hdj false hncj
      have hncji : ¬IsConst (value p (update (update ρ j (some false)) i (some false)) o) := by
        rwa [update_comm hij.symm]
      have h₂ := one_gate_saved p hfreei o hdi' false hncji
      refine ⟨false, ?_, fun _ => rfl⟩
      rw [update_comm hij.symm] at h₂
      lia
  · have h₁ := one_gate_saved p hi o hdi false (hnci false)
    have h₂ := one_gate_saved p (hfreej false) o hdj' false hncij
    exact ⟨false, by lia, fun _ => rfl⟩

private theorem reduce {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin (n + 1) → Fin m} (h : Represents p ρ o a b) (hn : 2 ≤ n) :
    ∃ (ρ' : PartialAssignment (Fin m)) (a' b' : Fin n → Fin m), Represents p ρ' o a' b' ∧
      #(keyGates p ρ') + 2 ≤ #(keyGates p ρ) := by
  obtain ⟨u, hdi, hdj⟩ := h.exists_essential_pair (by lia)
  let v := u.succAbove (⟨0, by lia⟩ : Fin n)
  let w := u.succAbove (⟨1, by lia⟩ : Fin n)
  have hv : v ≠ u := Fin.succAbove_ne u (⟨0, by lia⟩ : Fin n)
  have hw : w ≠ u := Fin.succAbove_ne u (⟨1, by lia⟩ : Fin n)
  have hvw : v ≠ w := by
    intro e
    have e' := Fin.succAbove_right_injective e
    simp at e'
  have hkeepA (i j : Fin (n + 1)) (hi : i ≠ u) :
      update (point (a i) (b j)) (a u) false = point (a i) (b j) :=
    update_point _ _ _ (h.left_ne hi.symm) (h.disjoint _ _)
  have hkeepB (i j : Fin (n + 1)) (hj : j ≠ u) :
      update (point (a i) (b j)) (b u) false = point (a i) (b j) :=
    update_point _ _ _ (h.disjoint _ _).symm (h.right_ne hj.symm)
  have hvalne : value p ρ o (point (a v) (b v)) ≠ value p ρ o (point (a v) (b w)) := by
    simp [h.correct, hvw]
  have hi := h.freeLeft u
  have hj := h.freeRight u
  have hij := h.disjoint u u
  have hfreej : update ρ (a u) (some false) (b u) = none := by
    simp [update_of_ne hij.symm, hj]
  have hnci (c : Bool) : ¬IsConst (value p (update ρ (a u) (some c)) o) := by
    intro hc
    cases c with
    | false =>
      apply hvalne
      simpa only [value_update_apply hi, hkeepA v v hv, hkeepA v w hv] using
        hc (point (a v) (b v)) (point (a v) (b w))
    | true =>
      have he := hc (fun t => decide (t = b u)) (fun t => decide (t = b v))
      simp [value_update_apply hi, update_one, h.correct, hv.symm] at he
  have hncj : ¬IsConst (value p (update ρ (b u) (some false)) o) := by
    intro hc
    apply hvalne
    simpa only [value_update_apply hj, hkeepB v v hv, hkeepB v w hw] using
      hc (point (a v) (b v)) (point (a v) (b w))
  have hrestore (i j : Fin (n + 1)) (hi' : i ≠ u) (hj' : j ≠ u) :
      value p (update (update ρ (a u) (some false)) (b u) (some false)) o (point (a i) (b j)) =
        value p ρ o (point (a i) (b j)) := by
    rw [value_update_apply hfreej, hkeepB _ _ hj', value_update_apply hi, hkeepA _ _ hi']
  have hncij : ¬IsConst (value p (update (update ρ (a u) (some false)) (b u) (some false)) o) :=
    fun hc => hvalne (by simpa only [hrestore v v hv hv, hrestore v w hv hw] using
      (hc (point (a v) (b v)) (point (a v) (b w))))
  obtain ⟨c, hcard, he⟩ := restrict_pair p ρ o (a u) (b u) hij hi hj hdi hdj hnci hncj hncij
  have hne (i : Fin n) := Fin.succAbove_ne u i
  refine ⟨_, a ∘ u.succAbove, b ∘ u.succAbove, ⟨?_, ?_, ?_, ?_⟩, hcard⟩
  · intro i j
    change value p _ o (point (a (u.succAbove i)) (b (u.succAbove j))) = _
    rw [he, hrestore _ _ (hne _) (hne _), h.correct]
    exact decide_eq_decide.mpr (Fin.succAbove_right_injective.ne_iff)
  · exact fun i j => h.disjoint _ _
  · intro i
    simp only [comp_apply, update_of_ne (h.disjoint _ _), update_of_ne (h.left_ne (hne _)),
      h.freeLeft]
  · intro j
    simp only [comp_apply, update_of_ne (h.right_ne (hne _)), update_of_ne (h.disjoint _ _).symm,
      h.freeRight]

/- The induction starts with a nine-row truth table. Tables are encoded little-endian,
in row-major order on the two promised indices. -/

private abbrev Table := Nat

-- Constants and the three row and three column indicators, respectively.
private def baseTables : List Table := [0, 511, 7, 56, 448, 73, 146, 292]

private def complement (x : Table) : Table := 511 - x

private def nextTables (ws : List Table) : List Table :=
  ws.flatMap fun x => complement x :: ws.flatMap fun y => [x &&& y, x ||| y]

private def freshTables (ws : List Table) : List Table :=
  ((nextTables ws).filter fun x => !(ws.contains x)).eraseDups

private def finishesWith (target x : Table) (ws : List Table) : Bool :=
  (x == target) || (complement x == target) ||
    ((x &&& target == target) && ws.any (fun y => x &&& y == target)) ||
    ((x ||| target == target) && ws.any (fun y => x ||| y == target))

private def canFinish (target : Table) (ws : List Table) : Bool :=
  ws.any (finishesWith target · ws)

private inductive TableTrace : List Table → ℕ → List Table → Prop where
  | nil (ws) : TableTrace ws 0 ws
  | cons {ws k ws' z} :
      z ∈ freshTables ws → TableTrace (z :: ws) k ws' → TableTrace ws (k + 1) ws'

private theorem TableTrace.snoc {ws k ws' z} (t : TableTrace ws k ws')
    (hz : z ∈ freshTables ws') : TableTrace ws (k + 1) (z :: ws') := by
  induction t with
  | nil => exact .cons hz (.nil _)
  | cons ht _ ih => exact .cons ht (ih hz)

private theorem TableTrace.subset {ws k ws'} (t : TableTrace ws k ws') :
    ∀ z ∈ ws, z ∈ ws' := by
  induction t with
  | nil => exact fun _ h => h
  | cons _ _ ih => exact fun z hz => ih z (List.mem_cons_of_mem _ hz)

private theorem mem_freshTables {z : Table} {ws : List Table} :
    z ∈ freshTables ws ↔ z ∈ nextTables ws ∧ z ∉ ws := by
  simp [freshTables]

private theorem finishesWith_iff {target x : Table} {ws : List Table} :
    finishesWith target x ws = true ↔
      x = target ∨ complement x = target ∨
        ∃ y ∈ ws, x &&& y = target ∨ x ||| y = target := by
  simp only [finishesWith, Bool.or_eq_true_iff, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  constructor
  · rintro (((h | h) | ⟨_, y, hy, h⟩) | ⟨_, y, hy, h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨y, hy, .inl h⟩)
    · exact .inr (.inr ⟨y, hy, .inr h⟩)
  · rintro (h | h | ⟨y, hy, h | h⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · refine .inl (.inr ⟨?_, y, hy, h⟩)
      rw [← h, ← Nat.and_assoc, Nat.and_self]
    · refine .inr ⟨?_, y, hy, h⟩
      rw [← h, ← Nat.or_assoc, Nat.or_self]

private theorem canFinish_of_mem {target : Table} {ws : List Table}
    (hm : target ∈ ws ∨ target ∈ nextTables ws) : canFinish target ws = true := by
  refine List.any_eq_true.2 ?_
  rcases hm with h | h
  · exact ⟨target, h, finishesWith_iff.2 (.inl rfl)⟩
  · obtain ⟨x, hx, hh⟩ := List.mem_flatMap.1 h
    rcases List.mem_cons.1 hh with rfl | h'
    · exact ⟨x, hx, finishesWith_iff.2 (.inr (.inl rfl))⟩
    · obtain ⟨y, hy, h''⟩ := List.mem_flatMap.1 h'
      exact ⟨x, hx, finishesWith_iff.2 (.inr (.inr ⟨y, hy, by
        simpa only [List.mem_cons, List.mem_nil_iff, or_false, eq_comm] using h''⟩))⟩

private theorem canFinish_cons {target z : Table} {ws : List Table}
    (h : canFinish target (z :: ws) = true) :
    canFinish target ws = true ∨ finishesWith target z ws = true := by
  obtain ⟨x, hx, hfin⟩ := List.any_eq_true.1 h
  rcases List.mem_cons.1 hx with hx | hx
  · subst x
    right
    apply finishesWith_iff.2
    rcases finishesWith_iff.1 hfin with he | he | ⟨y, hy, he⟩
    · exact .inl he
    · exact .inr (.inl he)
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl (by simpa using he)
      · exact .inr (.inr ⟨y, hy, he⟩)
  · rcases finishesWith_iff.1 hfin with he | he | ⟨y, hy, he⟩
    · exact .inl (List.any_eq_true.2 ⟨x, hx, finishesWith_iff.2 (.inl he)⟩)
    · exact .inl (List.any_eq_true.2 ⟨x, hx, finishesWith_iff.2 (.inr (.inl he))⟩)
    · rcases List.mem_cons.1 hy with hy | hy
      · subst y
        exact .inr (finishesWith_iff.2 (.inr (.inr ⟨x, hx,
          by simpa only [Nat.and_comm z x, Nat.or_comm z x] using he⟩)))
      · exact .inl (List.any_eq_true.2 ⟨x, hx, finishesWith_iff.2 (.inr (.inr ⟨y, hy, he⟩))⟩)

-- The mask records both available tables and candidates. Moving a candidate into the
-- available list preserves its bit. After a move, only operations using the new table
-- can produce candidates that were not already covered.
private def covered (ws : List Table) (state : Nat × List Table) (x : Table) : Prop :=
  x ∈ ws ∨ x ∈ state.2

private def validMask (ws : List Table) (state : Nat × List Table) : Prop :=
  ∀ x, state.1.testBit x = true ↔ covered ws state x

private def coversNext (ws : List Table) (state : Nat × List Table) : Prop :=
  ∀ x ∈ nextTables ws, covered ws state x

private def pushTable (state : Nat × List Table) (x : Table) : Nat × List Table :=
  if state.1.testBit x then state else (state.1 ||| 2 ^ x, x :: state.2)

private def pushTables (state : Nat × List Table) (xs : List Table) : Nat × List Table :=
  xs.foldl pushTable state

private def tableMask : List Table → Nat
  | [] => 0
  | x :: xs => tableMask xs ||| 2 ^ x

private theorem validMask_init (ws : List Table) : validMask ws (tableMask ws, []) := by
  intro x
  induction ws with
  | nil => simp [covered, tableMask]
  | cons z ws ih =>
    simp only [covered, List.not_mem_nil, or_false] at ih ⊢
    simp only [tableMask, Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow, ih,
      decide_eq_true_eq, List.mem_cons, eq_comm (a := z) (b := x), or_comm]

private theorem validMask_push {ws : List Table} {state : Nat × List Table} (h : validMask ws state)
    (x : Table) :
    validMask ws (pushTable state x) ∧ ∀ y, covered ws (pushTable state x) y ↔
      y ∈ x :: ws ∨ y ∈ state.2 := by
  by_cases hx : state.1.testBit x = true
  · have hxmem := (h x).1 hx
    simp only [pushTable, hx, ite_true]
    refine ⟨h, fun y => ?_⟩
    simp only [covered, List.mem_cons]
    exact ⟨fun hy => hy.elim (fun a => .inl (.inr a)) Or.inr,
      fun hy => hy.elim (fun z => z.elim (fun e => e ▸ hxmem) Or.inl) Or.inr⟩
  · have hx' : state.1.testBit x = false := Bool.eq_false_iff.2 hx
    simp only [pushTable, hx', Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_⟩
    · intro y
      change (state.1 ||| 2 ^ x).testBit y = true ↔ y ∈ ws ∨ y ∈ x :: state.2
      rw [Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow, h y]
      simp only [covered, List.mem_cons, decide_eq_true_eq, eq_comm (a := x) (b := y)]
      tauto
    · intro y
      simp only [covered, List.mem_cons]
      tauto

private theorem validMask_pushTables {ws : List Table} {state : Nat × List Table}
    (h : validMask ws state) (xs : List Table) :
    validMask ws (pushTables state xs) ∧
      ∀ y, covered ws (pushTables state xs) y ↔ y ∈ xs ∨ covered ws state y := by
  induction xs generalizing state with
  | nil => exact ⟨h, by simp [pushTables]⟩
  | cons x xs ih =>
    obtain ⟨hx, hpush⟩ := validMask_push h x
    obtain ⟨hxs, he⟩ := ih hx
    change validMask ws (pushTables (pushTable state x) xs) ∧ _
    refine ⟨hxs, fun y => ?_⟩
    change covered ws (pushTables (pushTable state x) xs) y ↔ _
    rw [he, hpush]
    simp only [covered, List.mem_cons]
    tauto

private def fromFresh (x : Table) (ws : List Table) : List Table :=
  complement x :: ws.flatMap fun y => [x &&& y, x ||| y]

private theorem mem_nextTables_cons {ws : List Table} {x y : Table}
    (hy : y ∈ nextTables (x :: ws)) :
    y = x ∨ y ∈ nextTables ws ∨ y ∈ fromFresh x ws := by
  obtain ⟨u, hu, hy⟩ := List.mem_flatMap.1 hy
  rcases List.mem_cons.1 hu with hux | huw
  · subst u
    rcases List.mem_cons.1 hy with hc | hh
    · exact .inr (.inr (List.mem_cons.2 (.inl hc)))
    · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.1 hh
      rcases List.mem_cons.1 hv with hvx | hvw
      · subst v
        have : y = x := by simpa using hr
        exact .inl this
      · exact .inr (.inr (List.mem_cons.2 (.inr (List.mem_flatMap.2 ⟨v, hvw, hr⟩))))
  · rcases List.mem_cons.1 hy with hc | hh
    · exact .inr (.inl (List.mem_flatMap.2 ⟨u, huw, List.mem_cons.2 (.inl hc)⟩))
    · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.1 hh
      rcases List.mem_cons.1 hv with hvx | hvw
      · subst v
        exact .inr (.inr (List.mem_cons.2 (.inr (List.mem_flatMap.2 ⟨u, huw,
          by simpa only [Nat.and_comm u x, Nat.or_comm u x] using hr⟩))))
      · exact .inr (.inl (List.mem_flatMap.2 ⟨u, huw,
          List.mem_cons.2 (.inr (List.mem_flatMap.2 ⟨v, hvw, hr⟩))⟩))

private def extendState (ws : List Table) (state : Nat × List Table) (x : Table) :
    Nat × List Table :=
  pushTables (state.1, state.2.erase x) (fromFresh x ws)

private theorem validMask_remove {ws : List Table} {state : Nat × List Table}
    {x : Table} (hx : x ∈ state.2) (y : Table) :
    covered (x :: ws) (state.1, state.2.erase x) y ↔ covered ws state y := by
  simp only [covered, List.mem_cons]
  by_cases hxy : y = x
  · subst y
    simp [hx]
  · rw [List.mem_erase_of_ne hxy]
    simp [hxy]

private theorem extend_valid {ws : List Table} {state : Nat × List Table} (h : validMask ws state)
    (hc : coversNext ws state) {x : Table} (hx : x ∈ state.2) :
    validMask (x :: ws) (extendState ws state x) ∧
      coversNext (x :: ws) (extendState ws state x) := by
  have h' : validMask (x :: ws) (state.1, state.2.erase x) := fun y =>
    (h y).trans (validMask_remove (ws := ws) (state := state) hx y).symm
  obtain ⟨hmask, hmem⟩ := validMask_pushTables h' (fromFresh x ws)
  refine ⟨hmask, fun y hy => (hmem y).2 ?_⟩
  rcases mem_nextTables_cons hy with e | hnext | hf
  · exact .inr (.inl (List.mem_cons.2 (.inl e)))
  · exact .inr ((validMask_remove (ws := ws) (state := state) hx y).2 (hc y hnext))
  · exact .inl hf

private def searchCached (target : Table) :
    ℕ → List Table → Nat × List Table → Bool
  | 0, ws, state => ws.contains target || state.2.contains target
  | 1, ws, state => ws.contains target || state.2.any (finishesWith target · ws)
  | k + 2, ws, state => ws.contains target || state.2.contains target ||
      state.2.any (fun x => searchCached target (k + 1) (x :: ws) (extendState ws state x))

private def search (target : Table) (fuel : ℕ) (ws : List Table) : Bool :=
  searchCached target fuel ws (pushTables (tableMask ws, []) (nextTables ws))

private theorem canFinish_mem {target : Table} {ws : List Table} (h : canFinish target ws = true) :
    target ∈ ws ∨ target ∈ nextTables ws := by
  obtain ⟨x, hx, hh⟩ := List.any_eq_true.1 h
  rcases finishesWith_iff.1 hh with he | he | ⟨y, hy, he⟩
  · exact .inl (he ▸ hx)
  · exact .inr (List.mem_flatMap.2 ⟨x, hx, List.mem_cons.2 (.inl he.symm)⟩)
  · refine .inr (List.mem_flatMap.2 ⟨x, hx, List.mem_cons.2 (.inr (List.mem_flatMap.2
      ⟨y, hy, ?_⟩))⟩)
    rcases he with he | he
    · exact List.mem_cons.2 (.inl he.symm)
    · exact List.mem_cons.2 (.inr (List.mem_cons.2 (.inl he.symm)))

private theorem TableTrace.canFinish {target : Table} {ws k ws'}
    (t : TableTrace ws k ws') (hm : target ∈ ws') (hf : k ≤ 1) : canFinish target ws = true := by
  cases t with
  | nil => exact canFinish_of_mem (.inl hm)
  | @cons _ k _ x hx t =>
    have hzlen : k = 0 := by lia
    subst k
    cases t
    exact canFinish_of_mem ((List.mem_cons.1 hm).elim
      (fun eq => .inr (eq ▸ (mem_freshTables.1 hx).1)) Or.inl)

private theorem TableTrace.searchCached {target : Table} {ws k ws'} {state : Nat × List Table}
    (t : TableTrace ws k ws') (hmask : validMask ws state) (hcov : coversNext ws state)
    (hm : target ∈ ws') (fuel : ℕ) (hf : k ≤ fuel + 1) :
    searchCached target fuel ws state = true := by
  induction t generalizing state fuel with
  | nil =>
    have htarget := List.contains_iff_mem.2 hm
    cases fuel with
    | zero => exact Bool.or_eq_true_iff.2 (.inl htarget)
    | succ q =>
      cases q with
      | zero => exact Bool.or_eq_true_iff.2 (.inl htarget)
      | succ q => exact Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 (.inl htarget)))
  | @cons ws k ws' z hz t ih =>
    have hzstate := (hcov _ (mem_freshTables.1 hz).1).resolve_left (mem_freshTables.1 hz).2
    cases fuel with
    | zero =>
      have hfinish := (TableTrace.cons hz t).canFinish hm (by lia)
      have htarget := (canFinish_mem hfinish).elim Or.inl (hcov _)
      exact Bool.or_eq_true_iff.2 (htarget.imp List.contains_iff_mem.2 List.contains_iff_mem.2)
    | succ fuel =>
      cases fuel with
      | zero =>
        have hfinish := t.canFinish hm (by lia)
        apply Bool.or_eq_true_iff.2
        rcases canFinish_cons hfinish with hd | hd
        · have htarget := (canFinish_mem hd).elim Or.inl (hcov _)
          exact htarget.imp List.contains_iff_mem.2
            (fun h => List.any_eq_true.2 ⟨target, h, finishesWith_iff.2 (.inl rfl)⟩)
        · exact .inr (List.any_eq_true.2 ⟨z, hzstate, hd⟩)
      | succ q =>
        obtain ⟨hmask', hcov'⟩ := extend_valid hmask hcov hzstate
        exact Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2
          ⟨z, hzstate, ih hmask' hcov' hm (q + 1) (by lia)⟩))

private theorem TableTrace.search {target : Table} {ws k ws'} (t : TableTrace ws k ws')
    (hm : target ∈ ws') (fuel : ℕ) (hf : k ≤ fuel + 1) : search target fuel ws = true := by
  obtain ⟨hmask, hmem⟩ := validMask_pushTables (validMask_init ws) (nextTables ws)
  exact t.searchCached hmask (fun x hx => (hmem x).2 (.inl hx)) hm fuel hf

private def packBits (f : Fin 9 → Bool) : BitVec 9 :=
  (BitVec.ofBoolListLE (List.ofFn f)).setWidth 9

private def pack (f : Fin 9 → Bool) : Table := (packBits f).toNat

private theorem pack_bit (f : Fin 9 → Bool) (i : Fin 9) : (packBits f).getLsbD i = f i := by
  unfold packBits
  rw [BitVec.getLsbD_setWidth, decide_eq_true i.isLt, Bool.true_and, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem pack_const (b : Bool) :
    pack (fun _ => b) = (if b then 511 else 0) := by
  cases b <;> decide

private theorem pack_not (f : Fin 9 → Bool) :
    pack (fun i => !f i) = complement (pack f) := by
  have eq : packBits (fun i => !f i) = ~~~(packBits f) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    change (packBits _).getLsbD (⟨k, hk⟩ : Fin 9) = (~~~(packBits f)).getLsbD k
    rw [pack_bit, BitVec.getLsbD_not]
    have he := pack_bit f ⟨k, hk⟩
    simp only [hk, decide_true, Bool.true_and, he]
  rw [pack, eq, BitVec.toNat_not, complement, pack]

private theorem pack_and (f q : Fin 9 → Bool) :
    pack (fun i => f i && q i) = pack f &&& pack q := by
  have eq : packBits (fun i => f i && q i) = packBits f &&& packBits q := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    change (packBits _).getLsbD (⟨k, hk⟩ : Fin 9) = (packBits f &&& packBits q).getLsbD k
    rw [pack_bit, BitVec.getLsbD_and]
    exact congrArg₂ (· && ·) (pack_bit f ⟨k, hk⟩).symm (pack_bit q ⟨k, hk⟩).symm
  simp only [pack, eq, BitVec.toNat_and]

private theorem pack_or (f q : Fin 9 → Bool) :
    pack (fun i => f i || q i) = pack f ||| pack q := by
  have eq : packBits (fun i => f i || q i) = packBits f ||| packBits q := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    change (packBits _).getLsbD (⟨k, hk⟩ : Fin 9) = (packBits f ||| packBits q).getLsbD k
    rw [pack_bit, BitVec.getLsbD_or]
    exact congrArg₂ (· || ·) (pack_bit f ⟨k, hk⟩).symm (pack_bit q ⟨k, hk⟩).symm
  simp only [pack, eq, BitVec.toNat_or]

private theorem value_castSucc (p : Program signature m g) (line : Line signature m g)
    (ρ : PartialAssignment (Fin m)) (w : Wire m g) :
    value (p.gate line) ρ w.castSucc = value p ρ w := by
  funext x
  exact p.trace_gate_castSucc line interpretation (ρ.fill x) w

private theorem value_last (p : Program signature m g) (line : Line signature m g)
    (ρ : PartialAssignment (Fin m)) :
    value (p.gate line) ρ (.gate (Fin.last g)) = lineFunction interpretation line (value p ρ) := by
  funext x
  rw [show value (p.gate line) ρ (.gate (Fin.last g)) x = _ from
    restricted_gate_apply interpretation (p.gate line) ρ (Fin.last g) x, Program.lines_gate_last]
  simp only [Line.mapWires_op, Line.mapWires_wires, Wire.Renaming.castSucc_apply,
    value_castSucc, lineFunction]

private theorem keyGate_castSucc (p : Program signature m g) (line : Line signature m g)
    (ρ : PartialAssignment (Fin m)) (k : Fin g) :
    KeyGate (p.gate line) ρ k.castSucc ↔ KeyGate p ρ k := by
  unfold KeyGate
  rw [Program.lines_gate_castSucc]
  simp only [DiffersFromArguments, Line.mapWires_op, Line.mapWires_wires,
    Wire.Renaming.castSucc_apply, ← Wire.castSucc_gate, value_castSucc]

open scoped Classical in
private theorem card_keyGates_gate (p : Program signature m g) (line : Line signature m g)
    (ρ : PartialAssignment (Fin m)) :
    #(keyGates (p.gate line) ρ) =
      #(keyGates p ρ) + if KeyGate (p.gate line) ρ (Fin.last g) then 1 else 0 := by
  classical
  simp only [keyGates, Finset.card_filter, Fin.sum_univ_castSucc, keyGate_castSucc]

private theorem mem_nextTables_not {ws : List Table} {x : Table} (hx : x ∈ ws) :
    complement x ∈ nextTables ws := List.mem_flatMap.2 ⟨x, hx, List.mem_cons_self⟩

private theorem mem_nextTables_and {ws : List Table} {x y : Table}
    (hx : x ∈ ws) (hy : y ∈ ws) : x &&& y ∈ nextTables ws :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨y, hy, List.mem_cons_self⟩)⟩

private theorem mem_nextTables_or {ws : List Table} {x y : Table}
    (hx : x ∈ ws) (hy : y ∈ ws) : x ||| y ∈ nextTables ws :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨y, hy, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

private theorem line_table_mem (p : Program signature m g) (line : Line signature m g)
    (ρ : PartialAssignment (Fin m)) (sample : Fin 9 → BitString m) (ws : List Table)
    (hargs : ∀ w, pack (value p ρ w ∘ sample) ∈ ws)
    (h0 : (0 : Table) ∈ ws) (h1 : (511 : Table) ∈ ws) :
    pack (lineFunction interpretation line (value p ρ) ∘ sample) ∈ ws ∨
      pack (lineFunction interpretation line (value p ρ) ∘ sample) ∈ nextTables ws := by
  obtain ⟨op, inputs⟩ := line
  cases op with
  | const b =>
    left
    change pack (fun _ => b) ∈ ws
    cases b
    · simpa only [pack_const, Bool.false_eq_true, ite_false] using h0
    · simpa only [pack_const, ite_true] using h1
  | not =>
    right
    change pack (fun r => !value p ρ (inputs 0) (sample r)) ∈ _
    rw [pack_not]
    exact mem_nextTables_not (hargs _)
  | and =>
    right
    change pack (fun r => value p ρ (inputs 0) (sample r) &&
      value p ρ (inputs 1) (sample r)) ∈ _
    rw [pack_and]
    exact mem_nextTables_and (hargs _) (hargs _)
  | or =>
    right
    change pack (fun r => value p ρ (inputs 0) (sample r) ||
      value p ρ (inputs 1) (sample r)) ∈ _
    rw [pack_or]
    exact mem_nextTables_or (hargs _) (hargs _)

private theorem table_trace (p : Program signature m g) (ρ : PartialAssignment (Fin m))
    (sample : Fin 9 → BitString m)
    (hinput : ∀ i : Fin m, pack (fun r => ρ.fill (sample r) i) ∈ baseTables) :
    ∃ k ws, k ≤ #(keyGates p ρ) ∧ TableTrace baseTables k ws ∧
      ∀ w, pack (value p ρ w ∘ sample) ∈ ws := by
  classical
  induction p with
  | empty =>
    refine ⟨0, baseTables, Nat.zero_le _, .nil _, ?_⟩
    intro w
    cases w with
    | input i => exact hinput i
    | gate i => exact Fin.elim0 i
  | @gate g p line ih =>
    obtain ⟨k, ws, hbound, htrace, hmem⟩ := ih
    let z := pack (value (p.gate line) ρ (.gate (Fin.last g)) ∘ sample)
    have h0 : (0 : Table) ∈ ws := htrace.subset _ (by decide)
    have h1 : (511 : Table) ∈ ws := htrace.subset _ (by decide)
    have hfinish (ws' : List Table) (hz : z ∈ ws') (hsub : ∀ t ∈ ws, t ∈ ws') (w : Wire m (g + 1)) :
        pack (value (p.gate line) ρ w ∘ sample) ∈ ws' := by
      cases w using Wire.lastCases with
      | last => exact hz
      | castSucc w => simpa only [value_castSucc] using hsub _ (hmem w)
    by_cases hz : z ∈ ws
    · rw [card_keyGates_gate]
      exact ⟨k, ws, hbound.trans (Nat.le_add_right ..), htrace, hfinish ws hz fun _ h => h⟩
    have hkey : KeyGate (p.gate line) ρ (Fin.last g) := by
      refine ⟨fun hc => hz ?_, ?_⟩
      · obtain ⟨c, hc⟩ := isConst_iff_exists_forall_eq.1 hc
        change pack (value (p.gate line) ρ (.gate (Fin.last g)) ∘ sample) ∈ ws
        rw [show value (p.gate line) ρ (.gate (Fin.last g)) ∘ sample = fun _ => c
          from funext fun x => hc (sample x), pack_const]
        cases c <;> assumption
      · rw [Program.lines_gate_last]
        intro s eq
        apply hz
        change value (p.gate line) ρ (.gate (Fin.last g)) =
          value (p.gate line) ρ (line.wires s).castSucc at eq
        change pack (value (p.gate line) ρ (.gate (Fin.last g)) ∘ sample) ∈ ws
        rw [eq, value_castSucc]
        exact hmem _
    have hgen : z ∈ nextTables ws := by
      have he : z = pack (lineFunction interpretation line (value p ρ) ∘ sample) := by
        simp only [z, value_last]
      rw [he]
      exact (line_table_mem p line ρ sample ws hmem h0 h1).resolve_left (he ▸ hz)
    refine ⟨k + 1, z :: ws, ?_, htrace.snoc (mem_freshTables.2 ⟨hgen, hz⟩), ?_⟩
    · rw [card_keyGates_gate, ite_eq_left hkey]
      exact Nat.add_le_add_right hbound _
    · exact hfinish _ (List.mem_cons_self) fun _ ht => List.mem_cons_of_mem _ ht

private def row (r : Fin 9) : Fin 3 := ⟨r.val / 3, by lia⟩

private def col (r : Fin 9) : Fin 3 := ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩

private theorem row_table_mem : ∀ u : Fin 3, pack (fun r => decide (u = row r)) ∈ baseTables := by
  decide

private theorem col_table_mem : ∀ u : Fin 3, pack (fun r => decide (u = col r)) ∈ baseTables := by
  decide

private theorem target_table : pack (fun r => decide (row r ≠ col r)) = 238 := by
  decide

private def permutations : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

private def position (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by lia⟩

private def symmetry (π : Fin 6 × Bool) (r : Fin 9) : Fin 9 :=
  if π.2 then position (permutations π.1 (row r)) (permutations π.1 (col r))
  else position (permutations π.1 (col r)) (permutations π.1 (row r))

private def relabel (π : Fin 9 → Fin 9) (x : Table) : Table :=
  pack fun r => x.testBit (π r)

private theorem relabel_and (π : Fin 9 → Fin 9) (x y : Table) :
    relabel π (x &&& y) = relabel π x &&& relabel π y := by
  change pack (fun r => _) = pack (fun r => _) &&& pack (fun r => _)
  simp only [Nat.testBit_and, pack_and]

private theorem relabel_or (π : Fin 9 → Fin 9) (x y : Table) :
    relabel π (x ||| y) = relabel π x ||| relabel π y := by
  change pack (fun r => _) = pack (fun r => _) ||| pack (fun r => _)
  simp only [Nat.testBit_or, pack_or]

private theorem relabel_not (π : Fin 9 → Fin 9) {x : Table} (hx : x < 512) :
    relabel π (complement x) = complement (relabel π x) := by
  have hcast : (BitVec.ofNat 9 x).toNat = x := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hx
  have hb : (~~~(BitVec.ofNat 9 x)).toNat = complement x := by
    rw [BitVec.toNat_not, hcast, complement]
  have he (r : Fin 9) : (complement x).testBit r = !x.testBit r := by
    rw [← hb]
    change (~~~(BitVec.ofNat 9 x)).getLsbD r = _
    rw [BitVec.getLsbD_not, decide_eq_true r.isLt, Bool.true_and]
    change Bool.not ((BitVec.ofNat 9 x).toNat.testBit r) = _
    rw [hcast]
  change pack (fun r => (complement x).testBit (π r)) = complement (pack _)
  simp only [he, pack_not]

private theorem nextTables_lt {z : Table} {ws : List Table}
    (hbound : ∀ x ∈ ws, x < 512) (hz : z ∈ nextTables ws) : z < 512 := by
  obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 hz
  rcases List.mem_cons.1 hz with h | h
  · rw [h, complement]
    exact (Nat.sub_le ..).trans_lt (by decide)
  · obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with h | h
    · rw [h]
      exact Nat.and_lt_two_pow (n := 9) x (hbound y hy)
    · rw [h]
      exact Nat.or_lt_two_pow (n := 9) (hbound x hx) (hbound y hy)

private theorem relabel_nextTables {z : Table} {ws replacement : List Table}
    (π : Fin 9 → Fin 9) (hb : ∀ x ∈ ws, x < 512)
    (hmap : ∀ x ∈ ws, relabel π x ∈ replacement) (hz : z ∈ nextTables ws) :
    relabel π z ∈ nextTables replacement := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 hz
  rcases List.mem_cons.1 h with h | h
  · rw [h, relabel_not π (hb x hx)]
    exact mem_nextTables_not (hmap x hx)
  · obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h
    · rw [h, relabel_and]
      exact mem_nextTables_and (hmap x hx) (hmap y hy)
    · rw [h, relabel_or]
      exact mem_nextTables_or (hmap x hx) (hmap y hy)

private theorem TableTrace.relabel_to {ws k ws'} (t : TableTrace ws k ws')
    (π : Fin 9 → Fin 9) (replacement : List Table) (hb : ∀ x ∈ ws, x < 512)
    (hmap : ∀ x ∈ ws, relabel π x ∈ replacement) :
    ∃ l finish, l ≤ k ∧ TableTrace replacement l finish ∧
      ∀ x ∈ ws', relabel π x ∈ finish := by
  induction t generalizing replacement with
  | nil => exact ⟨0, replacement, le_rfl, .nil _, hmap⟩
  | @cons ws k ws' z hz _ ih =>
    have hn := (mem_freshTables.1 hz).1
    have hb' (x) (hx : x ∈ z :: ws) : x < 512 :=
      (List.mem_cons.1 hx).elim (fun e => e ▸ nextTables_lt hb hn) (hb x)
    by_cases hm : relabel π z ∈ replacement
    · have hmap' (x) (hx : x ∈ z :: ws) : relabel π x ∈ replacement :=
        (List.mem_cons.1 hx).elim (fun e => e ▸ hm) (hmap x)
      obtain ⟨l, finish, hl, t, hf⟩ := ih replacement hb' hmap'
      exact ⟨l, finish, by lia, t, hf⟩
    · have hmap' (x) (hx : x ∈ z :: ws) : relabel π x ∈ relabel π z :: replacement :=
        (List.mem_cons.1 hx).elim (fun e => e ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem _ (hmap x h))
      obtain ⟨l, finish, hl, t, hf⟩ := ih (relabel π z :: replacement) hb' hmap'
      have hgen := relabel_nextTables π hb hmap hn
      exact ⟨l + 1, finish, by lia, .cons (mem_freshTables.2 ⟨hgen, hm⟩) t, hf⟩

-- Complement of a row, then AND and OR of a row with a column, for equal and unequal indices.
private def representatives : List Table := [504, 1, 2, 79, 151]

private theorem base_symmetry : ∀ π, ∀ x ∈ baseTables, relabel (symmetry π) x ∈ baseTables := by
  decide +kernel

private theorem target_symmetry : ∀ π, relabel (symmetry π) 238 = 238 := by
  decide +kernel

private theorem first_symmetry :
    ∀ z ∈ freshTables baseTables, ∃ π, relabel (symmetry π) z ∈ representatives := by
  decide +kernel

private theorem no_base_trace_of_certificates
    (hcertificate : ∀ z ∈ representatives, search 238 3 (z :: baseTables) = false)
    {k ws} (t : TableTrace baseTables k ws) (hk : k ≤ 5) : 238 ∉ ws := by
  intro hm
  cases t with
  | nil => exact (by decide : 238 ∉ baseTables) hm
  | @cons _ k _ z hz tail =>
    obtain ⟨π, hz'⟩ := first_symmetry z hz
    have hbound : ∀ x ∈ z :: baseTables, x < 512 := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact nextTables_lt (by decide) (mem_freshTables.1 hz).1
      · exact (by decide : ∀ x ∈ baseTables, x < 512) x hx
    have hmap (x) (hx : x ∈ z :: baseTables) :
        relabel (symmetry π) x ∈ relabel (symmetry π) z :: baseTables :=
      (List.mem_cons.1 hx).elim (fun e => e ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (base_symmetry π x h))
    obtain ⟨l, _, hl, tl, hm'⟩ := tail.relabel_to (symmetry π) _ hbound hmap
    have ht := hm' 238 hm
    rw [target_symmetry π] at ht
    have accepted := tl.search ht 3 (by lia)
    rw [hcertificate _ hz'] at accepted
    cases accepted

private theorem base_lower_of_search {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin 3 → Fin m} (h : Represents p ρ o a b)
    (hcertificate : ∀ z ∈ representatives, search 238 3 (z :: baseTables) = false) :
    6 ≤ #(keyGates p ρ) := by
  classical
  let sample : Fin 9 → BitString m := fun r => point (a (row r)) (b (col r))
  have hinput (i : Fin m) : pack (fun r => ρ.fill (sample r) i) ∈ baseTables := by
    cases hf : ρ i with
    | some c =>
      have he (r) := PartialAssignment.fill_of_eq_some hf (sample r)
      simp only [he, pack_const]
      cases c <;> decide
    | none =>
      simp only [PartialAssignment.fill_of_eq_none hf]
      by_cases ha : i ∈ Set.range a
      · obtain ⟨u, rfl⟩ := ha
        suffices he : (fun r => sample r (a u)) = fun r => decide (u = row r) by
          rw [he]
          exact row_table_mem _
        funext r
        change decide (a u = a (row r) ∨ a u = b (col r)) = _
        apply decide_eq_decide.mpr
        simp only [h.disjoint, or_false]
        exact ⟨fun he => not_ne_iff.mp (fun hne => h.left_ne hne he), congrArg a⟩
      · by_cases hb : i ∈ Set.range b
        · obtain ⟨u, rfl⟩ := hb
          suffices he : (fun r => sample r (b u)) = fun r => decide (u = col r) by
            rw [he]
            exact col_table_mem _
          funext r
          change decide (b u = a (row r) ∨ b u = b (col r)) = _
          apply decide_eq_decide.mpr
          rw [or_iff_right (fun he => h.disjoint _ _ he.symm)]
          exact ⟨fun he => not_ne_iff.mp (fun hne => h.right_ne hne he), congrArg b⟩
        · suffices he : (fun r => sample r i) = fun _ => false by
            rw [he, pack_const]
            decide
          funext r
          change decide (i = a (row r) ∨ i = b (col r)) = false
          exact decide_eq_false (fun he => he.elim
            (fun eq => ha ⟨_, eq.symm⟩) (fun eq => hb ⟨_, eq.symm⟩))
  obtain ⟨k, ws, hk, ht, hmem⟩ := table_trace p ρ sample hinput
  have hm := hmem o
  have he : value p ρ o ∘ sample = fun r => decide (row r ≠ col r) :=
    funext fun r => h.correct (row r) (col r)
  rw [he, target_table] at hm
  by_contra hn
  exact no_base_trace_of_certificates hcertificate ht (by lia) hm

private theorem lower_of_search {p : Program signature m g} {ρ : PartialAssignment (Fin m)}
    {o : Wire m g} {a b : Fin n → Fin m} (h : Represents p ρ o a b) (hn : 3 ≤ n)
    (hcertificate : ∀ z ∈ representatives, search 238 3 (z :: baseTables) = false) :
    2 * n ≤ #(keyGates p ρ) := by
  induction n, hn using Nat.le_induction generalizing ρ with
  | base => exact base_lower_of_search h hcertificate
  | succ n hn ih =>
    obtain ⟨ρ', a', b', h', hcard⟩ := reduce h (by lia)
    have lower := ih h'
    lia

private theorem search_first_not : search 238 3 (504 :: baseTables) = false := by
  decide +kernel

private theorem search_first_and_diagonal : search 238 3 (1 :: baseTables) = false := by
  decide +kernel

private theorem search_first_and_offDiagonal : search 238 3 (2 :: baseTables) = false := by
  decide +kernel

private theorem search_first_or_diagonal : search 238 3 (79 :: baseTables) = false := by
  decide +kernel

private theorem search_first_or_offDiagonal : search 238 3 (151 :: baseTables) = false := by
  decide +kernel

private theorem certificates : ∀ z ∈ representatives, search 238 3 (z :: baseTables) = false := by
  intro z hz
  simp only [representatives, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact search_first_not
  · exact search_first_and_diagonal
  · exact search_first_and_offDiagonal
  · exact search_first_or_diagonal
  · exact search_first_or_offDiagonal

private theorem native_lower_of_search {c : Circuit signature m 1} {a b : Fin n → Fin m}
    (hn : 3 ≤ n) (hdisjoint : ∀ u v, a u ≠ b v)
    (h : ∀ u v, c.eval interpretation (fun i => decide (i = a u ∨ i = b v)) 0 =
      decide (u ≠ v))
    (hcertificate : ∀ z ∈ representatives, search 238 3 (z :: baseTables) = false) :
    2 * n ≤ c.size := by
  have hp : Represents c.program PartialAssignment.empty (c.outputs 0) a b := by
    refine ⟨?_, hdisjoint, fun _ => rfl, fun _ => rfl⟩
    intro u v
    unfold value restricted
    rw [comp_apply, PartialAssignment.fill_empty]
    unfold point
    exact h u v
  exact (lower_of_search hp hn hcertificate).trans (by simpa using
    (Finset.card_le_univ (s := keyGates c.program PartialAssignment.empty)))

end Crown

/-- A native De Morgan circuit realizing the crown graph on one-hot pairs of `n ≥ 3` indices
uses at least `2 * n` gates. The two blocks occupy disjoint input wires, and evaluation outside
the promised inputs is arbitrary. This is OpenGoat's L-meta-17187 [OpenGoat2026Crown],
where gate count charges NOT and constants as well as AND and OR. -/
theorem two_mul_le_size_of_computes_crown {m n : ℕ} {c : Circuit signature m 1}
    {a b : Fin n → Fin m} (hn : 3 ≤ n) (hdisjoint : ∀ u v, a u ≠ b v)
    (h : ∀ u v, c.eval interpretation (fun i => decide (i = a u ∨ i = b v)) 0 =
      decide (u ≠ v)) : 2 * n ≤ c.size :=
  Crown.native_lower_of_search hn hdisjoint h Crown.certificates

end Cslib.Circuits.Boolean
