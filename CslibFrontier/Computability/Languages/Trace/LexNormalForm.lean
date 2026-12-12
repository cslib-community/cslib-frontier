/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Trace.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.List.Lex

/-!
# Lexicographic normal form and Ochmański's cycle-connectivity lemma

Over a linearly ordered alphabet `(α, ≤)` with independence graph `I : SimpleGraph α`, every
Mazurkiewicz trace `t : Cslib.Language.Trace I` has a unique lexicographically least representative
word, its **lexicographic normal form** (Diekert and Métivier, *Handbook of Formal Languages*,
Vol. 3, Ch. 8 [DiekertMetivier1997]; Ochmański [Ochmanski1985]).

A word `w` satisfies the local forbidden-pattern condition `Trace.IsLexNormalForm I w` (no factor
`b :: y ++ [a]` with `a < b`, `I.Adj a b`, and every letter of `y` independent of `a`) if and only
if `w` is lexicographically least in its trace equivalence class
(`Trace.isLexNormalForm_iff_isLeast_lex`). Every trace admits a unique lexicographic normal form
(`Trace.existsUnique_lexNormalForm`). Finally, we prove **Ochmański's cycle-connectivity lemma**
(`Trace.connected_of_isLexNormalForm_append_self`): if a nonempty word `u` satisfies
`Trace.IsLexNormalForm I (u ++ u)`, then the dependence graph `Iᶜ` induced on the letters occurring
in `u` is connected.

## Main definitions

* `Cslib.Language.Trace.IsLexNormalForm`: local forbidden-pattern characterization of
  lexicographic normal form.
* `Cslib.Language.Trace.lexNormalForm`: canonical lexicographic normal-form word of a trace.

## Main results

* `Cslib.Language.Trace.isLexNormalForm_iff_isLeast_lex`: `IsLexNormalForm I w` holds iff `w` is
  the lexicographically least representative of its trace.
* `Cslib.Language.Trace.existsUnique_lexNormalForm`: existence and uniqueness of the lexicographic
  normal form for every trace over `[LinearOrder α]`.
* `Cslib.Language.Trace.connected_of_isLexNormalForm_append_self`: Ochmański's cycle-connectivity
  lemma [Ochmanski1985; DiekertMetivier1997].

## References

* [V. Diekert and Y. Métivier, *Partial Commutation and Traces*][DiekertMetivier1997]
* [E. Ochmański, *Regular Behaviour of Concurrent Systems*][Ochmanski1985]
-/

public section

namespace Cslib.Language.Trace

universe u

variable {α : Type u}

/-- A word `w` over a linearly ordered alphabet is in **lexicographic normal form** if it contains
no factor `b :: y ++ [a]` with `a < b`, `I.Adj a b`, and every letter of `y` independent of `a`
[DiekertMetivier1997]. -/
@[expose] def IsLexNormalForm (I : SimpleGraph α) [LinearOrder α] (w : List α) : Prop :=
  ∀ p y q a b, w = p ++ b :: y ++ a :: q → a < b → I.Adj a b → (∀ c ∈ y, I.Adj a c) → False

private theorem list_lex_append_lt [LinearOrder α] {p u v : List α} (h : u < v) :
    p ++ u < p ++ v := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact List.Lex.cons ih

private theorem exists_first_diff_of_lt [LinearOrder α] {u v : List α} (hlen : u.length = v.length)
    (hlt : u < v) : ∃ p a b u' v', u = p ++ a :: u' ∧ v = p ++ b :: v' ∧ a < b := by
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp hlen.symm
    subst hv
    exact (lt_irrefl [] hlt).elim
  | cons a u ih =>
    cases v with
    | nil => simp only [List.length_cons, List.length_nil, Nat.add_one_ne_zero] at hlen
    | cons b v =>
      rcases hlt with _ | hab | htail
      · exact ⟨[], a, b, u, v, rfl, rfl, hab⟩
      · obtain ⟨p, a', b', u', v', hu, hv, hlt'⟩ := ih (Nat.succ.inj hlen) htail
        exact ⟨a :: p, a', b', u', v', by simp only [hu, List.cons_append],
          by simp only [hv, List.cons_append], hlt'⟩

/-- A word satisfies the local forbidden-pattern condition `IsLexNormalForm I w` if and only if it
is the lexicographically least word representing its trace [DiekertMetivier1997]. -/
theorem isLexNormalForm_iff_isLeast_lex (I : SimpleGraph α) [LinearOrder α] (w : List α) :
    IsLexNormalForm I w ↔ ∀ u : List α, Trace.ofList I u = Trace.ofList I w → w ≤ u := by
  constructor
  · intro hlex u hu
    by_contra hnotle
    have hlt : u < w := lt_of_not_ge hnotle
    have hlen : u.length = w.length := (perm_of_ofList_eq hu).length_eq
    obtain ⟨p, a, b, u', w', rfl, rfl, hab⟩ := exists_first_diff_of_lt hlen hlt
    have htail : Trace.ofList I (a :: u') = Trace.ofList I (b :: w') :=
      _root_.mul_left_cancel (a := Trace.ofList I p) (by simpa only [ofList_append] using hu)
    have hdvd : Trace.of I a ∣ Trace.ofList I (b :: w') :=
      ⟨Trace.ofList I u', by rw [← ofList_cons, htail]⟩
    obtain ⟨r, q, hrq, hindep⟩ := of_dvd_ofList_iff.mp hdvd
    cases r with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hrq
      exact ne_of_lt hab hrq.1.symm
    | cons c y =>
      simp only [List.cons_append, List.cons.injEq] at hrq
      obtain ⟨rfl, rfl⟩ := hrq
      exact hlex p y q a b (by simp only [List.append_assoc, List.cons_append]) hab
        (hindep b List.mem_cons_self).symm
        (fun x hx => (hindep x (List.mem_cons_of_mem b hx)).symm)
  · intro hmin p y q a b rfl hab hadj hy
    have hcomm : Commute (Trace.ofList I (b :: y)) (Trace.of I a) :=
      commute_ofList_of fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hadj.symm
        · exact (hy x hx').symm
    let u := p ++ a :: b :: y ++ q
    have hu_eq : Trace.ofList I u = Trace.ofList I (p ++ b :: y ++ a :: q) := by
      simp only [u, List.append_assoc, List.cons_append, ofList_append, ofList_cons]
      congr 1
      calc
        Trace.of I a * (Trace.of I b * (Trace.ofList I y * Trace.ofList I q))
            = (Trace.of I a * Trace.ofList I (b :: y)) * Trace.ofList I q := by
              simp only [ofList_cons, mul_assoc]
        _ = (Trace.ofList I (b :: y) * Trace.of I a) * Trace.ofList I q := by rw [← hcomm.eq]
        _ = Trace.of I b * (Trace.ofList I y * (Trace.of I a * Trace.ofList I q)) := by
              simp only [ofList_cons, mul_assoc]
    have hlt : u < p ++ b :: y ++ a :: q := by
      simpa only [u, List.append_assoc, List.cons_append] using
        list_lex_append_lt (p := p) (List.Lex.rel hab)
    exact not_lt_of_ge (hmin u hu_eq) hlt

/-- Every Mazurkiewicz trace over a linearly ordered alphabet admits a unique lexicographic normal
form [DiekertMetivier1997]. -/
theorem existsUnique_lexNormalForm (I : SimpleGraph α) [LinearOrder α] (t : Trace I) :
    ∃! w : List α, IsLexNormalForm I w ∧ Trace.ofList I w = t := by
  have hfin : Set.Finite {w : List α | Trace.ofList I w = t} := finite_fiber_ofList I t
  obtain ⟨u, hu⟩ := ofList_surjective I t
  have hne : hfin.toFinset.Nonempty := ⟨u, hfin.mem_toFinset.mpr hu⟩
  let m := hfin.toFinset.min' hne
  have hm_eq : Trace.ofList I m = t := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
  have hm_lex : IsLexNormalForm I m := by
    rw [isLexNormalForm_iff_isLeast_lex]
    intro v hv
    exact Finset.min'_le _ v (hfin.mem_toFinset.mpr (hv.trans hm_eq))
  refine ⟨m, ⟨hm_lex, hm_eq⟩, fun w ⟨hw_lex, hw_eq⟩ => le_antisymm ?_ ?_⟩
  · exact (isLexNormalForm_iff_isLeast_lex I w).mp hw_lex m (hm_eq.trans hw_eq.symm)
  · exact (isLexNormalForm_iff_isLeast_lex I m).mp hm_lex w (hw_eq.trans hm_eq.symm)

/-- The canonical lexicographic normal-form representative of a trace `t`. -/
noncomputable def lexNormalForm (I : SimpleGraph α) [LinearOrder α] (t : Trace I) : List α :=
  Classical.choose (existsUnique_lexNormalForm I t)

theorem isLexNormalForm_lexNormalForm (I : SimpleGraph α) [LinearOrder α] (t : Trace I) :
    IsLexNormalForm I (lexNormalForm I t) :=
  (Classical.choose_spec (existsUnique_lexNormalForm I t)).1.1

@[simp] theorem ofList_lexNormalForm (I : SimpleGraph α) [LinearOrder α] (t : Trace I) :
    Trace.ofList I (lexNormalForm I t) = t :=
  (Classical.choose_spec (existsUnique_lexNormalForm I t)).1.2

theorem lexNormalForm_ofList_of_isLexNormalForm {I : SimpleGraph α} [LinearOrder α] {w : List α}
    (h : IsLexNormalForm I w) : lexNormalForm I (Trace.ofList I w) = w :=
  ((Classical.choose_spec (existsUnique_lexNormalForm I (Trace.ofList I w))).2 w ⟨h, rfl⟩).symm

/-- **Ochmański's cycle-connectivity lemma** [Ochmanski1985; DiekertMetivier1997]: if a nonempty
word `u` satisfies `IsLexNormalForm I (u ++ u)`, then the dependence graph `Iᶜ` induced on the
letters occurring in `u` is connected. -/
theorem connected_of_isLexNormalForm_append_self {I : SimpleGraph α} [LinearOrder α] {u : List α}
    (hne : u ≠ []) (hlex : IsLexNormalForm I (u ++ u)) :
    (Iᶜ.induce {a | a ∈ u}).Connected := by
  classical
  have hnonempty : Nonempty {a | a ∈ u} := by
    obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨⟨a, List.mem_cons_self⟩⟩
  refine ⟨fun x y => ?_⟩
  by_contra hnot
  let P : α → Prop := fun a => ∃ ha : a ∈ u, (Iᶜ.induce {a | a ∈ u}).Reachable x ⟨a, ha⟩
  have hsplit : ∀ a ∈ u, ∀ b ∈ u, P a → ¬ P b → I.Adj a b := by
    intro a ha b hb ⟨_, hreach⟩ hnb
    by_contra hdep
    have hab : a ≠ b := fun heq => hnb (heq ▸ ⟨ha, hreach⟩)
    exact hnb ⟨hb, hreach.trans (SimpleGraph.Adj.reachable (show (Iᶜ.induce _).Adj ⟨a, ha⟩ ⟨b, hb⟩
      from ⟨hab, hdep⟩))⟩
  have hne_fin : u.toFinset.Nonempty := by
    obtain ⟨a, _, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
  let M : α := u.toFinset.max' hne_fin
  have hM_mem : M ∈ u := List.mem_toFinset.mp (Finset.max'_mem _ hne_fin)
  have hM_max : ∀ z ∈ u, z ≤ M := fun z hz => Finset.le_max' _ z (List.mem_toFinset.mpr hz)
  let Q : α → Prop := if P M then P else fun a => ¬ P a
  have hQM : Q M := by
    by_cases hPM : P M <;> simp only [Q, hPM, ↓reduceIte, not_false_eq_true]
  have hQ_neg : ∃ z ∈ u, ¬ Q z := by
    by_cases hPM : P M
    · exact ⟨y.val, y.prop, by simp only [Q, hPM, ↓reduceIte]; exact fun ⟨_, hr⟩ => hnot hr⟩
    · exact ⟨x.val, x.prop, by
        simp only [Q, hPM, ↓reduceIte, not_not]
        exact ⟨x.prop, SimpleGraph.Reachable.refl x⟩⟩
  have hQ_split : ∀ a ∈ u, ∀ b ∈ u, Q a → ¬ Q b → I.Adj a b := by
    intro a ha b hb hQa hnb
    by_cases hPM : P M
    · simp only [Q, hPM, ↓reduceIte] at hQa hnb
      exact hsplit a ha b hb hQa hnb
    · simp only [Q, hPM, ↓reduceIte, not_not] at hQa hnb
      exact (hsplit b hb a ha hnb hQa).symm
  obtain ⟨i, hi_u, hi_eq⟩ := List.mem_iff_getElem.mp hM_mem
  obtain ⟨z, hz_u, hz_nQ⟩ := hQ_neg
  obtain ⟨k, hk_u, hk_eq⟩ := List.mem_iff_getElem.mp hz_u
  let w := u ++ u
  have hw_len : w.length = u.length + u.length := List.length_append
  have hex : ∃ j, i < j ∧ ∃ hj : j < w.length, ¬ Q (w[j]'hj) := by
    refine ⟨u.length + k, by omega, by omega, ?_⟩
    have hget : w[u.length + k]'(by omega) = u[k] := by
      simp only [w, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [hget, hk_eq]
    exact hz_nQ
  let j := Nat.find hex
  obtain ⟨hij, hj_w, hj_nQ⟩ := Nat.find_spec hex
  have hwi : w[i]'(by omega) = M := by
    simp only [w, List.getElem_append_left hi_u, hi_eq]
  have hwj_u : w[j]'hj_w ∈ u := by
    have hm : w[j]'hj_w ∈ w := List.getElem_mem hj_w
    simpa only [w, List.mem_append, or_self] using hm
  have hlt_ji : w[j]'hj_w < M :=
    lt_of_le_of_ne (hM_max _ hwj_u) fun heq => hj_nQ (heq ▸ hQM)
  have hadj_ji : I.Adj (w[j]'hj_w) M := (hQ_split M hM_mem _ hwj_u hQM hj_nQ).symm
  let p := w.take i
  let y_mid := (w.drop (i + 1)).take (j - i - 1)
  let q := w.drop (j + 1)
  have hw_eq : w = p ++ M :: y_mid ++ (w[j]'hj_w) :: q := by
    have h1 : w = w.take j ++ (w[j]'hj_w) :: q := by
      rw [← List.drop_eq_getElem_cons hj_w, List.take_append_drop]
    have hij' : i < (w.take j).length := by rw [List.length_take]; omega
    have h2 : w.take j = p ++ M :: y_mid := by
      have hti : (w.take j).take i = p := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt (show i < j from hij))]
      have hgi : (w.take j)[i]'hij' = M := by rw [List.getElem_take, hwi]
      have hdi : (w.take j).drop (i + 1) = y_mid := by
        rw [List.drop_take]
        change (w.drop (i + 1)).take (j - (i + 1)) = (w.drop (i + 1)).take (j - i - 1)
        rw [Nat.sub_add_eq]
      rw [← hti, ← hgi, ← hdi, ← List.drop_eq_getElem_cons hij', List.take_append_drop]
    rw [← h2, ← h1]
  have hy_indep : ∀ c ∈ y_mid, I.Adj (w[j]'hj_w) c := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
    have ht_lt : t < j - i - 1 := by
      simp only [y_mid, List.length_take, List.length_drop] at ht
      omega
    have hkt : i + 1 + t < w.length := by omega
    have hget : y_mid[t]'ht = w[i + 1 + t]'hkt := by
      simp only [y_mid, List.getElem_take, List.getElem_drop]
    rw [hget]
    have hc_u : w[i + 1 + t]'hkt ∈ u := by
      have hm : w[i + 1 + t]'hkt ∈ w := List.getElem_mem hkt
      simpa only [w, List.mem_append, or_self] using hm
    have hc_Q : Q (w[i + 1 + t]'hkt) := by
      by_contra hnQ
      exact Nat.find_min hex (show i + 1 + t < j by omega) ⟨by omega, hkt, hnQ⟩
    exact (hQ_split _ hc_u _ hwj_u hc_Q hj_nQ).symm
  exact hlex p y_mid q (w[j]'hj_w) M hw_eq hlt_ji hadj_ji hy_indep

/-! ### Concrete non-vacuity witness -/

private example :
    let I : SimpleGraph (Fin 3) :=
      { Adj := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
        symm := ⟨by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        loopless := ⟨by rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩ }
    IsLexNormalForm I [0, 1, 2] ∧ ¬ IsLexNormalForm I [1, 0, 2] := by
  intro I
  refine ⟨?_, ?_⟩
  · intro p y q a b hw hab hadj _
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases p with _ | ⟨p₀, _ | ⟨p₁, p'⟩⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hw
        exact absurd hw.1 (by decide)
      · rcases y with _ | ⟨y₀, y'⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
          exact absurd hw.2.2.1 (by decide)
        · have hlen := congrArg List.length hw
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega
      · have hlen := congrArg List.length hw
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
    · exact absurd hab (by decide)
  · intro h
    exact h [] [] [2] 0 1 rfl (by decide) (Or.inl ⟨rfl, rfl⟩) (by simp)

end Cslib.Language.Trace
