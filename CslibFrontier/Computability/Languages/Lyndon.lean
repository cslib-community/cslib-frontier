/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.Language
public import Mathlib.Data.List.Rotate
public import CslibFrontier.Computability.Languages.StarFree
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Logics.SecondOrder.WordMSO.Schutzenberger
import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Set.Finite.List

/-!
# Lyndon's theorems on commuting words, conjugates, and primitive words

This module formalizes the results on commuting words in [Mateescu and Salomaa,
Section 2.2][MateescuSalomaa1997Intro], often called Lyndon's theorems:

* **Theorem 2.1**: if `xy = yz` with `x ≠ ε`, then `x = uv`, `y = (uv)ᵏu`, and `z = vu`.
* **Theorem 2.3**: a nonempty word `w` has `|w|` distinct conjugates iff it is primitive.

The commuting-words theorem (Theorem 2.2) appears in the combinatorics of words library.

From Section 2.3 it proves **Theorem 2.4** (for every unary language `L` there is a finite
`L_F ⊆ L` with `L* = L_F*`) and **Theorem 2.5**: the star of a nonempty word is star-free
exactly when the word is primitive.

Powers are written `(List.replicate k u).flatten`. The conjugates of `w` are its rotations
`w.rotate k` for `k < |w|`.

## Main definitions

* `Cslib.Language.IsPrimitive`: `w` is not a proper power `uᵏ` with `k ≥ 2`.
* `Cslib.Language.conjugates`: the finite set of rotations of `w`.

## Main results

* `Cslib.Language.exists_of_append_eq_append`: Theorem 2.1.
* `Cslib.Language.isPrimitive_iff_card_conjugates`: Theorem 2.3.
* `Cslib.Language.exists_finite_subset_kstar_eq_of_unary`: Theorem 2.4.
* `Cslib.Language.isStarFree_kstar_iff_isPrimitive`: Theorem 2.5.

## References

* [A. Mateescu and A. Salomaa, *Formal Languages: an Introduction and a Synopsis*, Handbook of
  Formal Languages, Vol. 1, Ch. 1][MateescuSalomaa1997Intro]
-/

public section

open scoped Computability

namespace Cslib.Language

variable {α : Type*}

/-- `k` copies of `u`. -/
private abbrev pw (k : ℕ) (u : List α) : List α := (List.replicate k u).flatten

private theorem pw_succ (k : ℕ) (u : List α) : pw (k + 1) u = u ++ pw k u := by
  simp [pw, List.replicate_succ]

private theorem pw_add (i j : ℕ) (u : List α) : pw (i + j) u = pw i u ++ pw j u := by
  simp only [pw, List.replicate_add, List.flatten_append]

private theorem length_pw (k : ℕ) (u : List α) : (pw k u).length = k * u.length := by
  induction k with
  | zero => simp [pw]
  | succ k ih => rw [pw_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- **Theorem 2.1** [MateescuSalomaa1997Intro]: if `xy = yz` and `x ≠ ε`, then there are words
`u`, `v` and `k ≥ 0` with `x = uv`, `y = (uv)ᵏu`, and `z = vu`. -/
theorem exists_of_append_eq_append {x y z : List α} (hx : x ≠ []) (h : x ++ y = y ++ z) :
    ∃ u v : List α, ∃ k : ℕ, x = u ++ v ∧ y = (List.replicate k (u ++ v)).flatten ++ u ∧
      z = v ++ u := by
  induction hn : y.length using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rcases List.append_eq_append_iff.mp h with ⟨a, hy, hy'⟩ | ⟨c, hxc, hz⟩
    · -- `y = x a = a z`, so `x a = a z` with `|a| < |y|`.
      have ha : x ++ a = a ++ z := hy.symm.trans hy'
      have hlt : a.length < n := by
        rw [← hn, hy, List.length_append]
        have := List.length_pos_iff.mpr hx
        omega
      obtain ⟨u, v, k, rfl, rfl, rfl⟩ := ih _ hlt ha rfl
      refine ⟨u, v, k + 1, rfl, ?_, rfl⟩
      rw [hy]
      simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    · exact ⟨y, c, 0, hxc, by simp, hz⟩

/-- A word is **primitive** if it is not a proper power `uᵏ` with `k ≥ 2`. -/
@[expose] def IsPrimitive (w : List α) : Prop :=
  ∀ (u : List α) (k : ℕ), w = (List.replicate k u).flatten → k ≤ 1

open Classical in
/-- The conjugates of `w`: its rotations `w.rotate k` for `k < |w|`. -/
@[expose] noncomputable def conjugates (w : List α) : Finset (List α) :=
  (Finset.range w.length).image w.rotate

/-- A word has at most as many distinct rotations as it has positions. -/
theorem card_conjugates_le (w : List α) : (conjugates w).card ≤ w.length := by
  classical
  unfold conjugates
  convert Finset.card_image_le
  simp

private theorem rotate_sub_eq_self {w : List α} {i j : ℕ} (hij : i < j) (hj : j < w.length)
    (h : w.rotate i = w.rotate j) : w.rotate (j - i) = w := by
  have h' := congrArg (fun l => l.rotate (w.length - i)) h
  simp only [List.rotate_rotate] at h'
  rw [show i + (w.length - i) = w.length by omega, List.rotate_length,
    show j + (w.length - i) = (j - i) + w.length by omega, ← List.rotate_rotate] at h'
  have e := List.rotate_length (w.rotate (j - i))
  rw [List.length_rotate] at e
  rw [e] at h'
  exact h'.symm

/-- A primitive word is not fixed by a nontrivial rotation. -/
private theorem rotate_ne_self_of_isPrimitive {w : List α} (hprim : IsPrimitive w) {d : ℕ}
    (hd0 : 0 < d) (hdn : d < w.length) : w.rotate d ≠ w := by
  intro hd
  rw [List.rotate_eq_drop_append_take hdn.le] at hd
  have hcomm : w.take d ++ w.drop d = w.drop d ++ w.take d := by
    rw [List.take_append_drop]; exact hd.symm
  obtain ⟨t, a, b, ha, hb⟩ :=
    (Cslib.Combinatorics.Words.append_eq_append_comm_iff_exists_common_root _ _).mp hcomm
  have hta : w.take d ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
  have htb : w.drop d ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  have ha1 : 1 ≤ a := by
    rcases a with _ | a
    · rw [List.replicate_zero, List.flatten_nil] at ha; exact absurd ha hta
    · omega
  have hb1 : 1 ≤ b := by
    rcases b with _ | b
    · rw [List.replicate_zero, List.flatten_nil] at hb; exact absurd hb htb
    · omega
  have := hprim t (a + b) (by
    rw [← List.take_append_drop d w, ha, hb]
    exact (pw_add a b t).symm)
  omega

/-- **Theorem 2.3** [MateescuSalomaa1997Intro]: a nonempty word `w` has exactly `|w|`
different conjugates iff `w` is primitive. -/
theorem isPrimitive_iff_card_conjugates {w : List α} (hw : w ≠ []) :
    IsPrimitive w ↔ (conjugates w).card = w.length := by
  classical
  have hn := List.length_pos_iff.mpr hw
  constructor
  · intro hprim
    unfold conjugates
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    -- Reduce to `w.rotate d = w` with `0 < d < |w|`.
    obtain ⟨d, hd0, hdn, hd⟩ : ∃ d, 0 < d ∧ d < w.length ∧ w.rotate d = w := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨j - i, by omega, by omega, rotate_sub_eq_self hlt hj hij⟩
      · exact ⟨i - j, by omega, by omega, rotate_sub_eq_self hlt hi hij.symm⟩
    exact rotate_ne_self_of_isPrimitive hprim hd0 hdn hd
  · intro hcard u k hwk
    by_contra hk
    push Not at hk
    have hu : u ≠ [] := by
      rintro rfl
      exact hw (hwk.trans (by simp))
    have hlen : w.length = k * u.length := by rw [hwk]; exact length_pw k u
    have hupos := List.length_pos_iff.mpr hu
    have hm : u.length < w.length := by
      rw [hlen]
      nlinarith
    -- Rotating by `|u|` fixes `w`.
    have hrot : w.rotate u.length = w := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hwk]
      change (pw (k' + 1) u).rotate u.length = pw (k' + 1) u
      rw [pw_succ, List.rotate_append_length_eq, ← pw_succ]
      simp only [pw, List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    have hsub : conjugates w ⊆ ((Finset.range w.length).erase u.length).image w.rotate := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      by_cases hiu : i = u.length
      · refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_range]; omega
        · rw [hiu, hrot, List.rotate_zero]
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hiu, hi⟩, rfl⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range] at this
    omega

/-! ### Powers of an imprimitive word are not star-free -/

private theorem pw_mul (r i : ℕ) (u : List α) : pw (r * i) u = pw r (pw i u) := by
  induction r with
  | zero => simp [pw]
  | succ r ih => rw [Nat.succ_mul, pw_add, ih]; simp [pw, List.replicate_succ']

private theorem pw_mem_kstar_iff {u : List α} (hu : u ≠ []) {i m : ℕ} :
    pw m u ∈ ({pw i u} : _root_.Language α)∗ ↔ ∃ r, m = r * i := by
  rw [mem_kstar_singleton_iff]
  have hupos := List.length_pos_iff.mpr hu
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have := congrArg List.length hr
    have hflat : ((List.replicate r (pw i u)).flatten).length = r * (i * u.length) := by
      rw [← length_pw i u]; exact length_pw r (pw i u)
    rw [length_pw, hflat, ← Nat.mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_right hupos this
  · rintro ⟨r, rfl⟩
    exact ⟨r, pw_mul r i u⟩

/-- **Theorem 2.5, "only if" half** [MateescuSalomaa1997Intro]: if `w = uⁱ` with `u ≠ ε` and
`i ≥ 2`, then `w*` is not star-free (it is not noncounting, Lemma 2.2). -/
theorem not_isStarFree_kstar_of_pow {u : List α} (hu : u ≠ []) {i : ℕ} (hi : 2 ≤ i) :
    ¬ IsStarFree ({(List.replicate i u).flatten} : _root_.Language α)∗ := by
  intro hsf
  obtain ⟨n, hn⟩ := hsf.exists_isAperiodicOfIndex
  -- Choose `j` with `i ∣ j + n`; then `u^(j+n) ∈ w*` but `u^(j+n+1) ∉ w*`.
  set j := i - n % i with hj
  have hdiv : ∃ r, j + n = r * i := by
    refine ⟨n / i + 1, ?_⟩
    have := Nat.mod_lt n (by omega : 0 < i)
    have := Nat.div_add_mod n i
    rw [hj, Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / i) i]
    generalize i * (n / i) = t at *
    omega
  have key := hn (pw j u) u []
  simp only [List.append_nil] at key
  rw [← pw_add, ← pw_add] at key
  change pw (j + n) u ∈ _ ↔ pw (j + (n + 1)) u ∈ _ at key
  rw [pw_mem_kstar_iff hu, pw_mem_kstar_iff hu] at key
  obtain ⟨r, hr⟩ := key.mp hdiv
  obtain ⟨r', hr'⟩ := hdiv
  have : r * i = r' * i + 1 := by omega
  have h1 : i ∣ 1 := by
    refine (Nat.dvd_add_right (Dvd.intro_left r' rfl)).mp ?_
    rw [← this]
    exact Dvd.intro_left r rfl
  have := Nat.le_of_dvd one_pos h1
  omega

/-- **Theorem 2.5, "only if" half**, stated with `IsPrimitive`: for `w ≠ ε`, if `w*` is
star-free then `w` is primitive. -/
theorem isPrimitive_of_isStarFree_kstar {w : List α} (hw : w ≠ [])
    (h : IsStarFree ({w} : _root_.Language α)∗) : IsPrimitive w := by
  intro u k hwk
  by_contra hk
  push Not at hk
  have hu : u ≠ [] := by
    rintro rfl
    exact hw (hwk.trans (by simp))
  exact not_isStarFree_kstar_of_pow hu hk (hwk ▸ h)

/-! ### Stars of unary languages are finitely generated (Theorem 2.4) -/

/-- Every additive submonoid of `ℕ` generated by `S` is generated by a finite subset of `S`. -/
private theorem exists_finset_subset_closure_eq (S : Set ℕ) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧
      AddSubmonoid.closure (T : Set ℕ) = AddSubmonoid.closure S := by
  classical
  by_cases hS : ∃ p ∈ S, 0 < p
  swap
  · push Not at hS
    refine ⟨∅, by simp, ?_⟩
    rw [Finset.coe_empty, AddSubmonoid.closure_empty, eq_comm, eq_bot_iff,
      AddSubmonoid.closure_le]
    intro x hx
    simp [Nat.le_zero.mp (hS x hx)]
  obtain ⟨p, hpS, hp⟩ := hS
  have hsub : ∀ m ∈ AddSubmonoid.closure S, ∃ t : Finset ℕ, (t : Set ℕ) ⊆ S ∧
      m ∈ AddSubmonoid.closure (t : Set ℕ) := by
    intro m hm
    obtain ⟨f, t, hts, -, rfl⟩ := AddSubmonoid.mem_closure_iff_exists_finset_subset.mp hm
    exact ⟨t, hts, AddSubmonoid.sum_mem _ fun a ha =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ha) _⟩
  have hres : ∀ r : ℕ, ∃ t : Finset ℕ, (t : Set ℕ) ⊆ S ∧
      ((∃ m ∈ AddSubmonoid.closure S, m % p = r) →
        ∃ m ∈ AddSubmonoid.closure (t : Set ℕ), m % p = r ∧
          ∀ m' ∈ AddSubmonoid.closure S, m' % p = r → m ≤ m') := by
    intro r
    by_cases hr : ∃ m, m ∈ AddSubmonoid.closure S ∧ m % p = r
    · obtain ⟨hmM, hmr⟩ := Nat.find_spec hr
      obtain ⟨t, hts, hmt⟩ := hsub _ hmM
      exact ⟨t, hts, fun _ => ⟨_, hmt, hmr, fun m' hm' hm'r => Nat.find_min' hr ⟨hm', hm'r⟩⟩⟩
    · exact ⟨∅, by simp, fun ⟨m, hm, hmr⟩ => absurd ⟨m, hm, hmr⟩ hr⟩
  choose t ht hgood using hres
  have hTS : ((insert p ((Finset.range p).biUnion t) : Finset ℕ) : Set ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_biUnion, Finset.coe_range, Set.mem_insert_iff,
      Set.mem_iUnion, Set.mem_Iio, Finset.mem_coe] at hx
    rcases hx with rfl | ⟨r, -, hx⟩
    exacts [hpS, ht r hx]
  refine ⟨_, hTS, le_antisymm (AddSubmonoid.closure_mono hTS) ?_⟩
  rw [AddSubmonoid.closure_le]
  intro s hs
  have hsM : s ∈ AddSubmonoid.closure S := AddSubmonoid.subset_closure hs
  obtain ⟨m, hmt, hmr, hmin⟩ := hgood (s % p) ⟨s, hsM, rfl⟩
  have hms : m ≤ s := hmin s hsM rfl
  obtain ⟨k, hk⟩ : p ∣ s - m :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmr.symm)
  have hs_eq : s = m + k • p := by rw [smul_eq_mul, Nat.mul_comm, ← hk]; omega
  rw [hs_eq]
  refine AddSubmonoid.add_mem _ ?_ (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ?_) _)
  · refine AddSubmonoid.closure_mono (fun x hx => ?_) hmt
    simp only [Finset.coe_insert, Finset.coe_biUnion, Finset.coe_range, Set.mem_insert_iff,
      Set.mem_iUnion, Set.mem_Iio, Finset.mem_coe]
    exact Or.inr ⟨s % p, Nat.mod_lt _ hp, hx⟩
  · simp

/-- Membership in the star of a unary language: `aⁿ ∈ K*` iff `n` is a sum of exponents of
words of `K`. -/
theorem mem_kstar_iff_of_unary {a : α} {K : _root_.Language α}
    (hK : ∀ w ∈ K, ∃ n, w = List.replicate n a) {w : List α} :
    w ∈ K∗ ↔ ∃ n ∈ AddSubmonoid.closure {m | List.replicate m a ∈ K},
      w = List.replicate n a := by
  rw [_root_.Language.mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => exact ⟨0, AddSubmonoid.zero_mem _, rfl⟩
    | cons y S ih =>
      obtain ⟨m, rfl⟩ := hK y (hS y (by simp))
      obtain ⟨n, hn, hSn⟩ := ih fun z hz => hS z (by simp [hz])
      refine ⟨m + n, AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ?_) hn, ?_⟩
      · exact hS _ (by simp)
      · rw [List.flatten_cons, hSn, List.replicate_add]
  · rintro ⟨n, hn, rfl⟩
    induction hn using AddSubmonoid.closure_induction with
    | mem m hm => exact ⟨[List.replicate m a], by simp, by simpa using hm⟩
    | zero => exact ⟨[], by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨S₁, h₁, hS₁⟩ := hx
      obtain ⟨S₂, h₂, hS₂⟩ := hy
      refine ⟨S₁ ++ S₂, ?_, fun z hz => ?_⟩
      · rw [List.flatten_append, ← h₁, ← h₂, List.replicate_add]
      · rcases List.mem_append.mp hz with hz | hz
        exacts [hS₁ z hz, hS₂ z hz]

/-- **Theorem 2.4** [MateescuSalomaa1997Intro]: for every language `L` over a one-letter
alphabet `{a}`, there is a finite `L_F ⊆ L` with `L* = L_F*`. -/
theorem exists_finite_subset_kstar_eq_of_unary {a : α} {L : _root_.Language α}
    (hL : ∀ w ∈ L, ∃ n, w = List.replicate n a) :
    ∃ F : _root_.Language α, F ≤ L ∧ (F : Set (List α)).Finite ∧ F∗ = L∗ := by
  classical
  obtain ⟨T, hTS, hcl⟩ := exists_finset_subset_closure_eq {m | List.replicate m a ∈ L}
  let F : _root_.Language α := {w | ∃ n ∈ T, w = List.replicate n a}
  have hFexp : {m | List.replicate m a ∈ F} = (T : Set ℕ) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, F]
    constructor
    · rintro ⟨n, hn, h⟩
      have := congrArg List.length h
      simp only [List.length_replicate] at this
      exact this ▸ hn
    · exact fun hm => ⟨m, hm, rfl⟩
  have hFu : ∀ w ∈ F, ∃ n, w = List.replicate n a := fun w ⟨n, _, h⟩ => ⟨n, h⟩
  refine ⟨F, fun w ⟨n, hn, h⟩ => h ▸ hTS hn, ?_, ?_⟩
  · exact (T.finite_toSet.image fun n => List.replicate n a).subset
      fun w ⟨n, hn, h⟩ => ⟨n, hn, h.symm⟩
  · ext w
    rw [mem_kstar_iff_of_unary hFu, mem_kstar_iff_of_unary hL, hFexp, hcl]

/-! ### Stars of primitive words are star-free (Theorem 2.5, "if" half) -/

private theorem hasPeriod_pw (k : ℕ) (w : List α) : (pw k w).HasPeriod w.length := by
  cases k with
  | zero => exact List.hasPeriod_empty _
  | succ k =>
    unfold List.HasPeriod
    rw [pw_succ, List.take_left' rfl, List.prefix_append_right_inj, ← pw_succ]
    exact ⟨w, by rw [pw_add k 1]; simp [pw]⟩

/-- Two words with period `|w|`, the same length, and the common prefix `w ≠ ε` are equal. -/
private theorem eq_of_hasPeriod {w u v : List α} (hw : w ≠ []) (hu : u.HasPeriod w.length)
    (hv : v.HasPeriod w.length) (hwu : w <+: u) (hwv : w <+: v)
    (hlen : u.length = v.length) : u = v := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < u.length
  · rw [← hu.getElem?_mod _ _ _ hi, ← hv.getElem?_mod _ _ _ (hlen ▸ hi)]
    have hm : i % w.length < w.length := Nat.mod_lt _ (List.length_pos_iff.mpr hw)
    obtain ⟨t, rfl⟩ := hwu
    obtain ⟨t', rfl⟩ := hwv
    rw [List.getElem?_append_left hm, List.getElem?_append_left hm]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The words of length `n + 1` whose first and last letters differ. -/
private def badWindows (n : ℕ) : _root_.Language α := {y | y.length = n + 1 ∧ y[0]? ≠ y[n]?}

/-- A word has period `n` iff it has no factor of length `n + 1` with different first and last
letters. -/
private theorem hasPeriod_iff_notMem_bad {n : ℕ} {x : List α} :
    x.HasPeriod n ↔ x ∉ (⊤ * badWindows n * ⊤ : _root_.Language α) := by
  rw [List.hasPeriod_iff_getElem?]
  constructor
  · intro h hx
    obtain ⟨st, hst, t, -, rfl⟩ := _root_.Language.mem_mul.mp hx
    obtain ⟨s, -, y, ⟨hy, hne⟩, rfl⟩ := _root_.Language.mem_mul.mp hst
    apply hne
    have := h s.length (by simp only [List.length_append, hy]; omega)
    have e : ∀ j < y.length, (s ++ y ++ t)[s.length + j]? = y[j]? := fun j hj => by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hj]
    calc y[0]? = (s ++ y ++ t)[s.length + 0]? := (e 0 (by omega)).symm
      _ = (s ++ y ++ t)[s.length + n]? := this
      _ = y[n]? := e n (by omega)
  · intro h i hi
    by_contra hne
    apply h
    refine _root_.Language.mem_mul.mpr ⟨x.take i ++ (x.drop i).take (n + 1),
      _root_.Language.mem_mul.mpr ⟨x.take i, trivial, _, ⟨?_, ?_⟩, rfl⟩,
      (x.drop i).drop (n + 1), trivial, ?_⟩
    · simp only [List.length_take, List.length_drop]
      omega
    · simpa [List.getElem?_take, List.getElem?_drop] using hne
    · simp [List.append_assoc]

/-- **Theorem 2.5, "if" half** [MateescuSalomaa1997Intro]: over a finite alphabet, if `w ≠ ε`
is primitive then `w*` is star-free. We use the Handbook's expression
`w* = {ε} ∪ (wΣ* ∩ Σ*w ∩ SUBWOK)`, with the "subwords OK" condition replaced by "every factor of
length `|w| + 1` begins and ends with the same letter" (the word has period `|w|`). -/
theorem isStarFree_kstar_of_isPrimitive [Finite α] {w : List α} (hw : w ≠ [])
    (hp : IsPrimitive w) : IsStarFree ({w} : _root_.Language α)∗ := by
  have hn0 : 0 < w.length := List.length_pos_iff.mpr hw
  have hbad : IsStarFree (badWindows w.length : _root_.Language α) :=
    IsStarFree.of_finite ((List.finite_length_eq α (w.length + 1)).subset fun _ hy => hy.1)
  have key : ({w} : _root_.Language α)∗ = 1 + ({w} * ⊤ ⊓ ⊤ * {w} ⊓
      (⊤ * badWindows w.length * ⊤)ᶜ) := by
    ext x
    rw [mem_kstar_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      rcases k with _ | k
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨_root_.Language.mem_mul.mpr ⟨w, rfl, pw k w, trivial, (pw_succ k w).symm⟩,
          _root_.Language.mem_mul.mpr ⟨pw k w, trivial, w, rfl, ?_⟩⟩,
          hasPeriod_iff_notMem_bad.mp (hasPeriod_pw (k + 1) w)⟩
        change pw k w ++ w = pw (k + 1) w
        rw [pw_add k 1]
        simp [pw]
    · rintro (hx | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨0, hx⟩
      · obtain ⟨a, ha, x₁, -, hx1⟩ := _root_.Language.mem_mul.mp h1
        rw [show a = w from ha] at hx1
        subst hx1
        obtain ⟨x₀, -, b, hb, hx⟩ := _root_.Language.mem_mul.mp h2
        rw [show b = w from hb] at hx
        have hper := hasPeriod_iff_notMem_bad.mpr h3
        have hlen : x₀.length = x₁.length := by
          have := congrArg List.length hx
          simp only [List.length_append] at this
          omega
        -- The rotation of `w` by `|x₁| mod |w|` is `w` itself.
        have hrot : w.rotate (x₁.length % w.length) = w := by
          apply List.ext_getElem?
          intro j
          by_cases hj : j < w.length
          · rw [List.getElem?_rotate hj, Nat.add_comm j, Nat.mod_add_mod]
            have e1 : (w ++ x₁)[x₀.length + j]? = w[j]? := by
              rw [← hx, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            rw [← hper.getElem?_mod _ _ _ (by simp only [List.length_append]; omega), hlen,
              List.getElem?_append_left (Nat.mod_lt _ hn0)] at e1
            exact e1
          · rw [List.getElem?_eq_none (by rw [List.length_rotate]; omega),
              List.getElem?_eq_none (by omega)]
        have hr : x₁.length % w.length = 0 := by
          by_contra hr
          exact rotate_ne_self_of_isPrimitive hp (Nat.pos_of_ne_zero hr)
            (Nat.mod_lt _ hn0) hrot
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hr
        refine ⟨q + 1, eq_of_hasPeriod hw hper (hasPeriod_pw (q + 1) w) (List.prefix_append _ _)
          ⟨pw q w, (pw_succ q w).symm⟩ ?_⟩
        rw [length_pw, List.length_append, hq]
        ring
  rw [key]
  exact IsStarFree.one.add ((((IsStarFree.singleton w).mul IsStarFree.top).inf
    (IsStarFree.top.mul (IsStarFree.singleton w))).inf ((IsStarFree.top.mul hbad).mul
      IsStarFree.top).compl)

/-- **Theorem 2.5** [MateescuSalomaa1997Intro]: over a finite alphabet, for `w ≠ ε`, the
language `w*` is star-free iff `w` is primitive. -/
theorem isStarFree_kstar_iff_isPrimitive [Finite α] {w : List α} (hw : w ≠ []) :
    IsStarFree ({w} : _root_.Language α)∗ ↔ IsPrimitive w :=
  ⟨isPrimitive_of_isStarFree_kstar hw, isStarFree_kstar_of_isPrimitive hw⟩

end Cslib.Language
