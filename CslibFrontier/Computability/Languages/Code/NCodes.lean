/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Basic
import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem

/-!
# n-codes

A language `K` is an `n`-code if every subset of `K` with at most `n` elements is a code
[JurgensenKonstantinidis1997, §6, p. 549]. The `n`-codes form a hierarchy between the codes and
all languages. This module proves the facts about it stated in the chapter:

* a language is a code iff it is an `n`-code for every `n` (`isUniquelyDecodable_iff_forall`);
  the classes decrease with `n` (`IsNCode.mono`);
* the `1`-codes are the languages without the empty word (`isNCode_one_iff`);
* a two-element set `{u, v}` is a code iff `uv ≠ vu` (`isUniquelyDecodable_pair_iff`), so the
  `2`-codes are the anti-commutative languages (`isNCode_two_iff`);
* a language without the empty word is a `2`-code iff it contains at most one power of each
  primitive word (`isNCode_two_iff_primitive`);
* if `K` is a code and `w₁, …, wₙ` are `n ≥ 2` distinct words of `K`, then
  `K ∪ {w₁ ⋯ wₙ}` is an `n`-code but not an `(n + 1)`-code (`isNCode_insert_flatten`,
  `not_isNCode_insert_flatten`).

## Main definitions

* `Cslib.Language.IsNCode`: `n`-codes.
* `Cslib.Language.IsPrimitiveWord`: nonempty words that are not proper powers.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*} {K J : Set (List α)} {m n : ℕ}

/-- A language is an `n`-*code* if each of its subsets with at most `n` elements is a code. -/
def IsNCode (n : ℕ) (K : Set (List α)) : Prop :=
  ∀ F : Finset (List α), (F : Set (List α)) ⊆ K → F.card ≤ n →
    IsUniquelyDecodable (F : Set (List α))

theorem IsNCode.mono (h : IsNCode n K) (hmn : m ≤ n) : IsNCode m K :=
  fun F hF hcard => h F hF (hcard.trans hmn)

theorem IsNCode.anti (h : IsNCode n K) (hJK : J ⊆ K) : IsNCode n J :=
  fun F hF hcard => h F (hF.trans hJK) hcard

theorem IsUniquelyDecodable.isNCode (h : IsUniquelyDecodable K) (n : ℕ) : IsNCode n K :=
  fun _ hF _ => h.anti hF

/-- A language is a code iff it is an `n`-code for every `n`. -/
theorem isUniquelyDecodable_iff_forall : IsUniquelyDecodable K ↔ ∀ n, IsNCode n K := by
  refine ⟨fun h n => IsUniquelyDecodable.isNCode h n, fun h => ?_⟩
  rw [isUniquelyDecodable_iff_forall_finset]
  exact fun F hF => h F.card F hF le_rfl

/-- The `1`-codes are the languages that do not contain the empty word. -/
theorem isNCode_one_iff : IsNCode 1 K ↔ [] ∉ K := by
  classical
  constructor
  · intro h hε
    have := h {[]} (by simpa using hε) (by simp)
    exact this.epsilon_notMem (by simp)
  · intro hε F hF hcard
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simpa using IsUniquelyDecodable.empty
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard hne.card_pos)
    rw [Finset.coe_singleton] at hF ⊢
    exact IsUniquelyDecodable.singleton fun h => hε (h ▸ hF rfl)

/-- A set of two distinct nonempty words is a code iff the words do not commute. -/
theorem isUniquelyDecodable_pair_iff {u v : List α} (hu : u ≠ []) (huv : u ≠ v) :
    IsUniquelyDecodable ({u, v} : Set (List α)) ↔ u ++ v ≠ v ++ u := by
  constructor
  · intro h hcomm
    have := h [u, v] [v, u] (by simp) (by simp) (by simpa using hcomm)
    exact huv (List.cons.inj this).1
  · intro hcomm
    by_contra hnot
    exact hcomm ((Cslib.Combinatorics.Words.append_eq_append_comm_iff_exists_common_root u v).mpr
      (Cslib.Combinatorics.Words.exists_common_root_of_not_isUniquelyDecodable_pair hu huv hnot))

/-- The `2`-codes are the languages without the empty word whose distinct words do not
commute. -/
theorem isNCode_two_iff :
    IsNCode 2 K ↔ [] ∉ K ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → u ++ v ≠ v ++ u := by
  classical
  constructor
  · intro h
    have hε := isNCode_one_iff.mp (h.mono (by omega))
    refine ⟨hε, fun u hu v hv huv => ?_⟩
    have hpair := h {u, v} (by simp [Set.insert_subset_iff, hu, hv])
      (Finset.card_le_two)
    rw [Finset.coe_pair] at hpair
    exact (isUniquelyDecodable_pair_iff (fun h => hε (h ▸ hu)) huv).mp hpair
  · rintro ⟨hε, hcomm⟩ F hF hcard
    rcases Nat.lt_or_ge F.card 2 with hlt | hge
    · exact isNCode_one_iff.mpr hε F hF (by omega)
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (le_antisymm hcard hge)
    rw [Finset.coe_pair] at hF ⊢
    have hu : u ∈ K := hF (Set.mem_insert _ _)
    have hv : v ∈ K := hF (by simp)
    exact (isUniquelyDecodable_pair_iff (fun h => hε (h ▸ hu)) huv).mpr (hcomm u hu v hv huv)

section Insert

section Expand

variable [DecidableEq α]

/-- Replace each occurrence of `w` in a list of words by the list `ws`. -/
private def expand (w : List α) (ws : List (List α)) (L : List (List α)) : List (List α) :=
  L.flatMap fun x => if x = w then ws else [x]

private theorem expand_cons (w : List α) (ws : List (List α)) (x : List α)
    (L : List (List α)) :
    expand w ws (x :: L) = (if x = w then ws else [x]) ++ expand w ws L :=
  List.flatMap_cons

private theorem flatten_expand {w : List α} {ws : List (List α)} (hw : ws.flatten = w)
    (L : List (List α)) : (expand w ws L).flatten = L.flatten := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [expand_cons, List.flatten_append, ih, List.flatten_cons]
    split_ifs with h
    · rw [hw, h]
    · simp

/-- A word `ws[j]` outside `T` occurs in an expansion only at positions `≥ j`. -/
private theorem le_of_getElem_expand {w : List α} {ws : List (List α)} {T : Set (List α)}
    (hws : ws.Nodup) {j : ℕ} (hj : j < ws.length) (hjT : ws[j] ∉ T) :
    ∀ L : List (List α), (∀ x ∈ L, x ∈ insert w T) →
      ∀ i (hi : i < (expand w ws L).length), (expand w ws L)[i] = ws[j] → j ≤ i := by
  intro L
  induction L with
  | nil => intro _ i hi; simp [expand] at hi
  | cons x L ih =>
    intro hL i hi heq
    simp only [expand_cons] at hi heq
    by_cases hx : x = w
    · simp only [hx, ↓reduceIte] at hi heq
      by_cases hil : i < ws.length
      · rw [List.getElem_append_left hil] at heq
        exact (hws.getElem_inj_iff.mp heq).ge
      · rw [List.getElem_append_right (by omega)] at heq
        have := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) _ (by simp at hi; omega) heq
        omega
    · simp only [hx, ↓reduceIte] at hi heq
      by_cases hi0 : i = 0
      · subst hi0
        simp only [List.getElem_append_left (by simp : 0 < [x].length),
          List.getElem_singleton] at heq
        rcases hL x List.mem_cons_self with h | h
        · exact (hx h).elim
        · exact (hjT (heq ▸ h)).elim
      · rw [List.getElem_append_right (by simp; omega)] at heq
        have := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) _
          (by simp only [List.length_append, List.length_singleton] at hi ⊢; omega) heq
        simp only [List.length_singleton] at this
        omega

/-- The expansion of `w` can not start with a letter `y ∈ T` where `w` started. -/
private theorem ne_of_mem {w : List α} {ws : List (List α)} {T : Set (List α)}
    (hws : ws.Nodup) {j : ℕ} (hj : j < ws.length) (hjT : ws[j] ∉ T) {y : List α} (hy : y ∈ T)
    {L : List (List α)} (hL : ∀ x ∈ L, x ∈ insert w T) (A : List (List α)) :
    ws ++ A ≠ [y] ++ expand w ws L := by
  intro h
  rcases ws with _ | ⟨a, ws'⟩
  · simp at hj
  simp only [List.cons_append, List.cons.injEq, List.nil_append] at h
  obtain ⟨rfl, h⟩ := h
  rcases j with _ | j
  · exact hjT hy
  · have hj' : j < ws'.length := by simpa using hj
    have hidx : j < (expand w (a :: ws') L).length := by
      rw [← h]; simp; omega
    have := le_of_getElem_expand hws hj hjT L hL j hidx (by
      simp only [← h, List.getElem_append_left hj', List.getElem_cons_succ])
    omega

/-- Expansion is injective on lists over `insert w T` when some `ws[j]` is outside `T`. -/
private theorem expand_injective {w : List α} {ws : List (List α)} {T : Set (List α)}
    (hws : ws.Nodup) (hne : ws ≠ []) {j : ℕ} (hj : j < ws.length) (hjT : ws[j] ∉ T) :
    ∀ L₁ L₂ : List (List α), (∀ x ∈ L₁, x ∈ insert w T) → (∀ x ∈ L₂, x ∈ insert w T) →
      expand w ws L₁ = expand w ws L₂ → L₁ = L₂ := by
  have hhead : ∀ x, (if x = w then ws else [x]) ≠ [] := by
    intro x; split_ifs <;> simp [hne]
  intro L₁
  induction L₁ with
  | nil =>
    rintro (_ | ⟨y, L₂⟩) _ _ h
    · rfl
    · rw [expand_cons] at h
      exact (hhead y (List.append_eq_nil_iff.mp h.symm).1).elim
  | cons x L₁ ih =>
    rintro (_ | ⟨y, L₂⟩) h₁ h₂ h
    · rw [expand_cons] at h
      exact (hhead x (List.append_eq_nil_iff.mp h).1).elim
    have h₁' : ∀ z ∈ L₁, z ∈ insert w T := fun z hz => h₁ z (List.mem_cons_of_mem _ hz)
    have h₂' : ∀ z ∈ L₂, z ∈ insert w T := fun z hz => h₂ z (List.mem_cons_of_mem _ hz)
    rw [expand_cons, expand_cons] at h
    by_cases hxy : x = y
    · subst hxy
      rw [ih L₂ h₁' h₂' (List.append_cancel_left h)]
    · exfalso
      have hx := h₁ x List.mem_cons_self
      have hy := h₂ y List.mem_cons_self
      by_cases hxw : x = w
      · have hyw : y ≠ w := fun h => hxy (hxw.trans h.symm)
        simp only [hxw, hyw, ↓reduceIte] at h
        exact ne_of_mem hws hj hjT (hy.resolve_left hyw) h₂' _ h
      · by_cases hyw : y = w
        · simp only [hxw, hyw, ↓reduceIte] at h
          exact ne_of_mem hws hj hjT (hx.resolve_left hxw) h₁' _ h.symm
        · simp only [hxw, hyw, ↓reduceIte, List.singleton_append, List.cons.injEq] at h
          exact hxy h.1

end Expand

/-- If `K` is a code and `ws` lists `n ≥ 2` distinct words of `K`, then adding their product
`w₁ ⋯ wₙ` to `K` gives an `n`-code. -/
theorem isNCode_insert_flatten (hK : IsUniquelyDecodable K) {ws : List (List α)}
    (hws : ws.Nodup) (hsub : ∀ w ∈ ws, w ∈ K) (hn : 2 ≤ ws.length) :
    IsNCode ws.length (insert ws.flatten K) := by
  classical
  intro F hF hcard
  by_cases hwF : ws.flatten ∈ F
  · -- some word of `ws` is missing from `F.erase ws.flatten`
    have hmiss : ∃ j, ∃ hj : j < ws.length, ws[j] ∉ ((F.erase ws.flatten : Finset _) : Set _) := by
      by_contra! hall
      have hsubF : ws.toFinset ⊆ F.erase ws.flatten := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
        exact hall j hj
      have := Finset.card_le_card hsubF
      rw [List.toFinset_card_of_nodup hws, Finset.card_erase_of_mem hwF] at this
      omega
    obtain ⟨j, hj, hjT⟩ := hmiss
    have hFeq : (F : Set (List α)) = insert ws.flatten (F.erase ws.flatten : Set (List α)) := by
      rw [Finset.coe_erase, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (by simpa using hwF)]
    rw [hFeq]
    intro L₁ L₂ h₁ h₂ hflat
    have hTK : ((F.erase ws.flatten : Finset _) : Set (List α)) ⊆ K := by
      intro x hx
      rw [Finset.coe_erase] at hx
      rcases hF hx.1 with h | h
      · exact (hx.2 h).elim
      · exact h
    have hexp : ∀ L : List (List α), (∀ x ∈ L, x ∈ insert ws.flatten
        ((F.erase ws.flatten : Finset _) : Set (List α))) →
          ∀ x ∈ expand ws.flatten ws L, x ∈ K := by
      intro L hL x hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      split_ifs at hxy with h
      · exact hsub x hxy
      · rcases hL y hy with h' | h'
        · exact (h h').elim
        · exact hTK (List.mem_singleton.mp hxy ▸ h')
    refine expand_injective hws (List.ne_nil_of_length_pos (by omega)) hj hjT L₁ L₂ h₁ h₂ ?_
    refine hK _ _ (hexp L₁ h₁) (hexp L₂ h₂) ?_
    rw [flatten_expand rfl, flatten_expand rfl, hflat]
  · refine hK.anti fun x hx => ?_
    rcases hF hx with rfl | h
    · exact (hwF hx).elim
    · exact h

/-- If `ws` lists `n ≥ 2` distinct words of `K`, then `K ∪ {w₁ ⋯ wₙ}` is not an
`(n + 1)`-code. -/
theorem not_isNCode_insert_flatten {ws : List (List α)} (hsub : ∀ w ∈ ws, w ∈ K)
    (hn : 2 ≤ ws.length) : ¬ IsNCode (ws.length + 1) (insert ws.flatten K) := by
  classical
  intro h
  have hcode := h (insert ws.flatten ws.toFinset) (by
      intro x hx
      simp only [Finset.coe_insert, List.coe_toFinset, Set.mem_insert_iff, Set.mem_ofPred_eq] at hx
      rcases hx with rfl | hx
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hsub x hx))
    ((Finset.card_insert_le _ _).trans (by
      have := List.toFinset_card_le ws
      omega))
  have := hcode ws [ws.flatten] (fun x hx => by simp [hx]) (by simp) (by simp)
  have := congrArg List.length this
  simp at this
  omega

end Insert


section Primitive

/-- A word is *primitive* if it is nonempty and not a proper power of another word. -/
def IsPrimitiveWord (w : List α) : Prop :=
  w ≠ [] ∧ ∀ (z : List α) (n : ℕ), (List.replicate n z).flatten = w → n = 1

theorem length_flatten_replicate (z : List α) (n : ℕ) :
    (List.replicate n z).flatten.length = n * z.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul,
      Nat.add_comm]

theorem flatten_replicate_flatten_replicate (z : List α) (m n : ℕ) :
    (List.replicate n (List.replicate m z).flatten).flatten =
      (List.replicate (m * n) z).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm, List.replicate_add,
      List.flatten_append]

/-- Every nonempty word is a power of a primitive word. -/
theorem exists_isPrimitiveWord_pow {w : List α} (hw : w ≠ []) :
    ∃ z, IsPrimitiveWord z ∧ ∃ n, w = (List.replicate n z).flatten := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hprim : IsPrimitiveWord w
    · exact ⟨w, hprim, 1, by simp⟩
    simp only [IsPrimitiveWord, hw, ne_eq, not_false_eq_true, true_and, not_forall] at hprim
    obtain ⟨z, n, hzn, hn1⟩ := hprim
    have hz : z ≠ [] := by
      rintro rfl
      exact hw (by simpa using hzn.symm)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hw (by simpa using hzn.symm)
    have hlt : z.length < k := by
      rw [← hlen, ← hzn, length_flatten_replicate]
      have := List.length_pos_of_ne_nil hz
      calc z.length < 2 * z.length := by omega
        _ ≤ n * z.length := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨y, hy, m, rfl⟩ := ih _ hlt hz rfl
    exact ⟨y, hy, m * n, by rw [← hzn, flatten_replicate_flatten_replicate]⟩

/-- A language is a `2`-code iff it does not contain the empty word and, for every primitive
word `w`, contains at most one power of `w`. -/
theorem isNCode_two_iff_primitive :
    IsNCode 2 K ↔ [] ∉ K ∧ ∀ w, IsPrimitiveWord w → ∀ m n : ℕ,
      (List.replicate m w).flatten ∈ K → (List.replicate n w).flatten ∈ K → m = n := by
  rw [isNCode_two_iff]
  refine and_congr_right fun hε => ⟨fun h w hw m n hm hn => ?_, fun h u hu v hv huv hcomm => ?_⟩
  · by_contra hmn
    have hne : (List.replicate m w).flatten ≠ (List.replicate n w).flatten := by
      intro heq
      have := congrArg List.length heq
      simp only [length_flatten_replicate] at this
      exact hmn (Nat.eq_of_mul_eq_mul_right (List.length_pos_of_ne_nil hw.1) this)
    refine h _ hm _ hn hne ?_
    rw [← List.flatten_append, ← List.flatten_append, ← List.replicate_add, ← List.replicate_add,
      Nat.add_comm]
  · obtain ⟨t, i, j, rfl, rfl⟩ :=
      (Cslib.Combinatorics.Words.append_eq_append_comm_iff_exists_common_root u v).mp hcomm
    have ht : t ≠ [] := by
      rintro rfl
      exact hε (by simpa using hu)
    obtain ⟨z, hz, k, rfl⟩ := exists_isPrimitiveWord_pow ht
    simp only [flatten_replicate_flatten_replicate] at hu hv huv
    exact huv (by rw [h z hz _ _ hu hv])

end Primitive

end Cslib.Language
