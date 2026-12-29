/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.AnySchemaPlacement
public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaDeletionPChannel
public import CslibFrontier.Computability.Languages.Code.HomophonicChannelsAnySchema

/-!
# Regrouping factorizations of word schemata of all index sets

Condition `𝒫₁` for the channel `γ_{g,f}` of Jürgensen and Konstantinidis
[JurgensenKonstantinidis1997, §5] regroups the encoding of a source message along a factorization
of the input. This file gives the bookkeeping on word schemata of all index sets, in terms of the
placements of module AnySchemaPlacement. It contains no result of the source; the proofs are
ours.

* `AnySchema.groupWord v p n`: the concatenation of the words `v p, …, v (p + n - 1)`.
* `AnySchema.IsPlacement.coarsen`, `AnySchema.IsPlacement.exists_coarsen` and
  `AnySchema.IsPlacement.refine`: a placement of words indexed by the positions of a word schema
  `ρ` turns into a placement of the concatenations along a factorization of `ρ`, and back.

## Main results

* `AnySchema.flatten_withFactors_flatMap`: concatenation is associative on word schemata of all
  index sets: `[⟨h(χ(k))⟩_k] ∼ [⟨h(a)⟩_{a ∈ [χ]}]` for every factorization `χ`.
* `IsZetaCode.equiv_of_flatten_equiv`: over a ζ-code, two factorizations of word
  schemata of any index sets with equivalent concatenations are equivalent.
* `AnySchema.isEncoding_iff_withFactors` and `AnySchema.isEncoding_iff_exists_isPlacement`: for a
  non-erasing relation `f`, the `f`-encodings of a word schema `x` of any index set are the
  concatenations of the factorizations `w` with the index set of `x` and `w(i) ∈ f(x(i))`, that
  is, the word schemata in which these words are placed.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §5.
-/

@[expose] public section

namespace Cslib.Language.AnySchema

open Cslib.ωSequence

variable {α β : Type*}

/-! ### Concatenating consecutive words -/

/-- The concatenation of the words `v p, …, v (p + n - 1)`. -/
def groupWord (v : ℤ → List β) (p : ℤ) (n : ℕ) : List β :=
  ((List.range n).map fun j : ℕ => v (p + j)).flatten

@[simp]
theorem groupWord_zero (v : ℤ → List β) (p : ℤ) : groupWord v p 0 = [] := rfl

theorem groupWord_succ (v : ℤ → List β) (p : ℤ) (n : ℕ) :
    groupWord v p (n + 1) = groupWord v p n ++ v (p + n) := by
  simp [groupWord, List.range_succ]

theorem length_groupWord_le (v : ℤ → List β) (p : ℤ) {n m : ℕ} (h : n ≤ m) :
    (groupWord v p n).length ≤ (groupWord v p m).length := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · rw [groupWord_succ, List.length_append]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · rw [show n = m + 1 by omega]

theorem groupWord_eq_flatMap {v : ℤ → List β} {p : ℤ} {L : List α} {h : α → List β}
    (hv : ∀ (j : ℕ) (hj : j < L.length), v (p + j) = h L[j]) :
    groupWord v p L.length = L.flatMap h := by
  rw [groupWord, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact hv j (by simpa using h₁)

namespace IsPlacement

variable {v : ℤ → List β} {J : Set ℤ} {d : ℤ → ℤ} {F : ℤ → Option β}

/-- Iterating `succ`: the word `v (p + n)` starts after the words `v p, …, v (p + n - 1)`. -/
theorem cut_add (h : IsPlacement v J d F) {p : ℤ} {n : ℕ} (hp : ∀ j ≤ n, p + j ∈ J) :
    d (p + n) = d p + (groupWord v p n).length := by
  induction n with
  | zero => simp [groupWord]
  | succ n ih =>
    have h₁ := h.succ (p + n) (hp n (by omega)) (by
      have := hp (n + 1) le_rfl
      rwa [Nat.cast_succ, ← add_assoc] at this)
    rw [groupWord_succ, List.length_append, Nat.cast_succ, ← add_assoc, h₁,
      ih fun j hj => hp j (by omega)]
    push_cast
    ring

theorem get_groupWord (h : IsPlacement v J d F) {p : ℤ} {n : ℕ} (hp : ∀ j < n, p + j ∈ J) :
    ∀ (t : ℕ) (ht : t < (groupWord v p n).length),
      F (d p + t) = some (groupWord v p n)[t] := by
  induction n with
  | zero => intro t ht; simp [groupWord] at ht
  | succ n ih =>
    intro t ht
    have hA := ih fun j hj => hp j (by omega)
    simp only [groupWord_succ] at ht ⊢
    rcases Nat.lt_or_ge t (groupWord v p n).length with h' | h'
    · rw [List.getElem_append_left h']
      exact hA t h'
    · rw [List.getElem_append_right h']
      rw [List.length_append] at ht
      have hc := h.cut_add (p := p) (n := n) fun j hj => hp j (by omega)
      have := h.get (p + n) (hp n (by omega)) (t - (groupWord v p n).length) (by omega)
      rw [hc] at this
      rw [← this]
      congr 1
      omega

variable {χ : ℤ → List α} {I : Set ℤ} {σ : ℤ → ℤ} {R : ℤ → Option α}

/-- A placement of words indexed by the positions of `R` gives a placement of their
concatenations along the nonempty factors `χ` placed in `R`, with the cuts of the first words. -/
theorem coarsen (hχ : IsPlacement χ I σ R) (hne : ∀ k ∈ I, χ k ≠ [])
    (h : IsPlacement v {p | (R p).isSome} d F) :
    IsPlacement (fun k => groupWord v (σ k) (χ k).length) I (fun k => d (σ k)) F := by
  have hmem : ∀ k ∈ I, ∀ j < (χ k).length, σ k + j ∈ {p | (R p).isSome} := fun k hk j hj => by
    simp [hχ.get k hk j hj]
  refine ⟨hχ.ordConnected, fun k hk hk' => ?_, fun k hk t ht => ?_, fun q hq => ?_⟩
  · rw [hχ.succ k hk hk']
    refine h.cut_add fun j hj => ?_
    rcases Nat.lt_or_ge j (χ k).length with hj' | hj'
    · exact hmem k hk j hj'
    · rw [show σ k + j = σ (k + 1) + ((0 : ℕ) : ℤ) by rw [hχ.succ k hk hk']; push_cast; omega]
      exact hmem (k + 1) hk' 0 (List.length_pos_iff.mpr (hne _ hk'))
  · exact h.get_groupWord (fun j hj => hmem k hk j hj) t ht
  · obtain ⟨p, hp, h₁, h₂⟩ := h.exists_of_isSome q hq
    obtain ⟨k, hk, h₃, h₄⟩ := hχ.exists_of_isSome p hp
    refine ⟨k, hk, ?_, ?_⟩
    · have := h.cut_add (p := σ k) (n := (p - σ k).toNat) fun j hj => hmem k hk j (by omega)
      rw [show σ k + ((p - σ k).toNat : ℤ) = p by omega] at this
      omega
    · have hc := h.cut_add (p := σ k) (n := (p - σ k).toNat) fun j hj => hmem k hk j (by omega)
      rw [show σ k + ((p - σ k).toNat : ℤ) = p by omega] at hc
      have hl := length_groupWord_le v (σ k) (show (p - σ k).toNat + 1 ≤ (χ k).length by omega)
      rw [groupWord_succ, List.length_append,
        show σ k + ((p - σ k).toNat : ℤ) = p by omega] at hl
      omega

/-- A placement of words indexed by the positions of `R` gives a placement of their
concatenations along the factors `χ` placed in `R`, also when some factors are empty. -/
theorem exists_coarsen (hχ : IsPlacement χ I σ R) (h : IsPlacement v {p | (R p).isSome} d F) :
    ∃ c, IsPlacement (fun k => groupWord v (σ k) (χ k).length) I c F := by
  classical
  have hmem : ∀ k ∈ I, ∀ j < (χ k).length, σ k + j ∈ {p | (R p).isSome} := fun k hk j hj => by
    simp [hχ.get k hk j hj]
  have hmax : ∀ {m m' : ℤ}, m ∈ {p | (R p).isSome} → m + 1 ∉ {p | (R p).isSome} →
      m' ∈ {p | (R p).isSome} → m' ≤ m := fun hm hm1 hm' => by
    by_contra hlt
    exact hm1 (h.ordConnected.out hm hm' ⟨by omega, by omega⟩)
  let top : ℤ := if hm : ∃ m ∈ {p | (R p).isSome}, m + 1 ∉ {p | (R p).isSome}
    then d hm.choose + (v hm.choose).length else 0
  have h0 : ∀ k ∈ I, χ k ≠ [] → σ k ∈ {p | (R p).isSome} := fun k hk hne => by
    simpa using hmem k hk 0 (List.length_pos_iff.mpr hne)
  refine ⟨fun k => if σ k ∈ {p | (R p).isSome} then d (σ k) else top, hχ.ordConnected,
    fun k hk hk' => ?_, fun k hk t ht => ?_, fun q hq => ?_⟩
  · have hs := hχ.succ k hk hk'
    by_cases hc : χ k = []
    · simp only [hc, List.length_nil, Nat.cast_zero, add_zero] at hs
      simp [hs, hc]
    have hl : 0 < (χ k).length := List.length_pos_iff.mpr hc
    simp only [h0 k hk hc, ↓reduceIte]
    split_ifs with h1
    · rw [hs]
      refine h.cut_add fun j hj => ?_
      rcases Nat.lt_or_ge j (χ k).length with hj' | hj'
      · exact hmem k hk j hj'
      · rwa [show σ k + j = σ (k + 1) by omega]
    have hlast := hmem k hk ((χ k).length - 1) (by omega)
    have hlast' : σ k + (((χ k).length - 1 : ℕ) : ℤ) + 1 ∉ {p | (R p).isSome} := by
      rwa [show σ k + (((χ k).length - 1 : ℕ) : ℤ) + 1 = σ (k + 1) by omega]
    simp only [top]
    split_ifs with hm
    · obtain ⟨hm₁, hm₂⟩ := hm.choose_spec
      have he := le_antisymm (hmax hm₁ hm₂ hlast) (hmax hlast hlast' hm₁)
      have hc' := h.cut_add (p := σ k) (n := (χ k).length - 1) fun j hj => hmem k hk j (by omega)
      have hg : (groupWord v (σ k) (χ k).length).length =
          (groupWord v (σ k) ((χ k).length - 1)).length +
            (v (σ k + (((χ k).length - 1 : ℕ) : ℤ))).length := by
        rw [← List.length_append, ← groupWord_succ, Nat.sub_add_cancel hl]
      rw [← he, hg, hc']
      push_cast
      ring
    · exact absurd ⟨_, hlast, hlast'⟩ hm
  · have hc : χ k ≠ [] := fun hc => by simp [hc] at ht
    simp only [h0 k hk hc, ↓reduceIte]
    exact h.get_groupWord (fun j hj => hmem k hk j hj) t ht
  · obtain ⟨p, hp, h₁, h₂⟩ := h.exists_of_isSome q hq
    obtain ⟨k, hk, h₃, h₄⟩ := hχ.exists_of_isSome p hp
    have hc : χ k ≠ [] := fun hc => by simp [hc] at h₄; omega
    refine ⟨k, hk, ?_⟩
    simp only [h0 k hk hc, ↓reduceIte]
    have hc' := h.cut_add (p := σ k) (n := (p - σ k).toNat) fun j hj => hmem k hk j (by omega)
    rw [show σ k + ((p - σ k).toNat : ℤ) = p by omega] at hc'
    have hl := length_groupWord_le v (σ k) (show (p - σ k).toNat + 1 ≤ (χ k).length by omega)
    rw [groupWord_succ, List.length_append,
      show σ k + ((p - σ k).toNat : ℤ) = p by omega] at hl
    constructor <;> omega

end IsPlacement

/-! ### Placements in concatenations -/

/-- The concatenation of a factorization is, at time `0`, a placement of its factors. -/
theorem exists_isPlacement_flatten_zero [Inhabited α] (φ : AnySchema (List α)) :
    ∃ c, IsPlacement φ.get {k | φ.InDom 0 k} c (φ.flatten.toInst 0) := by
  obtain ⟨c, t, h⟩ := exists_isPlacement_flatten φ
  refine ⟨fun k => c k - t, ?_⟩
  have := h.shift t
  rwa [show (fun p => φ.flatten.toInst t (p + t)) = φ.flatten.toInst 0 from
    funext fun p => by rw [toInst_eq_toInst_zero]; congr 1; omega] at this

/-- Word schemata in which the same words are placed are equivalent. -/
theorem equiv_of_isPlacement {w : ℤ → List α} {I : Set ℤ} {c c' : ℤ → ℤ} {u u' : AnySchema α}
    (h : IsPlacement w I c (u.toInst 0)) (h' : IsPlacement w I c' (u'.toInst 0)) :
    u.Equiv u' := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · exact equiv_of_toInst_eq ((h.eq_none_of_forall_nil fun _ hk => hk.elim).trans
      (h'.eq_none_of_forall_nil fun _ hk => hk.elim).symm)
  · refine equiv_of_toInst_eq (n := 0) (m := c k₀ - c' k₀) (funext fun p => ?_)
    rw [h.eq_shift h' hk₀ p, toInst_eq_toInst_zero u' (c k₀ - c' k₀)]

/-- Placements pass to equivalent word schemata. -/
theorem IsPlacement.of_equiv {w : ℤ → List α} {I : Set ℤ} {c : ℤ → ℤ} {u z : AnySchema α}
    (h : IsPlacement w I c (u.toInst 0)) (he : u.Equiv z) :
    ∃ c', IsPlacement w I c' (z.toInst 0) := by
  obtain ⟨j, hj⟩ := he.atTime
  have := h.shift (-j)
  rw [show (fun p => u.toInst 0 (p + -j)) = z.toInst 0 from funext fun p => by
    rw [show u.toInst 0 = (u.atTime 0).val from rfl, hj 0, zero_sub]
    change z.toInst (-j) _ = _
    rw [toInst_eq_toInst_zero z (-j)]
    congr 1
    ring] at this
  exact ⟨_, this⟩

/-- Equivalent word schemata have the same positions and letters, up to a shift. -/
theorem Equiv.exists_shift [Inhabited α] {u u' : AnySchema α} (h : u.Equiv u') :
    ∃ s : ℤ, ∀ i, (u.InDom 0 i ↔ u'.InDom 0 (i + s)) ∧ u.get i = u'.get (i + s) := by
  obtain ⟨j, hj⟩ := h.atTime
  have ht : ∀ i, u.toInst 0 i = u'.toInst 0 (i + j) := fun i => by
    rw [show u.toInst 0 = (u.atTime 0).val from rfl, hj 0, zero_sub]
    change u'.toInst (-j) _ = _
    rw [toInst_eq_toInst_zero u' (-j)]
    congr 1
    ring
  exact ⟨j, fun i => ⟨by rw [← isSome_toInst, ← isSome_toInst, ht], by simp only [get, ht]⟩⟩

/-- **Refining a placement**: if the concatenations of words indexed by the positions of `ρ`
along the factors placed in `ρ` are placed in `F`, then so are the words themselves. -/
theorem IsPlacement.refine {v : ℤ → List β} {χ : ℤ → List α} {I : Set ℤ}
    {σ c : ℤ → ℤ} {ρ : AnySchema α} {F : ℤ → Option β} (hχ : IsPlacement χ I σ (ρ.toInst 0))
    (h : IsPlacement (fun k => groupWord v (σ k) (χ k).length) I c F) :
    ∃ d, IsPlacement v {p | ρ.InDom 0 p} d F := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have hv : ∀ k ∈ {p | ρ.InDom 0 p}, v k = [] := fun k _ => by
      cases hk : v k with
      | nil => rfl
      | cons a _ => exact isEmptyElim a
    have hF : F = fun _ => none := funext fun q => by
      cases hq : F q with
      | none => rfl
      | some a => exact isEmptyElim a
    exact ⟨_, hF ▸ of_forall_nil (ordConnected_inDom ρ 0) hv 0⟩
  let : Inhabited β := Classical.inhabited_of_nonempty hβ
  rcases I.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · have hρ : ∀ k ∈ {p | ρ.InDom 0 p}, v k = [] := fun k hk => by
      obtain ⟨j, hj, -⟩ := hχ.exists_of_isSome k ((isSome_toInst ρ 0 k).mpr hk)
      exact hj.elim
    exact ⟨_, (h.eq_none_of_forall_nil fun _ hk => hk.elim) ▸
      of_forall_nil (ordConnected_inDom ρ 0) hρ 0⟩
  obtain ⟨d₀, hd₀⟩ := exists_isPlacement_flatten_zero (ρ.withFactors v)
  rw [show {k | (ρ.withFactors v).InDom 0 k} = {p | ρ.InDom 0 p} from
    Set.ext fun i => inDom_withFactors ρ v i] at hd₀
  have hv := hd₀.congr fun k hk => get_withFactors ρ v hk
  have hv' : IsPlacement v {p | (ρ.toInst 0 p).isSome} d₀
      ((ρ.withFactors v).flatten.toInst 0) := by
    simpa only [isSome_toInst] using hv
  obtain ⟨c', hco⟩ := hχ.exists_coarsen hv'
  refine ⟨fun p => d₀ p - (c' k₀ - c k₀), ?_⟩
  have := hv.shift (c' k₀ - c k₀)
  convert this using 1
  funext p
  rw [h.eq_shift hco hk₀ p]
  congr 1
  ring

/-! ### Associativity of concatenation -/

/-- **Concatenation is associative** on word schemata of all index sets: for every factorization
`χ`, concatenating the words `h(χ(k))` gives the concatenation of the images of the letters of
`[χ]`, up to equivalence. -/
theorem flatten_withFactors_flatMap [Inhabited α] [Inhabited β] (χ : AnySchema (List α))
    (h : α → List β) :
    (χ.withFactors fun k => (χ.get k).flatMap h).flatten.Equiv
      (χ.flatten.withFactors fun p => h (χ.flatten.get p)).flatten := by
  obtain ⟨σ, hσ⟩ := exists_isPlacement_flatten_zero χ
  obtain ⟨d, hd⟩ := exists_isPlacement_flatten_zero
    (χ.flatten.withFactors fun p => h (χ.flatten.get p))
  rw [show {k | (χ.flatten.withFactors fun p => h (χ.flatten.get p)).InDom 0 k} =
      {p | (χ.flatten.toInst 0 p).isSome} from
    Set.ext fun i => (inDom_withFactors χ.flatten _ i).trans (isSome_toInst χ.flatten 0 i).symm]
    at hd
  have hv := hd.congr fun k hk => get_withFactors χ.flatten _ ((isSome_toInst _ 0 k).mp hk)
  obtain ⟨c, hco⟩ := hσ.exists_coarsen hv
  have hco' := hco.congr (w' := fun k => (χ.get k).flatMap h) fun k hk =>
    groupWord_eq_flatMap fun j hj => by
    simp only [get, hσ.get k hk j hj, Option.getD_some]
  obtain ⟨e, he⟩ := exists_isPlacement_flatten_zero
    (χ.withFactors fun k => (χ.get k).flatMap h)
  rw [show {k | (χ.withFactors fun k => (χ.get k).flatMap h).InDom 0 k} = {k | χ.InDom 0 k}
    from Set.ext fun i => inDom_withFactors χ _ i] at he
  exact equiv_of_isPlacement (he.congr fun k hk => get_withFactors χ _ hk) hco'

/-! ### Factorizations over codes -/

/-- The type of the index set of a word schema. -/
private def kind {γ : Type*} : AnySchema γ → ℕ
  | ofSchema (.fin _) => 0
  | ofSchema (.inf _) => 1
  | neg _ => 2
  | bi _ => 3

private theorem Equiv.kind_eq {γ : Type*} {u w : AnySchema γ} (h : u.Equiv w) :
    kind u = kind w := by
  rcases h.eq_or with rfl | ⟨y, y', j, rfl, rfl, -⟩ <;> rfl

private theorem flatten_inf_of_forall [Inhabited α] {K : Set (List α)} (hK : [] ∉ K)
    {s : ωSequence (List α)} (hs : ∀ k, s k ∈ K) :
    (ofSchema (.inf s)).flatten = ofSchema (.inf s.flatten) := by
  simp only [flatten, WordSchema.flatten_inf_of_forall_ne_nil fun k h0 => hK (h0 ▸ hs k)]

private theorem kind_flatten [Inhabited α] {K : Set (List α)} (hK : [] ∉ K)
    {ψ : AnySchema (List α)} (h : ψ.Forall (· ∈ K)) : kind ψ.flatten = kind ψ := by
  rcases ψ with (L | s) | s | φ
  · rfl
  · rw [flatten_inf_of_forall hK h]; rfl
  · rw [flatten_neg fun k h0 => hK (h0 ▸ h k)]; rfl
  · rw [flatten_bi fun i h0 => hK (h0 ▸ h i)]; rfl

/-- Over a ζ-code, two factorizations of word schemata with equivalent concatenations are
equivalent: the index sets have the same type, and the factors agree up to a shift of the
indices for bi-infinite factorizations. -/
theorem _root_.Cslib.Language.IsZetaCode.equiv_of_flatten_equiv [Inhabited α]
    {K : Set (List α)} (hK : IsZetaCode K)
    {ψ ψ' : AnySchema (List α)} (h : ψ.Forall (· ∈ K)) (h' : ψ'.Forall (· ∈ K))
    (he : ψ.flatten.Equiv ψ'.flatten) : ψ.Equiv ψ' := by
  have hk := (kind_flatten hK.1 h).symm.trans (he.kind_eq.trans (kind_flatten hK.1 h'))
  rcases ψ with (L | s) | s | φ <;> rcases ψ' with (L' | s') | s' | φ' <;>
    simp only [kind, OfNat.ofNat_ne_zero, zero_ne_one, one_ne_zero, Nat.reduceEqDiff] at hk
  · change (ofSchema (.fin L.flatten)).Equiv (ofSchema (.fin L'.flatten)) at he
    rw [equiv_iff_eq fun _ => by simp] at he
    rw [hK.isOmegaCode.isUniquelyDecodable L L' h h' (by injection he with he; injection he)]
    exact Equiv.refl _
  · rw [flatten_inf_of_forall hK.1 h, flatten_inf_of_forall hK.1 h',
      equiv_iff_eq fun _ => by simp] at he
    rw [hK.isOmegaCode.2 s s' h h' (by injection he with he; injection he)]
    exact Equiv.refl _
  · rw [flatten_neg fun k h0 => hK.1 (h0 ▸ h k), flatten_neg fun k h0 => hK.1 (h0 ▸ h' k),
      equiv_iff_eq fun _ => by simp] at he
    have := hK.isNegOmegaCode.2 ⟨fun k => (s k).reverse⟩ ⟨fun k => (s' k).reverse⟩
      (fun k => show (s k).reverse.reverse ∈ K by rw [List.reverse_reverse]; exact h k)
      (fun k => show (s' k).reverse.reverse ∈ K by rw [List.reverse_reverse]; exact h' k)
      (by injection he)
    have hs : s = s' := ωSequence.ext fun k => by
      simpa using congrArg (fun t : ωSequence (List α) => (t k).reverse) this
    rw [hs]
    exact Equiv.refl _
  · rw [flatten_bi fun i h0 => hK.1 (h0 ▸ h i), flatten_bi fun i h0 => hK.1 (h0 ▸ h' i)] at he
    obtain ⟨j, hj⟩ := he
    exact hK.2 (zetaFlatten φ') φ ⟨h, j, hj⟩ φ' ⟨h', 0, fun i => by rw [zero_add]⟩

/-! ### Encodings -/

variable {f : α → Language β}

private theorem range_map_getD {L : List (List β)} {n : ℕ} (hn : n = L.length) :
    (List.range n).map (fun k : ℕ => L.getD k []) = L :=
  List.ext_getElem (by simp [hn]) fun k h₁ h₂ => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

variable [Inhabited α] [Inhabited β]

private theorem isEncoding_fin_iff_withFactors {l : List α} {z : AnySchema β} :
    IsEncoding f (ofSchema (.fin l)) z ↔ ∃ w : ℤ → List β,
      (∀ i, (ofSchema (.fin l)).InDom 0 i → w i ∈ f ((ofSchema (.fin l)).get i)) ∧
        ((ofSchema (.fin l)).withFactors w).flatten.Equiv z := by
  constructor
  · rintro ⟨z₀, rfl, hz⟩
    obtain ⟨v, hv, rfl⟩ := WordSchema.isEncoding_fin_iff.mp hz
    obtain ⟨vs, hvs, rfl⟩ := Language.mem_substWord_iff.mp hv
    have hlen := hvs.length_eq
    refine ⟨fun i => vs.getD i.toNat [], fun i hi => ?_, ?_⟩
    · simp only [InDom, zero_add] at hi
      have h₁ : i.toNat < l.length := by omega
      simp only [get, toInst, sub_zero, hi.1, ite_true, List.getElem?_eq_getElem h₁,
        Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hlen ▸ h₁)]
      exact (List.forall₂_iff_get.mp hvs).2 _ h₁ (hlen ▸ h₁)
    · change (ofSchema (WordSchema.fin ((List.range l.length).map fun k : ℕ =>
        vs.getD (k : ℤ).toNat [])).flatten).Equiv _
      simp only [Int.toNat_natCast, range_map_getD hlen]
      exact Equiv.refl _
  · rintro ⟨w, hw, hz⟩
    change (ofSchema (WordSchema.fin ((List.range l.length).map fun k : ℕ => w k).flatten)).Equiv _
      at hz
    rw [equiv_iff_eq fun _ => by simp] at hz
    subst hz
    refine ⟨_, rfl, WordSchema.isEncoding_fin_iff.mpr ⟨_, Language.mem_substWord_iff.mpr
      ⟨_, List.forall₂_iff_get.mpr ⟨by simp, fun k h₁ h₂ => ?_⟩, rfl⟩, rfl⟩⟩
    have := hw k ⟨by omega, by simp only [zero_add]; omega⟩
    simpa [get, toInst, List.getElem?_eq_getElem h₁] using this

private theorem isEncoding_inf_iff_withFactors (hf : ∀ a, [] ∉ f a) {s : ωSequence α}
    {z : AnySchema β} : IsEncoding f (ofSchema (.inf s)) z ↔ ∃ w : ℤ → List β,
      (∀ i, (ofSchema (.inf s)).InDom 0 i → w i ∈ f ((ofSchema (.inf s)).get i)) ∧
        ((ofSchema (.inf s)).withFactors w).flatten.Equiv z := by
  have hne' : ∀ {F : α → Language β}, (∀ a, [] ∉ F a) → ∀ {κ : ωSequence (List β)}
      {a : ωSequence α}, (∀ k, κ k ∈ F (a k)) → ∀ k, κ k ≠ [] :=
    fun hF _ _ h k h0 => hF _ (h0 ▸ h k)
  constructor
  · rintro ⟨z₀, rfl, hz⟩
    obtain ⟨κ, hκ, rfl⟩ := (WordSchema.isEncoding_inf_iff hf).mp hz
    refine ⟨fun i => κ i.toNat, fun i hi => ?_, ?_⟩
    · simp only [InDom] at hi
      simpa [get, toInst, hi] using hκ i.toNat
    · change (ofSchema (WordSchema.inf κ).flatten).Equiv _
      rw [WordSchema.flatten_inf_of_forall_ne_nil (hne' hf hκ)]
      exact Equiv.refl _
  · rintro ⟨w, hw, hz⟩
    have hw' : ∀ k : ℕ, w k ∈ f (s k) := fun k => by
      simpa [get, toInst] using hw k (show (0 : ℤ) ≤ k by omega)
    change (ofSchema (WordSchema.inf (⟨fun k : ℕ => w k⟩ : ωSequence (List β))).flatten).Equiv
      _ at hz
    rw [WordSchema.flatten_inf_of_forall_ne_nil
      (hne' (κ := ⟨fun k : ℕ => w k⟩) hf hw'),
      equiv_iff_eq fun _ => by simp] at hz
    exact ⟨_, hz.symm, (WordSchema.isEncoding_inf_iff hf).mpr ⟨_, hw', rfl⟩⟩

private theorem isEncoding_neg_iff_withFactors (hf : ∀ a, [] ∉ f a) {s : ωSequence α}
    {z : AnySchema β} : IsEncoding f (neg s) z ↔ ∃ w : ℤ → List β,
      (∀ i, (neg s).InDom 0 i → w i ∈ f ((neg s).get i)) ∧
        ((neg s).withFactors w).flatten.Equiv z := by
  have hne' : ∀ {F : α → Language β}, (∀ a, [] ∉ F a) → ∀ {κ : ωSequence (List β)}
      {a : ωSequence α}, (∀ k, κ k ∈ F (a k)) → ∀ k, κ k ≠ [] :=
    fun hF _ _ h k h0 => hF _ (h0 ▸ h k)
  have hfr : ∀ a, [] ∉ (f a).reverse := fun a h0 => hf a h0
  constructor
  · rintro ⟨z₀, rfl, hz⟩
    obtain ⟨κ, hκ, rfl⟩ := (WordSchema.isEncoding_inf_iff hfr).mp hz
    refine ⟨fun i => (κ (-i).toNat).reverse, fun i hi => ?_, ?_⟩
    · simp only [InDom] at hi
      simpa [get, toInst, hi, Language.mem_reverse] using hκ (-i).toNat
    · have e : (⟨fun k : ℕ => ((κ (-(-(k : ℤ))).toNat).reverse).reverse⟩ :
          ωSequence (List β)) = κ := ωSequence.ext fun k => by simp
      change (ofSchema (WordSchema.inf ⟨fun k : ℕ =>
        ((κ (-(-(k : ℤ))).toNat).reverse).reverse⟩).flatten).reverse.Equiv _
      rw [e, WordSchema.flatten_inf_of_forall_ne_nil (hne' hfr hκ)]
      exact Equiv.refl _
  · rintro ⟨w, hw, hz⟩
    have hw' : ∀ k : ℕ, (w (-k)).reverse ∈ (f (s k)).reverse := fun k => by
      simpa [get, toInst, Language.mem_reverse] using hw (-k) (show -(k : ℤ) ≤ 0 by omega)
    change (ofSchema (WordSchema.inf (⟨fun k : ℕ => (w (-(k : ℤ))).reverse⟩ :
      ωSequence (List β))).flatten).reverse.Equiv _ at hz
    rw [WordSchema.flatten_inf_of_forall_ne_nil
      (hne' (κ := ⟨fun k : ℕ => (w (-(k : ℤ))).reverse⟩) hfr hw'),
      equiv_iff_eq fun _ => by simp [reverse]] at hz
    exact ⟨_, hz.symm, (WordSchema.isEncoding_inf_iff hfr).mpr ⟨_, hw', rfl⟩⟩

private theorem isEncoding_bi_iff_withFactors (hf : ∀ a, [] ∉ f a) {x : ℤ → α}
    {z : AnySchema β} : IsEncoding f (bi x) z ↔ ∃ w : ℤ → List β,
      (∀ i, (bi x).InDom 0 i → w i ∈ f ((bi x).get i)) ∧
        ((bi x).withFactors w).flatten.Equiv z := by
  constructor
  · rintro ⟨y', rfl, φ, hφ, j, hj⟩
    refine ⟨φ, fun i _ => by simpa [get, toInst] using hφ i, ?_⟩
    change (bi φ).flatten.Equiv _
    rw [flatten_bi fun i h0 => hf _ (h0 ▸ hφ i)]
    exact ⟨j, hj⟩
  · rintro ⟨w, hw, hz⟩
    have hw' : ∀ i, w i ∈ f (x i) := fun i => by simpa [get, toInst] using hw i trivial
    change (bi w).flatten.Equiv _ at hz
    rw [flatten_bi fun i h0 => hf _ (h0 ▸ hw' i)] at hz
    rcases z with _ | _ | y'
    · exact absurd hz (by rintro ⟨⟩)
    · exact absurd hz (by rintro ⟨⟩)
    obtain ⟨j, hj⟩ := hz
    exact ⟨y', rfl, w, hw', j, hj⟩

/-- For a non-erasing relation `f`, the `f`-encodings of `x` are the concatenations of the
factorizations `w` with the index set of `x` and `w(i) ∈ f(x(i))`, up to equivalence. -/
theorem isEncoding_iff_withFactors (hf : ∀ a, [] ∉ f a) {x : AnySchema α} {z : AnySchema β} :
    IsEncoding f x z ↔ ∃ w : ℤ → List β, (∀ i, x.InDom 0 i → w i ∈ f (x.get i)) ∧
      (x.withFactors w).flatten.Equiv z := by
  rcases x with (l | s) | s | x
  exacts [isEncoding_fin_iff_withFactors, isEncoding_inf_iff_withFactors hf,
    isEncoding_neg_iff_withFactors hf, isEncoding_bi_iff_withFactors hf]

/-- For a non-erasing relation `f`, the `f`-encodings of `x` are the word schemata in which words
`w(i) ∈ f(x(i))`, `i ∈ I_x`, are placed. -/
theorem isEncoding_iff_exists_isPlacement (hf : ∀ a, [] ∉ f a) {x : AnySchema α}
    {z : AnySchema β} :
    IsEncoding f x z ↔ ∃ (w : ℤ → List β) (c : ℤ → ℤ),
      (∀ i, x.InDom 0 i → w i ∈ f (x.get i)) ∧ IsPlacement w {i | x.InDom 0 i} c (z.toInst 0) := by
  rw [isEncoding_iff_withFactors hf]
  have hpl : ∀ w : ℤ → List β, ∃ c,
      IsPlacement w {i | x.InDom 0 i} c ((x.withFactors w).flatten.toInst 0) := fun w => by
    obtain ⟨c, hc⟩ := exists_isPlacement_flatten_zero (x.withFactors w)
    rw [show {k | (x.withFactors w).InDom 0 k} = {i | x.InDom 0 i} from
      Set.ext fun i => inDom_withFactors x w i] at hc
    exact ⟨c, hc.congr fun k hk => get_withFactors x w hk⟩
  constructor
  · rintro ⟨w, hw, hz⟩
    obtain ⟨c, hc⟩ := hpl w
    obtain ⟨c', hc'⟩ := hc.of_equiv hz
    exact ⟨w, c', hw, hc'⟩
  · rintro ⟨w, c, hw, hc⟩
    obtain ⟨c', hc'⟩ := hpl w
    exact ⟨w, hw, equiv_of_isPlacement hc' hc⟩

omit [Inhabited α] in
/-- The encoding of a finite word by consecutive words. -/
theorem isEncoding_fin_groupWord (a : ℤ → α) (v : ℤ → List β) (p : ℤ) (n : ℕ)
    (h : ∀ j < n, v (p + j) ∈ f (a (p + j))) :
    IsEncoding f (ofSchema (.fin ((List.range n).map fun j : ℕ => a (p + j))))
      (ofSchema (.fin (groupWord v p n))) := by
  refine isEncoding_ofSchema_iff.mpr (WordSchema.isEncoding_fin_iff.mpr
    ⟨_, Language.mem_substWord_iff.mpr ⟨(List.range n).map fun j : ℕ => v (p + j), ?_, rfl⟩,
      rfl⟩)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun j hj => h j (List.mem_range.mp hj)

omit [Inhabited α] in
/-- **Encodings of segments of a regrouping.** Let `Ψ` be a factorization over an alphabet `δ`
whose letters carry a source letter `p c` and a word `h c ∈ F(p c)`, and let the factors of `Φ`
be the images `h(Ψ(k))`. Then the concatenation of every segment of `Φ` is an `F`-encoding of
the source letters of the concatenation of the same segment of `Ψ`. -/
theorem isEncoding_flatten_segment {δ : Type*} [Inhabited δ] (hF : ∀ a, [] ∉ f a)
    (Ψ : AnySchema (List δ)) (Φ : AnySchema (List β)) {b : Block} (hb : Ψ.IsBlock b)
    (p : δ → α) (h : δ → List β)
    (hmem : ∀ k, Ψ.InDom 0 k → ∀ c ∈ Ψ.get k, h c ∈ f (p c))
    (hΦ : ∀ k, Ψ.InDom 0 k → Φ.get k = (Ψ.get k).flatMap h) :
    IsEncoding f ((Ψ.segment b).flatten.withFactors fun q => p ((Ψ.segment b).flatten.get q))
      (Φ.segment b).flatten := by
  let : Inhabited α := ⟨p default⟩
  obtain ⟨τ, hτ⟩ := exists_isPlacement_flatten_zero (Ψ.segment b)
  rw [show {k | (Ψ.segment b).InDom 0 k} = b.dom from
    Set.ext fun _ => inDom_segment _ _ _] at hτ
  obtain ⟨e, he⟩ := exists_isPlacement_flatten_zero (Φ.segment b)
  rw [show {k | (Φ.segment b).InDom 0 k} = b.dom from
    Set.ext fun _ => inDom_segment _ _ _] at he
  have he' := he.congr (w' := fun j => groupWord (fun q => h ((Ψ.segment b).flatten.get q)) (τ j)
      ((Ψ.segment b).get j).length) fun j hj => by
    rw [get_segment Φ hj, hΦ _ (hb.inDom hj), ← get_segment Ψ hj]
    exact (groupWord_eq_flatMap fun t ht => by simp only [get, hτ.get j hj t ht,
      Option.getD_some]).symm
  obtain ⟨d, hd⟩ := hτ.refine he'
  refine (isEncoding_iff_exists_isPlacement hF).mpr ⟨fun q => h ((Ψ.segment b).flatten.get q), d,
    fun q hq => ?_, by rwa [show {i | ((Ψ.segment b).flatten.withFactors fun q =>
      p ((Ψ.segment b).flatten.get q)).InDom 0 i} = {q | (Ψ.segment b).flatten.InDom 0 q} from
      Set.ext fun i => inDom_withFactors (Ψ.segment b).flatten _ i]⟩
  have hq' : (Ψ.segment b).flatten.InDom 0 q := (inDom_withFactors (Ψ.segment b).flatten _ q).mp hq
  rw [get_withFactors (Ψ.segment b).flatten _ hq']
  obtain ⟨j, hj, h₁, h₂⟩ :=
    hτ.exists_of_isSome q ((isSome_toInst (Ψ.segment b).flatten 0 q).mpr hq')
  have hget := hτ.get j hj (q - τ j).toNat (by omega)
  rw [show τ j + ((q - τ j).toNat : ℤ) = q by omega] at hget
  have hc : (Ψ.segment b).flatten.get q ∈ (Ψ.segment b).get j := by
    simp only [get, hget, Option.getD_some]
    exact List.getElem_mem _
  rw [get_segment Ψ hj] at hc
  exact hmem _ (hb.inDom hj) _ hc

end Cslib.Language.AnySchema
