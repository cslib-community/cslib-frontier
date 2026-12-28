/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.AnySchemaRegroup

/-!
# Conditions `𝒫₁` and `𝒫₂` for homophonic channels on word schemata of all index sets

Proposition 5.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, p. 543] states that
the channel `γ_{g,f}` satisfies `𝒫₁` and `𝒫₂` for a ζ-code `g(X)` and `f ⊆ X × Y⁺`. Both conditions
are stated on p. 523 with guards: factorizations over sets of inputs of the channel, and contexts
that are inputs. Module ChannelsAnySchemaPChannel states them without guards, and `γ_{g,f}` can
fail the unguarded `𝒫₁`: a factorization of an input into words that are no inputs has no
admissible output factorization (for example `g(X) = {00}`,
`not_hasAdmissibleFactorizations_generated`). This file states the guarded conditions for
channels on all word schemata and proves them for `γ_{g,f}`. The unguarded conditions imply
the guarded ones. The guarded conditions of the model on finite and right-infinite word schemata
(module HomophonicChannels) are separate definitions and are not bridged to these. The proofs
are ours.

* `FullChannel.inputs`: the inputs `S(π₂(γ))` of a channel.
* `FullChannel.HasAdmissibleFactorizationsOnInputs`, `FullChannel.IsContextIndependentOnInputs`:
  `𝒫₁` and `𝒫₂` as stated on p. 523.
* `FullChannel.not_hasAdmissibleFactorizations_generated`: for `g(()) = 00` and `f(()) = {00}`,
  `γ_{g,f}` fails the unguarded `𝒫₁`.
* `AnySchema.IsEncoding.append_eq`: for a non-erasing relation, an encoding of a concatenation
  of word schemata comes from the concatenation of the sources.

## Main results

* `FullChannel.hasAdmissibleFactorizationsOnInputs_generated`: `γ_{g,f}` satisfies `𝒫₁` on all
  word schemata if `g(X)` is a ζ-code and `f` is non-erasing.
* `FullChannel.isContextIndependentOnInputs_generated`: `γ_{g,f}` satisfies `𝒫₂` on all word
  schemata if `g ⊆ f` and `f` is non-erasing.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§3, 5.
-/

@[expose] public section

namespace Cslib.Language

open AnySchema Cslib.ωSequence

variable {α β : Type*}

namespace AnySchema

variable [Inhabited β] {F F' : α → Language β}

theorem IsEncoding.mono (hFF : ∀ a, ∀ w ∈ F a, w ∈ F' a) {x : AnySchema α} {z : AnySchema β}
    (h : IsEncoding F x z) : IsEncoding F' x z := by
  rcases x with x | s | x
  · obtain ⟨z₀, rfl, hz⟩ := h
    exact ⟨z₀, rfl, hz.mono hFF⟩
  · obtain ⟨z₀, rfl, hz⟩ := h
    exact ⟨z₀, rfl, hz.mono fun a w hw => hFF a w.reverse hw⟩
  · obtain ⟨y', rfl, φ, hφ, j, hj⟩ := h
    exact ⟨y', rfl, φ, fun i => hFF _ _ (hφ i), j, hj⟩

private theorem isEncoding_fin_reverse {l : List α} {v : List β}
    (h : WordSchema.IsEncoding F (.fin l) (.fin v)) :
    WordSchema.IsEncoding (fun a => (F a).reverse) (.fin l.reverse) (.fin v.reverse) := by
  obtain ⟨w, hw, hwv⟩ := WordSchema.isEncoding_fin_iff.mp h
  cases hwv
  obtain ⟨vs, hvs, rfl⟩ := Language.mem_substWord_iff.mp hw
  refine WordSchema.isEncoding_fin_iff.mpr ⟨_, Language.mem_substWord_iff.mpr
    ⟨(vs.map List.reverse).reverse, ?_, List.reverse_flatten.symm⟩, rfl⟩
  rw [List.forall₂_reverse_iff, List.forall₂_map_right_iff]
  exact hvs.imp fun a y hy => show y.reverse.reverse ∈ F a by rwa [List.reverse_reverse]

private theorem eq_nil_of_isEncoding_nil (hF : ∀ a, [] ∉ F a) {x : AnySchema α}
    (h : IsEncoding F x nil) : x = nil := by
  rcases x with (l | s) | s | x
  · obtain ⟨w, hw, hwv⟩ := WordSchema.isEncoding_fin_iff.mp (isEncoding_ofSchema_iff.mp h)
    cases hwv
    obtain ⟨vs, hvs, hflat⟩ := Language.mem_substWord_iff.mp hw
    rcases hvs with _ | ⟨hv, -⟩
    · rfl
    · exact (hF _ (List.flatten_eq_nil_iff.mp hflat _ List.mem_cons_self ▸ hv)).elim
  · obtain ⟨κ, -, h⟩ := (WordSchema.isEncoding_inf_iff hF).mp (isEncoding_ofSchema_iff.mp h)
    cases h
  · obtain ⟨z, h, hz⟩ := h
    obtain ⟨κ, -, rfl⟩ := (WordSchema.isEncoding_inf_iff (f := fun a => (F a).reverse)
      fun a h0 => hF a h0).mp hz
    cases h
  · obtain ⟨y', h, -⟩ := h
    cases h

omit [Inhabited β] in
private theorem append_nil_right (y : AnySchema β) : y.append nil = some y := by
  rcases y with ((_ | ⟨c, u⟩) | s) | s | y <;> simp [append]

omit [Inhabited β] in
private theorem append_nil_left (y : AnySchema β) : (nil : AnySchema β).append y = some y := by
  rcases y with ((_ | ⟨c, u⟩) | s) | s | y <;> simp [append, nil_append_ωSequence]

private theorem append_eq_neg (hF : ∀ a, [] ∉ F a) {sa : ωSequence α}
    {b : AnySchema α} {za zb zab : AnySchema β} (ha : IsEncoding F (neg sa) za)
    (hb : IsEncoding F b zb) (h : za.append zb = some zab) (hzb : zb ≠ nil) :
    ∃ ab, (neg sa).append b = some ab ∧ IsEncoding F ab zab := by
  have hFr : ∀ a, [] ∉ (F a).reverse := fun a h0 => hF a h0
  obtain ⟨u, rfl, hu⟩ := ha
  obtain ⟨κa, hκa, rfl⟩ := (WordSchema.isEncoding_inf_iff hFr).mp hu
  rcases b with (lb | sb) | sb | xb
  · obtain ⟨v, rfl, hv⟩ := hb
    obtain ⟨v, hv', rfl⟩ := WordSchema.isEncoding_fin_iff.mp hv
    rcases v with _ | ⟨c, v⟩
    · exact absurd rfl hzb
    rcases lb with _ | ⟨d, lb⟩
    · obtain ⟨vs, hvs, hflat⟩ := Language.mem_substWord_iff.mp hv'
      cases hvs
      simp at hflat
    simp only [append, reverse, Option.some.injEq] at h
    subst h
    refine ⟨_, rfl, isEncoding_neg_iff.mpr ?_⟩
    exact (isEncoding_fin_reverse hv).append hFr
      ((WordSchema.isEncoding_inf_iff hFr).mpr ⟨κa, hκa, rfl⟩) (.inl trivial)
  · obtain ⟨z, rfl, hz⟩ := hb
    obtain ⟨κb, hκb, rfl⟩ := (WordSchema.isEncoding_inf_iff hF).mp hz
    simp only [append, reverse, Option.some.injEq] at h
    subst h
    refine ⟨_, rfl, _, rfl, fun i => if 0 ≤ i then κb i.toNat else (κa (-i - 1).toNat).reverse,
      fun i => ?_, 0, fun i => ?_⟩
    · by_cases hi : 0 ≤ i <;> simp only [hi, ite_true, ite_false]
      · exact hκb _
      · exact hκa _
    · rcases i with i | i
      · simp only [zetaFlatten, zero_add, Int.ofNat_eq_natCast, Nat.cast_nonneg, ite_true,
          Int.toNat_natCast]
        rfl
      · simp only [zetaFlatten, zero_add, show ¬(0 ≤ Int.negSucc i) by omega, ite_false,
          show (-Int.negSucc i - 1).toNat = i by omega]
        congr 2
        refine ωSequence.ext fun k => ?_
        change (if 0 ≤ Int.negSucc k then κb (Int.negSucc k).toNat
          else (κa (-Int.negSucc k - 1).toNat).reverse).reverse = κa k
        simp only [show ¬(0 ≤ Int.negSucc k) by omega, ite_false, List.reverse_reverse,
          show (-Int.negSucc k - 1).toNat = k by omega]
  · obtain ⟨z, rfl, hz⟩ := hb
    obtain ⟨κ, -, rfl⟩ := (WordSchema.isEncoding_inf_iff hFr).mp hz
    simp [append, reverse] at h
  · obtain ⟨y', rfl, -⟩ := hb
    simp [append, reverse] at h

/-- Over a non-erasing relation, encodings of two word schemata concatenate to an encoding of
their concatenation. -/
theorem IsEncoding.append_eq (hF : ∀ a, [] ∉ F a) {a b : AnySchema α}
    {za zb zab : AnySchema β} (ha : IsEncoding F a za) (hb : IsEncoding F b zb)
    (h : za.append zb = some zab) : ∃ ab, a.append b = some ab ∧ IsEncoding F ab zab := by
  by_cases hzb : zb = nil
  · subst hzb
    rw [eq_nil_of_isEncoding_nil hF hb, append_nil_right]
    rw [append_nil_right] at h
    cases h
    exact ⟨a, rfl, ha⟩
  by_cases hza : za = nil
  · subst hza
    rw [eq_nil_of_isEncoding_nil hF ha, append_nil_left]
    rw [append_nil_left] at h
    cases h
    exact ⟨b, rfl, hb⟩
  have hFr : ∀ a, [] ∉ (F a).reverse := fun a h0 => hF a h0
  rcases a with (la | sa) | sa | xa
  · obtain ⟨u, rfl, hu⟩ := ha
    obtain ⟨u, rfl⟩ : ∃ u', u = .fin u' := by
      rcases u with u | t
      · exact ⟨u, rfl⟩
      · obtain ⟨κ, -, h⟩ := WordSchema.isEncoding_fin_iff.mp hu
        cases h
    rcases b with b | sb | xb
    · obtain ⟨v, rfl, hv⟩ := hb
      simp only [append, Option.some.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, isEncoding_ofSchema_iff.mpr (hu.append hF hv (.inl trivial))⟩
    · obtain ⟨z, rfl, hz⟩ := hb
      obtain ⟨κ, -, rfl⟩ := (WordSchema.isEncoding_inf_iff hFr).mp hz
      rcases u with _ | ⟨c, u⟩
      · exact absurd rfl hza
      · simp [append, reverse] at h
    · obtain ⟨y', rfl, -⟩ := hb
      rcases u with _ | ⟨c, u⟩
      · exact absurd rfl hza
      · simp [append] at h
  · obtain ⟨u, rfl, hu⟩ := ha
    obtain ⟨κ, -, rfl⟩ := (WordSchema.isEncoding_inf_iff hF).mp hu
    rcases zb with ((_ | ⟨c, v⟩) | t) | t | y <;> first | exact absurd rfl hzb | simp [append] at h
  · exact append_eq_neg hF ha hb h hzb
  · obtain ⟨y', rfl, -⟩ := ha
    rcases zb with ((_ | ⟨c, v⟩) | t) | t | y <;> first | exact absurd rfl hzb | simp [append] at h

end AnySchema

namespace FullChannel

section Guarded

variable (γ : FullChannel β)

/-- The inputs `S(π₂(γ))` of a channel [JurgensenKonstantinidis1997, p. 522]: the word schemata
with an instance that has an output. -/
def inputs : Set (AnySchema β) :=
  {y | ∃ (n : ℤ) (y' : AnyInstance β), γ y' (y.atTime n)}

/-- Condition `𝒫₁` as stated on [JurgensenKonstantinidis1997, p. 523]: as
`HasAdmissibleFactorizations`, for factorizations over a set `Y ⊆ S(π₂(γ)) ∩ S(X⁺)`. -/
def HasAdmissibleFactorizationsOnInputs [Inhabited β] : Prop :=
  ∀ y y' : AnySchema β, y' ∈ γ.outputs y → ∀ Y : Set (List β), [] ∉ Y →
    (∀ w ∈ Y, ofSchema (.fin w) ∈ γ.inputs) →
    ∀ φ : AnySchema (List β), φ.Forall (· ∈ Y) → φ ≠ nil → φ.flatten.Equiv y →
      ∃ φ' : AnySchema (List β),
        φ'.Forall (fun x => ofSchema (.fin x) ∈ ⋃ z ∈ Y, γ.outputs (ofSchema (.fin z))) ∧
        φ'.flatten.Equiv y' ∧ γ.IsAdmissible y φ y' φ'

/-- Condition `𝒫₂` as stated on [JurgensenKonstantinidis1997, p. 523]: as
`IsContextIndependent`, for contexts `u, w ∈ S(π₂(γ))` with `[uvw, n] ∈ π₂(γ)`. -/
def IsContextIndependentOnInputs : Prop :=
  ∀ (u v v' w x x' : AnySchema β) (n n' : ℤ), append₃ u v w = some x →
    append₃ u v' w = some x' → u ∈ γ.inputs → w ∈ γ.inputs → (∃ y', γ y' (x.atTime n)) →
    γ (v'.atTime n') (v.atTime n) → γ (x'.atTime n') (x.atTime n)

variable {γ}

theorem HasAdmissibleFactorizations.onInputs [Inhabited β] (h : γ.HasAdmissibleFactorizations) :
    γ.HasAdmissibleFactorizationsOnInputs :=
  fun y y' hy Y hY _ => h y y' hy Y hY

theorem IsContextIndependent.onInputs (h : γ.IsContextIndependent) :
    γ.IsContextIndependentOnInputs :=
  fun u v v' w x x' n n' hx hx' _ _ _ => h u v v' w x x' n n' hx hx'

end Guarded

variable [Inhabited β] {g : α → List β} {f : α → Language β}

theorem mem_inputs_generated {y : AnySchema β} :
    y ∈ (generated g f).inputs ↔
      ∃ x : AnySchema α, IsEncoding (fun a => {g a}) x y ∧ ∃ y', IsEncoding f x y' := by
  constructor
  · rintro ⟨n, ⟨F, z, m, rfl⟩, h⟩
    obtain ⟨x, hx, hx'⟩ := generated_atTime.mp h
    exact ⟨x, hx, z, hx'⟩
  · rintro ⟨x, hx, y', hx'⟩
    exact ⟨0, y'.atTime 0, generated_atTime.mpr ⟨x, hx, hx'⟩⟩

/-- A finite input of `γ_{g,f}` is the `g`-encoding of a finite word. -/
theorem exists_eq_flatMap_of_mem_inputs (hg : ∀ a, g a ≠ []) {w : List β}
    (hw : ofSchema (.fin w) ∈ (generated g f).inputs) : ∃ l : List α, w = l.flatMap g := by
  obtain ⟨x, hx, -⟩ := mem_inputs_generated.mp hw
  have hg' : ∀ a, [] ∉ ({g a} : Language β) := fun a h0 => hg a (h0 : [] = g a).symm
  rcases x with (l | s) | s | x
  · obtain ⟨v, hv, h⟩ := WordSchema.isEncoding_fin_iff.mp (isEncoding_ofSchema_iff.mp hx)
    cases h
    exact ⟨l, by rw [Cslib.ForMathlib.Language.mem_substWord_singleton_iff.mp hv, List.flatMap_def]⟩
  · obtain ⟨κ, -, h⟩ := (WordSchema.isEncoding_inf_iff hg').mp (isEncoding_ofSchema_iff.mp hx)
    cases h
  · obtain ⟨z, h, hz⟩ := hx
    obtain ⟨κ, -, rfl⟩ := (WordSchema.isEncoding_inf_iff
      (f := fun a => ({g a} : Language β).reverse)
      fun a h0 => hg' a (Language.mem_reverse.mp h0)).mp hz
    cases h
  · obtain ⟨y', h, -⟩ := hx
    cases h

variable [Inhabited α]

/-- The factors of a factorization over finite inputs of `γ_{g,f}` line up with the letters of
the source message: the concatenation `ρ` of the source words of the factors is a shift of the
source message, up to letters with the same code word. -/
theorem exists_align (hK : IsZetaCode (Set.range g)) {x : AnySchema α} {y : AnySchema β}
    (hx : IsEncoding (fun a => {g a}) x y) {φ : AnySchema (List β)} (hφy : φ.flatten.Equiv y)
    (hφ : φ ≠ nil) {χ : AnySchema (List α)} (hdom : ∀ k, χ.InDom 0 k ↔ φ.InDom 0 k)
    (hne : ∀ k, χ.InDom 0 k → χ.get k ≠ [])
    (hχ : ∀ k, χ.InDom 0 k → φ.get k = (χ.get k).flatMap g) :
    ∃ s : ℤ, ∀ i, (x.InDom 0 i ↔ χ.flatten.InDom 0 (i + s)) ∧
      (x.InDom 0 i → g (x.get i) = g (χ.flatten.get (i + s))) := by
  have hg : ∀ a, [] ∉ ({g a} : Language β) := fun a h0 => hK.1 ⟨a, (h0 : [] = g a).symm⟩
  obtain ⟨σ, hσ⟩ := exists_isPlacement_flatten_zero χ
  obtain ⟨c, hc⟩ := exists_isPlacement_flatten_zero φ
  obtain ⟨c', hc'⟩ := hc.of_equiv hφy
  rw [show {k | φ.InDom 0 k} = {k | χ.InDom 0 k} from Set.ext fun k => (hdom k).symm] at hc'
  have hco := hc'.congr (w' := fun k => groupWord (fun p => g (χ.flatten.get p)) (σ k)
      (χ.get k).length) fun k hk => by
    rw [hχ k hk]
    exact (groupWord_eq_flatMap fun j hj => by
      simp only [AnySchema.get, hσ.get k hk j hj, Option.getD_some]).symm
  obtain ⟨k₀, hk₀⟩ := exists_inDom_of_ne_nil hφ
  obtain ⟨d, hd⟩ := hσ.refine hne ((hdom k₀).mpr hk₀) hco
  have hρ : IsEncoding (fun a => {g a}) χ.flatten y :=
    (isEncoding_iff_exists_isPlacement hg).mpr ⟨fun p => g (χ.flatten.get p), d, fun p _ => rfl, hd⟩
  obtain ⟨w₁, hw₁, he₁⟩ := (isEncoding_iff_withFactors hg).mp hx
  obtain ⟨w₂, hw₂, he₂⟩ := (isEncoding_iff_withFactors hg).mp hρ
  have hrange : ∀ {z : AnySchema α} {w : ℤ → List β},
      (∀ i, z.InDom 0 i → w i ∈ ({g (z.get i)} : Language β)) →
      (z.withFactors w).Forall (· ∈ Set.range g) :=
    fun hw => forall_withFactors _ _ fun i hi => ⟨_, (hw i hi).symm⟩
  obtain ⟨s, hs⟩ := (hK.equiv_of_flatten_equiv (hrange hw₁) (hrange hw₂)
    (he₁.trans he₂.symm)).exists_shift
  refine ⟨s, fun i => ⟨?_, fun hi => ?_⟩⟩
  · rw [← inDom_withFactors x w₁, (hs i).1, inDom_withFactors]
  · have hi₂ := (inDom_withFactors χ.flatten w₂ _).mp
      ((hs i).1.mp ((inDom_withFactors x w₁ i).mpr hi))
    have h₁ := (hs i).2
    rw [get_withFactors x w₁ hi, get_withFactors χ.flatten w₂ hi₂] at h₁
    rw [← (hw₁ i hi : w₁ i = _), ← (hw₂ _ hi₂ : w₂ _ = _), h₁]

omit [Inhabited α] in
/-- A factorization over finite inputs of `γ_{g,f}` has source words with the same index set. -/
theorem exists_sourceWords (hg : ∀ a, g a ≠ []) {Y : Set (List β)} (hY : [] ∉ Y)
    (hYin : ∀ w ∈ Y, ofSchema (.fin w) ∈ (generated g f).inputs) {φ : AnySchema (List β)}
    (hφY : φ.Forall (· ∈ Y)) :
    ∃ χ : AnySchema (List α), (∀ k, χ.InDom 0 k ↔ φ.InDom 0 k) ∧
      (∀ k, χ.InDom 0 k → χ.get k ≠ []) ∧ ∀ k, χ.InDom 0 k → φ.get k = (χ.get k).flatMap g := by
  classical
  choose χw hχw using fun w (hw : w ∈ Y) => exists_eq_flatMap_of_mem_inputs hg (hYin w hw)
  have hdom := inDom_withFactors φ fun k => if h : φ.get k ∈ Y then χw _ h else []
  have hget : ∀ k, (φ.withFactors fun k => if h : φ.get k ∈ Y then χw _ h else []).InDom 0 k →
      φ.get k = ((φ.withFactors fun k => if h : φ.get k ∈ Y then χw _ h else []).get k).flatMap
        g := fun k hk => by
    rw [get_withFactors φ _ ((hdom k).mp hk)]
    split_ifs with h
    · exact hχw _ h
    · exact absurd (hφY.get_mem ((hdom k).mp hk)) h
  refine ⟨_, hdom, fun k hk h0 => ?_, hget⟩
  have := hget k hk
  rw [h0, List.flatMap_nil] at this
  exact hY (this ▸ hφY.get_mem ((hdom k).mp hk))

/-- Factorizations whose factors encode the same groups of source letters, by `g` and by `f`,
are `γ_{g,f}`-admissible. -/
theorem isAdmissible_generated_of_pairs (hg : ∀ a, g a ≠ []) (hf : ∀ a, [] ∉ f a)
    {y y' : AnySchema β} {φ φ' : AnySchema (List β)} (Ψ : AnySchema (List (α × List β)))
    (hdom : ∀ k, φ.InDom 0 k ↔ Ψ.InDom 0 k) (hdom' : ∀ k, φ.InDom 0 k ↔ φ'.InDom 0 k)
    (hne : ∀ k, Ψ.InDom 0 k → Ψ.get k ≠ []) (hmem : ∀ k, Ψ.InDom 0 k → ∀ c ∈ Ψ.get k, c.2 ∈ f c.1)
    (h₁ : ∀ k, Ψ.InDom 0 k → φ.get k = (Ψ.get k).flatMap fun c => g c.1)
    (h₂ : ∀ k, Ψ.InDom 0 k → φ'.get k = (Ψ.get k).flatMap Prod.snd) :
    (generated g f).IsAdmissible y φ y' φ' :=
  ⟨hdom', fun _ _ _ _ hb => generated_atTime.mpr ⟨_,
    isEncoding_flatten_segment (fun a h0 => hg a (h0 : [] = g a).symm) Ψ φ (hb.congr hdom) hne
      Prod.fst (fun c => g c.1) (fun _ _ _ _ => rfl) h₁,
    isEncoding_flatten_segment hf Ψ φ' (hb.congr hdom) hne Prod.fst Prod.snd hmem h₂⟩⟩

private theorem hasAdmissibleFactorizationsOnInputs_generated_aux
    (hK : IsZetaCode (Set.range g)) (hf : ∀ a, [] ∉ f a) :
    (generated g f).HasAdmissibleFactorizationsOnInputs := by
  have hg0 : ∀ a, g a ≠ [] := fun a h0 => hK.1 ⟨a, h0⟩
  intro y y' hy Y hY hYin φ hφY hφ hφy
  obtain ⟨x, hgx, hfx⟩ := mem_outputs_generated.mp hy
  obtain ⟨χ, hdom, hne, hχget⟩ := exists_sourceWords hg0 hY hYin hφY
  obtain ⟨s, hs⟩ := exists_align hK hgx hφy hφ hdom hne hχget
  obtain ⟨σ, hσ⟩ := exists_isPlacement_flatten_zero χ
  obtain ⟨u, c, hu, hc⟩ := (isEncoding_iff_exists_isPlacement hf).mp hfx
  have hpos : ∀ k, χ.InDom 0 k → ∀ (j : ℕ) (hj : j < (χ.get k).length),
      x.InDom 0 (-s + (σ k + j)) ∧ g (x.get (-s + (σ k + j))) = g (χ.get k)[j] := by
    intro k hk j hj
    have hρ : χ.flatten.InDom 0 (σ k + j) := by
      rw [← isSome_toInst, hσ.get k hk j hj]; rfl
    have hx := (hs (-s + (σ k + j))).1.mpr (by rwa [neg_add_cancel_comm])
    refine ⟨hx, ?_⟩
    rw [(hs _).2 hx, neg_add_cancel_comm]
    simp only [AnySchema.get, hσ.get k hk j hj, Option.getD_some]
  have hu' : IsPlacement (fun p => u (-s + p)) {p | (χ.flatten.toInst 0 p).isSome}
      (fun p => c (-s + p)) (y'.toInst 0) := by
    have := hc.reindex (-s)
    rwa [show (-s + ·) ⁻¹' {i | x.InDom 0 i} = {p | (χ.flatten.toInst 0 p).isSome} from
      Set.ext fun p => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, isSome_toInst]
        rw [(hs (-s + p)).1, neg_add_cancel_comm]] at this
  have hco := hσ.coarsen hne hu'
  set W : ℤ → List β := fun k => groupWord (fun p => u (-s + p)) (σ k) (χ.get k).length
  have hdomp := inDom_withFactors φ fun k => (List.range (χ.get k).length).map fun j : ℕ =>
    (x.get (-s + (σ k + j)), u (-s + (σ k + j)))
  have hgetp := fun k (hk : φ.InDom 0 k) => get_withFactors φ (fun k =>
    (List.range (χ.get k).length).map fun j : ℕ =>
      (x.get (-s + (σ k + j)), u (-s + (σ k + j)))) hk
  have hadm : (generated g f).IsAdmissible y φ y' (φ.withFactors W) :=
    isAdmissible_generated_of_pairs hg0 hf _ (fun k => (hdomp k).symm)
      (fun i => (inDom_withFactors φ W i).symm) (fun k hk => by
        rw [hgetp k ((hdomp k).mp hk)]
        simpa using hne k ((hdom k).mpr ((hdomp k).mp hk))) (fun k hk c hc => by
        rw [hgetp k ((hdomp k).mp hk)] at hc
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        exact hu _ (hpos k ((hdom k).mpr ((hdomp k).mp hk)) j (List.mem_range.mp hj)).1)
      (fun k hk => by
        have hk' := (hdom k).mpr ((hdomp k).mp hk)
        rw [hgetp k ((hdomp k).mp hk), hχget k hk', ← groupWord_eq_flatMap
          (v := fun q => g (x.get (-s + q))) (p := σ k) fun j hj => (hpos k hk' j hj).2]
        simp only [groupWord, List.flatMap_def, List.map_map]
        rfl)
      (fun k hk => by
        rw [get_withFactors φ W ((hdomp k).mp hk), hgetp k ((hdomp k).mp hk)]
        simp only [W, groupWord, List.flatMap_def, List.map_map]
        rfl)
  obtain ⟨e, he⟩ := exists_isPlacement_flatten_zero (φ.withFactors W)
  rw [show {k | (φ.withFactors W).InDom 0 k} = {k | χ.InDom 0 k} from
    Set.ext fun k => (inDom_withFactors φ W k).trans (hdom k).symm] at he
  obtain ⟨n, n', hnn⟩ := hy
  refine ⟨φ.withFactors W, forall_withFactors φ W fun k hk => ?_, equiv_of_isPlacement
    (he.congr fun k hk => get_withFactors φ W ((hdom k).mp hk)) hco, hadm⟩
  have := hadm.2 n n' hnn (.fin k 1) ⟨one_pos, fun k' hk' => by
    rwa [show k + (k' : ℤ) = k by omega]⟩
  rw [flatten_segment_fin_one, flatten_segment_fin_one, get_withFactors φ W hk] at this
  exact Set.mem_iUnion₂.mpr ⟨φ.get k, hφY.get_mem hk, n, n', this⟩

omit [Inhabited α] in
/-- **Proposition 5.1, `𝒫₁`, on all word schemata** [JurgensenKonstantinidis1997, p. 543]: if
`g(X)` is a ζ-code and `f` is non-erasing, then `γ_{g,f}` satisfies `𝒫₁` as stated on p. 523. The
output factorization encodes, factor by factor, the letters of the source message that the
factors of the input factorization encode. -/
theorem hasAdmissibleFactorizationsOnInputs_generated (hK : IsZetaCode (Set.range g))
    (hf : ∀ a, [] ∉ f a) : (generated g f).HasAdmissibleFactorizationsOnInputs := by
  rcases isEmpty_or_nonempty α with hα | hα
  · intro y y' _ Y hY hYin φ hφY hφ _
    obtain ⟨k, hk⟩ := exists_inDom_of_ne_nil hφ
    obtain ⟨l, hl⟩ := exists_eq_flatMap_of_mem_inputs (fun a => isEmptyElim a)
      (hYin _ (hφY.get_mem hk))
    rcases l with _ | ⟨a, _⟩
    · have h := hφY.get_mem hk
      rw [hl, List.flatMap_nil] at h
      exact (hY h).elim
    · exact isEmptyElim a
  · let : Inhabited α := Classical.inhabited_of_nonempty hα
    exact hasAdmissibleFactorizationsOnInputs_generated_aux hK hf

omit [Inhabited α] in
/-- **Proposition 5.1, `𝒫₂`, on all word schemata** [JurgensenKonstantinidis1997, p. 543]: if
`g ⊆ f` and `f` is non-erasing, then `γ_{g,f}` satisfies `𝒫₂` as stated on p. 523. -/
theorem isContextIndependentOnInputs_generated (hg : ∀ a, g a ∈ f a) (hf : ∀ a, [] ∉ f a) :
    (generated g f).IsContextIndependentOnInputs := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have hnil : ∀ {F : α → Language β} {x : AnySchema α} {z : AnySchema β},
        IsEncoding F x z → z = nil := by
      intro F x z h
      rcases x with ((_ | ⟨a, _⟩) | s) | s | x
      · obtain ⟨z₀, rfl, hz⟩ := h
        obtain ⟨w, hw, rfl⟩ := WordSchema.isEncoding_fin_iff.mp hz
        obtain ⟨vs, hvs, rfl⟩ := Language.mem_substWord_iff.mp hw
        cases hvs
        rfl
      all_goals first | exact isEmptyElim a | exact isEmptyElim (s 0) | exact isEmptyElim (x 0)
    intro u v v' w x x' n n' hx hx' hu hw _ hγ
    obtain ⟨xv, hxv, hxv'⟩ := generated_atTime.mp hγ
    obtain ⟨xu, hxu, -⟩ := mem_inputs_generated.mp hu
    obtain ⟨xw, hxw, -⟩ := mem_inputs_generated.mp hw
    rw [hnil hxu, hnil hxv, hnil hxw] at hx
    rw [hnil hxu, hnil hxv', hnil hxw] at hx'
    have h₃ : append₃ (nil : AnySchema β) nil nil = some nil := rfl
    rw [h₃, Option.some.injEq] at hx hx'
    subst hx hx'
    exact emptyToEmpty_generated n n'
  let : Inhabited α := Classical.inhabited_of_nonempty hα
  have hg0 : ∀ a, g a ≠ [] := fun a h0 => hf a (h0 ▸ hg a)
  have hgS : ∀ a, [] ∉ ({g a} : Language β) := fun a h0 => hg0 a (h0 : [] = g a).symm
  have hmono : ∀ a, ∀ w ∈ ({g a} : Language β), w ∈ f a := fun a w hw =>
    (hw : w = g a) ▸ hg a
  intro u v v' w x x' n n' hx hx' hu hw _ hγ
  obtain ⟨xu, hxu, -⟩ := mem_inputs_generated.mp hu
  obtain ⟨xw, hxw, -⟩ := mem_inputs_generated.mp hw
  obtain ⟨xv, hxv, hxv'⟩ := generated_atTime.mp hγ
  obtain ⟨uv, huv, hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨uv', huv', hx'⟩ := Option.bind_eq_some_iff.mp hx'
  obtain ⟨s₁, hs₁, he₁⟩ := hxu.append_eq hgS hxv huv
  obtain ⟨S, hS, heS⟩ := he₁.append_eq hgS hxw hx
  obtain ⟨s₂, hs₂, he₂⟩ := (hxu.mono hmono).append_eq hf hxv' huv'
  obtain ⟨S', hS', heS'⟩ := he₂.append_eq hf (hxw.mono hmono) hx'
  rw [hs₁, Option.some.injEq] at hs₂
  subst hs₂
  rw [hS, Option.some.injEq] at hS'
  subst hS'
  exact generated_atTime.mpr ⟨S, heS, heS'⟩

/-- The guards of `𝒫₁` are needed: for `g(()) = 00` and `f(()) = {00}`, the channel `γ_{g,f}`
fails the unguarded `𝒫₁`, since the input `00` factors as `0 · 0` and `0` is no input. -/
theorem not_hasAdmissibleFactorizations_generated :
    ¬ (generated (fun _ : Unit => [false, false])
      (fun _ => {[false, false]})).HasAdmissibleFactorizations := by
  intro h
  have he : IsEncoding (fun _ : Unit => ({[false, false]} : Language Bool))
      (ofSchema (.fin [()])) (ofSchema (.fin [false, false])) := by
    simpa [groupWord] using isEncoding_fin_groupWord
      (f := fun _ : Unit => ({[false, false]} : Language Bool)) (fun _ => ())
      (fun _ => [false, false]) 0 1 (fun _ _ => rfl)
  obtain ⟨φ', hφ', heq, -⟩ := h _ _ (mem_outputs_generated.mpr ⟨_, he, he⟩) {[false]}
    (by simp) (ofSchema (.fin [[false], [false]])) (by simp [Forall, WordSchema.Forall])
    (by simp) ((equiv_iff_eq (by simp [AnySchema.flatten])).mpr rfl)
  have hnil : φ' = nil := by
    by_contra hne
    obtain ⟨k, hk⟩ := exists_inDom_of_ne_nil hne
    obtain ⟨z, hz, hout⟩ := Set.mem_iUnion₂.mp (hφ'.get_mem hk)
    obtain ⟨x, hx, -⟩ := mem_outputs_generated.mp hout
    obtain ⟨l, hl⟩ := exists_eq_flatMap_of_mem_inputs (f := fun _ => {[false, false]})
      (fun _ => by simp) (mem_inputs_generated.mpr ⟨x, (hz : z = [false]) ▸ hx, _, hx⟩)
    have := congrArg List.length hl
    simp at this
    omega
  subst hnil
  change (ofSchema (.fin []) : AnySchema Bool) = ofSchema (.fin [false, false]) at heq
  cases heq

end FullChannel

end Cslib.Language
