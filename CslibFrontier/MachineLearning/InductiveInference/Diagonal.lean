/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.InductiveInference.Pauses
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Telltales that cannot be enumerated

A uniformly decidable family on `ℕ × ℕ`. Each of its languages has a finite telltale, but no
uniformly r.e. family of telltales exists. The telltale condition of `identifiable_iff` thus
holds without the effectivity Angluin's condition adds [Angluin1980]. The family is identifiable
in the limit, but its telltales cannot be enumerated uniformly in the index. By
`effectivelyIdentifiable_iff`, no partial computable learner identifies it by indices, whether
on the texts with pauses of this library's model or only on texts without pauses.

The family is an original diagonal construction, not the example of [Angluin1980], which was not
consulted. Column `e`, the strings `(e, x)`, defeats the `e`-th r.e. relation `W` on
`ℕ × (ℕ × ℕ)` at the index `Nat.pair e 0`. Its *top* language contains every `(e, x)` except the
markers `(e, 2s + 1)` of the reaction stages `s > 0`. Stage `0` is a reaction stage, and a later
stage `s + 1` is one when `W` has enumerated, within fuel `s + 1`, the point `(e, 2r + 2)` for
the last reaction stage `r ≤ s`. Each reaction stage `s` contributes a *lower* language: every
`(e, x)` except the markers of the reaction stages up to `s` and the point `(e, 2s + 2)`.

* If there are finitely many reactions, the lower language of the last one `S` is properly
  inside the top language. The section of `W` misses `(e, 2S + 2)`, otherwise `W` would react
  again. So it lies inside that lower language and is not a telltale of the top language.
* If there are infinitely many reactions, the section contains every `(e, 2s + 2)`, so it is
  infinite.

Every lower language but the last keeps the marker `(e, 2u + 1)` of a later reaction `u`, so only
the last one lies inside the top language. The lower languages are pairwise incomparable, so
every language has a telltale of at most one point.

## Main definitions

* `Cslib.MachineLearning.InductiveInference.diagonalFamily`: the family.

## Main statements

* `Cslib.MachineLearning.InductiveInference.uniformlyDecidable_diagonalFamily`: it is uniformly
  decidable.
* `Cslib.MachineLearning.InductiveInference.diagonalFamily_nonempty`: its languages are nonempty.
* `Cslib.MachineLearning.InductiveInference.exists_isTelltale_diagonalFamily`: each language has a
  telltale.
* `Cslib.MachineLearning.InductiveInference.identifiable_range_diagonalFamily`: its range is
  identifiable in the limit, by a possibly noncomputable learner.
* `Cslib.MachineLearning.InductiveInference.not_exists_rePred_isTelltale_diagonalFamily`: it has
  no uniformly r.e. family of telltales.
* `Cslib.MachineLearning.InductiveInference.not_effectivelyIdentifiable_diagonalFamily`: no
  partial computable learner identifies it by indices.

## References

* [D. Angluin, *Inductive inference of formal languages from positive data*][Angluin1980]
-/

public section

namespace Cslib.MachineLearning.InductiveInference

open Set Encodable Denumerable Nat.Partrec

/-- Whether the code with index `e` halts within fuel `s` on the pair of the index `pair e 0` and
the string `(e, y)`. -/
private def Enum (e s y : ℕ) : Bool :=
  (Code.evaln s (ofNat Code e) (encode ((Nat.pair e 0, (e, y)) : ℕ × ℕ × ℕ))).isSome

/-- The last reaction stage of column `e` up to stage `s`. -/
private def curr (e s : ℕ) : ℕ :=
  s.rec 0 fun s c ↦ bif Enum e (s + 1) (2 * c + 2) then s + 1 else c

/-- `s` is a reaction stage of column `e`. -/
private def Resp (e s : ℕ) : Prop := curr e s = s

/-- The marker `x = 2s + 1` of a reaction stage `0 < s ≤ b`. -/
private def Removed (e b x : ℕ) : Prop :=
  x % 2 = 1 ∧ 0 < x / 2 ∧ x / 2 ≤ b ∧ Resp e (x / 2)

/-- The top language of column `e`: every `(e, x)` but the markers. -/
private def top (e : ℕ) : Set (ℕ × ℕ) := {a | a.1 = e ∧ ¬Removed e a.2 a.2}

/-- The language of a reaction stage `s`: drop the point `(e, 2s + 2)` and only the markers up to
`s`. -/
private def lower (e s : ℕ) : Set (ℕ × ℕ) := {a | a.1 = e ∧ a.2 ≠ 2 * s + 2 ∧ ¬Removed e s a.2}

private instance (e s : ℕ) : Decidable (Resp e s) := inferInstanceAs (Decidable (_ = _))

/-- The diagonal family. Index `Nat.pair e 0` is the top language of column `e`, and index
`Nat.pair e (s + 1)` is the lower language of `s` when `s` is a reaction stage, and the top language
otherwise. -/
noncomputable def diagonalFamily (n : ℕ) : Set (ℕ × ℕ) :=
  if 0 < n.unpair.2 ∧ Resp n.unpair.1 (n.unpair.2 - 1) then lower n.unpair.1 (n.unpair.2 - 1)
  else top n.unpair.1

/-! ### Reaction stages -/

private theorem curr_succ (e s : ℕ) :
    curr e (s + 1) = bif Enum e (s + 1) (2 * curr e s + 2) then s + 1 else curr e s := rfl

private theorem curr_le (e s : ℕ) : curr e s ≤ s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [curr_succ]; cases Enum e (s + 1) (2 * curr e s + 2) <;> simp; omega

private theorem curr_mono (e : ℕ) : Monotone (curr e) := monotone_nat_of_le_succ fun s ↦ by
  rw [curr_succ]
  cases Enum e (s + 1) (2 * curr e s + 2)
  · exact le_rfl
  · exact (curr_le e s).trans s.le_succ

private theorem resp_zero (e : ℕ) : Resp e 0 := rfl

private theorem resp_succ_iff {e s : ℕ} : Resp e (s + 1) ↔ Enum e (s + 1) (2 * curr e s + 2) := by
  unfold Resp
  rw [curr_succ]
  cases h : Enum e (s + 1) (2 * curr e s + 2)
  · simpa using (curr_le e s).trans_lt s.lt_succ_self |>.ne
  · simp

/-- The last reaction stage up to `t` is `S` when `S ≤ t` reacts and no later stage up to `t`
does. -/
private theorem curr_eq {e S t : ℕ} (hS : Resp e S) (hSt : S ≤ t)
    (h : ∀ u, S < u → u ≤ t → ¬Resp e u) : curr e t = S := by
  have hresp : ∀ t, Resp e (curr e t) := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold Resp at ih ⊢
      rw [curr_succ]
      cases hb : Enum e (t + 1) (2 * curr e t + 2)
      · simpa using ih
      · simpa [Resp] using (curr_succ e t).trans (by simp [hb])
  have hle : S ≤ curr e t := (hS.symm.le).trans (curr_mono e hSt)
  by_contra hne
  exact h _ (lt_of_le_of_ne hle (Ne.symm hne)) (curr_le e t) (hresp t)

/-- If every reaction stage has a later one, reaction stages are unbounded. -/
private theorem exists_resp_gt {e : ℕ} (h : ∀ S, Resp e S → ∃ u, S < u ∧ Resp e u) (a : ℕ) :
    ∃ b, Resp e b ∧ a < b := by
  induction a with
  | zero => obtain ⟨u, hu, hr⟩ := h 0 (resp_zero e); exact ⟨u, hr, hu⟩
  | succ a ih =>
    obtain ⟨b, hb, hab⟩ := ih
    rcases (Nat.succ_le_of_lt hab).lt_or_eq with hlt | rfl
    · exact ⟨b, hb, hlt⟩
    · obtain ⟨u, hu, hr⟩ := h _ hb; exact ⟨u, hr, hu⟩

/-! ### The languages -/

private theorem diagonalFamily_pair_zero (e : ℕ) : diagonalFamily (Nat.pair e 0) = top e := by
  simp [diagonalFamily]

private theorem diagonalFamily_pair_succ {e s : ℕ} (hs : Resp e s) :
    diagonalFamily (Nat.pair e (s + 1)) = lower e s := by
  simp [diagonalFamily, hs]

private theorem diagonalFamily_cases (n : ℕ) :
    diagonalFamily n = top n.unpair.1 ∨
      ∃ s, Resp n.unpair.1 s ∧ diagonalFamily n = lower n.unpair.1 s := by
  unfold diagonalFamily
  split_ifs with h
  · exact .inr ⟨_, h.2, rfl⟩
  · exact .inl rfl

private theorem zero_mem_top (e : ℕ) : (e, 0) ∈ top e := ⟨rfl, by simp [Removed]⟩

private theorem zero_mem_lower (e s : ℕ) : (e, 0) ∈ lower e s := ⟨rfl, by omega, by simp [Removed]⟩

private theorem even_mem_top (e s : ℕ) : (e, 2 * s + 2) ∈ top e := ⟨rfl, by simp [Removed]⟩

/-- A marker of a later reaction lies in the language of an earlier one, but not in the top
language. -/
private theorem marker_mem_lower {e s u : ℕ} (hu : Resp e u) (hsu : s < u) :
    (e, 2 * u + 1) ∈ lower e s ∧ (e, 2 * u + 1) ∉ top e := by
  have h2 : (2 * u + 1) / 2 = u := by omega
  refine ⟨⟨rfl, by omega, fun ⟨_, _, h, _⟩ ↦ by omega⟩, fun ⟨_, h⟩ ↦ h ?_⟩
  exact ⟨by omega, by omega, by omega, by simpa only [h2] using hu⟩

/-- Below the last reaction stage `s`, the top language is the language of `s` with the point
`(e, 2s + 2)` added back. -/
private theorem mem_top_iff {e s : ℕ} (h : ∀ u, s < u → ¬Resp e u) {a : ℕ × ℕ} :
    a ∈ top e ↔ a = (e, 2 * s + 2) ∨ a ∈ lower e s := by
  have hrem : ∀ x, Removed e x x ↔ Removed e s x := fun x ↦
    ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, not_lt.1 fun hlt ↦ h _ hlt h4, h4⟩,
      fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, Nat.div_le_self _ _, h4⟩⟩
  obtain ⟨a1, a2⟩ := a
  simp only [top, lower, mem_ofPred_eq, Prod.mk.injEq, hrem]
  constructor
  · rintro ⟨rfl, hr⟩
    by_cases ha : a2 = 2 * s + 2
    · exact .inl ⟨rfl, ha⟩
    · exact .inr ⟨rfl, ha, hr⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, _, hr⟩)
    · exact ⟨rfl, fun ⟨h1, _⟩ ↦ by omega⟩
    · exact ⟨rfl, hr⟩

/-- A language of the family properly inside the top language of column `e` is the language of
its last reaction stage. -/
private theorem eq_lower_of_ssubset_top {e n : ℕ} (h : diagonalFamily n ⊂ top e) :
    ∃ s, Resp e s ∧ (∀ u, s < u → ¬Resp e u) ∧ diagonalFamily n = lower e s := by
  rcases diagonalFamily_cases n with hn | ⟨s, hs, hn⟩
  · rw [hn] at h
    have := (h.1 (zero_mem_top _)).1
    simp only at this
    exact absurd (this ▸ h) (ssubset_irrefl _)
  · rw [hn] at h ⊢
    have he : n.unpair.1 = e := (h.1 (zero_mem_lower _ _)).1
    subst he
    refine ⟨s, hs, fun u hsu hu ↦ ?_, rfl⟩
    have := marker_mem_lower hu hsu
    exact this.2 (h.1 this.1)

/-! ### Telltales -/

private theorem isTelltale_top (e : ℕ) : ∃ T, IsTelltale (range diagonalFamily) (top e) T := by
  by_cases hlast : ∃ S, Resp e S ∧ ∀ u, S < u → ¬Resp e u
  · obtain ⟨S, hS, hlast⟩ := hlast
    refine ⟨{(e, 2 * S + 2)}, finite_singleton _, singleton_subset_iff.2 (even_mem_top e S), ?_⟩
    rintro _ ⟨n, rfl⟩ hT hss
    obtain ⟨s, hs, hs', hn⟩ := eq_lower_of_ssubset_top hss
    have hsS : s = S := le_antisymm (not_lt.1 fun h ↦ hlast _ h hs) (not_lt.1 fun h ↦ hs' _ h hS)
    subst hsS
    rw [hn] at hT
    exact (singleton_subset_iff.1 hT).2.1 rfl
  · push Not at hlast
    refine ⟨∅, finite_empty, empty_subset _, ?_⟩
    rintro _ ⟨n, rfl⟩ - hss
    obtain ⟨s, hs, hs', -⟩ := eq_lower_of_ssubset_top hss
    obtain ⟨u, hu, hr⟩ := hlast s hs
    exact hs' u hu hr

private theorem isTelltale_lower {e s : ℕ} (hs : Resp e s) :
    IsTelltale (range diagonalFamily) (lower e s) ∅ := by
  refine ⟨finite_empty, empty_subset _, ?_⟩
  rintro _ ⟨n, rfl⟩ - hss
  rcases diagonalFamily_cases n with hn | ⟨s', hs', hn⟩
  · rw [hn] at hss
    have he : n.unpair.1 = e := (hss.1 (zero_mem_top _)).1
    rw [he] at hss
    exact (hss.1 (even_mem_top e s)).2.1 rfl
  · rw [hn] at hss
    have he : n.unpair.1 = e := (hss.1 (zero_mem_lower _ _)).1
    rw [he] at hs' hss
    rcases lt_trichotomy s' s with hlt | rfl | hlt
    · have := marker_mem_lower hs hlt
      have hm := hss.1 this.1
      exact hm.2.2 ⟨by omega, by omega, by omega, by
        rwa [show (2 * s + 1) / 2 = s by omega]⟩
    · exact ssubset_irrefl _ hss
    · have hm : (e, 2 * s + 2) ∈ lower e s' := ⟨rfl, by omega, fun ⟨h, _⟩ ↦ by omega⟩
      exact (hss.1 hm).2.1 rfl

/-- Every language of `diagonalFamily` has a finite telltale. -/
theorem exists_isTelltale_diagonalFamily (n : ℕ) :
    ∃ T, IsTelltale (range diagonalFamily) (diagonalFamily n) T := by
  rcases diagonalFamily_cases n with hn | ⟨s, hs, hn⟩
  · rw [hn]; exact isTelltale_top _
  · rw [hn]; exact ⟨_, isTelltale_lower hs⟩

/-- The range of `diagonalFamily` is identifiable in the limit, by a possibly noncomputable
learner. -/
theorem identifiable_range_diagonalFamily : Identifiable (range diagonalFamily) :=
  identifiable_iff.2 ⟨countable_range _, by
    rintro _ ⟨n, rfl⟩; exact exists_isTelltale_diagonalFamily n⟩

/-- Every language of `diagonalFamily` is nonempty. -/
theorem diagonalFamily_nonempty (n : ℕ) : (diagonalFamily n).Nonempty := by
  rcases diagonalFamily_cases n with hn | ⟨s, -, hn⟩ <;> rw [hn]
  exacts [⟨_, zero_mem_top _⟩, ⟨_, zero_mem_lower _ _⟩]

/-! ### Uniform decidability -/

private theorem primrec_enum : Primrec fun p : ℕ × ℕ × ℕ ↦ Enum p.1 p.2.1 p.2.2 :=
  Primrec.option_isSome.comp <| Code.primrec_evaln.comp <|
    ((Primrec.fst.comp Primrec.snd).pair ((Primrec.ofNat Code).comp Primrec.fst)).pair <|
      Primrec.encode.comp <| (Primrec₂.natPair.comp Primrec.fst (Primrec.const 0)).pair <|
        Primrec.fst.pair (Primrec.snd.comp Primrec.snd)

private theorem primrec_curr : Primrec₂ curr :=
  (Primrec.nat_rec (f := fun _ : ℕ ↦ 0)
    (g := fun e (p : ℕ × ℕ) ↦ bif Enum e (p.1 + 1) (2 * p.2 + 2) then p.1 + 1 else p.2)
    (Primrec.const 0) <| Primrec.cond
      (primrec_enum.comp <| Primrec.fst.pair <|
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair <|
          Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).of_eq
    fun _ _ ↦ rfl

variable {β : Type*} [Primcodable β]

private theorem computablePred_resp {f g : β → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun q ↦ Resp (f q) (g q) :=
  (ComputablePred.nat_le hg (primrec_curr.to_comp.comp hf hg)).of_eq fun _ ↦
    ⟨fun h ↦ le_antisymm (curr_le _ _) h, fun h ↦ h.symm.le⟩

private theorem computablePred_removed {f g h : β → ℕ} (hf : Computable f) (hg : Computable g)
    (hh : Computable h) : ComputablePred fun q ↦ Removed (f q) (g q) (h q) :=
  have hdiv : Computable fun q ↦ h q / 2 := Primrec.nat_div.to_comp.comp hh (Computable.const 2)
  (ForMathlib.ComputablePred.and
    (ComputablePred.eq (Primrec.nat_mod.to_comp.comp hh (Computable.const 2)) (Computable.const 1))
    (ForMathlib.ComputablePred.and (ComputablePred.nat_lt (Computable.const 0) hdiv)
      (ForMathlib.ComputablePred.and (ComputablePred.nat_le hdiv hg)
        (computablePred_resp hf hdiv)))).of_eq fun _ ↦ Iff.rfl

/-- `diagonalFamily` is uniformly decidable. -/
theorem uniformlyDecidable_diagonalFamily : UniformlyDecidable diagonalFamily := by
  have he : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.fst)
  have hk : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.1.unpair.2 - 1 :=
    Primrec.nat_sub.to_comp.comp (Computable.snd.comp (Computable.unpair.comp Computable.fst))
      (Computable.const 1)
  have hx : Computable fun p : ℕ × (ℕ × ℕ) ↦ p.2.2 := Computable.snd.comp Computable.snd
  have hc : ComputablePred fun p : ℕ × (ℕ × ℕ) ↦
      0 < p.1.unpair.2 ∧ Resp p.1.unpair.1 (p.1.unpair.2 - 1) :=
    ForMathlib.ComputablePred.and
      (ComputablePred.nat_lt (Computable.const 0)
        (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
      (computablePred_resp he hk)
  refine (ForMathlib.ComputablePred.and
    (ComputablePred.eq (Computable.fst.comp Computable.snd) he) <|
    ForMathlib.ComputablePred.and
      (hc.imp <| ForMathlib.ComputablePred.and
        (ComputablePred.eq hx (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) hk) (Computable.const 2))).not
        (computablePred_removed he hk hx).not)
      (hc.not.imp (computablePred_removed he hx hx).not)).of_eq fun p ↦ ?_
  unfold diagonalFamily
  split_ifs with h <;> simp [h, top, lower]

/-! ### No uniformly r.e. telltales -/

/-- `diagonalFamily` has no uniformly r.e. family of telltales: column `e` defeats the `e`-th
candidate at the index `Nat.pair e 0`. -/
theorem not_exists_rePred_isTelltale_diagonalFamily :
    ¬∃ T : ℕ → Set (ℕ × ℕ), (REPred fun p : ℕ × (ℕ × ℕ) => p.2 ∈ T p.1) ∧
      ∀ n, IsTelltale (range diagonalFamily) (diagonalFamily n) (T n) := by
  rintro ⟨T, hT, htell⟩
  obtain ⟨c, hc⟩ := rePred_iff_exists_code.1 hT
  set e := encode c
  have hcode : ofNat Code e = c := ofNat_encode c
  -- The section at `pair e 0` is read off `Enum`.
  have henum : ∀ s y, Enum e s y → (e, y) ∈ T (Nat.pair e 0) := fun s y h ↦ by
    rw [hc (Nat.pair e 0, (e, y)), Part.dom_iff_mem]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    rw [hcode] at hx
    exact ⟨x, Code.evaln_sound hx⟩
  have hmem : ∀ y, (e, y) ∈ T (Nat.pair e 0) → ∃ k, ∀ s, k ≤ s → Enum e s y := fun y h ↦ by
    rw [hc (Nat.pair e 0, (e, y)), Part.dom_iff_mem] at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 hx
    refine ⟨k, fun s hks ↦ Option.isSome_iff_exists.2 ⟨x, ?_⟩⟩
    rw [hcode]
    exact Code.evaln_mono hks hk
  obtain ⟨hfin, hsub, hmin⟩ := htell (Nat.pair e 0)
  rw [diagonalFamily_pair_zero] at hsub hmin
  by_cases hlast : ∃ S, Resp e S ∧ ∀ u, S < u → ¬Resp e u
  · -- Finitely many reactions: the section lies inside the language of the last one.
    obtain ⟨S, hS, hlast⟩ := hlast
    have hnot : (e, 2 * S + 2) ∉ T (Nat.pair e 0) := fun h ↦ by
      obtain ⟨k, hk⟩ := hmem _ h
      have hcurr : curr e (max k S) = S :=
        curr_eq hS (le_max_right _ _) fun u hu _ ↦ hlast u hu
      refine hlast (max k S + 1) (by omega) (resp_succ_iff.2 ?_)
      rw [hcurr]
      exact hk _ (by omega)
    refine hmin _ ⟨_, diagonalFamily_pair_succ hS⟩ (fun a ha ↦ ?_) ?_
    · rcases (mem_top_iff hlast).1 (hsub ha) with rfl | h
      · exact absurd ha hnot
      · exact h
    · refine ⟨fun a ha ↦ (mem_top_iff hlast).2 (.inr ha), fun h ↦ ?_⟩
      exact (h (even_mem_top e S)).2.1 rfl
  · -- Infinitely many reactions: the section is infinite.
    push Not at hlast
    have hinf : {s | Resp e s}.Infinite := infinite_of_forall_exists_gt fun a ↦
      let ⟨b, hb, hab⟩ := exists_resp_gt hlast a; ⟨b, hb, hab⟩
    refine ((hinf.image (f := fun x : ℕ ↦ ((e, 2 * x + 2) : ℕ × ℕ))
      fun a _ b _ h ↦ by simpa using h).mono ?_).elim hfin
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hsu, hu⟩ := hlast s hs
    -- The next reaction after `s` enumerated `(e, 2s + 2)`.
    classical
    let v := Nat.find (⟨u, hsu, hu⟩ : ∃ u, s < u ∧ Resp e u)
    have hv : s < v ∧ Resp e v := Nat.find_spec (⟨u, hsu, hu⟩ : ∃ u, s < u ∧ Resp e u)
    obtain ⟨m, hm⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
    have hcurr : curr e m = s := curr_eq hs (by omega) fun w hw hwm hr ↦
      Nat.find_min (⟨u, hsu, hu⟩ : ∃ u, s < u ∧ Resp e u) (by omega : w < v) ⟨hw, hr⟩
    have := resp_succ_iff.1 (hm ▸ hv.2)
    rw [hcurr] at this
    exact henum _ _ this

/-- No partial computable learner identifies `diagonalFamily` by indices: by
`effectivelyIdentifiable_iff`, it would have uniformly r.e. telltales. Its range is still
identifiable by a noncomputable learner (`identifiable_range_diagonalFamily`). Texts here may
contain pauses. -/
theorem not_effectivelyIdentifiable_diagonalFamily : ¬EffectivelyIdentifiable diagonalFamily :=
  fun h ↦ not_exists_rePred_isTelltale_diagonalFamily <|
    (effectivelyIdentifiable_iff uniformlyDecidable_diagonalFamily).mp h

/-- No partial computable learner identifies `diagonalFamily` by indices even on texts without
pauses, since such a learner would give one for all texts. This strengthens
`not_effectivelyIdentifiable_diagonalFamily`. -/
theorem not_effectivelyIdentifiableWithoutPauses_diagonalFamily :
    ¬EffectivelyIdentifiableWithoutPauses diagonalFamily :=
  fun h ↦ not_effectivelyIdentifiable_diagonalFamily <|
    h.effectivelyIdentifiable

end Cslib.MachineLearning.InductiveInference
