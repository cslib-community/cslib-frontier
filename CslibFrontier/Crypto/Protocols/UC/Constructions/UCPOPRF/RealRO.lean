/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.RealGhost
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Real-Side Random-Oracle Commutation for `3HashTDH` UC POPRF

This module proves invariant preservation (`realU_keep_ro_*`) and step commutation
(`realU_step_ro_*`, `realU_step_internal_hashOut`) between the real-side `poprfRO` function-table
handler `stepROFn` and the `usedLog`-dropping unified random-oracle kernel `unifiedNoUsedRO` across
all four `POPRFROQuery` domains (`hashGroup`, `hashInfo`, `hashChal`, `hashOut`).

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.realU_keep_ro_hashGroup`,
  `Cslib.Crypto.Protocols.UC.POPRF.realU_keep_ro_hashInfo`,
  `Cslib.Crypto.Protocols.UC.POPRF.realU_keep_ro_hashChal`,
  `Cslib.Crypto.Protocols.UC.POPRF.realU_keep_ro_hashOut`
* `Cslib.Crypto.Protocols.UC.POPRF.realU_step_ro_hashGroup`,
  `Cslib.Crypto.Protocols.UC.POPRF.realU_step_ro_hashInfo`,
  `Cslib.Crypto.Protocols.UC.POPRF.realU_step_ro_hashChal`,
  `Cslib.Crypto.Protocols.UC.POPRF.realU_step_ro_hashOut`,
  `Cslib.Crypto.Protocols.UC.POPRF.realU_step_internal_hashOut`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (`IdenticalUntilBad`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Invariant preservation on `poprfRO` queries -/

/-- `RealUInv` is preserved by `stepROFn` on `.hashGroup d' x`. -/
theorem realU_keep_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    {v : POPRFROValue} {ro' : POPRFROQuery F → Option POPRFROValue}
    (hm : (v, ro') ∈ (stepROFn F outBits κ (.hashGroup d' x) g.st.2).support) :
    RealUInv F C d k { g with st := (g.st.1, ro') } := by
  classical
  cases hro : g.st.2 (.hashGroup d' x) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ g.st.2 (.hashGroup d' x) v₀ hro] at hm
    supp_cases hm
    exact hinv
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ g.st.2 (.hashGroup d' x) hro] at hm
    simp only [poprfROSample, sampleUnitElem, ProbComp.eval_uniform, pmf_norm] at hm
    supp_cases hm with ⟨t, -, heq⟩
    cases heq
    have hkeep : ∀ x' t', realH1Of F d g.st.2 x' = some t' →
        realH1Of F d (Function.update g.st.2 (.hashGroup d' x)
          (some (.groupElem (F.encode d' (t • F.generator d'))))) x' = some t' := by
      intro x' t' ht'
      by_cases hq : (POPRFROQuery.hashGroup d x' : POPRFROQuery F) = .hashGroup d' x
      · cases hq
        simp [realH1Of, hro] at ht'
      · simp only [realH1Of, Function.update_of_ne hq]
        exact ht'
    have h3eq := realH3Of_update_other F d g.st.2 (.hashGroup d' x) (fun _ h => by cases h)
      (some (.groupElem (F.encode d' (t • F.generator d'))))
    refine { hinv with
      h1_inv := fun x' v' h => by
        dsimp only at h
        by_cases hq : (POPRFROQuery.hashGroup d x' : POPRFROQuery F) = .hashGroup d' x
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨t, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.h1_inv x' v' h
      h1Other_inv := fun d'' x' v' hne h => by
        dsimp only at h
        by_cases hq : (POPRFROQuery.hashGroup d'' x' : POPRFROQuery F) = .hashGroup d' x
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨_, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.h1Other_inv d'' x' v' hne h
      h3_inv := fun info' v' h =>
        hinv.h3_inv info' v' ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      h3Other_inv := fun d'' info' v' hne h =>
        hinv.h3Other_inv d'' info' v' hne
          ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      hChal_inv := fun y b a t1 t2 v' h =>
        hinv.hChal_inv y b a t1 t2 v'
          ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      hChalOther_inv := fun d'' y b a t1 t2 v' hne h =>
        hinv.hChalOther_inv d'' y b a t1 t2 v' hne
          ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      directH2_inv := fun x' info' u' y h => by
        dsimp only
        rw [Function.update_of_ne (by rintro ⟨⟩)]
        exact hinv.directH2_inv x' info' u' y h
      h2_inv := fun x' info' u' v' h => by
        dsimp only at h ⊢
        rw [h3eq]
        rw [Function.update_of_ne (by rintro ⟨⟩)] at h
        obtain ⟨y, rfl, h1 | ⟨h0, t', m', ht', hm', hkm, hu⟩ | ⟨h0, h1', hu, hs1, hs3⟩⟩ :=
          hinv.h2_inv x' info' u' v' h
        · exact ⟨y, rfl, Or.inl h1⟩
        · exact ⟨y, rfl, Or.inr (Or.inl ⟨h0, t', m', hkeep _ _ ht', hm', hkm, hu⟩)⟩
        · cases h0r : realH1Of F d g.st.2 x' with
          | none => simp [h0r] at hs1
          | some t' =>
            have hs1' : (realH1Of F d (Function.update g.st.2 (.hashGroup d' x)
                (some (.groupElem (F.encode d' (t • F.generator d'))))) x').isSome = true := by
              rw [hkeep _ _ h0r]
              rfl
            exact ⟨y, rfl, Or.inr (Or.inr ⟨h0, h1', hu, hs1', hs3⟩)⟩
      pending_inv := fun sess hp => by
        obtain ⟨r, hr, t', ht', hm'⟩ := hinv.pending_inv sess hp
        exact ⟨r, hr, t', hkeep _ _ ht', hm'⟩
      honest_resp := fun h01 resp hresp => by
        obtain ⟨sess, r, t', m', hp, hi, hr, ht', hm', hkm, he⟩ := hinv.honest_resp h01 resp hresp
        exact ⟨sess, r, t', m', hp, hi, hr, hkeep _ _ ht', h3eq ▸ hm', hkm, he⟩ }

/-- `RealUInv` is preserved by `stepROFn` on `.hashInfo d' info`. -/
theorem realU_keep_ro_hashInfo (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (info : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    {v : POPRFROValue} {ro' : POPRFROQuery F → Option POPRFROValue}
    (hm : (v, ro') ∈ (stepROFn F outBits κ (.hashInfo d' info) g.st.2).support) :
    RealUInv F C d k { g with st := (g.st.1, ro') } := by
  classical
  cases hro : g.st.2 (.hashInfo d' info) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ g.st.2 (.hashInfo d' info) v₀ hro] at hm
    supp_cases hm
    exact hinv
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ g.st.2 (.hashInfo d' info) hro] at hm
    simp only [poprfROSample, ProbComp.eval_uniform, pmf_norm] at hm
    supp_cases hm with ⟨m, -, heq⟩
    cases heq
    have hkeep : ∀ info' m', realH3Of F d g.st.2 info' = some m' →
        realH3Of F d (Function.update g.st.2 (.hashInfo d' info) (some (.scalar m.val))) info' =
          some m' := by
      intro info' m' hm'
      by_cases hq : (POPRFROQuery.hashInfo d info' : POPRFROQuery F) = .hashInfo d' info
      · cases hq
        simp [realH3Of, hro] at hm'
      · simp only [realH3Of, Function.update_of_ne hq]
        exact hm'
    have h1eq := realH1Of_update_other F d g.st.2 (.hashInfo d' info) (fun _ h => by cases h)
      (some (.scalar m.val))
    refine { hinv with
      h1_inv := fun x' v' h =>
        hinv.h1_inv x' v' ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      h1Other_inv := fun d'' x' v' hne h =>
        hinv.h1Other_inv d'' x' v' hne
          ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      h3_inv := fun info' v' h => by
        dsimp only at h
        by_cases hq : (POPRFROQuery.hashInfo d info' : POPRFROQuery F) = .hashInfo d' info
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨m, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.h3_inv info' v' h
      h3Other_inv := fun d'' info' v' hne h => by
        dsimp only at h
        by_cases hq : (POPRFROQuery.hashInfo d'' info' : POPRFROQuery F) = .hashInfo d' info
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨_, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.h3Other_inv d'' info' v' hne h
      hChal_inv := fun y b a t1 t2 v' h =>
        hinv.hChal_inv y b a t1 t2 v'
          ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      hChalOther_inv := fun d'' y b a t1 t2 v' hne h =>
        hinv.hChalOther_inv d'' y b a t1 t2 v' hne
          ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      directH2_inv := fun x' info' u' y h => by
        dsimp only
        rw [Function.update_of_ne (by rintro ⟨⟩)]
        exact hinv.directH2_inv x' info' u' y h
      h2_inv := fun x' info' u' v' h => by
        dsimp only at h ⊢
        rw [h1eq]
        rw [Function.update_of_ne (by rintro ⟨⟩)] at h
        obtain ⟨y, rfl, h1 | ⟨h0, t', m', ht', hm', hkm, hu⟩ | ⟨h0, h1', hu, hs1, hs3⟩⟩ :=
          hinv.h2_inv x' info' u' v' h
        · exact ⟨y, rfl, Or.inl h1⟩
        · exact ⟨y, rfl, Or.inr (Or.inl ⟨h0, t', m', ht', hkeep _ _ hm', hkm, hu⟩)⟩
        · cases h0r : realH3Of F d g.st.2 info' with
          | none => simp [h0r] at hs3
          | some m' =>
            have hs3' : (realH3Of F d (Function.update g.st.2 (.hashInfo d' info)
                (some (.scalar m.val))) info').isSome = true := by
              rw [hkeep _ _ h0r]
              rfl
            exact ⟨y, rfl, Or.inr (Or.inr ⟨h0, h1', hu, hs1, hs3'⟩)⟩
      pending_inv := fun sess hp => by
        dsimp only
        rw [h1eq]
        exact hinv.pending_inv sess hp
      honest_resp := fun h01 resp hresp => by
        obtain ⟨sess, r, t', m', hp, hi, hr, ht', hm', hkm, he⟩ := hinv.honest_resp h01 resp hresp
        exact ⟨sess, r, t', m', hp, hi, hr, h1eq ▸ ht', hkeep _ _ hm', hkm, he⟩ }

/-- `RealUInv` is preserved by `stepROFn` on `.hashChal d' ...`. -/
theorem realU_keep_ro_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d))
    (y b a t1 t2 : List Bool) (g : RealGhost F) (hinv : RealUInv F C d k g)
    {v : POPRFROValue} {ro' : POPRFROQuery F → Option POPRFROValue}
    (hm : (v, ro') ∈ (stepROFn F outBits κ (.hashChal d' y b a t1 t2) g.st.2).support) :
    RealUInv F C d k { g with st := (g.st.1, ro') } := by
  classical
  cases hro : g.st.2 (.hashChal d' y b a t1 t2) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ g.st.2 _ v₀ hro] at hm
    supp_cases hm
    exact hinv
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ g.st.2 _ hro] at hm
    simp only [poprfROSample, ProbComp.eval_uniform, pmf_norm] at hm
    supp_cases hm with ⟨c, -, heq⟩
    cases heq
    have h1eq := realH1Of_update_other F d g.st.2 (.hashChal d' y b a t1 t2)
      (fun _ h => by cases h) (some (.scalar c.val))
    have h3eq := realH3Of_update_other F d g.st.2 (.hashChal d' y b a t1 t2)
      (fun _ h => by cases h) (some (.scalar c.val))
    refine { hinv with
      h1_inv := fun x' v' h =>
        hinv.h1_inv x' v' ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      h1Other_inv := fun d'' x' v' hne h =>
        hinv.h1Other_inv d'' x' v' hne
          ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      h3_inv := fun info' v' h =>
        hinv.h3_inv info' v' ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      h3Other_inv := fun d'' info' v' hne h =>
        hinv.h3Other_inv d'' info' v' hne
          ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
      hChal_inv := fun y' b' a' t1' t2' v' h => by
        dsimp only at h
        by_cases hq :
            (POPRFROQuery.hashChal d y' b' a' t1' t2' : POPRFROQuery F) = .hashChal d' y b a t1 t2
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨c, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.hChal_inv y' b' a' t1' t2' v' h
      hChalOther_inv := fun d'' y' b' a' t1' t2' v' hne h => by
        dsimp only at h
        by_cases hq :
            (POPRFROQuery.hashChal d'' y' b' a' t1' t2' : POPRFROQuery F) =
              .hashChal d' y b a t1 t2
        · cases hq
          simp only [Function.update_self, Option.some.injEq] at h
          exact ⟨_, h.symm⟩
        · rw [Function.update_of_ne hq] at h
          exact hinv.hChalOther_inv d'' y' b' a' t1' t2' v' hne h
      directH2_inv := fun x' info' u' y' h => by
        dsimp only
        rw [Function.update_of_ne (by rintro ⟨⟩)]
        exact hinv.directH2_inv x' info' u' y' h
      h2_inv := fun x' info' u' v' h => by
        dsimp only at h ⊢
        rw [h1eq, h3eq]
        rw [Function.update_of_ne (by rintro ⟨⟩)] at h
        exact hinv.h2_inv x' info' u' v' h
      pending_inv := fun sess hp => by
        dsimp only
        rw [h1eq]
        exact hinv.pending_inv sess hp
      honest_resp := fun h01 resp hresp => by
        dsimp only
        rw [h1eq, h3eq]
        exact hinv.honest_resp h01 resp hresp }

open Classical in
private theorem realU_keep_ro_hashOut_none_direct (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x info u : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) (y : ℕ) :
    RealUInv F C d k (realGhostUpdate F C d (.hashOut x info u) (.digest y)
      (g.st.1, Function.update g.st.2 (.hashOut x info u) (some (.digest y))) g) := by
  have h1eq := realH1Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h)
    (some (.digest y))
  have h3eq := realH3Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h)
    (some (.digest y))
  simp only [realGhostUpdate]
  refine { hinv with
    h1_inv := fun x' v' h =>
      hinv.h1_inv x' v' ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    h1Other_inv := fun d'' x' v' hne h =>
      hinv.h1Other_inv d'' x' v' hne
        ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    h3_inv := fun info' v' h =>
      hinv.h3_inv info' v' ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    h3Other_inv := fun d'' info' v' hne h =>
      hinv.h3Other_inv d'' info' v' hne
        ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    hChal_inv := fun y' b' a' t1' t2' v' h =>
      hinv.hChal_inv y' b' a' t1' t2' v'
        ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    hChalOther_inv := fun d'' y' b' a' t1' t2' v' hne h =>
      hinv.hChalOther_inv d'' y' b' a' t1' t2' v' hne
        ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    directH2_inv := fun x' info' u' y' h => by
      dsimp only at h ⊢
      by_cases hp :
          ({ input := x', info := info', elem := u' } : H2Key) =
            { input := x, info := info, elem := u }
      · cases hp
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨by simp, fun hn => by simp [hn]⟩
      · rw [Function.update_of_ne hp] at h
        have hne : (POPRFROQuery.hashOut x' info' u' : POPRFROQuery F) ≠ .hashOut x info u := by
          intro h'
          cases h'
          exact hp rfl
        rw [Function.update_of_ne hne]
        refine ⟨(hinv.directH2_inv _ _ _ _ h).1, fun hn => ?_⟩
        obtain ⟨hxMem, hiMem⟩ := (hinv.directH2_inv _ _ _ _ h).2 hn
        split_ifs
        · exact ⟨List.mem_cons_of_mem _ hxMem, List.mem_cons_of_mem _ hiMem⟩
        · exact ⟨hxMem, hiMem⟩
    h2_inv := fun x' info' u' v' h => by
      dsimp only at h ⊢
      rw [h1eq, h3eq]
      by_cases hp :
          ({ input := x', info := info', elem := u' } : H2Key) =
            { input := x, info := info, elem := u }
      · cases hp
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨y, rfl, Or.inl (by simp)⟩
      · have hne : (POPRFROQuery.hashOut x' info' u' : POPRFROQuery F) ≠ .hashOut x info u := by
          intro h'
          cases h'
          exact hp rfl
        rw [Function.update_of_ne hne] at h
        obtain ⟨y', rfl, hor⟩ := hinv.h2_inv x' info' u' v' h
        refine ⟨y', rfl, hor.imp_left fun h' => ?_⟩
        rwa [Function.update_of_ne hp]
    pending_inv := fun sess hp => by
      dsimp only
      rw [h1eq]
      exact hinv.pending_inv sess hp
    honest_resp := fun h01 resp hresp => by
      dsimp only
      rw [h1eq, h3eq]
      exact hinv.honest_resp h01 resp hresp }

open Classical in
private theorem realU_keep_ro_hashOut_none_internal (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x info u : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    (hro : g.st.2 (.hashOut x info u) = none) (y : ℕ)
    (hInt : ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, ∃ m : ZMod (F.order d),
        realH1Of F d g.st.2 x = some t ∧ realH3Of F d g.st.2 info = some m ∧
        k + m ≠ 0 ∧ u = F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ (∃ u0, decodeDLogWord F d u = some u0 ∧ u0 ≠ 0) ∧
        (realH1Of F d g.st.2 x).isSome = true ∧ (realH3Of F d g.st.2 info).isSome = true)) :
    RealUInv F C d k { g with st := (g.st.1,
      Function.update g.st.2 (.hashOut x info u) (some (.digest y))) } := by
  have h1eq := realH1Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h)
    (some (.digest y))
  have h3eq := realH3Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h)
    (some (.digest y))
  refine { hinv with
    h1_inv := fun x' v' h =>
      hinv.h1_inv x' v' ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    h1Other_inv := fun d'' x' v' hne h =>
      hinv.h1Other_inv d'' x' v' hne
        ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    h3_inv := fun info' v' h =>
      hinv.h3_inv info' v' ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    h3Other_inv := fun d'' info' v' hne h =>
      hinv.h3Other_inv d'' info' v' hne
        ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    hChal_inv := fun y' b' a' t1' t2' v' h =>
      hinv.hChal_inv y' b' a' t1' t2' v'
        ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    hChalOther_inv := fun d'' y' b' a' t1' t2' v' hne h =>
      hinv.hChalOther_inv d'' y' b' a' t1' t2' v' hne
        ((Function.update_of_ne (by rintro ⟨⟩) _ _).symm.trans h)
    directH2_inv := fun x' info' u' y' h => by
      dsimp only at h ⊢
      have hne : (POPRFROQuery.hashOut x' info' u' : POPRFROQuery F) ≠ .hashOut x info u := by
        intro h'
        cases h'
        rw [(hinv.directH2_inv _ _ _ _ h).1] at hro
        cases hro
      rw [Function.update_of_ne hne]
      exact hinv.directH2_inv x' info' u' y' h
    h2_inv := fun x' info' u' v' h => by
      dsimp only at h ⊢
      rw [h1eq, h3eq]
      by_cases hq : (POPRFROQuery.hashOut x' info' u' : POPRFROQuery F) = .hashOut x info u
      · cases hq
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨y, rfl, Or.inr hInt⟩
      · rw [Function.update_of_ne hq] at h
        exact hinv.h2_inv x' info' u' v' h
    pending_inv := fun sess hp => by
      dsimp only
      rw [h1eq]
      exact hinv.pending_inv sess hp
    honest_resp := fun h01 resp hresp => by
      dsimp only
      rw [h1eq, h3eq]
      exact hinv.honest_resp h01 resp hresp }

/-- `RealUInv` is preserved by `stepROFn` on `.hashOut x info u` (direct or internal). -/
theorem realU_keep_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x info u : List Bool)
    (isDirect : Bool) (g : RealGhost F) (hinv : RealUInv F C d k g)
    {v : POPRFROValue} {ro' : POPRFROQuery F → Option POPRFROValue}
    (hm : (v, ro') ∈ (stepROFn F outBits κ (.hashOut x info u) g.st.2).support)
    (hInt : isDirect = false →
      ((0 : Fin 2) ∉ C ∧ ∃ t : (ZMod (F.order d))ˣ, ∃ m : ZMod (F.order d),
        realH1Of F d g.st.2 x = some t ∧ realH3Of F d g.st.2 info = some m ∧
        k + m ≠ 0 ∧ u = F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ (∃ u0, decodeDLogWord F d u = some u0 ∧ u0 ≠ 0) ∧
        (realH1Of F d g.st.2 x).isSome = true ∧ (realH3Of F d g.st.2 info).isSome = true)) :
    RealUInv F C d k
      (if isDirect then realGhostUpdate F C d (.hashOut x info u) v (g.st.1, ro') g
       else { g with st := (g.st.1, ro') }) := by
  classical
  cases hro : g.st.2 (.hashOut x info u) with
  | some v₀ =>
    rw [stepROFn, RandomOracle.answer_of_some _ g.st.2 (.hashOut x info u) v₀ hro] at hm
    supp_cases hm
    cases isDirect with
    | false => exact hinv
    | true =>
      obtain ⟨y, rfl, -⟩ := hinv.h2_inv x info u v hro
      have hupd : Function.update g.st.2 (.hashOut x info u) (some (.digest y)) = g.st.2 :=
        Function.update_eq_self_iff.mpr hro.symm
      simpa only [↓reduceIte, hupd] using
        realU_keep_ro_hashOut_none_direct F C d k x info u g hinv y
  | none =>
    rw [stepROFn, RandomOracle.answer_of_none _ g.st.2 (.hashOut x info u) hro] at hm
    simp only [poprfROSample, pmf_norm] at hm
    supp_cases hm with ⟨y, -, heq⟩
    obtain ⟨hv, hro'⟩ := heq
    rw [hv, hro']
    cases isDirect with
    | true =>
      simpa only [↓reduceIte] using realU_keep_ro_hashOut_none_direct F C d k x info u g hinv y
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        realU_keep_ro_hashOut_none_internal F C d k x info u g hinv hro y (hInt rfl)

/-! ### Step commutation for `poprfRO` queries and internal `hashOut` -/

private theorem realU_step_ro_hashGroup_eq (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsedRO F outBits κ C d k (.hashGroup d x) e) =
      (stepROFn F outBits κ (.hashGroup d x) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  rw [realUKernel, PMF.bind_bind]
  simp only [PMF.bind_map, unifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, Function.comp_def,
    stepROFn, poprfROSample, sampleUnitElem, pmf_norm]
  cases hro : g.st.2 (.hashGroup d x) with
  | some v =>
    obtain ⟨t, rfl⟩ := hinv.h1_inv x v hro
    have ht0 : realH1Of F d g.st.2 x = some t := realH1Of_encode F d g.st.2 x t hro
    rw [RandomOracle.answer_of_some _ g.st.2 (.hashGroup d x) _ hro]
    simp only [PMF.pure_bind, realUKernel, PMF.map_bind, PMF.map_comp, Function.comp_def]
    peel_binds h1'
    have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
    peel_binds h3'
    change PMF.map _ (stepH1Fn F d x h1') = _
    rw [stepH1Fn, RandomOracle.answer_of_some _ h1' x t ht', PMF.pure_map]
    rfl
  | none =>
    have ht0 : realH1Of F d g.st.2 x = none := by simp [realH1Of, hro]
    have hupd : ∀ t : (ZMod (F.order d))ˣ,
        realH1Of F d (Function.update g.st.2 (.hashGroup d x)
          (some (.groupElem (F.encode d (t • F.generator d))))) =
        Function.update (realH1Of F d g.st.2) x (some t) := fun t => by
      funext x'
      by_cases hx : x' = x
      · subst hx; rw [Function.update_self]
        exact realH1Of_encode F d _ x' t (Function.update_self _ _ _)
      · have hne : (POPRFROQuery.hashGroup d x' : POPRFROQuery F) ≠ .hashGroup d x := by
          intro h; cases h; exact hx rfl
        simp [realH1Of, Function.update, hne, hx]
    have h3eq : ∀ t : (ZMod (F.order d))ˣ,
        realH3Of F d (Function.update g.st.2 (.hashGroup d x)
          (some (.groupElem (F.encode d (t • F.generator d))))) = realH3Of F d g.st.2 :=
      fun _ => realH3Of_update_other F d g.st.2 (.hashGroup d x) (fun _ h => by cases h) _
    have hsame : ∀ h1' h3' v, realToUnified F C d k { g with st := (g.st.1,
        Function.update g.st.2 (.hashGroup d x) (some v)) } h1' h3' =
        realToUnified F C d k g h1' h3' := fun h1' h3' v =>
      POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl
        (realToUnified_h1Other_update_ne F C d k g h1' h3' _ _ fun d'' _ hdd h => by
          cases h; simp at hdd)
        rfl
        (realToUnified_h3Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h)
        rfl
        (realHChalOf_update_other F d g.st.2 (.hashGroup d x) (fun _ _ _ _ _ h => by cases h) _)
        (realToUnified_hChalOther_update_ne F C d k g h1' h3' _ _ fun _ _ _ _ _ _ _ h => by cases h)
        (realToUnified_table_update_nonHashOut F C d k g h1' h3' _ _ fun _ _ _ h => by cases h)
    trans ((preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' =>
        stepH1Fn F d x h1').bind fun (t, h1'') =>
          (preH3 F d g.h2Infos (realH3Of F d g.st.2)).map fun h3' =>
            (.groupElem (F.encode d (t • F.generator d)), realToUnified F C d k g h1'' h3')
    · trans (preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' =>
        (preH3 F d g.h2Infos (realH3Of F d g.st.2)).bind fun h3' =>
          (stepH1Fn F d x h1').map fun (t, h1'') =>
            (.groupElem (F.encode d (t • F.generator d)), realToUnified F C d k g h1'' h3')
      · peel_binds h1'; peel_binds h3'
        rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
        have htr := stepH1Fn_realToUnified F C d k g hinv h1'_mem h3' x fun t s =>
          PMF.pure (POPRFROValue.groupElem (F.encode d (t • F.generator d)), s)
        exact (congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl)).trans
          (htr.trans (congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl)))
      · pmf_swap
    · dsimp only [preH1, stepH1Fn]
      rw [RandomOracle.answerList_bind_answer,
        RandomOracle.answer_of_none _ g.st.2 (.hashGroup d x) hro,
        RandomOracle.answer_of_none _ _ x ht0]
      simp only [realUKernel, preH1, ProbComp.eval_uniform, pmf_norm, hupd, h3eq, hsame]

/-- Step commutation for `stepROFn` on `.hashGroup d' x`. -/
theorem realU_step_ro_hashGroup (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsedRO F outBits κ C d k (.hashGroup d' x) e) =
      (stepROFn F outBits κ (.hashGroup d' x) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst heq
    exact realU_step_ro_hashGroup_eq F outBits κ C d' k x g hinv
  · have hne : d' ≠ d := fun h => hdd (by simp [h])
    rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, unifiedNoUsedRO, hdd, Bool.false_eq_true, ↓reduceIte,
      Function.comp_def, stepROFn, stepH1OtherFn, poprfROSample, sampleUnitElem, pmf_norm]
    cases hro : g.st.2 (.hashGroup d' x) with
    | some v =>
      obtain ⟨w, rfl⟩ := hinv.h1Other_inv d' x v hne hro
      have hho : ∀ h1' h3', (realToUnified F C d k g h1' h3').h1Other (.hashGroup d' x) = some w :=
        fun _ _ => by simp only [realToUnified, hdd, Bool.false_eq_true, ↓reduceIte, hro,
          Option.bind_some]
      rw [RandomOracle.answer_of_some _ g.st.2 (.hashGroup d' x) _ hro]
      simp only [PMF.pure_bind, realUKernel, PMF.map_bind, PMF.map_comp, Function.comp_def]
      peel_binds h1'
      peel_binds h3'
      rw [RandomOracle.answer_of_some _ _ _ w (hho h1' h3'), PMF.pure_map]
    | none =>
      have hho : ∀ h1' h3', (realToUnified F C d k g h1' h3').h1Other (.hashGroup d' x) = none :=
        fun _ _ => by simp only [realToUnified, hdd, Bool.false_eq_true, ↓reduceIte, hro,
          Option.bind_none]
      have h1eq : ∀ t : (ZMod (F.order d'))ˣ,
          realH1Of F d (Function.update g.st.2 (.hashGroup d' x)
            (some (.groupElem (F.encode d' (t • F.generator d'))))) = realH1Of F d g.st.2 :=
        fun _ => realH1Of_update_other F d g.st.2 (.hashGroup d' x)
          (fun _ h => by
            cases h
            exact hne rfl) _
      have h3eq : ∀ t : (ZMod (F.order d'))ˣ,
          realH3Of F d (Function.update g.st.2 (.hashGroup d' x)
            (some (.groupElem (F.encode d' (t • F.generator d'))))) = realH3Of F d g.st.2 :=
        fun _ => realH3Of_update_other F d g.st.2 (.hashGroup d' x) (fun _ h => by cases h) _
      rw [RandomOracle.answer_of_none _ g.st.2 (.hashGroup d' x) hro]
      simp only [hho, RandomOracle.answer_of_none, realUKernel, h1eq, h3eq, ProbComp.eval_uniform,
        pmf_norm]
      pmf_swap with u h1' h3'
      congr 1
      refine Prod.ext rfl
        (POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_ rfl ?_ ?_ ?_)
      · funext q
        cases q with
        | hashGroup d'' x'' =>
          dsimp only [realToUnified]
          by_cases hq : (POPRFROQuery.hashGroup d'' x'' : POPRFROQuery F) = .hashGroup d' x
          · cases hq
            simp only [hdd, Bool.false_eq_true, ↓reduceIte, Function.update_self, Option.bind_some]
          · simp only [Function.update_of_ne hq]
        | hashInfo _ _ | hashOut _ _ _ | hashChal _ _ _ _ _ _ =>
          dsimp only [realToUnified]
          rw [Function.update_of_ne (by rintro ⟨⟩)]
      · exact (realToUnified_h3Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h).symm
      · exact (realHChalOf_update_other F d g.st.2 (.hashGroup d' x)
          (fun _ _ _ _ _ h => by cases h) _).symm
      · exact (realToUnified_hChalOther_update_ne F C d k g h1' h3' _ _
          fun _ _ _ _ _ _ _ h => by cases h).symm
      · exact (realToUnified_table_update_nonHashOut F C d k g h1' h3' _ _
          fun _ _ _ h => by cases h).symm

private theorem realU_step_ro_hashInfo_eq (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (info : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsedRO F outBits κ C d k (.hashInfo d info) e) =
      (stepROFn F outBits κ (.hashInfo d info) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  rw [realUKernel, PMF.bind_bind]
  simp only [PMF.bind_map, unifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, Function.comp_def,
    stepROFn, poprfROSample, pmf_norm]
  cases hro : g.st.2 (.hashInfo d info) with
  | some v =>
    obtain ⟨m, rfl⟩ := hinv.h3_inv info v hro
    have hm0 : realH3Of F d g.st.2 info = some m := realH3Of_scalar F d g.st.2 info m hro
    rw [RandomOracle.answer_of_some _ g.st.2 (.hashInfo d info) _ hro]
    simp only [PMF.pure_bind, realUKernel, PMF.map_bind, PMF.map_comp, Function.comp_def]
    peel_binds h1'
    peel_binds h3'
    have hm' := (RandomOracle.mem_support_answerList _ g.h2Infos _ h3'_mem).1 info m hm0
    change PMF.map _ (stepH3Fn F d info h3') = _
    rw [stepH3Fn, RandomOracle.answer_of_some _ h3' info m hm', PMF.pure_map]
    rfl
  | none =>
    have hm0 : realH3Of F d g.st.2 info = none := by simp [realH3Of, hro]
    have hupd : ∀ m : ZMod (F.order d),
        realH3Of F d (Function.update g.st.2 (.hashInfo d info) (some (.scalar m.val))) =
        Function.update (realH3Of F d g.st.2) info (some m) := fun m => by
      funext info'
      by_cases hi : info' = info
      · subst hi
        rw [Function.update_self]
        exact realH3Of_scalar F d _ info' m (Function.update_self _ _ _)
      · have hne : (POPRFROQuery.hashInfo d info' : POPRFROQuery F) ≠ .hashInfo d info := by
          intro h
          cases h
          exact hi rfl
        simp [realH3Of, Function.update, hne, hi]
    have h1eq : ∀ m : ZMod (F.order d),
        realH1Of F d (Function.update g.st.2 (.hashInfo d info) (some (.scalar m.val))) =
          realH1Of F d g.st.2 :=
      fun _ => realH1Of_update_other F d g.st.2 (.hashInfo d info) (fun _ h => by cases h) _
    have hsame : ∀ h1' h3' v, realToUnified F C d k { g with st := (g.st.1,
        Function.update g.st.2 (.hashInfo d info) (some v)) } h1' h3' =
        realToUnified F C d k g h1' h3' := fun h1' h3' v =>
      POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl
        (realToUnified_h1Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h)
        rfl
        (realToUnified_h3Other_update_ne F C d k g h1' h3' _ _ fun d'' _ hdd h => by
          cases h
          simp at hdd)
        rfl
        (realHChalOf_update_other F d g.st.2 (.hashInfo d info) (fun _ _ _ _ _ h => by cases h) _)
        (realToUnified_hChalOther_update_ne F C d k g h1' h3' _ _
          fun _ _ _ _ _ _ _ h => by cases h)
        (realToUnified_table_update_nonHashOut F C d k g h1' h3' _ _ fun _ _ _ h => by cases h)
    trans (preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' =>
      ((preH3 F d g.h2Infos (realH3Of F d g.st.2)).bind fun h3' =>
        stepH3Fn F d info h3').map fun (m, h3'') =>
          (.scalar m.val, realToUnified F C d k g h1' h3'')
    · peel_binds h1'
      rw [PMF.map_bind]
      peel_binds h3'
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      have htr := stepH3Fn_realToUnified F C d k g hinv h1' h3'_mem info fun m s =>
        PMF.pure (POPRFROValue.scalar m.val, s)
      exact (congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl)).trans
        (htr.trans (congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl)))
    · dsimp only [preH3, stepH3Fn]
      rw [RandomOracle.answerList_bind_answer,
        RandomOracle.answer_of_none _ g.st.2 (.hashInfo d info) hro,
        RandomOracle.answer_of_none _ _ info hm0]
      simp only [realUKernel, preH3, ProbComp.eval_uniform, pmf_norm, hupd, h1eq, hsame]
      pmf_swap

/-- Step commutation for `stepROFn` on `.hashInfo d' info`. -/
theorem realU_step_ro_hashInfo (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d)) (info : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsedRO F outBits κ C d k (.hashInfo d' info) e) =
      (stepROFn F outBits κ (.hashInfo d' info) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst heq
    exact realU_step_ro_hashInfo_eq F outBits κ C d' k info g hinv
  · have hne : d' ≠ d := fun h => hdd (by simp [h])
    rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, unifiedNoUsedRO, hdd, Bool.false_eq_true, ↓reduceIte,
      Function.comp_def, stepROFn, stepH3OtherFn, poprfROSample, pmf_norm]
    cases hro : g.st.2 (.hashInfo d' info) with
    | some v =>
      obtain ⟨m, rfl⟩ := hinv.h3Other_inv d' info v hne hro
      have hho : ∀ h1' h3',
          (realToUnified F C d k g h1' h3').h3Other (.hashInfo d' info) = some m :=
        fun _ _ => by simp only [realToUnified, hdd, Bool.false_eq_true, ↓reduceIte, hro,
          Option.bind_some]
      rw [RandomOracle.answer_of_some _ g.st.2 (.hashInfo d' info) _ hro]
      simp only [PMF.pure_bind, realUKernel, PMF.map_bind, PMF.map_comp, Function.comp_def]
      peel_binds h1'
      peel_binds h3'
      rw [RandomOracle.answer_of_some _ _ _ m (hho h1' h3'), PMF.pure_map]
    | none =>
      have hho : ∀ h1' h3', (realToUnified F C d k g h1' h3').h3Other (.hashInfo d' info) = none :=
        fun _ _ => by simp only [realToUnified, hdd, Bool.false_eq_true, ↓reduceIte, hro,
          Option.bind_none]
      have h1eq : ∀ m : ZMod (F.order d'),
          realH1Of F d (Function.update g.st.2 (.hashInfo d' info) (some (.scalar m.val))) =
            realH1Of F d g.st.2 :=
        fun _ => realH1Of_update_other F d g.st.2 (.hashInfo d' info) (fun _ h => by cases h) _
      have h3eq : ∀ m : ZMod (F.order d'),
          realH3Of F d (Function.update g.st.2 (.hashInfo d' info) (some (.scalar m.val))) =
            realH3Of F d g.st.2 :=
        fun _ => realH3Of_update_other F d g.st.2 (.hashInfo d' info)
          (fun _ h => by
            cases h
            exact hne rfl) _
      rw [RandomOracle.answer_of_none _ g.st.2 (.hashInfo d' info) hro]
      simp only [hho, RandomOracle.answer_of_none, realUKernel, h1eq, h3eq, ProbComp.eval_uniform,
        pmf_norm]
      pmf_swap with m h1' h3'
      congr 1
      refine Prod.ext rfl
        (POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_ rfl ?_ ?_ ?_)
      · exact (realToUnified_h1Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h).symm
      · funext q
        cases q with
        | hashInfo d'' info'' =>
          dsimp only [realToUnified]
          by_cases hq : (POPRFROQuery.hashInfo d'' info'' : POPRFROQuery F) = .hashInfo d' info
          · cases hq
            simp only [hdd, Bool.false_eq_true, ↓reduceIte, Function.update_self, Option.bind_some]
          · simp only [Function.update_of_ne hq]
        | hashGroup _ _ | hashOut _ _ _ | hashChal _ _ _ _ _ _ =>
          dsimp only [realToUnified]
          rw [Function.update_of_ne (by rintro ⟨⟩)]
      · exact (realHChalOf_update_other F d g.st.2 (.hashInfo d' info)
          (fun _ _ _ _ _ h => by cases h) _).symm
      · exact (realToUnified_hChalOther_update_ne F C d k g h1' h3' _ _
          fun _ _ _ _ _ _ _ h => by cases h).symm
      · exact (realToUnified_table_update_nonHashOut F C d k g h1' h3' _ _
          fun _ _ _ h => by cases h).symm

/-- Step commutation for `stepROFn` on `.hashChal d' ...`. -/
theorem realU_step_ro_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d d' : F.Desc) (k : ZMod (F.order d))
    (y b a t1 t2 : List Bool) (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsedRO F outBits κ C d k (.hashChal d' y b a t1 t2) e) =
      (stepROFn F outBits κ (.hashChal d' y b a t1 t2) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' => (v, e') := by
  classical
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst heq
    let ck : HChalKey := { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
    rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, unifiedNoUsedRO, beq_self_eq_true, ↓reduceIte, Function.comp_def,
      stepROFn, stepHChalFn, poprfROSample, pmf_norm]
    cases hro : g.st.2 (.hashChal d' y b a t1 t2) with
    | some v =>
      obtain ⟨c, rfl⟩ := hinv.hChal_inv y b a t1 t2 v hro
      have hc0 : realHChalOf F d' g.st.2 ck = some c := realHChalOf_scalar F d' g.st.2 ck c hro
      rw [RandomOracle.answer_of_some _ g.st.2 _ _ hro]
      simp only [PMF.pure_bind, realUKernel, PMF.map_bind, PMF.map_comp, Function.comp_def]
      peel_binds h1'
      peel_binds h3'
      change PMF.map _ (RandomOracle.answer _ ck (realHChalOf F d' g.st.2)) = _
      rw [RandomOracle.answer_of_some _ _ ck c hc0, PMF.pure_map]
      rfl
    | none =>
      have hc0 : realHChalOf F d' g.st.2 ck = none := by simp [realHChalOf, ck, hro]
      have h1eq : ∀ c : ZMod (F.order d'),
          realH1Of F d' (Function.update g.st.2 (.hashChal d' y b a t1 t2) (some (.scalar c.val))) =
            realH1Of F d' g.st.2 :=
        fun _ => realH1Of_update_other F d' g.st.2 (.hashChal d' y b a t1 t2)
          (fun _ h => by cases h) _
      have h3eq : ∀ c : ZMod (F.order d'),
          realH3Of F d' (Function.update g.st.2 (.hashChal d' y b a t1 t2) (some (.scalar c.val))) =
            realH3Of F d' g.st.2 :=
        fun _ => realH3Of_update_other F d' g.st.2 (.hashChal d' y b a t1 t2)
          (fun _ h => by cases h) _
      have hupd : ∀ c : ZMod (F.order d'),
          realHChalOf F d' (Function.update g.st.2 (.hashChal d' y b a t1 t2)
            (some (.scalar c.val))) = Function.update (realHChalOf F d' g.st.2) ck (some c) := by
        intro c
        funext ck'
        by_cases hck : ck' = ck
        · subst hck
          rw [Function.update_self]
          exact realHChalOf_scalar F d' _ ck c (Function.update_self _ _ _)
        · cases ck' with
          | mk y' b' a' t1' t2' =>
            have hne : (POPRFROQuery.hashChal d' y' b' a' t1' t2' : POPRFROQuery F) ≠
                .hashChal d' y b a t1 t2 := by
              intro h
              cases h
              exact hck rfl
            simp [realHChalOf, Function.update, hne, hck]
      rw [RandomOracle.answer_of_none _ g.st.2 _ hro]
      have hhc : ∀ h1' h3',
          (realToUnified F C d' k g h1' h3').hChal
            { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 } = none :=
        fun _ _ => hc0
      simp only [hhc, RandomOracle.answer_of_none, realUKernel, h1eq, h3eq, ProbComp.eval_uniform,
        pmf_norm]
      pmf_swap with c h1' h3'
      congr 1
      refine Prod.ext rfl
        (POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_ rfl (hupd c).symm ?_ ?_)
      · exact (realToUnified_h1Other_update_ne F C d' k g h1' h3' _ _
          fun _ _ _ h => by cases h).symm
      · exact (realToUnified_h3Other_update_ne F C d' k g h1' h3' _ _
          fun _ _ _ h => by cases h).symm
      · exact (realToUnified_hChalOther_update_ne F C d' k g h1' h3' _ _
          fun d'' _ _ _ _ _ hdd h => by
            cases h
            simp at hdd).symm
      · exact (realToUnified_table_update_nonHashOut F C d' k g h1' h3' _ _
          fun _ _ _ h => by cases h).symm
  · have hne : d' ≠ d := fun h => hdd (by simp [h])
    rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, unifiedNoUsedRO, hdd, Bool.false_eq_true, ↓reduceIte,
      Function.comp_def, stepROFn, stepHChalOtherFn, poprfROSample, pmf_norm]
    cases hro : g.st.2 (.hashChal d' y b a t1 t2) with
    | some v =>
      obtain ⟨c, rfl⟩ := hinv.hChalOther_inv d' y b a t1 t2 v hne hro
      have hho : ∀ h1' h3',
          (realToUnified F C d k g h1' h3').hChalOther (.hashChal d' y b a t1 t2) = some c :=
        fun _ _ => by simp only [realToUnified, hdd, Bool.false_eq_true, ↓reduceIte, hro,
          Option.bind_some]
      rw [RandomOracle.answer_of_some _ g.st.2 _ _ hro]
      simp only [PMF.pure_bind, realUKernel, PMF.map_bind, PMF.map_comp, Function.comp_def]
      peel_binds h1'
      peel_binds h3'
      rw [RandomOracle.answer_of_some _ _ _ c (hho h1' h3'), PMF.pure_map]
    | none =>
      have hho : ∀ h1' h3',
          (realToUnified F C d k g h1' h3').hChalOther (.hashChal d' y b a t1 t2) = none :=
        fun _ _ => by simp only [realToUnified, hdd, Bool.false_eq_true, ↓reduceIte, hro,
          Option.bind_none]
      have h1eq : ∀ c : ZMod (F.order d'),
          realH1Of F d (Function.update g.st.2 (.hashChal d' y b a t1 t2) (some (.scalar c.val))) =
            realH1Of F d g.st.2 :=
        fun _ => realH1Of_update_other F d g.st.2 (.hashChal d' y b a t1 t2)
          (fun _ h => by cases h) _
      have h3eq : ∀ c : ZMod (F.order d'),
          realH3Of F d (Function.update g.st.2 (.hashChal d' y b a t1 t2) (some (.scalar c.val))) =
            realH3Of F d g.st.2 :=
        fun _ => realH3Of_update_other F d g.st.2 (.hashChal d' y b a t1 t2)
          (fun _ h => by cases h) _
      rw [RandomOracle.answer_of_none _ g.st.2 _ hro]
      simp only [hho, RandomOracle.answer_of_none, realUKernel, h1eq, h3eq, ProbComp.eval_uniform,
        pmf_norm]
      pmf_swap with c h1' h3'
      congr 1
      refine Prod.ext rfl
        (POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl ?_ rfl ?_ ?_ ?_)
      · exact (realToUnified_h1Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h).symm
      · exact (realToUnified_h3Other_update_ne F C d k g h1' h3' _ _ fun _ _ _ h => by cases h).symm
      · exact (realHChalOf_update_other F d g.st.2 (.hashChal d' y b a t1 t2)
          (fun _ _ _ _ _ h => by
            cases h
            exact hne rfl) _).symm
      · funext q
        cases q with
        | hashChal d'' y'' b'' a'' t1'' t2'' =>
          dsimp only [realToUnified]
          by_cases hq :
              (POPRFROQuery.hashChal d'' y'' b'' a'' t1'' t2'' : POPRFROQuery F) =
                .hashChal d' y b a t1 t2
          · cases hq
            simp only [hdd, Bool.false_eq_true, ↓reduceIte, Function.update_self, Option.bind_some]
          · simp only [Function.update_of_ne hq]
        | hashGroup _ _ | hashInfo _ _ | hashOut _ _ _ =>
          dsimp only [realToUnified]
          rw [Function.update_of_ne (by rintro ⟨⟩)]
      · exact (realToUnified_table_update_nonHashOut F C d k g h1' h3' _ _
          fun _ _ _ h => by cases h).symm

open Classical in
private theorem realU_step_ro_hashOut_none_body (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (x info u : List Bool) (g : RealGhost F) (hro : g.st.2 (.hashOut x info u) = none)
    (hneed : needsH1H3 F C d u)
    (h1'' : List Bool → Option (ZMod (F.order d))ˣ) (t : (ZMod (F.order d))ˣ) (ht : h1'' x = some t)
    (h3'' : List Bool → Option (ZMod (F.order d))) (m : ZMod (F.order d))
    (hm : h3'' info = some m) :
    let hk : H2Key := { input := x, info := info, elem := u }
    (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        match decodeDLogWord F d u with
        | some u0 =>
          if u0 == 0 then
            (dyadicSample outBits κ).eval.map fun y =>
              (POPRFROValue.digest y,
                { realToUnified F C d k g h1'' h3'' with
                  h2 := Function.update g.directH2 hk (some y) })
          else
            (stepTableFn outBits κ
              { keyTag := some (impliedPKTag F d t m u0), info := info, input := x }
              (realToUnified F C d k g h1'' h3'').table).map fun (y, tab') =>
                (POPRFROValue.digest y,
                  { realToUnified F C d k g h1'' h3'' with
                    table := tab', h2 := Function.update g.directH2 hk (some y) })
        | none =>
          (dyadicSample outBits κ).eval.map fun y =>
            (POPRFROValue.digest y,
              { realToUnified F C d k g h1'' h3'' with
                h2 := Function.update g.directH2 hk (some y) })
      else if (k + m == 0) = true then
        (dyadicSample outBits κ).eval.map fun y =>
          (POPRFROValue.digest y,
            { realToUnified F C d k g h1'' h3'' with
              h2 := Function.update g.directH2 hk (some y) })
      else if u == F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d) then
        (stepTableFn outBits κ { keyTag := none, info := info, input := x }
          (realToUnified F C d k g h1'' h3'').table).map fun (y, tab') =>
            (POPRFROValue.digest y,
              { realToUnified F C d k g h1'' h3'' with
                table := tab', h2 := Function.update g.directH2 hk (some y) })
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (POPRFROValue.digest y,
            { realToUnified F C d k g h1'' h3'' with
              h2 := Function.update g.directH2 hk (some y) })) =
      (dyadicSample outBits κ).eval.map fun y => (.digest y, realToUnified F C d k {
        st := (g.st.1, Function.update g.st.2 (.hashOut x info u) (some (.digest y))),
        h2Xs := x :: g.h2Xs, h2Infos := info :: g.h2Infos,
        directH2 := Function.update g.directH2 hk (some y) } h1'' h3'') := by
  intro hk
  by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
  · obtain ⟨u0, hdec, hu0⟩ := (hneed.resolve_left (fun h => h h01.1)).2.2
    have hu0b : (u0 == 0) = false := beq_false_of_ne hu0
    obtain ⟨hpkDec, hpm, heval⟩ := impliedPKTag_roundtrip F d t m u0 hu0
    have hpm' : ((t : ZMod (F.order d)) * u0⁻¹ - m + m == 0) = false := beq_false_of_ne hpm
    have huEq : F.encode d (u0 • F.generator d) = u :=
      (encode_of_decodeDLogWord_eq_some hdec).symm
    have htn : (realToUnified F C d k g h1'' h3'').table
        { keyTag := some (impliedPKTag F d t m u0), info := info, input := x } = none := by
      simp only [realToUnified, h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte, hpkDec, ht,
        hm, Option.bind_some, hpm', Bool.false_eq_true, heval, huEq, hro, Option.bind_none]
    simp only [h01.1, h01.2, hdec, hu0b, not_false_eq_true, and_self, Bool.false_eq_true,
      ↓reduceIte, stepTableFn, RandomOracle.answer_of_none _ _ _ htn, PMF.map_comp,
      Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
    exact realToUnified_update_ro_table F C d k
      { g with
        h2Xs := x :: g.h2Xs, h2Infos := info :: g.h2Infos,
        directH2 := Function.update g.directH2 hk (some y) }
      h1'' h3'' x info u t m ht hm y (some (impliedPKTag F d t m u0))
      (Or.inr ⟨h01.1, h01.2, u0, hdec, hu0, rfl⟩) inferInstance
  · have h0 : (0 : Fin 2) ∉ C := hneed.resolve_right (fun h => h01 ⟨h.1, h.2.1⟩)
    by_cases hkm : (k + m == 0) = true
    · have hkm' : k + m = 0 := beq_iff_eq.mp hkm
      simp only [h01, hkm, ↓reduceIte]
      refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
      exact (realToUnified_update_ro_hashOut F C d k
        { g with
          h2Xs := x :: g.h2Xs, h2Infos := info :: g.h2Infos,
          directH2 := Function.update g.directH2 hk (some y) }
        h1'' h3'' x info u y fun t' m' _ hm' => ⟨fun _ hne => by
          have : m' = m := Option.some.inj (hm'.symm.trans hm)
          subst this
          exact absurd hkm' hne, fun h => absurd h.1 h0⟩).symm
    · have hkm' : k + m ≠ 0 := fun h => hkm (beq_iff_eq.mpr h)
      by_cases hu : (u == F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d)) = true
      · have hu' := beq_iff_eq.mp hu
        have htn : (realToUnified F C d k g h1'' h3'').table
            { keyTag := none, info := info, input := x } = none := by
          simp only [realToUnified, h0, not_false_eq_true, ↓reduceIte, ht, hm, Option.bind_some,
            hkm, Bool.false_eq_true, ← hu', hro, Option.bind_none]
        simp only [h01, hkm, hu, Bool.false_eq_true, ↓reduceIte, stepTableFn,
          RandomOracle.answer_of_none _ _ _ htn, PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
        exact realToUnified_update_ro_table F C d k
          { g with
            h2Xs := x :: g.h2Xs, h2Infos := info :: g.h2Infos,
            directH2 := Function.update g.directH2 hk (some y) }
          h1'' h3'' x info u t m ht hm y none (Or.inl ⟨h0, rfl, hkm', hu'⟩) inferInstance
      · simp only [h01, hkm, hu, Bool.false_eq_true, ↓reduceIte]
        refine congrArg (PMF.map · _) (funext fun y => Prod.ext rfl ?_)
        exact (realToUnified_update_ro_hashOut F C d k
          { g with
            h2Xs := x :: g.h2Xs, h2Infos := info :: g.h2Infos,
            directH2 := Function.update g.directH2 hk (some y) }
          h1'' h3'' x info u y fun t' m' ht' hm' => ⟨fun _ _ huEq => hu (by
            have ht1 : t' = t := Option.some.inj (ht'.symm.trans ht)
            have hm1 : m' = m := Option.some.inj (hm'.symm.trans hm)
            subst ht1
            subst hm1
            simp [huEq]), fun h => absurd h.1 h0⟩).symm

open Classical in
private theorem realU_step_ro_hashOut_none_need (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (x info u : List Bool) (g : RealGhost F) (hinv : RealUInv F C d k g)
    (hd2 : g.directH2 { input := x, info := info, elem := u } = none)
    (hro : g.st.2 (.hashOut x info u) = none) (hneed : needsH1H3 F C d u) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsedRO F outBits κ C d k (.hashOut x info u) e) =
      (dyadicSample outBits κ).eval.bind fun y =>
        (realUKernel F C d k (realGhostUpdate F C d (.hashOut x info u) (.digest y)
          (g.st.1, Function.update g.st.2 (.hashOut x info u) (some (.digest y)))
          g)).map fun e' => (.digest y, e') := by
  let hk : H2Key := { input := x, info := info, elem := u }
  have h1eq : ∀ y, realH1Of F d (Function.update g.st.2 (.hashOut x info u) (some (.digest y))) =
      realH1Of F d g.st.2 :=
    fun _ => realH1Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h) _
  have h3eq : ∀ y, realH3Of F d (Function.update g.st.2 (.hashOut x info u) (some (.digest y))) =
      realH3Of F d g.st.2 :=
    fun _ => realH3Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h) _
  trans ((preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' => stepH1Fn F d x h1').bind
      fun (_, h1'') =>
        ((preH3 F d g.h2Infos (realH3Of F d g.st.2)).bind fun h3' => stepH3Fn F d info h3').bind
          fun (_, h3'') => (dyadicSample outBits κ).eval.map fun y =>
            (POPRFROValue.digest y, realToUnified F C d k {
              st := (g.st.1, Function.update g.st.2 (.hashOut x info u) (some (.digest y))),
              h2Xs := x :: g.h2Xs, h2Infos := info :: g.h2Infos,
              directH2 := Function.update g.directH2 hk (some y) } h1'' h3'')
  · rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    trans (preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' =>
      (preH3 F d g.h2Infos (realH3Of F d g.st.2)).bind fun h3' =>
        (stepH1Fn F d x h1').bind fun (_, h1'') =>
          (stepH3Fn F d info h3').bind fun (_, h3'') =>
            (dyadicSample outBits κ).eval.map fun y =>
              (POPRFROValue.digest y, realToUnified F C d k {
                st := (g.st.1, Function.update g.st.2 (.hashOut x info u) (some (.digest y))),
                h2Xs := x :: g.h2Xs, h2Infos := info :: g.h2Infos,
                directH2 := Function.update g.directH2 hk (some y) } h1'' h3'')
    · peel_binds h1'; peel_binds h3'
      dsimp only [unifiedNoUsedRO]
      rw [show (realToUnified F C d k g h1' h3').h2 { input := x, info := info, elem := u } = none
        from hd2]
      rcases hneed with h0 | ⟨h0, h1, u0, hdec, hu0⟩
      · have h01 : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) := fun h => h0 h.1
        simp only [h0, false_and, not_false_eq_true, ↓reduceIte]
        refine (stepH1Fn_realToUnified F C d k g hinv h1'_mem h3' x fun t s =>
          (stepH3Fn F d info s.h3).bind fun (m, h3'') =>
            let s₂ := { s with h3 := h3'' }
            if (k + m == 0) = true then
              (dyadicSample outBits κ).eval.map fun y =>
                (POPRFROValue.digest y, { s₂ with h2 := Function.update g.directH2 hk (some y) })
            else if u == F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d) then
              (stepTableFn outBits κ { keyTag := none, info := info, input := x } s.table).map
                fun (y, tab') =>
                  (POPRFROValue.digest y,
                    { s₂ with table := tab', h2 := Function.update g.directH2 hk (some y) })
            else
              (dyadicSample outBits κ).eval.map fun y =>
                (POPRFROValue.digest y,
                  { s₂ with h2 := Function.update g.directH2 hk (some y) })).trans ?_
        peel_binds p1
        refine (stepH3Fn_realToUnified F C d k g hinv p1.2 h3'_mem info fun m s =>
          if (k + m == 0) = true then
            (dyadicSample outBits κ).eval.map fun y =>
              (POPRFROValue.digest y, { s with h2 := Function.update g.directH2 hk (some y) })
          else if u == F.encode d (((k + m)⁻¹ * (p1.1 : ZMod (F.order d))) • F.generator d) then
            (stepTableFn outBits κ { keyTag := none, info := info, input := x } s.table).map
              fun (y, tab') =>
                (POPRFROValue.digest y,
                  { s with table := tab', h2 := Function.update g.directH2 hk (some y) })
          else
            (dyadicSample outBits κ).eval.map fun y =>
              (POPRFROValue.digest y,
                { s with h2 := Function.update g.directH2 hk (some y) })).trans ?_
        peel_binds p3
        simpa only [h01, ↓reduceIte] using
          realU_step_ro_hashOut_none_body F outBits κ C d k x info u g hro (Or.inl h0)
            p1.2 p1.1 (stepH1Fn_support F d x h1' p1_mem)
            p3.2 p3.1 (stepH3Fn_support F d info h3' p3_mem)
      · have hu0b : (u0 == 0) = false := beq_false_of_ne hu0
        simp only [h0, h1, hdec, hu0b, not_false_eq_true, and_self, Bool.false_eq_true, ↓reduceIte]
        refine (stepH1Fn_realToUnified F C d k g hinv h1'_mem h3' x fun t s =>
          (stepH3Fn F d info s.h3).bind fun (m, h3'') =>
            (stepTableFn outBits κ
              { keyTag := some (impliedPKTag F d t m u0), info := info, input := x } s.table).map
              fun (y, tab') =>
                (POPRFROValue.digest y,
                  { s with
                    h3 := h3'', table := tab',
                    h2 := Function.update g.directH2 hk (some y) })).trans
          ?_
        peel_binds p1
        refine (stepH3Fn_realToUnified F C d k g hinv p1.2 h3'_mem info fun m s =>
          (stepTableFn outBits κ
            { keyTag := some (impliedPKTag F d p1.1 m u0), info := info, input := x } s.table).map
            fun (y, tab') =>
              (POPRFROValue.digest y,
                { s with table := tab', h2 := Function.update g.directH2 hk (some y) })).trans ?_
        peel_binds p3
        simpa only [h0, h1, hdec, hu0b, not_false_eq_true, and_self, Bool.false_eq_true,
          ↓reduceIte] using
          realU_step_ro_hashOut_none_body F outBits κ C d k x info u g hro
            (Or.inr ⟨h0, h1, u0, hdec, hu0⟩) p1.2 p1.1 (stepH1Fn_support F d x h1' p1_mem)
            p3.2 p3.1 (stepH3Fn_support F d info h3' p3_mem)
    · pmf_swap
  · dsimp only [preH1, preH3, stepH1Fn, stepH3Fn]
    simp only [RandomOracle.answerList_bind_answer, pmf_norm, realGhostUpdate, realUKernel,
      hneed, ↓reduceIte, h1eq, h3eq, preH1, preH3, RandomOracle.answerList_cons]
    pmf_swap

open Classical in
private theorem realU_step_ro_hashOut_none (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x info u : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    (hd2 : g.directH2 { input := x, info := info, elem := u } = none)
    (hro : g.st.2 (.hashOut x info u) = none) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsedRO F outBits κ C d k (.hashOut x info u) e) =
      (dyadicSample outBits κ).eval.bind fun y =>
        (realUKernel F C d k (realGhostUpdate F C d (.hashOut x info u) (.digest y)
          (g.st.1, Function.update g.st.2 (.hashOut x info u) (some (.digest y)))
          g)).map fun e' => (.digest y, e') := by
  by_cases hneed : needsH1H3 F C d u
  · exact realU_step_ro_hashOut_none_need F outBits κ C d k x info u g hinv hd2 hro hneed
  · have h1eq : ∀ y, realH1Of F d (Function.update g.st.2 (.hashOut x info u) (some (.digest y))) =
        realH1Of F d g.st.2 :=
      fun _ => realH1Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h) _
    have h3eq : ∀ y, realH3Of F d (Function.update g.st.2 (.hashOut x info u) (some (.digest y))) =
        realH3Of F d g.st.2 :=
      fun _ => realH3Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h) _
    have h0 : (0 : Fin 2) ∈ C := by by_contra h; exact hneed (Or.inl h)
    have hnot01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C →
        ∀ u0, decodeDLogWord F d u = some u0 → u0 = 0 := fun h01 u0 hdec => by
      by_contra hne; exact hneed (Or.inr ⟨h01.1, h01.2, u0, hdec, hne⟩)
    rw [realUKernel, PMF.bind_bind]
    simp only [realGhostUpdate, realUKernel, hneed, h1eq, h3eq, ↓reduceIte, PMF.bind_map,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hstep : ∀ h1' h3',
        unifiedNoUsedRO F outBits κ C d k (.hashOut x info u) (realToUnified F C d k g h1' h3') =
        (dyadicSample outBits κ).eval.bind fun y =>
          PMF.pure (.digest y, realToUnified F C d k {
            st := (g.st.1, Function.update g.st.2 (.hashOut x info u) (some (.digest y))),
            h2Xs := g.h2Xs, h2Infos := g.h2Infos,
            directH2 := Function.update g.directH2
              { input := x, info := info, elem := u } (some y) } h1' h3') := by
      intro h1' h3'
      have hclose : ∀ y,
          { realToUnified F C d k g h1' h3' with
            h2 := Function.update g.directH2 { input := x, info := info, elem := u } (some y) } =
          realToUnified F C d k {
            st := (g.st.1, Function.update g.st.2 (.hashOut x info u) (some (.digest y))),
            h2Xs := g.h2Xs, h2Infos := g.h2Infos,
            directH2 := Function.update g.directH2
              { input := x, info := info, elem := u } (some y) } h1' h3' := fun y => by
        have hno := realToUnified_update_ro_hashOut F C d k g h1' h3' x info u y
          fun _ _ _ _ => ⟨fun h => absurd h0 h, hnot01⟩
        exact POPRFUnifiedState.ext rfl rfl rfl rfl rfl rfl rfl rfl
          (congrArg POPRFUnifiedState.h1Other hno).symm rfl
          (congrArg POPRFUnifiedState.h3Other hno).symm rfl
          (congrArg POPRFUnifiedState.hChal hno).symm
          (congrArg POPRFUnifiedState.hChalOther hno).symm
          (congrArg POPRFUnifiedState.table hno).symm
      dsimp only [unifiedNoUsedRO]
      rw [show (realToUnified F C d k g h1' h3').h2 { input := x, info := info, elem := u } = none
        from hd2]
      by_cases h1 : (1 : Fin 2) ∉ C
      · simp only [h0, h1, not_false_eq_true, and_self, ↓reduceIte]
        cases hdec : decodeDLogWord F d u with
        | none =>
          rw [← PMF.bind_pure_comp]
          exact congrArg (PMF.bind _) (funext fun y => congrArg PMF.pure (Prod.ext rfl (hclose y)))
        | some u0 =>
          have hu0 := hnot01 ⟨h0, h1⟩ u0 hdec
          subst hu0
          simp only [beq_self_eq_true, ↓reduceIte, ← PMF.bind_pure_comp]
          exact congrArg (PMF.bind _) (funext fun y => congrArg PMF.pure (Prod.ext rfl (hclose y)))
      · simp only [h0, h1, and_false, not_true_eq_false, ↓reduceIte, ← PMF.bind_pure_comp]
        exact congrArg (PMF.bind _) (funext fun y => congrArg PMF.pure (Prod.ext rfl (hclose y)))
    simp only [hstep]
    pmf_swap

/-- Step commutation for `stepROFn` on `.hashOut x info u`. -/
theorem realU_step_ro_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x info u : List Bool)
    (g : RealGhost F) (hinv : RealUInv F C d k g) :
    (realUKernel F C d k g).bind
        (fun e => unifiedNoUsedRO F outBits κ C d k (.hashOut x info u) e) =
      (stepROFn F outBits κ (.hashOut x info u) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k (realGhostUpdate F C d (.hashOut x info u) v (g.st.1, ro') g)).map
          fun e' => (v, e') := by
  classical
  cases hd2 : g.directH2 { input := x, info := info, elem := u } with
  | some y =>
    obtain ⟨hro, hmem⟩ := hinv.directH2_inv x info u y hd2
    have hupd : Function.update g.directH2 { input := x, info := info, elem := u } (some y) =
        g.directH2 := Function.update_eq_self_iff.mpr hd2.symm
    have hres1 : preH1 F d (if needsH1H3 F C d u then x :: g.h2Xs else g.h2Xs)
        (realH1Of F d g.st.2) = preH1 F d g.h2Xs (realH1Of F d g.st.2) := by
      split_ifs with hn
      · exact RandomOracle.answerList_cons_of_mem _ (hmem hn).1 _
      · rfl
    have hres3 : preH3 F d (if needsH1H3 F C d u then info :: g.h2Infos else g.h2Infos)
        (realH3Of F d g.st.2) = preH3 F d g.h2Infos (realH3Of F d g.st.2) := by
      split_ifs with hn
      · exact RandomOracle.answerList_cons_of_mem _ (hmem hn).2 _
      · rfl
    rw [realUKernel, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, stepROFn,
      RandomOracle.answer_of_some _ g.st.2 (.hashOut x info u) _ hro, PMF.pure_bind,
      realGhostUpdate, realUKernel, hupd, hres1, hres3, PMF.map_bind, PMF.map_comp]
    peel_binds h1'; peel_binds h3'
    dsimp only [unifiedNoUsedRO]
    rw [show (realToUnified F C d k g h1' h3').h2 { input := x, info := info, elem := u } = some y
      from hd2]
    rfl
  | none =>
    cases hro : g.st.2 (.hashOut x info u) with
    | none =>
      simp only [stepROFn, RandomOracle.answer_of_none _ g.st.2 (.hashOut x info u) hro,
        poprfROSample, pmf_norm]
      exact realU_step_ro_hashOut_none F outBits κ C d k x info u g hinv hd2 hro
    | some v =>
      obtain ⟨y, rfl, hdir | hrest⟩ := hinv.h2_inv x info u v hro
      · rw [hd2] at hdir; cases hdir
      · have ⟨t₀, m₀, ht₀, hm₀, hbranch⟩ : ∃ t₀ m₀,
            realH1Of F d g.st.2 x = some t₀ ∧ realH3Of F d g.st.2 info = some m₀ ∧
            ∀ h1' h3', h1' x = some t₀ → h3' info = some m₀ →
              unifiedNoUsedRO F outBits κ C d k (.hashOut x info u)
                (realToUnified F C d k g h1' h3') =
                PMF.pure (.digest y, realToUnified F C d k
                  (realGhostUpdate F C d (.hashOut x info u) (.digest y) g.st g) h1' h3') := by
          rcases hrest with ⟨h0, t₀, m₀, ht₀, hm₀, hkm, huEq⟩ |
            ⟨h0, h1, ⟨u0, hdec, hu0⟩, hs1, hs3⟩
          · have hkm' : (k + m₀ == 0) = false := beq_false_of_ne hkm
            refine ⟨t₀, m₀, ht₀, hm₀, fun h1' h3' ht' hm' => ?_⟩
            have htab : (realToUnified F C d k g h1' h3').table
                { keyTag := none, info := info, input := x } = some y := by
              simp only [realToUnified, h0, not_false_eq_true, ↓reduceIte, ht', hm',
                Option.bind_some, hkm', Bool.false_eq_true, ← huEq, hro]
            dsimp only [unifiedNoUsedRO]
            rw [show (realToUnified F C d k g h1' h3').h2
              { input := x, info := info, elem := u } = none from hd2]
            simp only [h0, false_and, not_false_eq_true, ↓reduceIte,
              show (realToUnified F C d k g h1' h3').h1 = h1' from rfl,
              show (realToUnified F C d k g h1' h3').h3 = h3' from rfl,
              stepH1Fn, stepH3Fn, stepTableFn, RandomOracle.answer_of_some _ h1' x t₀ ht',
              RandomOracle.answer_of_some _ h3' info m₀ hm', hkm', Bool.false_eq_true, huEq,
              beq_self_eq_true, PMF.pure_bind]
            rw [RandomOracle.answer_of_some (h := htab), PMF.pure_map]
            simp only [realGhostUpdate]; rfl
          · cases h1' : realH1Of F d g.st.2 x with
            | none => simp [h1'] at hs1
            | some t₀ =>
              cases h3' : realH3Of F d g.st.2 info with
              | none => simp [h3'] at hs3
              | some m₀ =>
                obtain ⟨hpkDec, hpm, heval⟩ := impliedPKTag_roundtrip F d t₀ m₀ u0 hu0
                have hu0b : (u0 == 0) = false := beq_false_of_ne hu0
                have hpm' : ((t₀ : ZMod (F.order d)) * u0⁻¹ - m₀ + m₀ == 0) = false :=
                  beq_false_of_ne hpm
                have huEq : F.encode d (u0 • F.generator d) = u :=
                  (encode_of_decodeDLogWord_eq_some hdec).symm
                refine ⟨t₀, m₀, rfl, rfl, fun h1'' h3'' ht' hm' => ?_⟩
                have htab : (realToUnified F C d k g h1'' h3'').table
                    { keyTag := some (impliedPKTag F d t₀ m₀ u0), info := info, input := x } =
                    some y := by
                  simp only [realToUnified, h0, h1, not_false_eq_true, and_self, ↓reduceIte,
                    hpkDec, ht', hm', Option.bind_some, hpm', Bool.false_eq_true, heval, huEq, hro]
                dsimp only [unifiedNoUsedRO]
                rw [show (realToUnified F C d k g h1'' h3'').h2
                  { input := x, info := info, elem := u } = none from hd2]
                simp only [h0, h1, not_false_eq_true, and_self, ↓reduceIte,
                  hdec, hu0b, Bool.false_eq_true,
                  show (realToUnified F C d k g h1'' h3'').h1 = h1'' from rfl,
                  show (realToUnified F C d k g h1'' h3'').h3 = h3'' from rfl,
                  stepH1Fn, stepH3Fn, stepTableFn, RandomOracle.answer_of_some _ h1'' x t₀ ht',
                  RandomOracle.answer_of_some _ h3'' info m₀ hm', PMF.pure_bind]
                rw [RandomOracle.answer_of_some (h := htab), PMF.pure_map]
                simp only [realGhostUpdate]; rfl
        have hres1 : preH1 F d (if needsH1H3 F C d u then x :: g.h2Xs else g.h2Xs)
            (realH1Of F d g.st.2) = preH1 F d g.h2Xs (realH1Of F d g.st.2) := by
          split_ifs <;> [exact RandomOracle.answerList_cons_of_some _ g.h2Xs ht₀; rfl]
        have hres3 : preH3 F d (if needsH1H3 F C d u then info :: g.h2Infos else g.h2Infos)
            (realH3Of F d g.st.2) = preH3 F d g.h2Infos (realH3Of F d g.st.2) := by
          split_ifs <;> [exact RandomOracle.answerList_cons_of_some _ g.h2Infos hm₀; rfl]
        rw [realUKernel, PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def, stepROFn,
          RandomOracle.answer_of_some _ g.st.2 (.hashOut x info u) _ hro, PMF.pure_bind,
          realGhostUpdate, realUKernel, hres1, hres3, PMF.map_bind, PMF.map_comp]
        peel_binds h1'
        have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t₀ ht₀
        peel_binds h3'
        have hm' := (RandomOracle.mem_support_answerList _ g.h2Infos _ h3'_mem).1 info m₀ hm₀
        exact hbranch h1' h3' ht' hm'

/-- Step commutation for internal protocol `H₂(x, info, u)` lookups against `stepTableFn`. -/
theorem realU_step_internal_hashOut (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (g : RealGhost F) (hinv : RealUInv F C d k g)
    (x info u : List Bool) (t : (ZMod (F.order d))ˣ) (m : ZMod (F.order d))
    (ht0 : realH1Of F d g.st.2 x = some t) (hm0 : realH3Of F d g.st.2 info = some m)
    (tag : Option (List Bool))
    (htag : ((0 : Fin 2) ∉ C ∧ tag = none ∧ k + m ≠ 0 ∧
        u = F.encode d (((k + m)⁻¹ * (t : ZMod (F.order d))) • F.generator d)) ∨
      ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ ∃ u0, decodeDLogWord F d u = some u0 ∧ u0 ≠ 0 ∧
        tag = some (impliedPKTag F d t m u0))) :
    (realUKernel F C d k g).bind (fun e =>
        (stepTableFn outBits κ { keyTag := tag, info := info, input := x } e.table).map
          fun (y, tab') => (y, { e with table := tab' })) =
      (stepROFn F outBits κ (.hashOut x info u) g.st.2).bind fun (v, ro') =>
        (realUKernel F C d k { g with st := (g.st.1, ro') }).map fun e' =>
          ((match v with | .digest y => y | _ => 0), e') := by
  classical
  rw [realUKernel, PMF.bind_bind]
  cases hro : g.st.2 (.hashOut x info u) with
  | some v =>
    obtain ⟨y, rfl, -⟩ := hinv.h2_inv x info u v hro
    simp only [PMF.bind_map, Function.comp_def, stepROFn,
      RandomOracle.answer_of_some _ g.st.2 (.hashOut x info u) _ hro, PMF.pure_bind,
      realUKernel, PMF.map_bind, PMF.map_comp]
    peel_binds h1'
    have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
    peel_binds h3'
    have hm' := (RandomOracle.mem_support_answerList _ g.h2Infos _ h3'_mem).1 info m hm0
    have htab : (realToUnified F C d k g h1' h3').table
        { keyTag := tag, info := info, input := x } = some y := by
      rcases htag with ⟨h0, rfl, hkm, rfl⟩ | ⟨h0, h1, u0, hdec, hu0, rfl⟩
      · have hkm' : (k + m == 0) = false := beq_false_of_ne hkm
        simp only [realToUnified, h0, not_false_eq_true, ↓reduceIte, ht', hm', Option.bind_some,
          hkm', Bool.false_eq_true, hro]
      · obtain ⟨hpkDec, hpm, heval⟩ := impliedPKTag_roundtrip F d t m u0 hu0
        have hpm' : ((t : ZMod (F.order d)) * u0⁻¹ - m + m == 0) = false := beq_false_of_ne hpm
        have huEq : F.encode d (u0 • F.generator d) = u :=
          (encode_of_decodeDLogWord_eq_some hdec).symm
        simp only [realToUnified, h0, h1, not_false_eq_true, and_self, ↓reduceIte, hpkDec, ht',
          hm', Option.bind_some, hpm', Bool.false_eq_true, heval, huEq, hro]
    dsimp only [stepTableFn]
    rw [RandomOracle.answer_of_some (h := htab), PMF.pure_map]
  | none =>
    have h1eq : ∀ y, realH1Of F d (Function.update g.st.2 (.hashOut x info u) (some (.digest y))) =
        realH1Of F d g.st.2 :=
      fun _ => realH1Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h) _
    have h3eq : ∀ y, realH3Of F d (Function.update g.st.2 (.hashOut x info u) (some (.digest y))) =
        realH3Of F d g.st.2 :=
      fun _ => realH3Of_update_other F d g.st.2 (.hashOut x info u) (fun _ h => by cases h) _
    simp only [PMF.bind_map, Function.comp_def, stepROFn,
      RandomOracle.answer_of_none _ g.st.2 (.hashOut x info u) hro, poprfROSample, pmf_norm,
      realUKernel, h1eq, h3eq]
    trans (preH1 F d g.h2Xs (realH1Of F d g.st.2)).bind fun h1' =>
      (preH3 F d g.h2Infos (realH3Of F d g.st.2)).bind fun h3' =>
        (dyadicSample outBits κ).eval.bind fun y =>
          PMF.pure (y, realToUnified F C d k { g with st := (g.st.1,
            Function.update g.st.2 (.hashOut x info u) (some (.digest y))) } h1' h3')
    · peel_binds h1'
      have ht' := (RandomOracle.mem_support_answerList _ g.h2Xs _ h1'_mem).1 x t ht0
      peel_binds h3'
      have hm' := (RandomOracle.mem_support_answerList _ g.h2Infos _ h3'_mem).1 info m hm0
      have htn : (realToUnified F C d k g h1' h3').table
          { keyTag := tag, info := info, input := x } = none := by
        rcases htag with ⟨h0, rfl, hkm, rfl⟩ | ⟨h0, h1, u0, hdec, hu0, rfl⟩
        · have hkm' : (k + m == 0) = false := beq_false_of_ne hkm
          simp only [realToUnified, h0, not_false_eq_true, ↓reduceIte, ht', hm', Option.bind_some,
            hkm', Bool.false_eq_true, hro, Option.bind_none]
        · obtain ⟨hpkDec, hpm, heval⟩ := impliedPKTag_roundtrip F d t m u0 hu0
          have hpm' : ((t : ZMod (F.order d)) * u0⁻¹ - m + m == 0) = false := beq_false_of_ne hpm
          have huEq : F.encode d (u0 • F.generator d) = u :=
            (encode_of_decodeDLogWord_eq_some hdec).symm
          simp only [realToUnified, h0, h1, not_false_eq_true, and_self, ↓reduceIte, hpkDec, ht',
            hm', Option.bind_some, hpm', Bool.false_eq_true, heval, huEq, hro, Option.bind_none]
      simp only [stepTableFn, RandomOracle.answer_of_none _ _ _ htn, PMF.map_comp]
      peel_binds y
      exact congrArg PMF.pure (Prod.ext rfl
        (realToUnified_update_ro_table F C d k g h1' h3' x info u t m ht' hm' y tag htag _))
    · pmf_swap

end Cslib.Crypto.Protocols.UC.POPRF

end
