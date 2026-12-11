/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: candidate
module

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Invariant
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product

/-!
# Committed-AND Soundness and Unconditional UC Realization

Completes the two-hop security proof for `comAndProtocol` realizing `fHComAnd` in the
`fHCom2 (extCap cap)` hybrid model:

* **Hop 2 (`closeTo_mid_ideal`):** bounds the statistical distance between `midMachine` and the
  ideal execution `fHComAnd ∘ comAndSim` by `cap κ * 2⁻¹ ^ κ` via a per-slot soundness budget on
  corrupt-prover challenges (`SoundGood`).
* **Main theorems (`advantage_comAnd_le`, `realizesWithin_comAnd`, `realizes_comAnd`):** combine
  Hop 1 (`eval_exec_real_eq_mid`) and Hop 2 (`closeTo_mid_ideal`) with `comAndSim_polyBounded` to
  establish unconditional statistical UC realization whenever `cap` is polynomially bounded.

## Main results

* `advantage_comAnd_le`: concrete statistical distinguishing advantage `≤ cap κ * 2⁻¹ ^ κ`.
* `realizesWithin_comAnd`: concrete `RealizesWithin` with straight-line simulator overhead
  `compSimPoly (X + 2)`.
* `realizes_comAnd`: unconditional `Realizes (comAndProtocol cap) (fHComAnd cap)` for any
  polynomially bounded capacity `cap`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Probability
open scoped NNReal ENNReal

private theorem closeTo_bind_right_of_bad {α β : Type*} (μ : PMF α) (bad : Set α)
    {f g : α → PMF β} {δ : ℝ≥0∞} (h : ∀ a ∈ μ.support, a ∉ bad → CloseTo (f a) (g a) δ) :
    CloseTo (μ.bind f) (μ.bind g) (μ.toOuterMeasure bad + δ) := fun event => by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  calc ∑' a, μ a * (f a).toOuterMeasure event
      ≤ ∑' a, (μ a * (g a).toOuterMeasure event + (bad.indicator μ a + μ a * δ)) := by
        refine tsum_le_tsum fun a => ?_
        by_cases h0 : μ a = 0
        · simp [h0]
        · by_cases hb : a ∈ bad
          · simp only [Set.indicator_of_mem hb]
            have h1 : μ a * (f a).toOuterMeasure event ≤ μ a :=
              mul_le_of_le_one_right zero_le (Probability.PMF.toOuterMeasure_le_one (f a) event)
            exact h1.trans (le_add_self.trans (add_le_add le_rfl le_self_add))
          · simp only [Set.indicator_of_notMem hb, zero_add]
            calc μ a * (f a).toOuterMeasure event
                ≤ μ a * ((g a).toOuterMeasure event + δ) :=
                  mul_le_mul_of_nonneg_left (h a h0 hb event) zero_le
              _ = μ a * (g a).toOuterMeasure event + μ a * δ := mul_add _ _ _
    _ = (∑' a, μ a * (g a).toOuterMeasure event) + ((∑' a, bad.indicator μ a) + δ) := by
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]


/-! ### Hop 2: `midMachine` to ideal execution (`≤ cap κ * 2⁻¹ ^ κ`) -/

private def SoundGood (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) : Prop :=
  ∀ s ∈ C, (1 - s) ∉ C → ∀ idD,
    (∀ idA idB, st.1.simVerifier s idD = .verified idA idB ↔
      st.2.andSlots s idD = .verified idA idB) ∧
    (st.1.simVerifier s idD = .aborted ↔ st.2.andSlots s idD = .aborted) ∧
    (∀ idA idB es, st.1.simVerifier s idD = .challenged idA idB es →
      bankAndHolds (st.2.hcom.bank s).bits idA idB idD = false →
      ∃ r < κ,
        let a := ((st.1.simHCom.bank s).bits idA).getD false
        let b := ((st.1.simHCom.bank s).bits idB).getD false
        let d := ((st.1.simHCom.bank s).bits idD).getD false
        let rBit := ((st.1.simHCom.bank s).bits (andRSlot (cap κ) κ idD r)).getD false
        let uBit := ((st.1.simHCom.bank s).bits (andUSlot (cap κ) κ idD r)).getD false
        let e := es.getD r false
        ((uBit ^^ (e && d)) ^^ ((rBit ^^ (e && a)) && b)) = true)

private theorem soundGood_init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    SoundGood cap κ C
      ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) :=
  fun _ _ _ _ => ⟨fun _ _ => by simp [HComAndState.init], by simp [HComAndState.init],
    fun _ _ _ h => by cases h⟩

private theorem soundGood_of_corrupt_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {st st' : ComAndSimState × HComAndState} (hg : SoundGood cap κ C st)
    (hEq : ∀ s ∈ C, (1 - s) ∉ C →
      (st'.1.simHCom.bank s).bits = (st.1.simHCom.bank s).bits ∧
      (st'.2.hcom.bank s).bits = (st.2.hcom.bank s).bits ∧
      st'.1.simVerifier s = st.1.simVerifier s ∧
      st'.2.andSlots s = st.2.andSlots s) :
    SoundGood cap κ C st' := fun s hm hv idD => by
  obtain ⟨h1, h2, h3, h4⟩ := hEq s hm hv
  simpa only [h1, h2, h3, h4] using hg s hm hv idD

private theorem evalVerifyAux_accepted_imp_andHolds {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD idA idB : ℕ} {es : List Bool}
    (h : SimInv cap κ C (sS, sF)) (hg : SoundGood cap κ C (sS, sF))
    (hm : sender ∈ C) (hv : (1 - sender) ∉ C)
    (hvs : sS.simVerifier sender idD = .challenged idA idB es)
    (hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ = .accepted) :
    sF.andHolds sender idA idB idD = true := by
  cases hbh : bankAndHolds (sF.hcom.bank sender).bits idA idB idD with
  | true => exact hbh
  | false =>
    exfalso
    obtain ⟨hA, hB, hD, _, _, hbA, hbB, hbD, hbAux⟩ :=
      (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
    obtain ⟨r, hr, hfail⟩ := (hg sender hm hv idD).2.2 idA idB es hvs hbh
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hbA
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbB
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hbD
    obtain ⟨rBit, hrBit⟩ := Option.isSome_iff_exists.mp (hbAux r hr).1
    obtain ⟨uBit, huBit⟩ := Option.isSome_iff_exists.mp (hbAux r hr).2
    obtain ⟨t, _, ho1, _, ho2⟩ := (evalVerifyAux_accepted_iff _ _ _ _ _ _ _ _).mp hev r hr
    have ht : t = (rBit ^^ (es.getD r false && a)) := by
      have h1 := ((h sender).corrupt_opened_xor hm _ _ ho1).2
      rw [xorBits_andLin1 hrBit ha] at h1
      exact h1
    have hfv : false = ((uBit ^^ (es.getD r false && d)) ^^ (t && b)) := by
      have h2 := ((h sender).corrupt_opened_xor hm _ _ ho2).2
      rw [xorBits_andLin2 huBit hd hb] at h2
      exact h2
    dsimp only at ha hb hd hrBit huBit hfail
    simp only [ha, hb, hd, hrBit, huBit, Option.getD_some] at hfail
    rw [ht, hfail] at hfv
    cases hfv

private theorem soundGood_corruptCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {i : Fin 2} {id : ℕ} {b : Bool}
    (h : SimInv cap κ C (sS, sF)) (hg : SoundGood cap κ C (sS, sF)) (hi : i ∈ C) :
    SoundGood cap κ C
      ({ sS with simHCom := (sS.simHCom.stepInput i (.commit id b)).2 },
        if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF) := by
  have hand : (if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF).andSlots =
      sF.andSlots := by
    split_ifs <;> rfl
  intro s hm hv idD
  by_cases es : s = i
  · subst es
    have h0 := h s
    have hg0 := hg s hm hv idD
    refine ⟨by simpa [hand] using hg0.1, by simpa [hand] using hg0.2.1, fun idA idB es hc hbh => ?_⟩
    obtain ⟨hA, hB, hD, _, _, hbA, hbB, hbD, hbAux⟩ := h0.corrupt_ver_chal hm hv idD idA idB es hc
    have hnone_ne : ∀ j, ((sS.simHCom.bank s).bits j).isSome = true →
        ((sS.simHCom.bank s).bits id).isNone = true → j ≠ id := fun j hs hn eq => by
      subst eq
      cases h' : (sS.simHCom.bank s).bits j <;> simp [h'] at hs hn
    have hstepS : ∀ j, ((sS.simHCom.bank s).bits j).isSome = true →
        ((sS.simHCom.stepInput s (.commit id b)).2.bank s).bits j = (sS.simHCom.bank s).bits j := by
      intro j hj
      dsimp only [HCom2State.stepInput, HComState.stepSender]
      simp only [Function.update_self]
      cases hcond : (decide (id < (sS.simHCom.bank s).cap) && ((sS.simHCom.bank s).bits id).isNone)
      · simp
      · simp only [↓reduceIte]
        exact Function.update_of_ne (hnone_ne j hj ((Bool.and_eq_true _ _).mp hcond).2) _ _
    have hstepF : ∀ j, j < cap κ → ((sS.simHCom.bank s).bits j).isSome = true →
        ((if id < cap κ then (sF.stepInput s (.commit id b)).2 else sF).hcom.bank s).bits j =
          (sF.hcom.bank s).bits j := by
      intro j hj hjs
      split_ifs with hlt
      · dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
        simp only [Function.update_self]
        cases hcond : (decide (id < (sF.hcom.bank s).cap) && ((sF.hcom.bank s).bits id).isNone)
        · simp
        · simp only [↓reduceIte]
          have hns : ((sS.simHCom.bank s).bits id).isNone = true := by
            rw [h0.corrupt_bits hm id hlt]
            exact ((Bool.and_eq_true _ _).mp hcond).2
          exact Function.update_of_ne (hnone_ne j hjs hns) _ _
      · rfl
    have hbh0 : bankAndHolds (sF.hcom.bank s).bits idA idB idD = false := by
      dsimp only [bankAndHolds] at hbh ⊢
      rwa [hstepF idA hA hbA, hstepF idB hB hbB, hstepF idD hD hbD] at hbh
    obtain ⟨r, hr, hfail⟩ := hg0.2.2 idA idB es hc hbh0
    refine ⟨r, hr, ?_⟩
    rw [hstepS idA hbA, hstepS idB hbB, hstepS idD hbD,
      hstepS _ (hbAux r hr).1, hstepS _ (hbAux r hr).2]
    exact hfail
  · have hbS : ((sS.simHCom.stepInput i (.commit id b)).2.bank s).bits =
        (sS.simHCom.bank s).bits := by
      simp [HCom2State.stepInput, es]
    have hbF : ((if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF).hcom.bank s).bits =
        (sF.hcom.bank s).bits := by
      split_ifs <;> simp [HComAndState.stepInput, HCom2State.stepInput, es]
    simpa only [hbS, hbF, hand] using hg s hm hv idD

private theorem soundGood_sendChallenge_good {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idA idB idD : ℕ} {es : List Bool}
    (hg : SoundGood cap κ C (sS, sF)) (hidle : sS.simVerifier sender idD = .idle)
    (hgood : sender ∈ C → (1 - sender) ∉ C →
      bankAndHolds (sF.hcom.bank sender).bits idA idB idD = false →
      ∃ r < κ,
        let a := ((sS.simHCom.bank sender).bits idA).getD false
        let b := ((sS.simHCom.bank sender).bits idB).getD false
        let d := ((sS.simHCom.bank sender).bits idD).getD false
        let rBit := ((sS.simHCom.bank sender).bits (andRSlot (cap κ) κ idD r)).getD false
        let uBit := ((sS.simHCom.bank sender).bits (andUSlot (cap κ) κ idD r)).getD false
        let e := es.getD r false
        ((uBit ^^ (e && d)) ^^ ((rBit ^^ (e && a)) && b)) = true) :
    SoundGood cap κ C (sS.setVerifier sender idD (.challenged idA idB es), sF) := by
  intro s hm hv d
  by_cases e : s = sender
  · subst e
    by_cases ed : d = idD
    · subst ed
      obtain ⟨hver, hab, _⟩ := hg s hm hv d
      refine ⟨fun a b => ?_, ?_, fun a b es' hc hbh => ?_⟩
      · simp only [ComAndSimState.setVerifier, Function.update_self, reduceCtorEq, false_iff]
        intro h1
        have h2 := (hver a b).mpr h1
        rw [hidle] at h2
        cases h2
      · simp only [ComAndSimState.setVerifier, Function.update_self, reduceCtorEq, false_iff]
        intro h1
        have h2 := hab.mpr h1
        rw [hidle] at h2
        cases h2
      · simp only [ComAndSimState.setVerifier, Function.update_self,
          VerifierProofState.challenged.injEq] at hc
        rcases hc with ⟨rfl, rfl, rfl⟩
        exact hgood hm hv hbh
    · simpa [ComAndSimState.setVerifier, ed] using hg s hm hv d
  · simpa [ComAndSimState.setVerifier, e] using hg s hm hv d

private theorem badChallenge_measure_le {κ : ℕ} {a b d : Bool} (rBit uBit : Fin κ → Bool)
    (hd : d ≠ (a && b)) :
    (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        { eVec : Fin κ → Bool |
          ∀ r : Fin κ, ((uBit r ^^ (eVec r && d)) ^^ ((rBit r ^^ (eVec r && a)) && b)) = false } ≤
      (2 : ℝ≥0∞)⁻¹ ^ κ := by
  let S : Set (Fin κ → Bool) :=
    { eVec | ∀ r : Fin κ, ((uBit r ^^ (eVec r && d)) ^^ ((rBit r ^^ (eVec r && a)) && b)) = false }
  have hsub : S.Subsingleton := fun e₁ h₁ e₂ h₂ => funext fun r =>
    andCheck_sound_unique hd (h₁ r) (h₂ r)
  change (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure S ≤ (2 : ℝ≥0∞)⁻¹ ^ κ
  rcases hsub.eq_empty_or_singleton with h0 | ⟨e₀, h1⟩
  · simp [h0]
  · rw [h1, PMF.toOuterMeasure_apply_singleton, uniformOfFintype_finBool_apply]

private def remainingCount (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) : ℕ :=
  ∑ s : Fin 2, if s ∈ C ∧ (1 - s) ∉ C then
    ((Finset.range (cap κ)).filter fun idD => st.1.simVerifier s idD = .idle).card
  else 0

private theorem remainingCount_le_cap (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) : remainingCount cap κ C st ≤ cap κ := by
  dsimp only [remainingCount]
  rw [Fin.sum_univ_two]
  have h01 : (1 - (0 : Fin 2)) = 1 := rfl
  have h10 : (1 - (1 : Fin 2)) = 0 := rfl
  rw [h01, h10]
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h0, h1, not_true_eq_false, and_false, ↓reduceIte, add_zero, Nat.zero_le]
  · simp only [h0, h1, not_false_eq_true, and_self, false_and, ↓reduceIte, add_zero]
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  · simp only [h0, h1, not_false_eq_true, and_self, false_and, ↓reduceIte, zero_add]
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  · simp only [h0, h1, false_and, ↓reduceIte, add_zero, Nat.zero_le]

private theorem remainingCount_of_ver_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {st st' : ComAndSimState × HComAndState} (h : st'.1.simVerifier = st.1.simVerifier) :
    remainingCount cap κ C st' = remainingCount cap κ C st := by
  simp only [remainingCount, h]

private theorem remainingCount_setVerifier_challenged {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idA idB idD : ℕ} {es : List Bool}
    (hm : sender ∈ C) (hv : (1 - sender) ∉ C) (hD : idD < cap κ)
    (hidle : sS.simVerifier sender idD = .idle) :
    remainingCount cap κ C (sS.setVerifier sender idD (.challenged idA idB es), sF) + 1 =
      remainingCount cap κ C (sS, sF) := by
  dsimp only [remainingCount, ComAndSimState.setVerifier]
  have hsub : ∀ s : Fin 2, s ≠ sender → ¬(s ∈ C ∧ (1 - s) ∉ C) := by
    intro s hne ⟨hsm, hsv⟩
    fin_cases sender <;> fin_cases s <;> simp_all
  rw [Finset.sum_eq_single sender (fun s _ hne => if_neg (hsub s hne))
      (fun h => (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single sender (fun s _ hne => if_neg (hsub s hne))
      (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [hm, hv, not_false_eq_true, and_self, ↓reduceIte, Function.update_self]
  have hfilt :
      (Finset.range (cap κ)).filter
          (fun d => Function.update (sS.simVerifier sender) idD (.challenged idA idB es) d =
            .idle) =
        ((Finset.range (cap κ)).filter (fun d => sS.simVerifier sender d = .idle)).erase idD := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    by_cases ed : d = idD
    · subst ed
      simp
    · simp [ed]
  rw [hfilt, Finset.card_erase_add_one]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hD, hidle⟩
where
  if_neg {α : Type} {p : Prop} [Decidable p] {a b : α} (hp : ¬p) : (if p then a else b) = b := by
    simp [hp]

private theorem remainingCount_setVerifier_same {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {sender : Fin 2} {idD : ℕ}
    {vSt : VerifierProofState}
    (h : sender ∉ C ∨ (1 - sender) ∈ C ∨ (sS.simVerifier sender idD ≠ .idle ∧ vSt ≠ .idle)) :
    remainingCount cap κ C (sS.setVerifier sender idD vSt, sF') =
      remainingCount cap κ C (sS, sF) := by
  dsimp only [remainingCount]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases e : s = sender
  · subst e
    rcases h with hns | hvc | ⟨h1, h2⟩
    · simp [hns]
    · simp [hvc]
    · split_ifs
      · congr 1
        ext d
        simp only [Finset.mem_filter, ComAndSimState.setVerifier, Function.update_self]
        by_cases ed : d = idD
        · subst ed
          simp [h1, h2]
        · simp [ed]
      · rfl
  · simp [ComAndSimState.setVerifier, e]

private theorem queryAnd_eq_of_soundGood {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (hg : SoundGood cap κ C (sS, sF)) {i : Fin 2} (hi : i ∉ C) (idA idB idD : ℕ) :
    Machine.closeEval (((midMachine cap κ C).handle (.inl (i, .queryAnd idA idB idD))).run
        (sS, sF)) =
      Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inl (i, .queryAnd idA idB idD))).run (sS, sF)) := by
  erw [closeEval_execMachine_ideal_inl]
  simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure, fHComAnd,
    ProbComp.eval_pure, PMF.pure_map, HComAndState.stepInput]
  let sender := 1 - i
  have hv : (1 - sender) ∉ C := by rwa [fin2_sub_sub]
  have hver : ∀ a b, sS.simVerifier sender idD = .verified a b ↔
      sF.andSlots sender idD = .verified a b := fun a b => by
    by_cases hm : sender ∈ C
    · exact (hg sender hm hv idD).1 a b
    · exact (h sender).honest_ver_eq hm hv idD a b
  have hab : sS.simVerifier sender idD = .aborted ↔ sF.andSlots sender idD = .aborted := by
    by_cases hm : sender ∈ C
    · exact (hg sender hm hv idD).2.1
    · exact ⟨fun h1 => ((h sender).honest_ver_no_abort hm idD h1).elim,
        fun h2 => ((h sender).honest_and_no_abort hm idD h2).elim⟩
  cases hvS : sS.simVerifier sender idD with
  | verified a₁ b₁ =>
    have hF := (hver a₁ b₁).mp hvS
    rw [hF]
    dsimp only
    split_ifs <;> rfl
  | aborted =>
    have hF := hab.mp hvS
    rw [hF]
    rfl
  | idle =>
    cases hvF : sF.andSlots sender idD with
    | verified a₂ b₂ =>
      have h1 := (hver a₂ b₂).mpr hvF
      rw [hvS] at h1
      cases h1
    | aborted =>
      have h1 := hab.mpr hvF
      rw [hvS] at h1
      cases h1
    | idle | pending _ _ => rfl
  | challenged _ _ _ =>
    cases hvF : sF.andSlots sender idD with
    | verified a₂ b₂ =>
      have h1 := (hver a₂ b₂).mpr hvF
      rw [hvS] at h1
      cases h1
    | aborted =>
      have h1 := hab.mpr hvF
      rw [hvS] at h1
      cases h1
    | idle | pending _ _ => rfl

private theorem hop2_step_same {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st : ComAndSimState × HComAndState}
    {k₁ k₂ : ComAndExecSpec q × (ComAndSimState × HComAndState) → PMF α}
    (heq : Machine.closeEval (((midMachine cap κ C).handle q).run st) =
      Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q).run st))
    (hk : ∀ r st', SimInv cap κ C st' → SoundGood cap κ C st' →
      CloseTo (k₁ (r, st')) (k₂ (r, st'))
        ((remainingCount cap κ C st' : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ))
    (hpres : ∀ y ∈ (Machine.closeEval (((midMachine cap κ C).handle q).run st)).support,
      SimInv cap κ C y.2 ∧ SoundGood cap κ C y.2 ∧
        remainingCount cap κ C y.2 ≤ remainingCount cap κ C st) :
    CloseTo ((Machine.closeEval (((midMachine cap κ C).handle q).run st)).bind k₁)
      ((Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle q).run st)).bind k₂)
      ((remainingCount cap κ C st : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) := by
  rw [← heq]
  refine CloseTo.bind_right _ fun y hy => ?_
  obtain ⟨hI, hG, hle⟩ := hpres y hy
  exact (hk y.1 y.2 hI hG).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) zero_le)

private theorem hop2_step_sendChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {sender : Fin 2} {idA idB idD : ℕ} {sS : ComAndSimState} {sF : HComAndState}
    {k₁ k₂ :
      ComAndExecSpec (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) ×
        (ComAndSimState × HComAndState) → PMF α}
    (h : SimInv cap κ C (sS, sF)) (hg : SoundGood cap κ C (sS, sF))
    (hk : ∀ r st', SimInv cap κ C st' → SoundGood cap κ C st' →
      CloseTo (k₁ (r, st')) (k₂ (r, st'))
        ((remainingCount cap κ C st' : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ)) :
    CloseTo
      ((Machine.closeEval
        (((midMachine cap κ C).handle (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run
          (sS, sF))).bind k₁)
      ((Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (sS, sF))).bind k₂)
      ((remainingCount cap κ C (sS, sF) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) := by
  have heq := closeEval_ideal_sendChallenge cap κ C sender idA idB idD sS sF
  change CloseTo ((Machine.closeEval _).bind k₁) ((Machine.closeEval _).bind k₂) _
  erw [heq]
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte, PMF.pure_bind]
    exact hk _ (sS, sF) h hg
  · simp only [hv, ↓reduceIte]
    have h1 : SimInv cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) :=
      simInv_syncProof h
    have hg1 : SoundGood cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) :=
      soundGood_of_corrupt_eq hg fun s hm _ => by
        refine ⟨?_, rfl, ?_, rfl⟩
        · dsimp only [syncProofPure]
          split_ifs with g
          · rfl
          · cases sF.andSlots sender idD <;> try rfl
            all_goals
              have hs : s ≠ sender := fun eq => g (by simp [eq ▸ hm])
              simp [ComAndSimState.setProver, ComAndSimState.setBank, hs]
        · dsimp only [syncProofPure]
          split_ifs
          · rfl
          · cases sF.andSlots sender idD <;> rfl
    have hrc1 : remainingCount cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) =
        remainingCount cap κ C (sS, sF) :=
      remainingCount_of_ver_eq (by
        dsimp only [syncProofPure]
        split_ifs
        · rfl
        · cases sF.andSlots sender idD <;> rfl)
    generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at h1 hg1 hrc1 ⊢
    cases hvs : s1.simVerifier sender idD with
    | challenged a' b' es =>
      dsimp only
      split_ifs <;> (rw [PMF.pure_bind, PMF.pure_bind, ← hrc1]; exact hk _ (s1, sF) h1 hg1)
    | verified _ _ | aborted =>
      dsimp only
      rw [PMF.pure_bind, PMF.pure_bind, ← hrc1]
      exact hk _ (s1, sF) h1 hg1
    | idle =>
      dsimp only
      cases hcond : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
          (if sender ∈ C then true else (s1.simProver sender idD).ann? == some (idA, idB)) &&
          !(s1.simHCom.bank sender).aborted && (s1.simHCom.bank sender).comDelivered idA &&
          (s1.simHCom.bank sender).comDelivered idB && (s1.simHCom.bank sender).comDelivered idD &&
          evalCheckAuxCom (s1.simHCom.bank sender) (cap κ) κ idD κ) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
        rw [← hrc1]
        exact hk _ (s1, sF) h1 hg1
      | true =>
        simp only [↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hD⟩, hauth⟩, _⟩, hcA⟩, hcB⟩, hcD⟩, haux⟩
        rw [eval_sampleBits, PMF.map_comp, PMF.bind_map, PMF.bind_map]
        by_cases hcor : sender ∈ C ∧ bankAndHolds (sF.hcom.bank sender).bits idA idB idD = false
        · obtain ⟨hm, hbh⟩ := hcor
          have hbA := (h1 sender).comDel_bits idA hcA
          have hbB := (h1 sender).comDel_bits idB hcB
          have hbD := (h1 sender).comDel_bits idD hcD
          have haux' := (evalCheckAuxCom_iff _ _ _ _ _).mp haux
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hbA
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbB
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hbD
          have hne_and : d ≠ (a && b) := by
            have haF : (sF.hcom.bank sender).bits idA = some a :=
              ((h1 sender).corrupt_bits hm idA hA).symm.trans ha
            have hbF : (sF.hcom.bank sender).bits idB = some b :=
              ((h1 sender).corrupt_bits hm idB hB).symm.trans hb
            have hdF : (sF.hcom.bank sender).bits idD = some d :=
              ((h1 sender).corrupt_bits hm idD hD).symm.trans hd
            simpa [bankAndHolds, haF, hbF, hdF] using hbh
          let rBit : Fin κ → Bool := fun r =>
            ((s1.simHCom.bank sender).bits (andRSlot (cap κ) κ idD r.val)).getD false
          let uBit : Fin κ → Bool := fun r =>
            ((s1.simHCom.bank sender).bits (andUSlot (cap κ) κ idD r.val)).getD false
          let bad : Set (Fin κ → Bool) :=
            { eVec | ∀ r : Fin κ,
              ((uBit r ^^ (eVec r && d)) ^^ ((rBit r ^^ (eVec r && a)) && b)) = false }
          have hdrop : ∀ eVec : Fin κ → Bool,
              remainingCount cap κ C
                (s1.setVerifier sender idD (.challenged idA idB (List.ofFn eVec)), sF) + 1 =
                remainingCount cap κ C (sS, sF) := fun eVec => by
            rw [← hrc1]
            exact remainingCount_setVerifier_challenged hm hv hD hvs
          have hbound :
              (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure bad +
                ((remainingCount cap κ C (sS, sF) - 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ ≤
              (remainingCount cap κ C (sS, sF) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
            have hpos : 1 ≤ remainingCount cap κ C (sS, sF) := by
              have := hdrop (fun _ => false)
              omega
            calc (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure bad +
                    ((remainingCount cap κ C (sS, sF) - 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ
                ≤ (2 : ℝ≥0∞)⁻¹ ^ κ +
                    ((remainingCount cap κ C (sS, sF) - 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ :=
                  add_le_add (badChallenge_measure_le rBit uBit hne_and) le_rfl
              _ = (1 + ((remainingCount cap κ C (sS, sF) - 1 : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
                  rw [add_mul, one_mul]
              _ = (remainingCount cap κ C (sS, sF) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
                  congr 1
                  norm_cast
                  omega
          refine (closeTo_bind_right_of_bad (PMF.uniformOfFintype (Fin κ → Bool)) bad
            fun eVec _ hnb => ?_).mono hbound
          have hI' := simInv_sendChallenge (es := List.ofFn eVec) h1 hv hvs hA hB hD
            (fun hns => by simpa [hns] using hauth) hcA hcB hcD haux (List.length_ofFn ..)
          have hG' : SoundGood cap κ C
              (s1.setVerifier sender idD (.challenged idA idB (List.ofFn eVec)), sF) := by
            refine soundGood_sendChallenge_good hg1 hvs fun _ _ _ => ?_
            have hne' : ∃ r : Fin κ,
                ((uBit r ^^ (eVec r && d)) ^^ ((rBit r ^^ (eVec r && a)) && b)) ≠ false := by
              by_contra hall
              push Not at hall
              exact hnb hall
            obtain ⟨⟨r, hr⟩, hfail⟩ := hne'
            refine ⟨r, hr, ?_⟩
            have hget : (List.ofFn eVec).getD r false = eVec ⟨r, hr⟩ := by
              simp [List.getD_eq_getElem?_getD, hr]
            dsimp only at ha hb hd
            simp only [ha, hb, hd, Option.getD_some, hget]
            cases hval : ((uBit ⟨r, hr⟩ ^^ (eVec ⟨r, hr⟩ && d)) ^^
                ((rBit ⟨r, hr⟩ ^^ (eVec ⟨r, hr⟩ && a)) && b))
            · exact (hfail hval).elim
            · rfl
          have hrc' : remainingCount cap κ C
              (s1.setVerifier sender idD (.challenged idA idB (List.ofFn eVec)), sF) =
              remainingCount cap κ C (sS, sF) - 1 := by
            have := hdrop eVec
            omega
          simpa only [Function.comp_def, hrc'] using hk _ _ hI' hG'
        · refine CloseTo.bind_right _ fun eVec _ => ?_
          have hI' := simInv_sendChallenge (es := List.ofFn eVec) h1 hv hvs hA hB hD
            (fun hns => by simpa [hns] using hauth) hcA hcB hcD haux (List.length_ofFn ..)
          have hG' : SoundGood cap κ C
              (s1.setVerifier sender idD (.challenged idA idB (List.ofFn eVec)), sF) :=
            soundGood_sendChallenge_good hg1 hvs fun hm _ hbh => (hcor ⟨hm, hbh⟩).elim
          have hle : remainingCount cap κ C
              (s1.setVerifier sender idD (.challenged idA idB (List.ofFn eVec)), sF) ≤
              remainingCount cap κ C (sS, sF) := by
            by_cases hm : sender ∈ C
            · have := remainingCount_setVerifier_challenged (sF := sF) (es := List.ofFn eVec)
                (idA := idA) (idB := idB) hm hv hD hvs
              omega
            · rw [remainingCount_setVerifier_same (Or.inl hm), hrc1]
          exact (hk _ _ hI' hG').mono
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) zero_le)

private theorem hop2_step_finishVerify {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sender : Fin 2} {idD : ℕ} {sS : ComAndSimState} {sF : HComAndState}
    (h : SimInv cap κ C (sS, sF)) (hg : SoundGood cap κ C (sS, sF))
    {y : RoutedNetR HComAndOutput ComAndFullNetR × (ComAndSimState × HComAndState)}
    (hy : y ∈ (Machine.closeEval
      (((midMachine cap κ C).handle (.inr (.inr (.inl (.finishVerify sender idD))))).run
        (sS, sF))).support) :
    SoundGood cap κ C y.2 ∧ remainingCount cap κ C y.2 ≤ remainingCount cap κ C (sS, sF) := by
  have hy := mem_support_of_eq (closeEval_ideal_finishVerify cap κ C sender idD sS sF) hy
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte] at hy
    rw [eq_of_mem_support_pure hy]
    exact ⟨hg, le_rfl⟩
  · simp only [hv, ↓reduceIte] at hy
    cases hvs : sS.simVerifier sender idD with
    | idle | verified _ _ | aborted =>
      simp only [hvs] at hy
      rw [eq_of_mem_support_pure hy]
      exact ⟨hg, le_rfl⟩
    | challenged idA idB es =>
      simp only [hvs] at hy
      cases hab : (sS.simHCom.bank sender).aborted with
      | true =>
        simp only [hab, ↓reduceIte] at hy
        rw [eq_of_mem_support_pure hy]
        exact ⟨hg, le_rfl⟩
      | false =>
        simp only [hab, Bool.false_eq_true, ↓reduceIte] at hy
        cases hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
        | waiting =>
          simp only [hev] at hy
          rw [eq_of_mem_support_pure hy]
          exact ⟨hg, le_rfl⟩
        | rejected =>
          simp only [hev] at hy
          rw [eq_of_mem_support_pure hy]
          have hrc : remainingCount cap κ C (sS.setVerifier sender idD .aborted,
              (sF.stepBackdoor (.abortAnd sender idD)).2) = remainingCount cap κ C (sS, sF) :=
            remainingCount_setVerifier_same (Or.inr (Or.inr ⟨by simp [hvs], by simp⟩))
          refine ⟨?_, hrc.le⟩
          by_cases hm : sender ∈ C
          · have hslot := (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
            have habS : (sF.stepBackdoor (.abortAnd sender idD)).2 =
                sF.setAnd sender idD .aborted := by
              dsimp only [HComAndState.stepBackdoor]
              rw [hslot.2.2.2.2.1]
            rw [habS]
            intro s hms hvs' d
            by_cases e : s = sender
            · subst e
              by_cases ed : d = idD
              · subst ed
                simp [ComAndSimState.setVerifier, HComAndState.setAnd]
              · simpa [ComAndSimState.setVerifier, HComAndState.setAnd, ed] using hg s hms hvs' d
            · simpa [ComAndSimState.setVerifier, HComAndState.setAnd, e] using hg s hms hvs' d
          · exact (evalVerifyAux_ne_rejected idA es
              ((h sender).honest_aux_lin2_no_true hm idD idB) κ hev).elim
        | accepted =>
          simp only [hev] at hy
          by_cases hm : sender ∈ C
          · simp only [hm, ↓reduceIte] at hy
            rw [eq_of_mem_support_pure hy]
            have hrc :
                remainingCount cap κ C
                  (sS.setVerifier sender idD (.verified idA idB),
                    (((sF.stepInput sender (.proveAnd idA idB idD)).2).stepBackdoor
                      (.deliverAnd sender idD)).2) =
                  remainingCount cap κ C (sS, sF) :=
              remainingCount_setVerifier_same
                (Or.inr (Or.inr ⟨by simp [hvs], fun h => by cases h⟩))
            refine ⟨?_, hrc.le⟩
            have hslot := (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
            have hhold := evalVerifyAux_accepted_imp_andHolds h hg hm hv hvs hev
            have habF : (sF.hcom.bank sender).aborted = false := (h sender).aborted_eq ▸ hab
            have hF2 : (((sF.stepInput sender (.proveAnd idA idB idD)).2).stepBackdoor
                (.deliverAnd sender idD)).2 = sF.setAnd sender idD (.verified idA idB) := by
              dsimp only [HComAndState.stepInput, HComAndState.stepBackdoor]
              rw [hslot.2.2.2.2.1, hhold]
              simp only [decide_true, Bool.true_and, ↓reduceIte, HComAndState.setAnd, habF,
                Bool.not_false, Function.update_self, Function.update_idem]
            rw [hF2]
            intro s hms hvs' d
            by_cases e : s = sender
            · subst e
              by_cases ed : d = idD
              · subst ed
                simp [ComAndSimState.setVerifier, HComAndState.setAnd]
              · simpa [ComAndSimState.setVerifier, HComAndState.setAnd, ed] using hg s hms hvs' d
            · simpa [ComAndSimState.setVerifier, HComAndState.setAnd, e] using hg s hms hvs' d
          · simp only [hm, ↓reduceIte] at hy
            rw [eq_of_mem_support_pure hy]
            have hrc :
                remainingCount cap κ C
                  (sS.setVerifier sender idD (.verified idA idB),
                    (sF.stepBackdoor (.deliverAnd sender idD)).2) =
                  remainingCount cap κ C (sS, sF) :=
              remainingCount_setVerifier_same (Or.inl hm)
            refine ⟨soundGood_of_corrupt_eq hg fun s hms _ => ?_, hrc.le⟩
            have hne : s ≠ sender := fun e => hm (e ▸ hms)
            have hhc : ((sF.stepBackdoor (.deliverAnd sender idD)).2.hcom.bank s).bits =
                (sF.hcom.bank s).bits := by
              dsimp only [HComAndState.stepBackdoor]
              split_ifs
              · cases sF.andSlots sender idD <;> rfl
              · rfl
            refine ⟨rfl, hhc, by simp [ComAndSimState.setVerifier, hne], ?_⟩
            dsimp only [HComAndState.stepBackdoor]
            split_ifs
            · cases sF.andSlots sender idD <;> simp [HComAndState.setAnd, hne]
            · rfl

private theorem closeTo_mid_ideal {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ComAndExecSpec α) :
    CloseTo ((midMachine cap κ C).run prog).eval
      ((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).run prog).eval
      ((cap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) := by
  let R : (ComAndSimState × HComAndState) → (ComAndSimState × HComAndState) → Prop :=
    fun s₁ s₂ => s₁ = s₂ ∧ SimInv cap κ C s₁ ∧ SoundGood cap κ C s₁
  let budget : (ComAndSimState × HComAndState) → ℝ≥0∞ :=
    fun s => (remainingCount cap κ C s : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ
  refine Machine.closeTo_eval_run (midMachine cap κ C)
    (execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C) R budget
    ((cap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) prog ?_ ?_
  · intro k₁ k₂ hk
    erw [midMachine_init_eval, PMF.pure_bind, PMF.pure_bind]
    exact (hk _ _ ⟨rfl, simInv_init cap κ C, soundGood_init cap κ C⟩).mono
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (remainingCount_le_cap cap κ C _)) zero_le)
  · intro q st₁ st₂ k₁ k₂ ⟨rfl, hI, hG⟩ hk
    have hk' : ∀ r st', SimInv cap κ C st' → SoundGood cap κ C st' →
        CloseTo (k₁ (r, st')) (k₂ (r, st')) (budget st') :=
      fun r st' hI' hG' => hk r st' st' ⟨rfl, hI', hG'⟩
    rcases st₁ with ⟨sS, sF⟩
    rcases q with ⟨i, x⟩ | nq
    · by_cases hqa : ∃ idA idB idD, x = .queryAnd idA idB idD
      · rcases hqa with ⟨idA, idB, idD, rfl⟩
        by_cases hi : i ∈ C
        · refine hop2_step_same ?_ hk' fun y hy => ?_
          · erw [closeEval_execMachine_ideal_inl]
            simp only [midMachine, hi, ↓reduceIte, StateT.run_pure, Machine.closeEval_pure]
            rfl
          · simp only [midMachine, hi, ↓reduceIte, StateT.run_pure, Machine.closeEval_pure] at hy
            rw [eq_of_mem_support_pure hy]
            exact ⟨hI, hG, le_rfl⟩
        · refine hop2_step_same (queryAnd_eq_of_soundGood hI hG hi idA idB idD) hk' fun y hy => ?_
          simp only [midMachine, hi, ↓reduceIte] at hy
          dsimp only [StateT.run] at hy
          rw [Machine.closeEval_pure] at hy
          rw [congrArg Prod.snd (eq_of_mem_support_pure hy)]
          exact ⟨hI, hG, le_rfl⟩
      · have hne : ∀ a b d, x ≠ .queryAnd a b d := fun a b d e => hqa ⟨a, b, d, e⟩
        refine hop2_step_same
          (congrArg (fun f => Machine.closeEval (f.run (sS, sF)))
            (midMachine_handle_inl_of_ne_queryAnd cap κ C i x hne)) hk' fun y hy => ?_
        refine ⟨simInv_mid_step cap κ C _ (sS, sF) hI y hy, ?_⟩
        rw [midMachine_handle_inl_of_ne_queryAnd cap κ C i x hne] at hy
        have hy := mem_support_of_eq
          (closeEval_execMachine_ideal_inl (fHComAnd cap) (comAndSim cap) κ C i x (sS, sF)) hy
        by_cases hi : i ∈ C
        · simp only [hi, ↓reduceIte] at hy
          rw [eq_of_mem_support_pure hy]
          exact ⟨hG, le_rfl⟩
        · simp only [hi, ↓reduceIte, fHComAnd] at hy
          dsimp only [StateT.run] at hy
          rw [ProbComp.eval_pure, PMF.pure_map] at hy
          rw [eq_of_mem_support_pure hy]
          refine ⟨soundGood_of_corrupt_eq hG fun s hm _ => ?_, le_rfl⟩
          have hne_i : s ≠ i := fun e => hi (e ▸ hm)
          refine ⟨rfl, ?_, rfl, ?_⟩
          · cases x with
            | queryAnd a b d => exact (hne a b d rfl).elim
            | proveAnd _ _ _ =>
              dsimp only [HComAndState.stepInput]
              split_ifs <;> rfl
            | commit _ _ | openLin _ | queryCommit _ | queryOpen _ =>
              simp only [HComAndState.stepInput, HCom2State.stepInput, Function.update_of_ne hne_i]
          · cases x with
            | queryAnd a b d => exact (hne a b d rfl).elim
            | proveAnd idA idB idD =>
              dsimp only [HComAndState.stepInput]
              split_ifs
              · simp [HComAndState.setAnd, hne_i]
              · rfl
            | commit _ _ | openLin _ | queryCommit _ | queryOpen _ => rfl
    · rcases nq with ⟨i, x⟩ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
      · refine hop2_step_same rfl hk' fun y hy => ?_
        have h0 := closeEval_ideal_inr_of_pure cap κ C (.inl (i, x)) sS sS sF sF (.inl none) rfl
        rw [eq_of_mem_support_pure (mem_support_of_eq h0 hy)]
        exact ⟨hI, hG, le_rfl⟩
      · cases nq with
        | readProof sender idD =>
          refine hop2_step_same rfl hk' fun y hy => ?_
          refine ⟨simInv_mid_step cap κ C _ (sS, sF) hI y hy, ?_⟩
          rw [eq_of_mem_support_pure
            (mem_support_of_eq (closeEval_ideal_readProof cap κ C sender idD sS sF) hy)]
          split_ifs
          · exact ⟨hG, le_rfl⟩
          · exact ⟨soundGood_of_corrupt_eq hG fun s hm _ =>
              ⟨syncProofPure_bits_of_corrupt (cap κ) κ sender hm idD sS sF, rfl,
                congrFun (syncProofPure_simVerifier C (cap κ) κ sender idD sS sF) s, rfl⟩,
              (remainingCount_of_ver_eq
                (syncProofPure_simVerifier C (cap κ) κ sender idD sS sF)).le⟩
        | sendChallenge sender idA idB idD =>
          exact hop2_step_sendChallenge hI hG hk'
        | deliverChallenge sender idD es =>
          refine hop2_step_same rfl hk' fun y hy => ?_
          refine ⟨simInv_mid_step cap κ C _ (sS, sF) hI y hy, ?_⟩
          have hy := mem_support_of_eq
            (closeEval_ideal_deliverChallenge cap κ C sender idD es sS sF) hy
          by_cases hm : sender ∈ C
          · simp only [hm, ↓reduceIte] at hy
            rw [eq_of_mem_support_pure hy]
            exact ⟨hG, le_rfl⟩
          · simp only [hm, ↓reduceIte] at hy
            have hSame1 : ∀ s ∈ C,
                ((syncProofPure C (cap κ) κ sender idD sS sF).simHCom.bank s).bits =
                  (sS.simHCom.bank s).bits ∧
                (syncProofPure C (cap κ) κ sender idD sS sF).simVerifier s = sS.simVerifier s :=
              fun s hms => ⟨syncProofPure_bits_of_corrupt (cap κ) κ sender hms idD sS sF,
                congrFun (syncProofPure_simVerifier C (cap κ) κ sender idD sS sF) s⟩
            have hrc1 :
                remainingCount cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) =
                  remainingCount cap κ C (sS, sF) :=
              remainingCount_of_ver_eq (syncProofPure_simVerifier C (cap κ) κ sender idD sS sF)
            generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hy hSame1 hrc1
            cases hp : s1.simProver sender idD with
            | idle | responded _ _ _ _ =>
              simp only [hp] at hy
              rw [eq_of_mem_support_pure hy]
              exact ⟨soundGood_of_corrupt_eq hG fun s hms _ =>
                ⟨(hSame1 s hms).1, rfl, (hSame1 s hms).2, rfl⟩, hrc1.le⟩
            | committed idA idB =>
              simp only [hp] at hy
              split_ifs at hy with hlen
              · rcases exists_of_mem_support_map hy with ⟨tBits, _, rfl⟩
                refine ⟨soundGood_of_corrupt_eq hG fun s hms _ => ?_,
                  (remainingCount_of_ver_eq (st := (s1, sF)) rfl).trans hrc1 |>.le⟩
                have hne : s ≠ sender := fun e => hm (e ▸ hms)
                exact ⟨by
                    simp only [ComAndSimState.setProver, ComAndSimState.setBank,
                      Function.update_of_ne hne]
                    exact (hSame1 s hms).1,
                  rfl, (hSame1 s hms).2, rfl⟩
              · rw [eq_of_mem_support_pure hy]
                exact ⟨soundGood_of_corrupt_eq hG fun s hms _ =>
                  ⟨(hSame1 s hms).1, rfl, (hSame1 s hms).2, rfl⟩, hrc1.le⟩
        | finishVerify sender idD =>
          refine hop2_step_same rfl hk' fun y hy =>
            ⟨simInv_mid_step cap κ C _ (sS, sF) hI y hy, hop2_step_finishVerify hI hG hy⟩
      · refine hop2_step_same rfl hk' fun y hy => ?_
        refine ⟨simInv_mid_step cap κ C _ (sS, sF) hI y hy, ?_⟩
        have hy := mem_support_of_eq (closeEval_ideal_corruptHCom cap κ C i cmd sS sF) hy
        by_cases hi : i ∈ C
        · simp only [hi, not_true_eq_false, ↓reduceIte] at hy
          cases cmd with
          | commit id b =>
            rw [eq_of_mem_support_pure hy]
            exact ⟨soundGood_corruptCommit hI hG hi, le_rfl⟩
          | openLin ids =>
            rw [eq_of_mem_support_pure hy]
            refine ⟨soundGood_of_corrupt_eq hG fun s _ _ =>
              ⟨hcom2_stepInput_openLin_bits _ i s ids, ?_, rfl, ?_⟩, le_rfl⟩
            · dsimp only
              split_ifs
              · exact hcom2_stepInput_openLin_bits _ i s ids
              · rfl
            · dsimp only
              split_ifs <;> rfl
          | queryCommit _ | queryOpen _ =>
            rw [eq_of_mem_support_pure hy]
            exact ⟨hG, le_rfl⟩
        · simp only [hi, not_false_eq_true, ↓reduceIte] at hy
          rw [eq_of_mem_support_pure hy]
          exact ⟨hG, le_rfl⟩
      · refine hop2_step_same rfl hk' fun y hy => ?_
        refine ⟨simInv_mid_step cap κ C _ (sS, sF) hI y hy, ?_⟩
        have hy := mem_support_of_eq (closeEval_ideal_hcomBackdoor cap κ C sender bq sS sF) hy
        cases bq with
        | queryCommit id =>
          rw [eq_of_mem_support_pure hy]
          exact ⟨soundGood_of_corrupt_eq hG fun s hm _ =>
            ⟨(hcom2_stepBackdoor_bits _ _ s).trans (syncSlotPure_bits_of_corrupt (cap κ) κ sender hm
              id sS sF), rfl, congrFun (syncSlotPure_simVerifier C (cap κ) κ sender id sS sF) s,
              rfl⟩,
            (remainingCount_of_ver_eq (syncSlotPure_simVerifier C (cap κ) κ sender id sS sF)).le⟩
        | queryOpen ids =>
          rw [eq_of_mem_support_pure hy]
          exact ⟨soundGood_of_corrupt_eq hG fun s _ _ =>
            ⟨(hcom2_stepBackdoor_bits _ _ s).trans (syncUserOpenPure_bits C (cap κ) sender s ids sS
              sF), rfl, congrFun (syncUserOpenPure_simVerifier C (cap κ) sender ids sS sF) s, rfl⟩,
            (remainingCount_of_ver_eq (syncUserOpenPure_simVerifier C (cap κ) sender ids sS sF)).le⟩
        | deliverCommit id =>
          rw [eq_of_mem_support_pure hy]
          exact ⟨soundGood_of_corrupt_eq hG fun s hm _ =>
            ⟨(hcom2_stepBackdoor_bits _ _ s).trans (syncSlotPure_bits_of_corrupt (cap κ) κ sender hm
              id sS sF),
              ite_stepBackdoor_hcom_bits _ sF _ s,
              congrFun (syncSlotPure_simVerifier C (cap κ) κ sender id sS sF) s,
              ite_stepBackdoor_hcom_andSlots _ sF _ s⟩,
            (remainingCount_of_ver_eq (syncSlotPure_simVerifier C (cap κ) κ sender id sS sF)).le⟩
        | deliverOpen ids =>
          rw [eq_of_mem_support_pure hy]
          exact ⟨soundGood_of_corrupt_eq hG fun s _ _ =>
            ⟨(hcom2_stepBackdoor_bits _ _ s).trans (syncUserOpenPure_bits C (cap κ) sender s ids sS
              sF),
              ite_stepBackdoor_hcom_bits _ sF _ s,
              congrFun (syncUserOpenPure_simVerifier C (cap κ) sender ids sS sF) s,
              ite_stepBackdoor_hcom_andSlots _ sF _ s⟩,
            (remainingCount_of_ver_eq (syncUserOpenPure_simVerifier C (cap κ) sender ids sS sF)).le⟩
        | abort =>
          rw [eq_of_mem_support_pure hy]
          exact ⟨soundGood_of_corrupt_eq hG fun s _ _ =>
            ⟨hcom2_stepBackdoor_bits _ _ s, hcom2_stepBackdoor_bits _ _ s, rfl, rfl⟩, le_rfl⟩


/-! ### Master UC realization theorems -/

/-- Concrete advantage bound against the dummy adversary: for every environment `Z`, static
corruption set `C ⊆ Fin 2`, security parameter `κ`, and auxiliary input `z`, the straight-line
simulator `comAndSim cap` achieves statistical distinguishing advantage at most
`(cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ` (zero computational assumptions). -/
theorem advantage_comAnd_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComAndInput HComAndOutput (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)) (κ : ℕ) (z : List Bool) :
    advantage (comAndProtocol cap) (fHComAnd cap).toProtocol (dummyAdversary 2 _ _)
      (comAndSim cap) C Z κ z ≤ (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  have hclose : CloseTo
      (exec (comAndProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fHComAnd cap).toProtocol (comAndSim cap) C Z κ z).eval
      (((cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ : ℝ≥0) : ℝ≥0∞) := by
    rw [exec_dummyAdversary, eval_exec_real_eq_mid]
    have hcast : (((cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ : ℝ≥0) : ℝ≥0∞) =
        (cap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
      push_cast
      rfl
    rw [hcast]
    exact closeTo_mid_ideal cap κ C (Z κ z)
  exact ENNReal.coe_le_coe.mp (Game.closeTo_iff_coe_advantage_le.mp hclose)

/-- Concrete UC realization of `fHComAnd cap` in the `fHCom2 (extCap cap)` hybrid model with
explicit straight-line black-box simulator overhead `compSimPoly (X + 2)` and statistical error
`cap κ / 2 ^ κ`, independent of adversary and environment call budgets. -/
theorem realizesWithin_comAnd (cap : ℕ → ℕ) :
    RealizesWithin (comAndProtocol cap) (fHComAnd cap)
      (compSimPoly (Polynomial.X + 2))
      (fun _ _ κ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  have hdummy : EmulatesDummyWithin (comAndProtocol cap) (fHComAnd cap).toProtocol
      (Polynomial.X + 2) (fun _ κ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
    ⟨comAndSim cap, comAndSim_polyBounded cap,
      fun C Z _ _ κ z => advantage_comAnd_le cap C Z κ z⟩
  exact hdummy.emulatesWithin

/-- Unconditional statistical UC realization of `fHComAnd cap` in the `fHCom2 (extCap cap)` hybrid
model whenever the slot capacity `cap` is polynomially bounded (`∀ κ, cap κ ≤ p.eval κ`), with zero
computational assumptions.

*Source.* Parallel-repeated unconditional zero-knowledge committed-AND proof in the UC
`fHCom2`-hybrid model ([Canetti2020], Section 4; [CanettiFischlin2001], Figure 2), specialized to
this library's call-bounded static-corruption statistical UC framework (`UC.Realizes`). -/
theorem realizes_comAnd {cap : ℕ → ℕ} {p : Polynomial ℕ} (hcap : ∀ κ, cap κ ≤ p.eval κ) :
    Realizes (comAndProtocol cap) (fHComAnd cap) := by
  refine (realizesWithin_comAnd cap).emulates fun _ _ => ?_
  have hpb : PolynomiallyBounded cap := (PolynomiallyBounded.polynomial_eval p).mono_of_le hcap
  simpa only [inv_pow] using hpb.negligible_mul_inv_two_pow


/-! #### Concrete boundary examples -/

/-- Valid committed-AND proof completeness at concrete capacity `4`, security parameter `2`, and
inputs `a = true, b = true`. -/
private example :
    (exec (comAndProtocol (fun _ => 4)) (dummyAdversary 2 _ _) ∅
      (comAndHonestEnv (fun _ => 4) 0 0 1 2 true true) 2 []).eval = PMF.pure true :=
  eval_exec_comAndHonestEnv (fun _ => 4) 0 true true 2 []
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Cheating-prover rejection witness: when the second linear opening `v_0` evaluates to `true`
(as forced on at least one challenge bit whenever `d ≠ a && b`), `evalVerifyAux` returns
`.rejected`. -/
private example :
    let l1 := andLin1 4 1 2 0 0 true
    let l2 := andLin2 4 1 2 1 0 true false
    let bank : HComState :=
      { cap := extCap (fun _ => 4) 1
        opened := Function.update (Function.update (fun _ => none) l1 (some false)) l2 (some true)
        openDelivered := Function.update (Function.update (fun _ => false) l1 true) l2 true }
    evalVerifyAux bank 4 1 2 0 1 [true] 1 = .rejected := by
  decide

/-- Abort boundary on `fHComAnd`: after sender `0` aborts, `deliverAnd 0 2` leaves slot `2`
pending and receiver `1`'s `queryAnd 0 1 2` returns `some .aborted`. -/
private example :
    let s1 := (HComAndState.stepInput 0 (.commit 0 true) (HComAndState.init 4)).2
    let s2 := (HComAndState.stepInput 0 (.commit 1 true) s1).2
    let s3 := (HComAndState.stepInput 0 (.commit 2 true) s2).2
    let s4 := (HComAndState.stepInput 0 (.proveAnd 0 1 2) s3).2
    let s5 := (HComAndState.stepBackdoor (.hcom ⟨0, .abort⟩) s4).2
    let s6 := (HComAndState.stepBackdoor (.deliverAnd 0 2) s5).2
    s6.andSlots 0 2 = .pending 0 1 ∧
      (HComAndState.stepInput 1 (.queryAnd 0 1 2) s6).1 = some .aborted := by
  simp [HComAndState.init, HCom2State.init, HComAndState.stepInput, HCom2State.stepInput,
    HComState.stepSender, HComAndState.andHolds, HComAndState.setAnd, HComAndState.stepBackdoor,
    HCom2State.stepBackdoor, HComState.stepBackdoor]


end Cslib.Crypto.Protocols.UC
