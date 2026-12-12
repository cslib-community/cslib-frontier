/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Salted
import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Det
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.BindingPrograms
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# End-to-end asymptotic extracted+ROM VOLE-ACT credit conservation for UOV

Equates `detCommitmentBindingReductionWord` and `saltedCommitmentBindingReductionWord`
with `HashAndSign` binding experiments
(`romBindingExperiment_wordDetScheme_eq_detCommitmentBindingReductionWord`,
`romBindingExperiment_wordSaltedScheme_eq_saltedCommitmentBindingReductionWord`) and establishes
extracted+ROM credit conservation steps `negligible_romExtractedConservationWord_of_eufCma`,
`negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable`, and
`negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`
for the promoted word-level schemes `wordDetScheme` and `wordSaltedScheme` (classical
no-retry ROM under novel `WordPreimageSimulatable`, after `[KosugeXagawa2022]`, Figs. 3–4,
Defs. 4 & 7, Thm. 1; typed query-bounded reductions and idealized inversion-table
`detScheme`/`saltedScheme` in `HashAndSign.lean` retain their original scope).
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

private theorem clipPreimageWord_decodePreimageWord_eq {bound : ℕ} {sig : List Bool}
    (hbound : sig.length ≤ bound) :
    (clipPreimageWord bound (decodePreimageWord sig)).map Subtype.val =
      decodePreimageWord sig := by
  apply clipPreimageWord_map_val_eq
  intro s hs
  exact (decodePreimageWord_length_le sig hs).trans hbound

/-- When the lookup projects to a typed lookup paired with the original bad cache, compare
the continuations at each supported word lookup. -/
private theorem bind_congr_of_cache_projection {α Y Good Bad Out : Type}
    {μ : PMF α} {ν : PMF (Y × Good)}
    {projY : α → Y} {projGood : α → Good} {projBad : α → Bad} {bad : Bad}
    (h : μ.map (fun a => (projY a, (projGood a, projBad a))) =
      ν.map (fun yg => (yg.1, (yg.2, bad))))
    {wordStep : α → PMF Out} {typedStep : Y × Good → PMF Out}
    (hstep : ∀ a ∈ μ.support, projBad a = bad →
      wordStep a = typedStep (projY a, projGood a)) :
    μ.bind wordStep = ν.bind typedStep := by
  apply PMF.bind_congr_of_map_eq_map h (fun p => (p.1, p.2.1)) (fun _ => rfl)
  exact fun a ha he => hstep a ha (congrArg (fun p => p.2.2) he)

private abbrev HasCacheSplit {Q Val : Type} [DecidableEq Q] (tLen : ℕ)
    (parse : List Bool → Option Q) (valMap : Val → BitString tLen)
    (roCache : List (List Bool × Val)) (w : List Bool)
    (μ : PMF (Val × List (List Bool × Val))) : Prop :=
  match parse w with
  | some q =>
    μ.map (fun yr =>
        (valMap yr.1, (filterGoodCache parse valMap yr.2, filterBadCache parse valMap yr.2))) =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) q
        (filterGoodCache parse valMap roCache))).map
        (fun yg => (yg.1, (yg.2, filterBadCache parse valMap roCache)))
  | none =>
    μ.map (fun yr =>
        (valMap yr.1, (filterGoodCache parse valMap yr.2, filterBadCache parse valMap yr.2))) =
      match (filterBadCache parse valMap roCache).lookup w with
      | some y => PMF.pure (y, (filterGoodCache parse valMap roCache,
          filterBadCache parse valMap roCache))
      | none => (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
          (y, (filterGoodCache parse valMap roCache,
            (w, y) :: filterBadCache parse valMap roCache))

private abbrev TypedReq (Sig : Type) :=
  Conservation.Request (List Bool) (List Bool) (List Bool) (List Bool) Sig

private theorem bind_lookupOrSampleWord_congr_of_parse {Q Out : Type} [DecidableEq Q]
    {tLen : ℕ} {parse : List Bool → Option Q} {ro0 : List (List Bool × List Bool)}
    {qL : List Bool} {qR : Q} (embed : Q ↪ List Bool)
    (hiff : ∀ w q, parse w = some q ↔ w = embed q) (hq : parse qL = some qR)
    (hro0 : WordRoCacheInv tLen ro0)
    {wordStep : List Bool × List (List Bool × List Bool) → PMF Out}
    {typedStep : BitString tLen × List (Q × BitString tLen) → PMF Out}
    (hstep : ∀ y ro', (y, ro') ∈ (ProbComp.eval (lookupOrSampleWord tLen qL ro0)).support →
      y.length = tLen → WordRoCacheInv tLen ro' →
      filterBadCache parse (BitString.ofList tLen) ro' =
        filterBadCache parse (BitString.ofList tLen) ro0 →
      wordStep (y, ro') = typedStep (BitString.ofList tLen y,
        filterGoodWordCache parse tLen ro')) :
    (ProbComp.eval (lookupOrSampleWord tLen qL ro0)).bind wordStep =
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) qR
        (filterGoodWordCache parse tLen ro0))).bind typedStep := by
  have hRo := lookupOrSampleWord_map_ofList tLen parse embed hiff ro0 qL
  simp only [hq] at hRo
  refine bind_congr_of_cache_projection hRo fun ⟨y, ro'⟩ hy hbad => ?_
  obtain ⟨hyLen, hro'⟩ := lookupOrSampleWord_support_eq hro0 hy
  exact hstep y ro' hy hyLen hro' hbad

private noncomputable def wordTypedStep {Sig Q State : Type} (tLen : ℕ)
    (parse : List Bool → Option Q) (sigToWord : Sig → List Bool) (wordToSig : List Bool → Sig)
    (outer : (q : TypedReq Sig ⊕ Q) → State →
      PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString tLen) q × State)) :
    Bool × List Bool → List (List Bool × BitString tLen) × State →
      PMF (List Bool × (List (List Bool × BitString tLen) × State))
  | (true, w), st =>
    match parse w with
    | some mr => (outer (Sum.inr mr) st.2).map fun ys => (encBitString tLen ys.1, (st.1, ys.2))
    | none =>
      match st.1.lookup w with
      | some y => PMF.pure (encBitString tLen y, st)
      | none => (Probability.PMF.uniformOfFintype (BitString tLen)).map fun y =>
          (encBitString tLen y, ((w, y) :: st.1, st.2))
  | (false, w), st =>
    (outer (Sum.inl (mapWordRequestSig wordToSig (Conservation.wordRequestDecoder.decode w)))
      st.2).map fun rs => (encSilentOption encBits (rs.1.map sigToWord), (st.1, rs.2))

private theorem eval_runWith_wordAdversaryToTyped_step {Sig Q State : Type} (tLen : ℕ)
    (parse : List Bool → Option Q) (sigToWord : Sig → List Bool) (wordToSig : List Bool → Sig)
    (A : WordROMExtractedAdversary) (n : ℕ) (ck pk : List Bool)
    (outer : (q : TypedReq Sig ⊕ Q) → State →
      PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString tLen) q × State))
    (s₀ : State) :
    ProbOracleComp.runWith outer
      (wordAdversaryToTyped tLen parse sigToWord wordToSig A n ck pk) s₀ =
    (ProbOracleComp.runWith (wordTypedStep tLen parse sigToWord wordToSig outer)
      (A n (encWordPair (pk, ck))) ([], s₀)).map fun (out, _, s) => (out, s) := by
  rw [eval_runWith_wordAdversaryToTyped]
  refine congrArg (PMF.map (α := List Bool × (List (List Bool × BitString tLen) × State))
      fun (out, _, s) => (out, s))
    (congrArg (fun h => ProbOracleComp.runWith h (A n (encWordPair (pk, ck))) ([], s₀))
      (funext fun ⟨isHash, w⟩ => funext fun st => ?_))
  cases isHash
  · rfl
  · dsimp only [wordTypedStep]
    cases parse w <;> rfl

private theorem runWith_map_of_queriesSatisfy {Query : Type} {spec : Query → Type}
    {S₁ S₂ α : Type}
    (h₁ : (q : Query) → S₁ → PMF (spec q × S₁))
    (h₂ : (q : Query) → S₂ → PMF (spec q × S₂))
    (Inv : S₁ → Prop) (f : S₁ → S₂) (QPred : Query → Prop)
    (hstep : ∀ q s₁, QPred q → Inv s₁ →
      (h₁ q s₁).map (fun p => (p.1, f p.2)) = h₂ q (f s₁) ∧
      ∀ a s₁', (a, s₁') ∈ (h₁ q s₁).support → Inv s₁')
    {prog : ProbOracleComp spec α}
    (hQ : prog.QueriesSatisfy QPred)
    {s₁ : S₁} (hs₁ : Inv s₁) :
    (ProbOracleComp.runWith h₁ prog s₁).map (fun p => (p.1, f p.2)) =
      ProbOracleComp.runWith h₂ prog (f s₁) := by
  induction prog using OracleComp.induction generalizing s₁ with
  | pure a =>
    simp [ProbOracleComp.runWith, PMF.pure_map]
  | query_bind q cont ih =>
    rcases OracleComp.QueriesSatisfy.liftBind_iff.mp hQ with ⟨hQq, hcont⟩
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        PMF.map_bind, PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind (ProbComp.unifOracle m)) (funext fun a => ih a (hcont a) hs₁)
    | inr wq =>
      obtain ⟨hmap, hinv⟩ := hstep wq s₁ hQq hs₁
      simp only [ProbOracleComp.runWith, OracleComp.runWith_freeMBind, OracleComp.runWith_query,
        PMF.map_bind, ← hmap, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun x hx => ih x.1 (hcont x.1) (hinv x.1 x.2 hx)

/-- Shared bisimulation equating a word-level conservation binding handler with its typed
`wordAdversaryToTyped` counterpart across deterministic/salted reductions and ROM bridges. -/
private theorem conservation_binding_bisim
    {tLen : ℕ} {Q Sig Val Cache₁ Extra₂ S₂ β : Type} [DecidableEq Q]
    {parse : List Bool → Option Q} {wordToSig : List Bool → Sig} {sigToWord : Sig → List Bool}
    {com : List Bool → List Bool → ℕ → List Bool → List Bool}
    (f : Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool) → β)
    {A : WordROMExtractedAdversary} {n : ℕ} {ck pk : List Bool} {c₀ : Cache₁}
    {lhsStep : Bool × List Bool → Cache₁ × List WordConservationRequest →
      PMF (List Bool × (Cache₁ × List WordConservationRequest))}
    {rhsOuter : (q : TypedReq Sig ⊕ Q) → S₂ →
      PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString tLen) q × S₂)}
    {s₂₀ : S₂} {getAcc₂ : S₂ → List (TypedReq Sig)}
    (valMap : Val → BitString tLen) (valToWord : Val → List Bool)
    (getRo : Cache₁ → List (List Bool × Val)) (setRo : Cache₁ → List (List Bool × Val) → Cache₁)
    (repExtra : Cache₁ → Extra₂)
    (mkS₂ : List (Q × BitString tLen) → List (TypedReq Sig) → Extra₂ → S₂)
    (hs₂₀ : s₂₀ = mkS₂ [] [] (repExtra c₀))
    (RoInv : List (List Bool × Val) → Prop) (ValInv : Val → Prop) (CacheInv : Cache₁ → Prop)
    (hGetSet : ∀ c ro, getRo (setRo c ro) = ro)
    (hRepExtraSet : ∀ c ro, repExtra (setRo c ro) = repExtra c)
    (hGetAcc : ∀ good acc e, getAcc₂ (mkS₂ good acc e) = acc)
    (hCacheRo : ∀ c, CacheInv c → RoInv (getRo c))
    (hSetInv : ∀ c ro, CacheInv c → RoInv ro → CacheInv (setRo c ro))
    (lookupRO : List Bool → List (List Bool × Val) → PMF (Val × List (List Bool × Val)))
    (hRoSplit : ∀ ro w, HasCacheSplit tLen parse valMap ro w (lookupRO w ro))
    (hRoSupp : ∀ {ro w y ro'}, RoInv ro → (y, ro') ∈ (lookupRO w ro).support →
      ValInv y ∧ RoInv ro')
    (hValEnc : ∀ y, ValInv y → valToWord y = encBitString tLen (valMap y))
    {bound : ℕ}
    (hboundSig : (A n (encWordPair (pk, ck))).QueriesSatisfy fun q =>
      (reqToSpendDefault (Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    (hc₀Ro : getRo c₀ = []) (hc₀Inv : CacheInv c₀)
    (vqL : WordSpendReq → List Bool) (vqR : WordSpendReq → Q)
    (checkL : WordSpendReq → Val → Bool) (checkR : WordSpendReq → BitString tLen → Bool)
    (signL : Cache₁ → List WordConservationRequest → WordConservationRequest →
      PMF (List Bool × (Cache₁ × List WordConservationRequest)))
    (signR : List (Q × BitString tLen) → List (TypedReq Sig) → Extra₂ →
      WordConservationRequest → PMF (Option Sig × S₂))
    (hHashL : ∀ w c acc,
      lhsStep (true, w) (c, acc) = (lookupRO w (getRo c)).map fun yr =>
        (valToWord yr.1, (setRo c yr.2, acc)))
    (hHashR : ∀ mr good acc' e,
      rhsOuter (Sum.inr mr) (mkS₂ good acc' e) =
        (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) mr good)).map fun yg =>
          (yg.1, mkS₂ yg.2 acc' e))
    (hIssueL : ∀ w ir c acc, Conservation.wordRequestDecoder.decode w = .issue ir →
      lhsStep (false, w) (c, acc) =
        if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
          signL c acc (.issue ir)
        else PMF.pure (encSilentOption encBits none, (c, acc)))
    (hIssueR : ∀ ir good acc' e,
      rhsOuter (Sum.inl (.issue ir)) (mkS₂ good acc' e) =
        if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
          signR good acc' e (.issue ir)
        else PMF.pure (none, mkS₂ good acc' e))
    (hSpendL : ∀ w sr c acc, Conservation.wordRequestDecoder.decode w = .spend sr →
      lhsStep (false, w) (c, acc) =
        if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !Conservation.hasSpentNullifier acc sr.ctx sr.nullifier then
          (lookupRO (vqL sr) (getRo c)).bind fun yr =>
            if checkL sr yr.1 then signL (setRo c yr.2) acc (.spend sr)
            else PMF.pure (encSilentOption encBits none, (setRo c yr.2, acc))
        else PMF.pure (encSilentOption encBits none, (c, acc)))
    (hSpendR : ∀ sr good acc' e,
      rhsOuter (Sum.inl (mapWordRequestSig wordToSig (.spend sr))) (mkS₂ good acc' e) =
        if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !Conservation.hasSpentNullifier acc' sr.ctx sr.nullifier then
          (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) (vqR sr) good)).bind
            fun yg =>
              if checkR sr yg.1 then signR yg.2 acc' e (.spend sr)
              else PMF.pure (none, mkS₂ yg.2 acc' e)
        else PMF.pure (none, mkS₂ good acc' e))
    (hvq : ∀ sr, parse (vqL sr) = some (vqR sr))
    (hCheck : ∀ (sr : WordSpendReq) y, ValInv y → sr.signature.length ≤ bound →
      checkL sr y = checkR sr (valMap y))
    (hSign : ∀ c acc req, CacheInv c →
      (signL c acc req).map (fun x => (x.1,
          (filterBadCache parse valMap (getRo x.2.1),
            mkS₂ (filterGoodCache parse valMap (getRo x.2.1))
              (x.2.2.map (mapWordRequestSig wordToSig)) (repExtra x.2.1)))) =
        (signR (filterGoodCache parse valMap (getRo c))
            (acc.map (mapWordRequestSig wordToSig)) (repExtra c) req).map
          (fun rs => (encSilentOption encBits (rs.1.map sigToWord),
            (filterBadCache parse valMap (getRo c), rs.2))) ∧
      ∀ a s', (a, s') ∈ (signL c acc req).support → CacheInv s'.1) :
    (ProbOracleComp.runWith lhsStep (A n (encWordPair (pk, ck))) (c₀, [])).bind
        (fun res => PMF.pure (f (romFindBindingCollision com res.2.2))) =
      (ProbOracleComp.runWith rhsOuter
          (wordAdversaryToTyped tLen parse sigToWord wordToSig A n ck pk) s₂₀).bind
        (fun res => PMF.pure (f (romFindBindingCollision com (getAcc₂ res.2)))) := by
  subst hs₂₀
  let repState (st : Cache₁ × List WordConservationRequest) :=
    (filterBadCache parse valMap (getRo st.1), mkS₂ (filterGoodCache parse valMap (getRo st.1))
      (st.2.map (mapWordRequestSig wordToSig)) (repExtra st.1))
  rw [eval_runWith_wordAdversaryToTyped_step tLen parse sigToWord wordToSig A n ck pk rhsOuter]
  have hBisim := runWith_map_of_queriesSatisfy lhsStep
    (wordTypedStep tLen parse sigToWord wordToSig rhsOuter) (fun st => CacheInv st.1) repState _
    ?_ hboundSig (s₁ := (c₀, [])) hc₀Inv
  · simp only [repState, hc₀Ro, filterBadCache, filterGoodCache, List.map_nil,
      List.filterMap_nil] at hBisim
    rw [PMF.bind_map, ← hBisim, PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _, acc⟩ _ => by
      simp only [Function.comp_def, hGetAcc, romFindBindingCollision_map_mapWordRequestSig]
  · intro ⟨isHash, w⟩ ⟨c, acc⟩ hq hInv
    have hRoInv : RoInv (getRo c) := hCacheRo c hInv
    cases isHash
    · dsimp only [wordTypedStep]
      cases hdec : Conservation.wordRequestDecoder.decode w with
      | issue ir =>
        simp only [repState, mapWordRequestSig, hIssueL w ir c acc hdec, hIssueR ir]
        split_ifs
        · exact hSign c acc (.issue ir) hInv
        · simp [pmf_norm, hInv]
      | spend sr =>
        simp only [repState, hSpendL w sr c acc hdec, hSpendR sr,
          hasSpentNullifier_map_mapWordRequestSig]
        split_ifs
        · simp only [PMF.map_bind]
          refine ⟨?_, fun _ _ hs' => by
            supp_cases hs' with ⟨⟨_, ro₁⟩, hy₁, ⟨_, h⟩ | ⟨_, _, rfl⟩⟩
            · exact (hSign _ _ _ (hSetInv c ro₁ hInv (hRoSupp hRoInv hy₁).2)).2 _ _ h
            · exact hSetInv c ro₁ hInv (hRoSupp hRoInv hy₁).2⟩
          have hRo := hRoSplit (getRo c) (vqL sr)
          simp only [HasCacheSplit, hvq sr] at hRo
          refine bind_congr_of_cache_projection hRo fun ⟨y₁, ro₁⟩ hy₁ hbad => ?_
          obtain ⟨hy₁Inv, hro₁Inv⟩ := hRoSupp hRoInv hy₁
          rw [← hCheck sr y₁ hy₁Inv (by simpa only [hdec, reqToSpendDefault] using hq)]
          cases checkL sr y₁
          · simp [pmf_norm, hGetSet, hRepExtraSet, hbad]
          · simpa only [↓reduceIte, hGetSet, hRepExtraSet, hbad] using
              (hSign (setRo c ro₁) acc (.spend sr) (hSetInv c ro₁ hInv hro₁Inv)).1
        · simp [pmf_norm, hInv]
    · rw [hHashL w c acc]
      refine ⟨?_, fun _ _ hs' => by
        supp_cases hs' with ⟨⟨_, ro'⟩, hsupp, _, rfl⟩
        exact hSetInv c ro' hInv (hRoSupp hRoInv hsupp).2⟩
      have hRo := hRoSplit (getRo c) w
      trans (((lookupRO w (getRo c)).map fun yr => (valMap yr.1,
          (filterGoodCache parse valMap yr.2, filterBadCache parse valMap yr.2))).map fun b =>
          (encBitString tLen b.1,
            (b.2.2, mkS₂ b.2.1 (acc.map (mapWordRequestSig wordToSig)) (repExtra c))))
      · rw [PMF.map_comp, PMF.map_comp]
        exact PMF.map_congr_on_support _ _ _ fun ⟨y, ro'⟩ hsupp => by
          simp only [Function.comp_def, repState, hGetSet, hRepExtraSet,
            hValEnc y (hRoSupp hRoInv hsupp).1]
      · dsimp only [wordTypedStep, repState]
        cases hp : parse w <;> simp only [HasCacheSplit, hp] at hRo <;> rw [hRo]
        · cases (filterBadCache parse valMap (getRo c)).lookup w <;> simp [pmf_norm]
        · simp [hHashR, pmf_norm]

/-- Shared word-level commitment-binding reduction bisimulation specializing
`conservation_binding_bisim` to `bindingHandlerWordOf` for `det` and `salted` reductions. -/
private theorem bindingReductionWord_bisim
    {Q Sig Cache Extra₂ S₂ : Type} [DecidableEq Q]
    {sys : WordTrapdoorPreimageSystem}
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    {n bound : ℕ} {ck pk sk : List Bool}
    {parse : List Bool → Option Q} {wordToSig : List Bool → Sig} {sigToWord : Sig → List Bool}
    {getRo : Cache → List (List Bool × List Bool)}
    {setRo : Cache → List (List Bool × List Bool) → Cache}
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    {signWord : BindingCaller → Cache → List WordConservationRequest → WordConservationRequest →
      ProbComp (List Bool × (Cache × List WordConservationRequest))}
    {A : WordROMExtractedAdversary} {c₀ : Cache}
    {rhsOuter : (q : TypedReq Sig ⊕ Q) → S₂ →
      PMF (((fun _ => Option Sig) ⊕ₒ fun _ => BitString (sys.targetLen n)) q × S₂)}
    {s₂₀ : S₂} {getAcc₂ : S₂ → List (TypedReq Sig)}
    (embed : Q ↪ List Bool) (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (repExtra : Cache → Extra₂)
    (mkS₂ : List (Q × BitString (sys.targetLen n)) → List (TypedReq Sig) → Extra₂ → S₂)
    (hs₂₀ : s₂₀ = mkS₂ [] [] (repExtra c₀)) (CacheInv : Cache → Prop)
    (hGetSet : ∀ c ro, getRo (setRo c ro) = ro)
    (hRepExtraSet : ∀ c ro, repExtra (setRo c ro) = repExtra c)
    (hGetAcc : ∀ good acc e, getAcc₂ (mkS₂ good acc e) = acc)
    (hCacheRo : ∀ c, CacheInv c → WordRoCacheInv (sys.targetLen n) (getRo c))
    (hSetInv : ∀ c ro, CacheInv c → WordRoCacheInv (sys.targetLen n) ro → CacheInv (setRo c ro))
    (hboundSig : (A n (encWordPair (pk, ck))).QueriesSatisfy fun q =>
      (reqToSpendDefault (Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    (hc₀Ro : getRo c₀ = []) (hc₀Inv : CacheInv c₀)
    (vqR : WordSpendReq → Q) (checkR : BitString (sys.targetLen n) → Sig → Bool)
    (signR : List (Q × BitString (sys.targetLen n)) → List (TypedReq Sig) → Extra₂ →
      WordConservationRequest → PMF (Option Sig × S₂))
    (hHashR : ∀ mr good acc' e,
      rhsOuter (Sum.inr mr) (mkS₂ good acc' e) =
        (ProbComp.eval (lookupOrSampleTarget (Target := BitString (sys.targetLen n)) mr good)).map
          fun yg => (yg.1, mkS₂ yg.2 acc' e))
    (hIssueR : ∀ ir good acc' e,
      rhsOuter (Sum.inl (.issue ir)) (mkS₂ good acc' e) =
        if decide (com n ck ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then
          signR good acc' e (.issue ir)
        else PMF.pure (none, mkS₂ good acc' e))
    (hSpendR : ∀ sr good acc' e,
      rhsOuter (Sum.inl (mapWordRequestSig wordToSig (.spend sr))) (mkS₂ good acc' e) =
        if decide (com n ck sr.newNullifier sr.ctx sr.newCredit sr.newOpening =
              sr.changeCommitment) &&
            decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
            !Conservation.hasSpentNullifier acc' sr.ctx sr.nullifier then
          (ProbComp.eval (lookupOrSampleTarget (Target := BitString (sys.targetLen n))
              (vqR sr) good)).bind fun yg =>
            if checkR yg.1 (wordToSig sr.signature) then signR yg.2 acc' e (.spend sr)
            else PMF.pure (none, mkS₂ yg.2 acc' e)
        else PMF.pure (none, mkS₂ good acc' e))
    (hvq : ∀ sr, parse (verifyQuery n pk
      (Credit.target (com n ck) Conservation.wordTag sr.inputNote sr.oldOpening) sr.signature) =
      some (vqR sr))
    (hCheck : ∀ (sr : WordSpendReq) y, y.length = sys.targetLen n →
      sr.signature.length ≤ bound →
      verifyCheck n pk
        (Credit.target (com n ck) Conservation.wordTag sr.inputNote sr.oldOpening) sr.signature y =
        checkR (BitString.ofList (sys.targetLen n) y) (wordToSig sr.signature))
    (hSign : ∀ c acc req, CacheInv c →
      (ProbComp.eval (signWord ((n, ck), (pk, sk)) c acc req)).map (fun x => (x.1,
          (filterBadWordCache parse (sys.targetLen n) (getRo x.2.1),
            mkS₂ (filterGoodWordCache parse (sys.targetLen n) (getRo x.2.1))
              (x.2.2.map (mapWordRequestSig wordToSig)) (repExtra x.2.1)))) =
        (signR (filterGoodWordCache parse (sys.targetLen n) (getRo c))
            (acc.map (mapWordRequestSig wordToSig)) (repExtra c) req).map
          (fun rs => (encSilentOption encBits (rs.1.map sigToWord),
            (filterBadWordCache parse (sys.targetLen n) (getRo c), rs.2))) ∧
      ∀ a s', (a, s') ∈ (ProbComp.eval (signWord ((n, ck), (pk, sk)) c acc req)).support →
        CacheInv s'.1) :
    (ProbComp.eval ((A n (encWordPair (pk, ck))).runState
        (bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord
          ((n, ck), (pk, sk))) (c₀, []))).bind
        (fun res => PMF.pure (romFindBindingCollision (com n ck) res.2.2)) =
      (ProbOracleComp.runWith rhsOuter
          (wordAdversaryToTyped (sys.targetLen n) parse sigToWord wordToSig A n ck pk) s₂₀).bind
        (fun res => PMF.pure (romFindBindingCollision (com n ck) (getAcc₂ res.2))) := by
  have hL := ProbOracleComp.eval_runState (A n (encWordPair (pk, ck)))
    (bindingHandlerWordOf sys com getRo setRo verifyQuery verifyCheck signWord ((n, ck), (pk, sk)))
    (c₀, [])
  dsimp only [StateT.run] at hL
  rw [hL]
  exact conservation_binding_bisim id (BitString.ofList (sys.targetLen n)) id getRo setRo repExtra
    mkS₂ hs₂₀ (WordRoCacheInv (sys.targetLen n)) (fun y => y.length = sys.targetLen n) CacheInv
    hGetSet hRepExtraSet hGetAcc hCacheRo hSetInv
    (fun w ro => ProbComp.eval (lookupOrSampleWord (sys.targetLen n) w ro))
    (lookupOrSampleWord_map_ofList (sys.targetLen n) parse embed hiff)
    (fun hro hsupp => lookupOrSampleWord_support_eq hro hsupp)
    (fun y hy => by simpa only [id_eq, encBitString_apply] using (BitString.ofFn_ofList hy).symm)
    hboundSig hc₀Ro hc₀Inv
    (fun sr => verifyQuery n pk
      (Credit.target (com n ck) Conservation.wordTag sr.inputNote sr.oldOpening) sr.signature) vqR
    (fun sr y => verifyCheck n pk
      (Credit.target (com n ck) Conservation.wordTag sr.inputNote sr.oldOpening) sr.signature y)
    (fun sr y => checkR y (wordToSig sr.signature))
    (fun c acc req => ProbComp.eval (signWord ((n, ck), (pk, sk)) c acc req)) signR
    (fun w c acc => by
      simp only [bindingHandlerWordOf, ↓reduceIte, pmf_norm, ← PMF.bind_pure_comp]
      rfl)
    hHashR
    (fun w ir c acc hdec => by
      simp only [bindingHandlerWordOf, Bool.false_eq_true, ↓reduceIte, hdec]
      split_ifs <;> simp [pmf_norm])
    hIssueR
    (fun w sr c acc hdec => by
      simp only [bindingHandlerWordOf, Bool.false_eq_true, ↓reduceIte, hdec]
      split_ifs
      · simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
        split_ifs <;> simp [pmf_norm]
      · simp [pmf_norm])
    hSpendR hvq hCheck hSign

private theorem romExtracted_runWith_toTyped_eq
    {tLen : ℕ} {Q Sig SK₁ SK₂ : Type} [DecidableEq Q]
    {parse : List Bool → Option Q} {wordToSig : List Bool → Sig} {sigToWord : Sig → List Bool}
    {com : List Bool → List Bool → ℕ → List Bool → List Bool}
    {CS : Crypto.Commitment.Scheme Unit (List Bool × List Bool × ℕ) (List Bool) (List Bool)}
    {wordScheme : Crypto.Protocols.ROMSignature.Scheme (List Bool) SK₁ (List Bool) (List Bool)
      (List Bool) (BitString tLen)}
    {typedScheme : Crypto.Protocols.ROMSignature.Scheme (List Bool) SK₂ (List Bool × ℕ) Sig Q
      (BitString tLen)}
    {keys₁ : List Bool × SK₁} {keys₂ : List Bool × SK₂}
    {A : WordROMExtractedAdversary} {n : ℕ} {ck pk : List Bool} {bound : ℕ}
    (embed : Q ↪ List Bool) (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (hboundSig : (A n (encWordPair (pk, ck))).QueriesSatisfy fun q =>
      (reqToSpendDefault (Conservation.wordRequestDecoder.decode q.2)).signature.length ≤ bound)
    (vqL : WordSpendReq → List Bool) (vqR : WordSpendReq → Q)
    (checkL : BitString tLen → List Bool → Bool) (checkR : BitString tLen → Sig → Bool)
    (hvq : ∀ sr, parse (vqL sr) = some (vqR sr))
    (hCheck : ∀ (sr : WordSpendReq) y, sr.signature.length ≤ bound →
      checkL y sr.signature = checkR y (wordToSig sr.signature))
    (hverifyL : ∀ sr,
      (pairROMScheme wordScheme Conservation.wordTag).verify keys₁.1
          (Credit.target com Prod.mk sr.inputNote sr.oldOpening) sr.signature =
        (do let y ← OracleComp.query (vqL sr); pure (checkL y sr.signature)))
    (hverifyR : ∀ sr,
      typedScheme.verify keys₂.1 (Credit.target com Prod.mk sr.inputNote sr.oldOpening)
          (wordToSig sr.signature) =
        (do let y ← OracleComp.query (vqR sr); pure (checkR y (wordToSig sr.signature))))
    (hSign : ∀ (ro : List (List Bool × BitString tLen)) (acc : List WordConservationRequest)
        (req : WordConservationRequest),
      ((pairROMScheme wordScheme Conservation.wordTag).signCoins keys₁.2
          (req.signedMessage Prod.mk) >>= fun coins =>
        (interpret (ROMSignature.oracle (BitString tLen))
          ((pairROMScheme wordScheme Conservation.wordTag).sign keys₁.2
            (req.signedMessage Prod.mk) coins)).run ro >>= fun p =>
          PMF.pure (encSilentOption encBits (some p.1), (p.2, acc ++ [req]))).map
        (fun x => (x.1, (filterBadBitCache parse x.2.1,
          (filterGoodBitCache parse x.2.1, x.2.2.map (mapWordRequestSig wordToSig))))) =
      (typedScheme.signCoins keys₂.2 (req.signedMessage Prod.mk) >>= fun coins =>
        (interpret (ROMSignature.oracle (BitString tLen))
          (typedScheme.sign keys₂.2 (req.signedMessage Prod.mk) coins)).run
            (filterGoodBitCache parse ro) >>= fun p =>
          PMF.pure (some p.1, (p.2, acc.map (mapWordRequestSig wordToSig) ++
            [mapWordRequestSig wordToSig req]))).map
        (fun rs => (encSilentOption encBits (rs.1.map sigToWord),
          (filterBadBitCache parse ro, rs.2)))) :
    let lhsOuter := romExtractedIssuerHandler com
      (pairROMScheme wordScheme Conservation.wordTag) keys₁
    let rhsOuter := romExtractedIssuerHandler com typedScheme keys₂
    (ProbOracleComp.runWith lhsOuter (A.toTyped (encBitString tLen) n ck pk) ([], [])).bind
        (fun res => PMF.pure (CS.isBindingCollision () (romFindBindingCollision com res.2.2))) =
      (ProbOracleComp.runWith rhsOuter
          (wordAdversaryToTyped tLen parse sigToWord wordToSig A n ck pk) ([], [])).bind
        (fun res => PMF.pure (CS.isBindingCollision () (romFindBindingCollision com res.2.2))) := by
  intro lhsOuter rhsOuter
  rw [eval_runWith_toTyped (encBitString tLen) A n ck pk lhsOuter ([], [])]
  let signL ro acc (req : WordConservationRequest) :=
    (pairROMScheme wordScheme Conservation.wordTag).signCoins keys₁.2 (req.signedMessage Prod.mk)
      >>= fun coins => (interpret (ROMSignature.oracle (BitString tLen))
        ((pairROMScheme wordScheme Conservation.wordTag).sign keys₁.2
          (req.signedMessage Prod.mk) coins)).run ro >>= fun p =>
        PMF.pure (encSilentOption encBits (some p.1), (p.2, acc ++ [req]))
  let signR good acc' (_ : Unit) (req : WordConservationRequest) :=
    typedScheme.signCoins keys₂.2 (req.signedMessage Prod.mk) >>= fun coins =>
      (interpret (ROMSignature.oracle (BitString tLen))
        (typedScheme.sign keys₂.2 (req.signedMessage Prod.mk) coins)).run good >>= fun p =>
        PMF.pure (some p.1, (p.2, acc' ++ [mapWordRequestSig wordToSig req]))
  exact conservation_binding_bisim (CS.isBindingCollision ()) id (encBitString tLen) id
    (fun _ ro => ro) (fun _ => ()) (fun good acc _ => (good, acc)) rfl (fun _ => True)
    (fun _ => True) (fun _ => True) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun w ro => ProbComp.eval (lookupOrSampleTarget w ro))
    (lookupOrSampleTarget_map_split tLen parse embed hiff) (fun _ _ => ⟨trivial, trivial⟩)
    (fun _ _ => rfl) hboundSig rfl trivial vqL vqR
    (fun sr y => checkL y sr.signature) (fun sr y => checkR y (wordToSig sr.signature)) signL signR
    (fun w ro acc => by
      simp only [lhsOuter, romExtractedIssuerHandler, pmf_norm, ← eval_lookupOrSampleTarget,
        ← PMF.bind_pure_comp]
      rfl)
    (fun mr good acc' _ => by
      simp only [rhsOuter, romExtractedIssuerHandler, pmf_norm, ← eval_lookupOrSampleTarget,
        ← PMF.bind_pure_comp])
    (fun w ir ro acc hdec => by
      dsimp only
      rw [hdec]
      dsimp only [lhsOuter, romExtractedIssuerHandler]
      split_ifs <;> simp [signL, pmf_norm, Conservation.Request.signedMessage])
    (fun ir good acc' _ => by
      dsimp only [rhsOuter, romExtractedIssuerHandler]
      split_ifs <;> simp [signR, pmf_norm, mapWordRequestSig, Conservation.Request.signedMessage])
    (fun w sr ro acc hdec => by
      dsimp only
      rw [hdec]
      dsimp only [lhsOuter, romExtractedIssuerHandler]
      split_ifs
      · rw [hverifyL sr]
        simp only [interp_norm, pmf_norm, ← eval_lookupOrSampleTarget]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, ro₁⟩ _ => ?_
        split_ifs <;> simp [signL, pmf_norm, Conservation.Request.signedMessage]
      · simp [pmf_norm])
    (fun sr good acc' _ => by
      dsimp only [rhsOuter, romExtractedIssuerHandler, mapWordRequestSig]
      split_ifs
      · have hvr := hverifyR sr
        dsimp only [Conservation.SpendRequest.inputNote] at hvr ⊢
        rw [hvr]
        simp only [interp_norm, pmf_norm, ← eval_lookupOrSampleTarget]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, good₁⟩ _ => ?_
        split_ifs <;> simp [signR, pmf_norm, mapWordRequestSig, Conservation.Request.signedMessage]
      · simp [pmf_norm])
    hvq (fun sr y _ hsig => hCheck sr y hsig)
    (fun ro acc req _ => ⟨hSign ro acc req, fun _ _ _ => trivial⟩)

private theorem lookupOrSampleTarget_signStep_eq {tLen : ℕ} {Q Sig : Type} [DecidableEq Q]
    {parse : List Bool → Option Q} {wordToSig : List Bool → Sig} {sigToWord : Sig → List Bool}
    {ro0 : List (List Bool × BitString tLen)} {acc0 : List WordConservationRequest}
    {req : WordConservationRequest} {qL : List Bool} {qR : Q}
    (embed : Q ↪ List Bool) (hiff : ∀ w q, parse w = some q ↔ w = embed q)
    (hq : parse qL = some qR)
    (mkSigL : BitString tLen → List Bool) (mkSigR : BitString tLen → Sig)
    (hsig : ∀ y, mkSigL y = sigToWord (mkSigR y)) :
    (ProbComp.eval (lookupOrSampleTarget qL ro0)).bind (fun p =>
      PMF.pure (encSilentOption encBits (some (mkSigL p.1)),
        (filterBadBitCache parse p.2,
          (filterGoodBitCache parse p.2,
            (acc0 ++ [req]).map (mapWordRequestSig wordToSig))))) =
    (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen) qR
        (filterGoodBitCache parse ro0))).bind (fun p =>
      PMF.pure (encSilentOption encBits ((some (mkSigR p.1)).map sigToWord),
        (filterBadBitCache parse ro0,
          (p.2, acc0.map (mapWordRequestSig wordToSig) ++
            [mapWordRequestSig wordToSig req])))) := by
  have hRo := lookupOrSampleTarget_map_split tLen parse embed hiff ro0 qL
  simp only [hq] at hRo
  refine bind_congr_of_cache_projection hRo fun ⟨y, ro⟩ _ hbad => ?_
  simp [hsig, hbad]

private theorem eval_wordNoteComScheme_bindingExperiment_congr
    (H : List Bool → List Bool → List Bool) (n : ℕ) (ck : List Bool)
    {red₁ red₂ : Unit → ProbComp (Crypto.Commitment.BindingCollision
      (List Bool × List Bool × ℕ) (List Bool) (List Bool))}
    (h : ProbComp.eval (red₁ ()) = ProbComp.eval (red₂ ())) :
    ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment red₁) =
      ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment red₂) := by
  simp only [Crypto.Commitment.Scheme.bindingExperiment, wordNoteComScheme, pmf_norm, h]

private def wordTagEmbed : (List Bool × ℕ) ↪ List Bool :=
  ⟨fun p => AnonymousToken.Conservation.wordTag p.1 p.2,
    AnonymousToken.Conservation.wordTag_injective⟩

private theorem parseWordTag?_iff_wordTagEmbed (w : List Bool) (q : List Bool × ℕ) :
    parseWordTag? w = some q ↔ w = wordTagEmbed q :=
  parseWordTag?_eq_some_iff w q.1 q.2

private noncomputable def detOuterInv (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (sk : List Bool) :
    BitString (sys.targetLen n) →
    StateT (List (BitString (sys.targetLen n) × Option (BoundedWord bound))) PMF
      (Option (BoundedWord bound)) :=
  fun y invCache =>
    match invCache.lookup y with
    | some x => PMF.pure (x, invCache)
    | none =>
      (ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).map fun x =>
        (x, (y, x) :: invCache)

private theorem lazyInvertWord_step_eq (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (pk sk : List Bool) (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (hboundInv : sysInvBound sys n ≤ bound)
    (invCache : List (List Bool × Option (List Bool)))
    (hInvCacheInv : WordInvCacheInv (sys.targetLen n) bound invCache)
    {yWord : List Bool} (hyLen : yWord.length = sys.targetLen n) :
    ((ProbComp.eval (lazyInvertWord sys n sk yWord invCache)).map fun p =>
        (clipPreimageWord bound p.1,
          p.2.map fun q =>
            (BitString.ofList (sys.targetLen n) q.1, clipPreimageWord bound q.2))) =
      detOuterInv sys n bound sk (BitString.ofList (sys.targetLen n) yWord)
        (invCache.map fun q =>
          (BitString.ofList (sys.targetLen n) q.1, clipPreimageWord bound q.2)) ∧
    ∀ xOpt inv',
      (xOpt, inv') ∈ (ProbComp.eval (lazyInvertWord sys n sk yWord invCache)).support →
      (∀ x, xOpt = some x → x.length ≤ bound) ∧
      WordInvCacheInv (sys.targetLen n) bound inv' := by
  let tLen := sys.targetLen n
  dsimp only [lazyInvertWord, memoize, detOuterInv]
  rw [lookup_map_bitStringInvCache tLen bound invCache hyLen hInvCacheInv]
  cases hlu : invCache.lookup yWord with
  | some xOpt =>
    simp only [Option.map_some, pmf_norm]
    refine ⟨trivial, fun xOpt' inv' hmem => ?_⟩
    supp_cases hmem with ⟨rfl, rfl⟩
    exact ⟨(hInvCacheInv (yWord, xOpt') (List.mem_of_lookup_eq_some hlu)).2, hInvCacheInv⟩
  | none =>
    simp only [Option.map_none, pmf_norm]
    have henc : encBitString tLen (BitString.ofList tLen yWord) = yWord := by
      rw [encBitString_apply, BitString.ofFn_ofList hyLen]
    have hInvEq :
        ProbComp.eval ((toBoundedTyped sys n bound).invert sk (BitString.ofList tLen yWord)) =
          (ProbComp.eval (sys.invert n sk yWord)).map (clipPreimageWord bound) := by
      dsimp only [toBoundedTyped]
      rw [henc, ProbComp.eval_map]
    rw [hInvEq, PMF.map_comp, ← PMF.bind_pure_comp]
    refine ⟨rfl, fun xOpt' inv' hmem => ?_⟩
    supp_cases hmem with ⟨xOpt, hx, rfl, rfl⟩
    have hxBd : ∀ s, xOpt' = some s → s.length ≤ bound := fun s hs =>
      (sysInvBound_spec sys n hkeys (BitString.ofList tLen yWord)
        (by rwa [henc, ← hs])).trans hboundInv
    refine ⟨hxBd, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | heTl
    · exact ⟨hyLen, hxBd⟩
    · exact hInvCacheInv e heTl

private theorem eval_detCommitmentBindingReductionWord_eq
    (sys : WordTrapdoorPreimageSystem)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    ProbComp.eval (detCommitmentBindingReductionWord sys com A n ck) =
      ProbComp.eval (detCommitmentBindingReduction (com n ck)
        (toBoundedTyped sys n bound) (detTypedAdversary sys bound A n ck) ()) := by
  let tLen := sys.targetLen n
  let repInv : List (List Bool × Option (List Bool)) →
      List (BitString tLen × Option (BoundedWord bound)) :=
    List.map fun p => (BitString.ofList tLen p.1, clipPreimageWord bound p.2)
  dsimp only [detCommitmentBindingReductionWord, detCommitmentBindingReduction]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  rw [ProbOracleComp.eval_runState]
  trans ((ProbOracleComp.runWith (detOuterInv sys n bound sk)
      (detBindingProg (com n ck) (toBoundedTyped sys n bound) pk
        (detTypedAdversary sys bound A n ck)) []).bind
    fun a => PMF.pure (romFindBindingCollision (com n ck) a.1))
  swap
  · refine congr (congrArg PMF.bind ?_) rfl
    refine congr (congr (congrArg ProbOracleComp.runWith ?_) rfl) rfl
    funext y invCache
    cases hlu : invCache.lookup y <;>
      simp only [detOuterInv, hlu, pmf_norm, ← PMF.bind_pure_comp]
  dsimp only [detBindingProg, detTypedAdversary]
  simp only [runWith_norm, pmf_norm]
  have hH :
      detBindingHandlerWord sys com =
        bindingHandlerWordOf sys com Prod.fst (fun c ro => (ro, c.2)) detVerifyQuery
          (detVerifyCheck sys)
          (fun caller c acc req => detBindingSignWord sys caller.1.1 caller.2.2 c.1 c.2 acc req) :=
    rfl
  rw [hH]
  let midStep q (st : (_ × _) × _) :=
    PMF.map (fun p => (p.1.1, p.1.2, p.2))
      (ProbOracleComp.runWith (detOuterInv sys n bound sk)
        ((detBindingProgHandler (com n ck) (toBoundedTyped sys n bound) pk q).run st.1) st.2)
  refine bindingReductionWord_bisim (rhsOuter := midStep) (getAcc₂ := fun s => s.1.2)
    wordTagEmbed parseWordTag?_iff_wordTagEmbed (fun c => repInv c.2)
    (fun good acc e => ((good, acc), e)) rfl
    (fun c => WordRoCacheInv tLen c.1 ∧ WordInvCacheInv tLen bound c.2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => h.1)
    (fun _ _ hc hro => ⟨hro, hc.2⟩) (hboundSig pk sk hkeys) rfl
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    (fun sr => Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening)
    (fun y sig => (toBoundedTyped sys n bound).check pk y sig)
    (fun good acc' inv req =>
      (ProbComp.eval (lookupOrSampleTarget (Target := BitString tLen)
          (req.signedMessage Prod.mk) good)).bind fun yg =>
        (detOuterInv sys n bound sk yg.1 inv).map fun xi =>
          (some xi.1, ((yg.2, acc' ++ [mapWordRequestSig (fun sigWord =>
            clipPreimageWord bound (decodePreimageWord sigWord)) req]), xi.2)))
    (fun mr good acc' inv => by
      simp only [midStep, detBindingProgHandler, StateT.run, runWith_norm, pmf_norm,
        ← PMF.bind_pure_comp])
    (fun ir good acc' inv => by
      dsimp only [midStep, detBindingProgHandler, StateT.run]
      split_ifs <;> simp [runWith_norm, pmf_norm, mapWordRequestSig,
        Conservation.Request.signedMessage, ← PMF.bind_pure_comp, tLen])
    (fun sr good acc' inv => by
      dsimp only [midStep, detBindingProgHandler, StateT.run, mapWordRequestSig]
      split_ifs
      · simp only [runWith_norm, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, good₁⟩ _ => ?_
        split_ifs <;> simp [runWith_norm, pmf_norm, Conservation.Request.signedMessage,
          ← PMF.bind_pure_comp, tLen]
      · simp [runWith_norm, pmf_norm])
    (fun sr => parseWordTag?_wordTag _ _)
    (fun sr y hy hsig => by
      rw [detVerifyCheck, toBoundedTyped_check_eq, encBitString_apply, BitString.ofFn_ofList hy,
        clipPreimageWord_decodePreimageWord_eq hsig])
    (fun ⟨ro0, inv0⟩ acc0 req ⟨hro0, hinv0⟩ => by
      refine ⟨?_, fun _ _ hs' => by
        supp_cases hs' [detBindingSignWord] with
          ⟨⟨yW, ro'⟩, hroSupp, ⟨xOpt, inv'⟩, hinvSupp, _, rfl⟩
        rcases lookupOrSampleWord_support_eq hro0 hroSupp with ⟨hyW, hroInv'⟩
        exact ⟨hroInv', (lazyInvertWord_step_eq sys n bound pk sk hkeys hboundInv inv0 hinv0
          hyW).2 xOpt inv' hinvSupp |>.2⟩⟩
      simp only [detBindingSignWord, pmf_norm]
      refine bind_lookupOrSampleWord_congr_of_parse wordTagEmbed parseWordTag?_iff_wordTagEmbed
        (parseWordTag?_wordTag _ _) hro0 fun yW ro' _ hyLen _ hbad => ?_
      have hStep := lazyInvertWord_step_eq sys n bound pk sk hkeys hboundInv inv0 hinv0 hyLen
      rw [← hStep.1, PMF.map_comp, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨xOpt, inv'⟩ hinvSupp => ?_
      have hxBd := (hStep.2 xOpt inv' hinvSupp).1
      dsimp only [tLen] at hbad ⊢
      simp only [Function.comp_def, Option.map_some, clipPreimageWord_map_val_eq bound hxBd,
        filterBadWordCache, hbad, filterGoodWordCache, repInv, tLen, List.map_append,
        List.map_cons, List.map_nil])

private theorem romBindingExperiment_wordDetScheme_eq_toTyped
    (sys : WordTrapdoorPreimageSystem)
    (H : List Bool → List Bool → List Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (pairROMScheme (wordDetScheme sys n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (encBitString (sys.targetLen n)) n ck) =
      romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (detScheme (M := List Bool × ℕ) (toBoundedTyped sys n bound))
        (detTypedAdversary sys bound A n ck) := by
  let tLen := sys.targetLen n
  simp only [romBindingExperiment, runROMExtractedConservation, wordNoteComScheme, pmf_norm]
  have hkg :
      (pairROMScheme (wordDetScheme sys n) AnonymousToken.Conservation.wordTag).keyGen =
        (ProbComp.eval (sys.keyGen n)).bind fun keys =>
          (PMF.pi fun y : BitString tLen =>
            ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)).map fun tbl =>
              (keys.1, (keys.2, fun w => (tbl (BitString.ofList tLen w)).map Subtype.val)) := by
    simp only [pairROMScheme, wordDetScheme, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map]
    exact PMF.bind_pure_comp _ _
  have hkgDet :
      (detScheme (M := List Bool × ℕ) (toBoundedTyped sys n bound)).keyGen =
        (ProbComp.eval (sys.keyGen n)).bind fun keys =>
          (PMF.pi fun y : BitString tLen =>
            ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)).map
            fun tbl => (keys.1, (keys.2, tbl)) := by
    simp only [detScheme, toBoundedTyped, pmf_norm]
    exact PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_pure_comp _ _
  rw [hkg, hkgDet]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  refine PMF.bind_congr_on_support _ _ _ fun tbl _ => ?_
  dsimp only [detTypedAdversary]
  refine romExtracted_runWith_toTyped_eq wordTagEmbed parseWordTag?_iff_wordTagEmbed
    (hboundSig pk sk hkeys)
    (fun sr => AnonymousToken.Credit.target (com n ck) AnonymousToken.Conservation.wordTag
      sr.inputNote sr.oldOpening)
    (fun sr => AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening)
    (fun y sig => sys.wordCheck n pk (encBitString tLen y) (decodePreimageWord sig))
    (fun y sig => (toBoundedTyped sys n bound).check pk y sig)
    (fun _ => parseWordTag?_wordTag _ _)
    (fun sr y hsig => by rw [toBoundedTyped_check_eq, clipPreimageWord_decodePreimageWord_eq hsig])
    (fun _ => rfl) (fun _ => rfl) fun ro acc req => by
      simp only [pairROMScheme, wordDetScheme, detScheme, interp_norm, pmf_norm,
        ← eval_lookupOrSampleTarget]
      exact lookupOrSampleTarget_signStep_eq wordTagEmbed parseWordTag?_iff_wordTagEmbed
        (parseWordTag?_wordTag (req.signedMessage Prod.mk).1 (req.signedMessage Prod.mk).2)
        (fun y => encSilentOption encBits
          ((tbl (BitString.ofList tLen (encBitString tLen y))).map Subtype.val))
        tbl fun y => by simp [encBitString_apply, BitString.ofList_ofFn]

private theorem saltedTyped_embed_injective (sLen : ℕ) :
    Function.Injective
      (fun p : (List Bool × ℕ) × BitString sLen =>
        encProd encBits encBits
          (AnonymousToken.Conservation.wordTag p.1.1 p.1.2, encBitString sLen p.2)) := by
  intro a b h
  rcases Prod.ext_iff.mp ((encProd encBits encBits).injective h) with ⟨hTag, hSalt⟩
  exact Prod.ext (AnonymousToken.Conservation.wordTag_injective hTag)
    ((encBitString sLen).injective hSalt)

private def saltedWordTagEmbed (sLen : ℕ) : ((List Bool × ℕ) × BitString sLen) ↪ List Bool :=
  ⟨fun p =>
    encProd encBits encBits
      (AnonymousToken.Conservation.wordTag p.1.1 p.1.2, encBitString sLen p.2),
    saltedTyped_embed_injective sLen⟩

private theorem parseSaltedTagQuery?_iff_saltedWordTagEmbed (sLen : ℕ) (w : List Bool)
    (q : (List Bool × ℕ) × BitString sLen) :
    parseSaltedTagQuery? sLen w = some q ↔ w = saltedWordTagEmbed sLen q :=
  parseSaltedTagQuery?_eq_some_iff sLen w q.1.1 q.1.2 q.2

private theorem parseSaltedTagQuery?_wordTag_encBitString (sLen : ℕ) (c : List Bool) (r : ℕ)
    (s : BitString sLen) :
    parseSaltedTagQuery? sLen
      (encProd encBits encBits (AnonymousToken.Conservation.wordTag c r, encBitString sLen s)) =
      some ((c, r), s) :=
  (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen _ _).mpr rfl

private theorem encBitString_decodeSaltedSig_fst (sLen : ℕ) (sig : List Bool) :
    encBitString sLen (decodeSaltedSig sLen sig).1 = (parseSaltedSigWord sLen sig).1 := by
  rw [decodeSaltedSig_eq_parse]
  simpa only [encBitString_apply] using BitString.ofFn_ofList (parseSaltedSigWord_length sLen sig)

private theorem clipPreimageWord_decodeSaltedSig_eq (sLen bound : ℕ) {sig : List Bool}
    (hbound : sig.length ≤ bound) :
    (clipPreimageWord bound (decodeSaltedSig sLen sig).2).map Subtype.val =
      (decodeSaltedSig sLen sig).2 := by
  apply clipPreimageWord_map_val_eq
  intro s hs
  exact (decodeSaltedSig_snd_length_le sLen sig hs).trans hbound

private theorem eval_saltedCommitmentBindingReductionWord_eq
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    ProbComp.eval (saltedCommitmentBindingReductionWord sys saltLen com A n ck) =
      ProbComp.eval (saltedCommitmentBindingReduction (com n ck)
        (toBoundedTyped sys n bound) (saltedTypedAdversary sys saltLen bound A n ck) ()) := by
  let tLen := sys.targetLen n
  let sLen := saltLen n
  dsimp only [saltedCommitmentBindingReductionWord, saltedCommitmentBindingReduction]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only
  rw [ProbOracleComp.eval_runState]
  dsimp only [saltedTypedAdversary]
  have hH :
      saltedBindingHandlerWord sys saltLen com =
        bindingHandlerWordOf sys com id (fun _ ro => ro) (saltedVerifyQuery saltLen)
          (saltedVerifyCheck sys saltLen)
          (fun caller ro acc req =>
            saltedBindingSignWord sys (saltLen caller.1.1) caller.1.1 caller.2.2 ro acc req) :=
    rfl
  rw [hH]
  refine bindingReductionWord_bisim (getAcc₂ := Prod.snd) (saltedWordTagEmbed sLen)
    (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen) (fun _ => ())
    (fun good acc _ => (good, acc)) rfl (WordRoCacheInv tLen) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ h => h) (fun _ _ _ h => h) (hboundSig pk sk hkeys) rfl
    (fun _ h => by cases h)
    (fun sr => (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening,
      (decodeSaltedSig sLen sr.signature).1))
    (fun y sig => (toBoundedTyped sys n bound).check pk y sig.2)
    (fun good acc' _ req =>
      (Probability.PMF.uniformOfFintype (BitString sLen)).bind fun s =>
        (ProbComp.eval (lookupOrSampleTarget (req.signedMessage Prod.mk, s) good)).bind fun yg =>
          (ProbComp.eval ((toBoundedTyped sys n bound).invert sk yg.1)).map fun xOpt =>
            (some (s, xOpt), (yg.2, acc' ++ [mapWordRequestSig (fun sigWord =>
              ((decodeSaltedSig sLen sigWord).1,
                clipPreimageWord bound (decodeSaltedSig sLen sigWord).2)) req])))
    (fun mr good acc' _ => by
      simp only [saltedBindingHandler, pmf_norm, ← PMF.bind_pure_comp])
    (fun ir good acc' _ => by
      dsimp only [saltedBindingHandler]
      split_ifs <;> simp [pmf_norm, ProbComp.eval_uniform, mapWordRequestSig,
        Conservation.Request.signedMessage, ← PMF.bind_pure_comp, sLen])
    (fun sr good acc' _ => by
      dsimp only [saltedBindingHandler, mapWordRequestSig]
      split_ifs
      · simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, good₁⟩ _ => ?_
        split_ifs <;> simp [pmf_norm, ProbComp.eval_uniform, Conservation.Request.signedMessage,
          ← PMF.bind_pure_comp, sLen]
      · simp [pmf_norm])
    (fun sr => by
      dsimp only [saltedVerifyQuery, Credit.target]
      rw [← encBitString_decodeSaltedSig_fst sLen sr.signature,
        parseSaltedTagQuery?_wordTag_encBitString])
    (fun sr y hy hsig => by
      rw [saltedVerifyCheck, toBoundedTyped_check_eq, encBitString_apply, BitString.ofFn_ofList hy]
      exact congrArg (sys.wordCheck n pk y)
        (clipPreimageWord_decodeSaltedSig_eq sLen bound hsig).symm)
    (fun ro0 acc0 req hro0 => by
      refine ⟨?_, fun _ _ hs' => by
        supp_cases hs' [saltedBindingSignWord] with ⟨r, _, ⟨y, ro'⟩, hy, xOpt, _, _, rfl⟩
        exact (lookupOrSampleWord_support_eq hro0 hy).2⟩
      simp only [saltedBindingSignWord, pmf_norm, BitString.eval_sampleList, BitString.uniformList]
      refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
      refine bind_lookupOrSampleWord_congr_of_parse (saltedWordTagEmbed sLen)
        (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen)
        (parseSaltedTagQuery?_wordTag_encBitString sLen
          (req.signedMessage Prod.mk).1 (req.signedMessage Prod.mk).2 s)
        hro0 fun y ro' _ hyLen _ hbad => ?_
      have hyEq : encBitString (sys.targetLen n) (BitString.ofList tLen y) = y := by
        simpa only [encBitString_apply] using BitString.ofFn_ofList hyLen
      simp only [toBoundedTyped, pmf_norm, hyEq, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun xOpt hxOpt => ?_
      have hclip : (clipPreimageWord bound xOpt).map Subtype.val = xOpt :=
        clipPreimageWord_map_val_eq bound fun pre hpre =>
          (sysInvBound_spec sys n hkeys (BitString.ofList tLen y)
            (hyEq.symm ▸ hpre ▸ hxOpt)).trans hboundInv
      dsimp only [id_eq, sLen, tLen] at hbad ⊢
      simp only [Option.map_some, encBitString_apply, hclip, filterBadWordCache, hbad,
        filterGoodWordCache, List.map_append, List.map_cons, List.map_nil])

private theorem romBindingExperiment_wordSaltedScheme_eq_toTyped
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (n bound : ℕ) (ck : List Bool)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSig : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support →
      (A n (AnonymousToken.encWordPair (pk, ck))).QueriesSatisfy fun q =>
        (reqToSpendDefault
          (AnonymousToken.Conservation.wordRequestDecoder.decode q.2)).signature.length ≤
          bound) :
    romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (pairROMScheme (wordSaltedScheme sys saltLen n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (encBitString (sys.targetLen n)) n ck) =
      romBindingExperiment (com n ck) (wordNoteComScheme H n ck)
        (saltedScheme (toBoundedTyped sys n bound) (BitString (saltLen n)))
        (saltedTypedAdversary sys saltLen bound A n ck) := by
  let sLen := saltLen n
  simp only [romBindingExperiment, runROMExtractedConservation, wordNoteComScheme,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
  change (ProbComp.eval (sys.keyGen n)).bind _ = (ProbComp.eval (sys.keyGen n)).bind _
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [saltedTypedAdversary]
  refine romExtracted_runWith_toTyped_eq (saltedWordTagEmbed sLen)
    (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen) (hboundSig pk sk hkeys)
    (fun sr => encProd encBits encBits (AnonymousToken.Credit.target (com n ck)
      AnonymousToken.Conservation.wordTag sr.inputNote sr.oldOpening,
      encBitString sLen (decodeSaltedSig sLen sr.signature).1))
    (fun sr => (AnonymousToken.Credit.target (com n ck) Prod.mk sr.inputNote sr.oldOpening,
      (decodeSaltedSig sLen sr.signature).1))
    (fun y sig =>
      sys.wordCheck n pk (encBitString (sys.targetLen n) y) (decodeSaltedSig sLen sig).2)
    (fun y sig => (toBoundedTyped sys n bound).check pk y sig.2)
    (fun sr => parseSaltedTagQuery?_wordTag_encBitString sLen _ _ _)
    (fun sr y hsig => by
      rw [toBoundedTyped_check_eq, clipPreimageWord_decodeSaltedSig_eq sLen bound hsig])
    (fun _ => rfl) (fun _ => rfl) fun ro acc req => by
      simp only [pairROMScheme, wordSaltedScheme, saltedScheme, interp_norm, pmf_norm,
        ← eval_lookupOrSampleTarget]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun tbl _ => ?_
      dsimp only [Function.comp_def]
      exact lookupOrSampleTarget_signStep_eq (saltedWordTagEmbed sLen)
        (parseSaltedTagQuery?_iff_saltedWordTagEmbed sLen)
        (parseSaltedTagQuery?_wordTag_encBitString sLen (req.signedMessage Prod.mk).1
          (req.signedMessage Prod.mk).2 r)
        (fun y => encProd encBits (encSilentOption encBits)
          (encBitString sLen r, (tbl y).map Subtype.val))
        (fun y => (r, tbl y)) fun _ => rfl

private theorem isCollision_noteCollisionToPair (H : List Bool → List Bool → List Bool)
    (n : ℕ) (ck : List Bool)
    (col : Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ) (List Bool) (List Bool))
    (hbind : (wordNoteComScheme H n ck).isBindingCollision () col = true) :
    Crypto.isCollision H (fun _ _ => true) n ck
      (AnonymousToken.Conservation.noteCollisionToPair col).1
      (AnonymousToken.Conservation.noteCollisionToPair col).2 = true := by
  simp only [wordNoteComScheme, Crypto.Commitment.Scheme.isBindingCollision,
    Bool.and_eq_true, decide_eq_true_eq] at hbind
  rcases hbind with ⟨⟨hne, hc0⟩, hc1⟩
  simp only [Crypto.isCollision, AnonymousToken.Conservation.noteCollisionToPair,
    Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨fun heq => hne ?_, hc0.trans hc1.symm⟩
  have hinj := AnonymousToken.Conservation.encComInput.injective heq
  exact Prod.ext (congrArg AnonymousToken.Conservation.ComInput.nullifier hinj)
    (Prod.ext (congrArg AnonymousToken.Conservation.ComInput.context hinj)
      (congrArg AnonymousToken.Conservation.ComInput.credit hinj))

private theorem negligible_wordNoteComBinding_of_isPPT
    (H : List Bool → List Bool → List Bool) (hCR : CollisionResistant H)
    (red : ℕ → List Bool →
      ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
        (List Bool) (List Bool)))
    (hredPPT : IsPPTOn AnonymousToken.encParamInput
      AnonymousToken.Conservation.encWordBindingCollision fun p => red p.1 p.2) :
    Negligible (fun n => Game.succProbability
      ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
        ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment (fun _ => red n ck)))) := by
  let collFinder : Crypto.CollisionFinder :=
    fun n ck => AnonymousToken.Conservation.noteCollisionToPair <$> red n ck
  have hcollPPT : IsPPT (encProd encBits encBits) collFinder :=
    (hredPPT.map AnonymousToken.Conservation.computableInPolyTime_noteCollisionToPair).isPPT
  have hcollNeg := hCR.negligible collFinder hcollPPT
  refine negligible_of_le hcollNeg fun n => ?_
  have hle :
      ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
          ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment (fun _ => red n ck))) true ≤
        (ProbComp.eval (Crypto.collisionGame H (fun _ _ => true) collFinder n)) true := by
    rw [Crypto.collisionGame, ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ck _ => ?_
    simp only [Crypto.Commitment.Scheme.bindingExperiment, wordNoteComScheme, collFinder, pmf_norm]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun col _ => ?_
    cases hcol : (wordNoteComScheme H n ck).isBindingCollision () col
    · dsimp only [wordNoteComScheme] at hcol
      simp [hcol]
    · have hcol'' : (wordNoteComScheme H n ck).isBindingCollision () col = true := hcol
      dsimp only [wordNoteComScheme] at hcol''
      rw [isCollision_noteCollisionToPair H n ck col hcol]
      simp [hcol'']
  ennreal_to_nnreal [Game.succProbability] using hle

private theorem exists_wordPreimageOptBound (sys : WordTrapdoorPreimageSystem) :
    ∃ optBound : ℕ → ℕ,
      ComputableInPolyTime optBound encUnary encUnary ∧
      ∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
        ∀ y : BitString (sys.targetLen n),
          ∀ xOpt ∈ (ProbComp.eval (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).support,
            (encSilentOption encBits xOpt).length ≤ optBound n := by
  obtain ⟨keyBound, _, hkeyPoly, _, hkeyLen, _, _⟩ := sys.exists_bounds
  obtain ⟨ci, di, hinvLen⟩ := sys.invert_ppt.length_le
  let inBound : ℕ → ℕ := fun n => 2 * n + 1 + (2 * keyBound n + 1 + sys.targetLen n)
  let optBound : ℕ → ℕ := fun n => ci * (inBound n + 1) ^ di
  have htarget := sys.targetLen_poly
  refine ⟨optBound, by dsimp [optBound, inBound]; fun_prop, fun n keys hkeys y xOpt hxOpt => ?_⟩
  have hsk : keys.2.length ≤ keyBound n := (hkeyLen n keys hkeys).2
  have hin :
      (encProd encUnary (encProd encBits encBits)
        (n, keys.2, encBitString (sys.targetLen n) y)).length ≤ inBound n := by
    enc_len [encBitString_apply, List.length_ofFn, inBound]
  exact (hinvLen (n, keys.2, encBitString (sys.targetLen n) y) xOpt hxOpt).trans
    (Nat.mul_le_mul_left ci (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) di))

private theorem wordInvTable_support_length_le (sys : WordTrapdoorPreimageSystem)
    {optBound : ℕ → ℕ}
    (hoptLe : ∀ n keys, keys ∈ (ProbComp.eval (sys.keyGen n)).support →
      ∀ y : BitString (sys.targetLen n),
        ∀ xOpt ∈ (ProbComp.eval (sys.invert n keys.2 (encBitString (sys.targetLen n) y))).support,
          (encSilentOption encBits xOpt).length ≤ optBound n)
    {n : ℕ} {pk sk : List Bool}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    {tbl : BitString (sys.targetLen n) → Option (List Bool)}
    (htbl : tbl ∈ (wordInvTable sys n sk).support) (y : BitString (sys.targetLen n)) :
    (encSilentOption encBits (tbl y)).length ≤ optBound n := by
  dsimp only [wordInvTable] at htbl
  rw [PMF.mem_support_map_iff] at htbl
  rcases htbl with ⟨bTbl, hbTbl, rfl⟩
  have hMem := (Probability.PMF.mem_support_pi_iff _ _).mp hbTbl y
  rw [PMF.mem_support_map_iff] at hMem
  rcases hMem with ⟨xOpt, hxOptSupp, hxOptEq⟩
  dsimp only
  rw [← hxOptEq, clipPreimageWord_map_val_eq (sysInvBound sys n)
    fun _ hs => sysInvBound_spec sys n hkeys y (hs ▸ hxOptSupp)]
  exact hoptLe n (pk, sk) hkeys y xOpt hxOptSupp

private theorem romSignature_query_pure_support {Q D Out : Type} [DecidableEq Q]
    [Fintype D] [Nonempty D] {q : Q} {f : D → Out} {dCache dCache' : List (Q × D)} {out : Out}
    (h : (out, dCache') ∈ ((interpret (ROMSignature.oracle D)
      (OracleComp.query q >>= fun y => pure (f y))).run dCache).support) :
    ∃ y : D, out = f y := by
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨y, _⟩, _, rfl, _⟩
  exact ⟨y, rfl⟩

private theorem exists_wordDetScheme_sigBound (sys : WordTrapdoorPreimageSystem) :
    ∃ sigBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
        AnonymousToken.encNatPair encUnary ∧
      ∀ n pk sk, (pk, sk) ∈ (wordDetScheme sys n).keyGen.support →
        ∀ msg coins, coins ∈ ((wordDetScheme sys n).signCoins sk msg).support →
          ∀ (dCache : List (List Bool × BitString (sys.targetLen n))) sig dCache',
            (sig, dCache') ∈ ((interpret (ROMSignature.oracle (BitString (sys.targetLen n)))
              ((wordDetScheme sys n).sign sk msg coins)).run dCache).support →
            sig.length ≤ sigBound n msg.length := by
  obtain ⟨optBound, hoptPoly, hoptLe⟩ := exists_wordPreimageOptBound sys
  refine ⟨fun n _ => optBound n, by realize_ppt, ?_⟩
  intro n pk sk hkeys msg _ _ dCache sig dCache' hsupp
  dsimp only [wordDetScheme] at hkeys hsupp
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  rcases hkeys with ⟨⟨pk', sk'⟩, hkeysSupp, tbl, htblSupp, rfl, rfl⟩
  obtain ⟨y, rfl⟩ := romSignature_query_pure_support hsupp
  simpa only [encBitString_apply, BitString.ofList_ofFn] using
    wordInvTable_support_length_le sys hoptLe hkeysSupp htblSupp y

private theorem exists_wordSaltedScheme_sigBound (sys : WordTrapdoorPreimageSystem)
    {saltLen : ℕ → ℕ} (hsalt : ComputableInPolyTime saltLen encUnary encUnary) :
    ∃ sigBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
        AnonymousToken.encNatPair encUnary ∧
      ∀ n pk sk, (pk, sk) ∈ (wordSaltedScheme sys saltLen n).keyGen.support →
        ∀ msg coins, coins ∈ ((wordSaltedScheme sys saltLen n).signCoins sk msg).support →
          ∀ (dCache : List (List Bool × BitString (sys.targetLen n))) sig dCache',
            (sig, dCache') ∈ ((interpret (ROMSignature.oracle (BitString (sys.targetLen n)))
              ((wordSaltedScheme sys saltLen n).sign sk msg coins)).run dCache).support →
            sig.length ≤ sigBound n msg.length := by
  obtain ⟨optBound, hoptPoly, hoptLe⟩ := exists_wordPreimageOptBound sys
  let sigBound : ℕ → ℕ → ℕ := fun n _ => 2 * saltLen n + 1 + optBound n
  refine ⟨sigBound, by realize_ppt [sigBound], ?_⟩
  intro n pk sk hkeys msg coins hcoins dCache sig dCache' hsupp
  dsimp only [wordSaltedScheme] at hkeys hsupp
  let coins' : BitString (saltLen n) × (BitString (sys.targetLen n) → Option (List Bool)) := coins
  have hcoins' : coins' ∈ ((Probability.PMF.uniformOfFintype (BitString (saltLen n))).bind fun r =>
      (wordInvTable sys n sk).bind fun f => PMF.pure (r, f)).support := hcoins
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcoins'
  rcases hcoins' with ⟨r, _, tbl, htblSupp, hcoinsEq⟩
  obtain ⟨y, rfl⟩ := romSignature_query_pure_support hsupp
  have hyLen := wordInvTable_support_length_le sys hoptLe hkeys htblSupp y
  rw [show coins.2 = tbl from congrArg Prod.snd hcoinsEq]
  enc_len [encWordOptPair, encBitString_apply, List.length_ofFn, sigBound]

/-- Concrete word-level extracted + ROM credit conservation bound for any ROM signature scheme
satisfying the verification/output-length interface (`verifyQuery`, `verifyCheck`, `sigBound`,
`digestBound`), decomposing `romExtractedConservationWordGame` into `wordEufCmaGame` of
`sampledRomTargetForgerWord` plus the sampled-`ck` `romBindingExperiment` probability. -/
theorem romExtractedConservationWordGame_succProbability_le
    {SK : Type} {Digest : ℕ → Type}
    [(n : ℕ) → Fintype (Digest n)] [(n : ℕ) → Nonempty (Digest n)]
    (digestEncoding : (n : ℕ) → Digest n ↪ List Bool)
    (scheme : (n : ℕ) → Crypto.Protocols.ROMSignature.Scheme (List Bool) SK
      (List Bool) (List Bool) (List Bool) (Digest n))
    (H : List Bool → List Bool → List Bool)
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (n : ℕ)
    (hverify : ∀ pk m sig,
      (scheme n).verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding n d))))
    (hsigLen : ∀ pk sk, (pk, sk) ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest n)) sig dCache',
          (sig, dCache') ∈ ((interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ d : Digest n, (digestEncoding n d).length ≤ digestBound n)
    (A : WordROMExtractedAdversary) :
    Game.succProbability (romExtractedConservationWordGame digestEncoding scheme H A n) ≤
      Game.succProbability (ROMSignature.wordEufCmaGame (digestEncoding n) (scheme n)
        (sampledRomTargetForgerWord sigBound digestBound
          (AnonymousToken.Conservation.wordNoteCom H) verifyQuery verifyCheck A n)) +
      Game.succProbability
        ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
          romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
            (wordNoteComScheme H n ck)
            (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
            (A.toTyped (digestEncoding n) n ck)) := by
  have hbound :
      (romExtractedConservationWordGame digestEncoding scheme H A n) true ≤
        (ROMSignature.wordEufCmaGame (digestEncoding n) (scheme n)
          (sampledRomTargetForgerWord sigBound digestBound
            (AnonymousToken.Conservation.wordNoteCom H) verifyQuery verifyCheck A n)) true +
          ((ProbComp.eval (BitString.sampleList n)).bind fun ck =>
            romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
              (wordNoteComScheme H n ck)
              (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
              (A.toTyped (digestEncoding n) n ck)) true := by
    dsimp only [romExtractedConservationWordGame, PMF.monad_bind_eq_bind]
    rw [← eval_wordEufCmaGame_sampledRomTargetForgerWord_eq_worldGame (digestEncoding n)
        (scheme n) (AnonymousToken.Conservation.wordNoteCom H) verifyQuery verifyCheck sigBound
        digestBound n hdigestLen hsigLen hverify A]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun ck _ => ?_
    have hcons := romExtractedConservationExperiment_succProbability_le
      (AnonymousToken.Conservation.wordNoteCom H n ck) (wordNoteComScheme H n ck)
      (fun _ _ _ _ _ _ => rfl) (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
      (A.toTyped (digestEncoding n) n ck)
    ennreal_to_nnreal [Game.succProbability] using hcons
  ennreal_to_nnreal [Game.succProbability, Pi.add_apply] using hbound

/-- Generic word-level credit conservation step in the extracted + ROM model: for any
`ROMSignature.EUFCMA` scheme whose verification oracle query and check are efficient, any
collision-resistant note commitment hash `H`, and any efficient binding-collision extractor `red`
matching `romBindingExperiment`, every oracle-PPT adversary has negligible advantage in
`romExtractedConservationWordGame`. -/
theorem negligible_romExtractedConservationWord_of_eufCma
    {SK : Type} {Digest : ℕ → Type}
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)]
    {digestEncoding : (n : ℕ) → Digest n ↪ List Bool}
    {scheme : (n : ℕ) → Crypto.Protocols.ROMSignature.Scheme (List Bool) SK
      (List Bool) (List Bool) (List Bool) (Digest n)}
    (hEuf : Crypto.Protocols.ROMSignature.EUFCMA digestEncoding scheme)
    {H : List Bool → List Bool → List Bool}
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    {sigBound : ℕ → ℕ → ℕ} {digestBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      AnonymousToken.encNatPair encUnary)
    (hdigestBound : ComputableInPolyTime digestBound encUnary encUnary)
    {verifyQuery : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hvq : ComputableInPolyTime (fun p => verifyQuery p.1.1 p.1.2 p.2.1 p.2.2)
      encVerifyQueryInput encBits)
    {verifyCheck : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    (hvc : ComputableInPolyTime (fun p => verifyCheck p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encVerifyCheckInput encBool)
    (hverify : ∀ n pk m sig,
      (scheme n).verify pk m sig = (do
        let d ← OracleComp.query (verifyQuery n pk m sig)
        pure (verifyCheck n pk m sig (digestEncoding n d))))
    (hsigLen : ∀ n pk sk, (pk, sk) ∈ (scheme n).keyGen.support →
      ∀ msg coins, coins ∈ ((scheme n).signCoins sk msg).support →
        ∀ (dCache : List (List Bool × Digest n)) sig dCache',
          (sig, dCache') ∈ ((interpret (ROMSignature.oracle (Digest n))
            ((scheme n).sign sk msg coins)).run dCache).support →
          sig.length ≤ sigBound n msg.length)
    (hdigestLen : ∀ n (d : Digest n), (digestEncoding n d).length ≤ digestBound n)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A)
    (red : ℕ → List Bool →
      ProbComp (Crypto.Commitment.BindingCollision (List Bool × List Bool × ℕ)
        (List Bool) (List Bool)))
    (hredPPT : IsPPTOn AnonymousToken.encParamInput
      AnonymousToken.Conservation.encWordBindingCollision fun p => red p.1 p.2)
    (hbind : ∀ n ck, ck ∈ (ProbComp.eval (BitString.sampleList n)).support →
      romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
        (wordNoteComScheme H n ck)
        (pairROMScheme (scheme n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (digestEncoding n) n ck) =
        ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment (fun _ => red n ck))) :
    Negligible (fun n => Game.succProbability
      (romExtractedConservationWordGame digestEncoding scheme H A n)) := by
  have hcom := AnonymousToken.Conservation.computableInPolyTime_wordNoteCom hHPoly
  have hforgeNeg := romTargetForgerWord_eufCma_negligible hEuf hsigBound hdigestBound
    hcom hvq hvc hA
  have hbindNeg := negligible_wordNoteComBinding_of_isPPT H hCR red hredPPT
  negligible using fun n => by
    have hle := romExtractedConservationWordGame_succProbability_le digestEncoding scheme H n
      (hverify n) (hsigLen n) (hdigestLen n) A (sigBound := sigBound) (digestBound := digestBound)
      (verifyQuery := verifyQuery) (verifyCheck := verifyCheck)
    rewrite [PMF.bind_congr_on_support _ _ _ (hbind n)] at hle
    exact hle

/-- Equates the word-level `romBindingExperiment` for deterministic unsalted trapdoor signatures
(`wordDetScheme sys`) with `wordNoteComScheme`'s binding experiment applied to
`detCommitmentBindingReductionWord`. -/
theorem romBindingExperiment_wordDetScheme_eq_detCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem) (H : List Bool → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (hA : IsOraclePPT encBits A) (n : ℕ) (ck : List Bool) :
    romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
        (wordNoteComScheme H n ck)
        (pairROMScheme (wordDetScheme sys n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (encBitString (sys.targetLen n)) n ck) =
      ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment
        (fun _ => detCommitmentBindingReductionWord sys
          (AnonymousToken.Conservation.wordNoteCom H) A n ck)) := by
  obtain ⟨bound, hboundInv, hboundSig⟩ := exists_wordAdv_spendSig_bound sys hA n ck
  rw [romBindingExperiment_wordDetScheme_eq_toTyped sys H
      (AnonymousToken.Conservation.wordNoteCom H) A n bound ck hboundInv hboundSig,
    romBindingExperiment_detScheme_eq (AnonymousToken.Conservation.wordNoteCom H n ck)
      (wordNoteComScheme H n ck) (toBoundedTyped sys n bound)
      (detTypedAdversary sys bound A n ck)]
  exact eval_wordNoteComScheme_bindingExperiment_congr H n ck
    (eval_detCommitmentBindingReductionWord_eq sys (AnonymousToken.Conservation.wordNoteCom H)
      A n bound ck hboundInv hboundSig).symm

/-- Extracted + ROM credit conservation step for deterministic unsalted hash-and-sign trapdoor
signatures (`wordDetScheme`): combines `wordDetScheme_eufCma_of_wordPreimageSimulatable` with
collision resistance of `H` to give negligible overspending probability in
`romExtractedConservationWordGame`. -/
theorem negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable
    (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    (A : WordROMExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (wordDetScheme sys) H A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := exists_wordDetScheme_sigBound sys
  have hEuf := wordDetScheme_eufCma_of_wordPreimageSimulatable sys hPR hPS
  have hcom := AnonymousToken.Conservation.computableInPolyTime_wordNoteCom hHPoly
  have hredPPT := isPPT_detCommitmentBindingReductionWord sys hcom hA
  refine negligible_romExtractedConservationWord_of_eufCma hEuf hHPoly hCR
    hsigPoly sys.targetLen_poly computableInPolyTime_detVerifyQuery
    (computableInPolyTime_detVerifyCheck sys)
    (fun _ _ _ _ => rfl) hsigLen
    (fun n d => by simp [encBitString_apply])
    hA (detCommitmentBindingReductionWord sys (AnonymousToken.Conservation.wordNoteCom H) A)
    hredPPT fun n ck _ =>
      romBindingExperiment_wordDetScheme_eq_detCommitmentBindingReductionWord sys H A hA n ck

/-- Equates the word-level `romBindingExperiment` for salted trapdoor signatures
(`wordSaltedScheme sys saltLen`) with `wordNoteComScheme`'s binding experiment applied to
`saltedCommitmentBindingReductionWord`. -/
theorem romBindingExperiment_wordSaltedScheme_eq_saltedCommitmentBindingReductionWord
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (A : WordROMExtractedAdversary) (hA : IsOraclePPT encBits A) (n : ℕ) (ck : List Bool) :
    romBindingExperiment (AnonymousToken.Conservation.wordNoteCom H n ck)
        (wordNoteComScheme H n ck)
        (pairROMScheme (wordSaltedScheme sys saltLen n) AnonymousToken.Conservation.wordTag)
        (A.toTyped (encBitString (sys.targetLen n)) n ck) =
      ProbComp.eval ((wordNoteComScheme H n ck).bindingExperiment
        (fun _ => saltedCommitmentBindingReductionWord sys saltLen
          (AnonymousToken.Conservation.wordNoteCom H) A n ck)) := by
  obtain ⟨bound, hboundInv, hboundSig⟩ := exists_wordAdv_spendSig_bound sys hA n ck
  rw [romBindingExperiment_wordSaltedScheme_eq_toTyped sys saltLen H
      (AnonymousToken.Conservation.wordNoteCom H) A n bound ck hboundInv hboundSig,
    romBindingExperiment_saltedScheme_eq (AnonymousToken.Conservation.wordNoteCom H n ck)
      (wordNoteComScheme H n ck) (toBoundedTyped sys n bound)
      (saltedTypedAdversary sys saltLen bound A n ck)]
  exact eval_wordNoteComScheme_bindingExperiment_congr H n ck
    (eval_saltedCommitmentBindingReductionWord_eq sys saltLen
      (AnonymousToken.Conservation.wordNoteCom H) A n bound ck hboundInv hboundSig).symm

/-- Extracted + ROM credit conservation step for salted hash-and-sign trapdoor signatures
(`wordSaltedScheme`): combines `wordSaltedScheme_eufCma_of_wordPreimageSimulatable` with
collision resistance of `H` to give negligible overspending probability in
`romExtractedConservationWordGame`. -/
theorem negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hsaltNeg : Negligible (fun n => (2⁻¹ : ℝ≥0) ^ saltLen n))
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H)
    (A : WordROMExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (wordSaltedScheme sys saltLen) H A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := exists_wordSaltedScheme_sigBound sys hsaltLen
  have hEuf := wordSaltedScheme_eufCma_of_wordPreimageSimulatable sys saltLen hsaltLen hsaltNeg
    hPR hPS
  have hcom := AnonymousToken.Conservation.computableInPolyTime_wordNoteCom hHPoly
  have hredPPT := isPPT_saltedCommitmentBindingReductionWord sys hsaltLen hcom hA
  refine negligible_romExtractedConservationWord_of_eufCma hEuf hHPoly hCR
    hsigPoly sys.targetLen_poly (computableInPolyTime_saltedVerifyQuery hsaltLen)
    (computableInPolyTime_saltedVerifyCheck sys hsaltLen) ?_ hsigLen
    (fun n d => by simp [encBitString_apply])
    hA (saltedCommitmentBindingReductionWord sys saltLen
      (AnonymousToken.Conservation.wordNoteCom H) A)
    hredPPT fun n ck _ =>
      romBindingExperiment_wordSaltedScheme_eq_saltedCommitmentBindingReductionWord sys saltLen H A
        hA n ck
  · intro n pk m sig
    dsimp only [wordSaltedScheme, saltedVerifyQuery, saltedVerifyCheck, decodeSaltedSig]
    rw [encBitString_apply, BitString.ofFn_ofList (parseSaltedSigWord_length (saltLen n) sig)]

end Cslib.Crypto.UOV.HashAndSign
