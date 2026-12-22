/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.Reduction
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.GoodCache
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Non-Interactive Plookup over KZG in the Random Oracle Model: AGM Soundness

Original formalization combining the ROM sampling-closeness and bad-insertion bounds
(`Plookup.FiatShamir.BadCache`), good-cache algebraic extractor (`Plookup.FiatShamir.GoodCache`),
and uniform strict-PPT transcript-binding reduction (`Plookup.FiatShamir.Reduction`) to prove
concrete and asymptotic AGM + ROM soundness for bit-string word-level Fiat–Shamir Plookup
(`plookupFS_soundGame_le`, `plookupFSSound_of_qsdhHard`).

## Scope

* **Relation to `CslibFrontier.Crypto.Protocols.Plookup.FiatShamir`**: `Plookup.FiatShamir` treats
  the algebraic / known-polynomial `Q`-query lazy-ROM model over group elements and `DegBoundPoly`;
  this module completes the bit-string word-level uniform strict-PPT AGM-to-`QSDHHard` Fiat–Shamir
  soundness reduction built across `Plookup.FiatShamir.{Completeness,PolyBounds,Reduction,BadCache,
  GoodCache}`.
* **Soundness model and assumptions**: `plookupFSSound_of_qsdhHard` holds in the AGM + lazy ROM for
  every uniform strict-PPT algebraic prover (`PlookupFSAlgebraicProver.IsPPT`) under
  `BonehBoyenSig.QSDHHard P spec.setup` and polynomially bounded setup descriptor lengths.
* **No primary-source locator claims**: `[GabizonWilliamson2020]` and `[FiatShamir1986]` are
  background references motivating an original formalization; no primary-source section/page
  locators or `register_result` entry are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.PlookupFSSound`: asymptotic AGM + ROM soundness property.

## Main results

* `Cslib.Crypto.Protocols.Plookup.plookupFS_soundGame_le`: concrete ROM + KZG-transcript-binding
  and `qsdhGuessGen` soundness inequality.
* `Cslib.Crypto.Protocols.Plookup.plookupFSSound_of_qsdhHard`: Fiat–Shamir Plookup AGM + ROM
  soundness theorem under `BonehBoyenSig.QSDHHard` and polynomial setup descriptor length.

## References

Background references motivating Fiat–Shamir KZG-Plookup (primary-source text was not inspected for
theorem or section locators; this formalization is original):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986], CRYPTO 1986.
-/

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Probability RandomOracle Turing.MultiTapeTM
open Cslib.Crypto Protocols.KZG Cslib.ProbOracleComp
open scoped BigOperators ENNReal NNReal

section SoundnessInROM

private theorem runWith_fsCombinedComp_cheat_le (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (n : ℕ)
    (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) :
    let q := P.G₀.order desc
    let _ : NeZero q := ⟨Nat.Prime.ne_zero (P.G₀.prime_order desc)⟩
    let tSrs := spec.tSrs n
    let powers := P.G₀.powerTable desc tSrs τ
    let pub : PlookupKZGPublicInput P :=
      { desc := desc, g0Powers := powers, g1Gen := P.G₁.encode desc (P.G₁.generator desc),
        g1Tau := P.G₁.encode desc (τ • P.G₁.generator desc), d := spec.d n,
        ω := spec.ω n desc, table := spec.table n desc }
    let pubBytes := (encPlookupKZGPublicInput P) pub
    let dist : PlookupFSQuery → PMF (ZMod q) := fun _ => PMF.uniformOfFintype (ZMod q)
    let resStep := runWith (fun arg => fsSoundStep P desc tSrs powers arg.1 arg.2)
      (prover.run n pub) []
    let body := resStep.bind fun (algPrf, cache₀) =>
      let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes algPrf.proof
      (memoize dist kβ cache₀).bind fun p₁ =>
      (memoize dist kγ p₁.2).bind fun p₂ =>
      (memoize dist kv p₂.2).bind fun p₃ =>
      (memoize dist kζ p₃.2).bind fun p₄ =>
      let ro : PlookupFSQuery → ZMod q := fun k => (p₄.2.lookup k).getD 0
      let _ := Classical.propDecidable (IsPlookupFSCheat P spec n desc τ pubBytes algPrf ro)
      PMF.pure (decide (IsPlookupFSCheat P spec n desc τ pubBytes algPrf ro))
    body true ≤
      (runWith (fun arg => fsSoundStep P desc tSrs powers arg.1 arg.2)
          (fsCombinedComp pubBytes (prover.run n pub)) []).toOuterMeasure
        {x | IsPlookupFSCheat P spec n desc τ pubBytes x.1 (fun k => (x.2.lookup k).getD 0)} := by
  intro q _ tSrs powers pub pubBytes dist resStep body
  classical
  rw [run_fsCombinedComp_handler, PMF.toOuterMeasure_bind_apply]
  dsimp only [body]
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun ⟨algPrf, cache₀⟩ => ?_
  dsimp only [plookupFSChallengeQueries]
  let cont :=
    (memoize dist (.beta pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂)
        cache₀).bind fun p₁ =>
    (memoize dist (.gamma pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂)
        p₁.2).bind fun p₂ =>
    (memoize dist (.v pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂
        algPrf.proof.commZ) p₂.2).bind fun p₃ =>
    memoize dist (.zeta pubBytes algPrf.proof.commF algPrf.proof.commH₁ algPrf.proof.commH₂
        algPrf.proof.commZ algPrf.proof.commQ) p₃.2
  by_cases hrep : IsValidPlookupAlgCommits P desc tSrs powers
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃
  · obtain ⟨hv1, hv2, hv3, hv4⟩ :=
      (isValidPlookupAlgCommits_spec P desc tSrs powers pubBytes algPrf hrep).2
    have hstep : ∀ (qs : PlookupFSAlgQuery) (c : List (PlookupFSQuery × ZMod q)),
        isValidAlgQueryWord P desc tSrs powers qs = true →
        fsSoundStep P desc tSrs powers () (encPlookupFSAlgQuery qs) c =
          (memoize dist qs.toFSQuery c).map fun p => (encNat p.1.val, p.2) := fun qs c hvs => by
      rw [fsSoundStep, (decodePlookupFSAlgQuery_eq_some_iff _ qs).mpr rfl]
      simp only [hvs, ↓reduceIte]
      rfl
    have hbind : ((fsSoundStep P desc tSrs powers ()
          (encPlookupFSAlgQuery (algPrf.toChallengeAlgQueries pubBytes).1) cache₀).bind fun x =>
        (fsSoundStep P desc tSrs powers ()
          (encPlookupFSAlgQuery (algPrf.toChallengeAlgQueries pubBytes).2.1) x.2).bind fun x =>
        (fsSoundStep P desc tSrs powers ()
          (encPlookupFSAlgQuery (algPrf.toChallengeAlgQueries pubBytes).2.2.1) x.2).bind fun x =>
        (fsSoundStep P desc tSrs powers ()
          (encPlookupFSAlgQuery (algPrf.toChallengeAlgQueries pubBytes).2.2.2) x.2).map fun x =>
          (algPrf, x.2)) = cont.map fun p₄ => (algPrf, p₄.2) := by
      dsimp only [PlookupFSAlgProof.toChallengeAlgQueries]
      simp only [hstep _ _ hv1, hstep _ _ hv2, hstep _ _ hv3, hstep _ _ hv4, cont,
        PlookupFSAlgQuery.toFSQuery, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hlhs : (cont.bind fun p₄ => PMF.pure (decide (IsPlookupFSCheat P spec n desc τ
        pubBytes algPrf fun k => (p₄.2.lookup k).getD 0))) true =
        (cont.map fun p₄ => (algPrf, p₄.2)).toOuterMeasure
          {x | IsPlookupFSCheat P spec n desc τ pubBytes x.1 fun k => (x.2.lookup k).getD 0} := by
      rw [Cslib.Probability.PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hbind, ← hlhs]
    refine le_of_eq ?_
    simp only [resStep, cont, PMF.bind_bind]
  · have hzero : (cont.bind fun p₄ => PMF.pure (decide (IsPlookupFSCheat P spec n desc τ
        pubBytes algPrf fun k => (p₄.2.lookup k).getD 0))) true = 0 := by
      rw [Cslib.Probability.PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_apply]
      have hemp : ∀ p₄ : ZMod q × List (PlookupFSQuery × ZMod q),
          ¬ IsPlookupFSCheat P spec n desc τ pubBytes algPrf
            fun k => (p₄.2.lookup k).getD 0 := fun _ hc => hrep hc.1
      simp [hemp]
    dsimp only [cont] at hzero
    simp only [PMF.bind_bind] at hzero
    rw [hzero, mul_zero]
    exact bot_le

private theorem lookup_isSome_self_of_mem_support_fsUnifStep (P : PairingGroupFamily)
    (desc : P.G₀.Desc) (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc))
    {qs : PlookupFSAlgQuery} (hv : isValidAlgQueryWord P desc tSrs powers qs = true)
    {c : FSCacheWord} {x : List Bool × FSCacheWord}
    (hx : x ∈ (fsUnifStep P desc powers (encPlookupFSAlgQuery qs) c).support) :
    (x.2.lookup qs.toFSQuery).isSome = true := by
  rcases x with ⟨x1, x2⟩
  simp only [fsUnifStep, PMF.mem_support_map_iff] at hx
  obtain ⟨r, _, hreq⟩ := hx
  rw [fsCacheStep_eq_sound P desc tSrs powers hlen hp,
    (decodePlookupFSAlgQuery_eq_some_iff _ _).mpr rfl] at hreq
  simp only [hv, ↓reduceIte] at hreq
  cases hlu : c.lookup qs.toFSQuery with
  | some p =>
      rw [hlu] at hreq
      obtain ⟨_, rfl⟩ := Prod.mk.inj hreq.symm
      simp [hlu]
  | none =>
      rw [hlu] at hreq
      obtain ⟨_, rfl⟩ := Prod.mk.inj hreq.symm
      simp

private theorem lookup_isSome_mono_of_mem_support_fsUnifStep (P : PairingGroupFamily)
    (desc : P.G₀.Desc) (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc))
    {argBits : List Bool} {c : FSCacheWord} {x : List Bool × FSCacheWord}
    (hx : x ∈ (fsUnifStep P desc powers argBits c).support)
    {k : PlookupFSQuery} (hk : (c.lookup k).isSome = true) :
    (x.2.lookup k).isSome = true := by
  rcases x with ⟨x1, x2⟩
  simp only [fsUnifStep, PMF.mem_support_map_iff] at hx
  obtain ⟨r, _, hreq⟩ := hx
  rw [fsCacheStep_eq_sound P desc tSrs powers hlen hp] at hreq
  cases hdec : decodePlookupFSAlgQuery argBits with
  | none =>
      rw [hdec] at hreq
      obtain ⟨_, rfl⟩ := Prod.mk.inj hreq.symm
      exact hk
  | some aq =>
      rw [hdec] at hreq
      by_cases hv : isValidAlgQueryWord P desc tSrs powers aq = true
      · simp only [hv, ↓reduceIte] at hreq
        cases hlu : c.lookup aq.toFSQuery with
        | some p =>
            rw [hlu] at hreq
            obtain ⟨_, rfl⟩ := Prod.mk.inj hreq.symm
            exact hk
        | none =>
            rw [hlu] at hreq
            obtain ⟨_, rfl⟩ := Prod.mk.inj hreq.symm
            simp only [List.lookup_cons]
            cases (k == aq.toFSQuery) <;> simp [hk]
      · have hvf : isValidAlgQueryWord P desc tSrs powers aq = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hreq
        obtain ⟨_, rfl⟩ := Prod.mk.inj hreq.symm
        exact hk

private theorem fsUnifStep_combined_keys_mem (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) (hlen : powers.length = tSrs + 1)
    (hp : ∀ e ∈ powers, e ∈ Set.range (P.G₀.encode desc)) (pubBytes : List Bool)
    (comp : FunctionOracleComp Unit PlookupFSAlgProof) {algPrf : PlookupFSAlgProof}
    {c₄ : FSCacheWord}
    (hmem : (algPrf, c₄) ∈ (runWith (fun (_, b) s => fsUnifStep P desc powers b s)
      (fsCombinedComp pubBytes comp) []).support)
    (hrep : IsValidPlookupAlgCommits P desc tSrs powers
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃) :
    let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes algPrf.proof
    (∃ p, c₄.lookup kβ = some p) ∧ (∃ p, c₄.lookup kγ = some p) ∧
      (∃ p, c₄.lookup kv = some p) ∧ (∃ p, c₄.lookup kζ = some p) := by
  rw [run_fsCombinedComp_handler] at hmem
  supp_cases hmem with
    ⟨⟨alg', c₀⟩, _, ⟨_, c₁⟩, h1, ⟨_, c₂⟩, h2, ⟨_, c₃⟩, h3, ⟨_, c₄'⟩, h4, h1e, h2e⟩
  dsimp only at h1e h2e
  subst alg' c₄'
  obtain ⟨hv1, hv2, hv3, hv4⟩ :=
    (isValidPlookupAlgCommits_spec P desc tSrs powers pubBytes algPrf hrep).2
  have s1 := lookup_isSome_self_of_mem_support_fsUnifStep P desc tSrs powers hlen hp hv1 h1
  have s2a := lookup_isSome_mono_of_mem_support_fsUnifStep P desc tSrs powers hlen hp h2 s1
  have s2b := lookup_isSome_self_of_mem_support_fsUnifStep P desc tSrs powers hlen hp hv2 h2
  have s3a := lookup_isSome_mono_of_mem_support_fsUnifStep P desc tSrs powers hlen hp h3 s2a
  have s3b := lookup_isSome_mono_of_mem_support_fsUnifStep P desc tSrs powers hlen hp h3 s2b
  have s3c := lookup_isSome_self_of_mem_support_fsUnifStep P desc tSrs powers hlen hp hv3 h3
  have s4a := lookup_isSome_mono_of_mem_support_fsUnifStep P desc tSrs powers hlen hp h4 s3a
  have s4b := lookup_isSome_mono_of_mem_support_fsUnifStep P desc tSrs powers hlen hp h4 s3b
  have s4c := lookup_isSome_mono_of_mem_support_fsUnifStep P desc tSrs powers hlen hp h4 s3c
  have s4d := lookup_isSome_self_of_mem_support_fsUnifStep P desc tSrs powers hlen hp hv4 h4
  simp only [plookupFSChallengeQueries,
    PlookupFSAlgQuery.toFSQuery, Option.isSome_iff_exists] at s4a s4b s4c s4d ⊢
  exact ⟨s4a, s4b, s4c, s4d⟩

private theorem plookupFSToTranscriptBind_eval_eq (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (n : ℕ)
    (inp : BonehBoyenSig.QSDHInput P) :
    let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n inp)
    ProbComp.eval (plookupFSToTranscriptBind P spec prover n inp) =
      (runWith (fun (_, b) s => ProbComp.eval (fsSampleExpStep P n inp.desc inp.powers b s))
        (fsCombinedComp pubBytes (prover.run n (fsPubInput P spec n inp))) []).map
        fun (algPrf, c₄) =>
          match findDisagreeingRep (P.G₀.order inp.desc) inp.powers.length algPrf c₄ with
          | none => buildHonestBreak P spec n inp algPrf c₄
          | some (p₁, p₂) =>
              let x := (pairConflictPoint (P.G₀.order inp.desc) inp.powers.length p₁ p₂).getD 0
              buildConflictBreak P inp.desc inp.powers p₁.1 p₁.2 p₂.2 x := by
  intro pubBytes
  have hrun := fsRunProver_eval_eq P spec prover n inp
  simp only [plookupFSToTranscriptBind, ProbComp.eval_bind, ProbComp.eval_pure, hrun,
    run_fsCombinedComp_handler, PMF.map_bind, PMF.map_comp, pubBytes]
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rfl

private theorem toOuterMeasure_le_add_of_support_subset {α : Type*} (μ : PMF α)
    (E A B : Set α) (hsub : ∀ x ∈ μ.support, x ∈ E → x ∈ A ∪ B) :
    μ.toOuterMeasure E ≤ μ.toOuterMeasure A + μ.toOuterMeasure B := by
  classical
  have hle : μ.toOuterMeasure E ≤ μ.toOuterMeasure (A ∪ B) := by
    simp only [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ μ.support
    · by_cases he : x ∈ E
      · simp [Set.indicator, he, hsub x hx he]
      · simp [Set.indicator, he]
    · have hx0 : μ x = 0 := (PMF.apply_eq_zero_iff μ x).mpr hx
      rw [Set.indicator_apply, Set.indicator_apply, hx0]
      split_ifs <;> rfl
  exact hle.trans (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) A B)

private theorem fsUnifStep_combined_cheat_le (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (n Q : ℕ)
    (desc : P.G₀.Desc) (hdesc : desc ∈ (spec.setup n).support) (τ : ZMod (P.G₀.order desc))
    (hqt : 2 * spec.d n + 2 < P.G₀.order desc) (hle : spec.tSrs n + 1 ≤ P.G₀.order desc)
    (hQ : (prover.run n (fsPubInput P spec n
      ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ,
        P.G₁.encode desc (τ • P.G₁.generator desc)⟩)).IsQueryBounded Q) :
    let q := P.G₀.order desc
    let tSrs := spec.tSrs n
    let inp : BonehBoyenSig.QSDHInput P :=
      ⟨desc, P.G₀.powerTable desc tSrs τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
    let pub := fsPubInput P spec n inp
    let pubBytes := (encPlookupKZGPublicInput P) pub
    let prog := fsCombinedComp pubBytes (prover.run n pub)
    (runWith (fun (_, b) s => fsUnifStep P desc inp.powers b s) prog []).toOuterMeasure
        {x | IsPlookupFSCheat P spec n desc τ pubBytes x.1
          fun k => ((repCache q x.2).lookup k).getD 0} ≤
      (ProbComp.eval (plookupFSToTranscriptBind P spec prover n inp)).toOuterMeasure
          {out | IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ out} +
        (((Q + 4 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n +
          ((Q + 4 : ℕ) * (4 * spec.d n + 3 * tSrs + 3 * Q + 17) : ℕ) / (q : ℝ≥0∞)) := by
  intro q tSrs inp pub pubBytes prog
  classical
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  have hlen : inp.powers.length = tSrs + 1 := P.G₀.length_powerTable desc tSrs τ
  have hpow : ∀ e ∈ inp.powers, e ∈ Set.range (P.G₀.encode desc) := fun e he => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨_, (P.G₀.getElem_powerTable desc tSrs τ hi).symm⟩
  let ω : ZMod q := spec.ω n desc
  let t := plookupTableVec spec n desc
  let tP := plookupInterp (spec.d n) ω t
  let outFn : PlookupFSAlgProof × FSCacheWord → PlookupTranscriptBreak := fun (algPrf, c₄) =>
    match findDisagreeingRep q inp.powers.length algPrf c₄ with
    | none => buildHonestBreak P spec n inp algPrf c₄
    | some (p₁, p₂) =>
        let x := (pairConflictPoint q inp.powers.length p₁ p₂).getD 0
        buildConflictBreak P desc inp.powers p₁.1 p₁.2 p₂.2 x
  let Echeat : Set (PlookupFSAlgProof × FSCacheWord) :=
    {x | IsPlookupFSCheat P spec n desc τ pubBytes x.1
      fun k => ((repCache q x.2).lookup k).getD 0}
  let Ebad : Set (PlookupFSAlgProof × FSCacheWord) := {x | BadCache tSrs (spec.d n) ω t tP x.2}
  let Ebrk : Set (PlookupFSAlgProof × FSCacheWord) :=
    {x | IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ (outFn x)}
  have hsplit := toOuterMeasure_le_add_of_support_subset
    (runWith (fun (_, b) s => fsUnifStep P desc inp.powers b s) prog []) Echeat Ebad Ebrk
    fun ⟨algPrf, c₄⟩ hmem hch => by
    by_cases hbad : BadCache tSrs (spec.d n) ω t tP c₄
    · exact Or.inl hbad
    · refine Or.inr ?_
      have hc := cacheRepsValid_runWith_fsUnifStep P desc tSrs inp.powers hlen hpow prog hmem
      rcases hch with ⟨hrep, hver, hviol⟩
      have hkeys := fsUnifStep_combined_keys_mem P desc tSrs inp.powers hlen hpow pubBytes
        (prover.run n pub) hmem hrep
      cases hfind : findDisagreeingRep q inp.powers.length algPrf c₄ with
      | some p12 =>
          simpa only [Ebrk, Set.mem_ofPred_eq, outFn, inp, q, hfind] using
            conflictBreak_sound P desc tSrs τ algPrf c₄ hrep hc hfind
      | none =>
          by_contra hnobrk
          exact not_badCache_contradiction P spec n desc hdesc τ hqt hle algPrf c₄ hrep hc
            hbad hfind hkeys hver hviol
            (by simpa only [Ebrk, Set.mem_ofPred_eq, outFn, hfind] using hnobrk)
  have hprog : prog.IsQueryBounded (Q + 4) := isQueryBounded_fsCombinedComp pubBytes hQ
  have hbadBound := toOuterMeasure_runWith_fsUnifStep_bad_le P desc tSrs (spec.d n) inp.powers
    hlen hpow ω t (tP := tP) ((natDegree_plookupInterp_le t).trans (spec.d_le_tSrs n)) prog hprog
  have hclose := (closeTo_runWith_fsSampleExp_fsUnif P n desc inp.powers hprog).symm Ebrk
  have heqBind : (runWith (fun (_, b) s => ProbComp.eval (fsSampleExpStep P n desc inp.powers b s))
      prog []).toOuterMeasure Ebrk =
      (ProbComp.eval (plookupFSToTranscriptBind P spec prover n inp)).toOuterMeasure
        {out | IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ out} := by
    rw [plookupFSToTranscriptBind_eval_eq, PMF.toOuterMeasure_map_apply]
    rfl
  rw [heqBind, mul_one_div] at hclose
  rw [show (Q + 4) * (4 * spec.d n + 3 * tSrs + 3 * (Q + 4) + 5) =
      (Q + 4) * (4 * spec.d n + 3 * tSrs + 3 * Q + 17) by ring] at hbadBound
  exact hsplit.trans ((add_le_add hbadBound hclose).trans_eq (by ring))

private theorem fsSoundBody_le_transcriptBindBody (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (n Q : ℕ)
    (desc : P.G₀.Desc) (hdesc : desc ∈ (spec.setup n).support) (τ : ZMod (P.G₀.order desc))
    (hQ : (prover.run n (fsPubInput P spec n
      ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ,
        P.G₁.encode desc (τ • P.G₁.generator desc)⟩)).IsQueryBounded Q) :
    let q := P.G₀.order desc
    let _ : NeZero q := ⟨Nat.Prime.ne_zero (P.G₀.prime_order desc)⟩
    let tSrs := spec.tSrs n
    let inp : BonehBoyenSig.QSDHInput P :=
      ⟨desc, P.G₀.powerTable desc tSrs τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
    let pub := fsPubInput P spec n inp
    let pubBytes := (encPlookupKZGPublicInput P) pub
    let dist : PlookupFSQuery → PMF (ZMod q) := fun _ => PMF.uniformOfFintype (ZMod q)
    let soundBody := (runWith (fun arg => fsSoundStep P desc tSrs inp.powers arg.1 arg.2)
      (prover.run n pub) []).bind fun (algPrf, cache₀) =>
      let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes algPrf.proof
      (memoize dist kβ cache₀).bind fun p₁ =>
      (memoize dist kγ p₁.2).bind fun p₂ =>
      (memoize dist kv p₂.2).bind fun p₃ =>
      (memoize dist kζ p₃.2).bind fun p₄ =>
      let ro : PlookupFSQuery → ZMod q := fun k => (p₄.2.lookup k).getD 0
      let _ := Classical.propDecidable (IsPlookupFSCheat P spec n desc τ pubBytes algPrf ro)
      PMF.pure (decide (IsPlookupFSCheat P spec n desc τ pubBytes algPrf ro))
    let bindBody := (ProbComp.eval (plookupFSToTranscriptBind P spec prover n inp)).bind fun out =>
      let _ := Classical.propDecidable (IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ out)
      PMF.pure (decide (IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ out))
    soundBody true ≤ bindBody true +
      (((Q + 4 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n +
        ((Q + 4 : ℕ) * (4 * spec.d n + 3 * tSrs + 3 * Q + 17) : ℕ) / (q : ℝ≥0∞)) := by
  intro q _ tSrs inp pub pubBytes dist soundBody bindBody
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  by_cases hcond : 2 * spec.d n + 2 < q ∧ tSrs + 1 ≤ q
  · rcases hcond with ⟨hqt, hle⟩
    have hlen : inp.powers.length = tSrs + 1 := P.G₀.length_powerTable desc tSrs τ
    have hpow : ∀ e ∈ inp.powers, e ∈ Set.range (P.G₀.encode desc) := fun e he => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨_, (P.G₀.getElem_powerTable desc tSrs τ hi).symm⟩
    let prog := fsCombinedComp pubBytes (prover.run n pub)
    have h1 := runWith_fsCombinedComp_cheat_le P spec prover n desc τ
    have hmap : (runWith (fun arg => fsSoundStep P desc tSrs inp.powers arg.1 arg.2) prog
        []).toOuterMeasure
          {x | IsPlookupFSCheat P spec n desc τ pubBytes x.1 fun k => (x.2.lookup k).getD 0} =
        (runWith (fun (_, b) s => fsUnifStep P desc inp.powers b s) prog []).toOuterMeasure
          {x | IsPlookupFSCheat P spec n desc τ pubBytes x.1
            fun k => ((repCache q x.2).lookup k).getD 0} := by
      rw [← runWith_fsUnif_eq_fsSound P desc tSrs inp.powers hlen hpow prog,
        PMF.toOuterMeasure_map_apply]
      rfl
    have h2 := fsUnifStep_combined_cheat_le P spec prover n Q desc hdesc τ hqt hle hQ
    have hbind : (ProbComp.eval (plookupFSToTranscriptBind P spec prover n inp)).toOuterMeasure
        {out | IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ out} = bindBody true := by
      classical
      exact (Cslib.Probability.PMF.bind_pure_decide_apply_true _ _).symm
    exact h1.trans (hmap.symm ▸ (h2.trans_eq (by rw [hbind])))
  · have hqpos : 0 < q := (Fact.out : Nat.Prime q).pos
    have h1 : soundBody true ≤ 1 := PMF.coe_le_one soundBody true
    have hqle : q ≤ (Q + 4) * (4 * spec.d n + 3 * tSrs + 3 * Q + 17) := by
      have hge1 : 1 ≤ Q + 4 := by omega
      have hle2 : 2 * spec.d n + 2 ≤ 4 * spec.d n + 3 * tSrs + 3 * Q + 17 := by omega
      have hle3 : tSrs ≤ 4 * spec.d n + 3 * tSrs + 3 * Q + 17 := by omega
      rcases not_and_or.mp hcond with h1' | h2'
      · exact (by omega : q ≤ 2 * spec.d n + 2).trans (hle2.trans (Nat.le_mul_of_pos_left _ hge1))
      · exact (by omega : q ≤ tSrs).trans (hle3.trans (Nat.le_mul_of_pos_left _ hge1))
    have hone : (1 : ℝ≥0∞) ≤
        ((Q + 4) * (4 * spec.d n + 3 * tSrs + 3 * Q + 17) : ℕ) / (q : ℝ≥0∞) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hqpos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact Nat.cast_le.mpr hqle
    exact h1.trans (hone.trans (le_add_self.trans le_add_self))

private theorem tsum_pmf_mul_add_const {α : Type*} (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑' a, μ a * (f a + c)) = (∑' a, μ a * f a) + c := by
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

public section

/-- Asymptotic Fiat–Shamir Plookup AGM + ROM soundness: every uniform strict-PPT algebraic prover
wins `plookupFSSoundGame` with at most negligible probability. -/
@[expose] def PlookupFSSound (P : PairingGroupFamily) (spec : PlookupKZGSpec P) : Prop :=
  ∀ prover : PlookupFSAlgebraicProver P, prover.IsPPT →
    Negligible fun n => Game.succProbability (plookupFSSoundGame P spec prover n)

/-- Concrete ROM + KZG-transcript-binding soundness inequality for Fiat–Shamir Plookup:
any prover making at most `Q` ROM queries on every supported instance wins `plookupFSSoundGame`
with probability at most the transcript-binding win probability of `plookupFSToTranscriptBind`
plus the `(Q + 4) / 2^n` ROM statistical-closeness loss and the `(Q + 4) * (...) / q`
bad-insertion escape loss bounded via `qsdhGuessGen`. -/
theorem plookupFS_soundGame_le (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupFSAlgebraicProver P) (n Q : ℕ)
    (hQ : ∀ desc ∈ (spec.setup n).support, ∀ τ : ZMod (P.G₀.order desc),
      let pub : PlookupKZGPublicInput P :=
        { desc := desc
          g0Powers := P.G₀.powerTable desc (spec.tSrs n) τ
          g1Gen := P.G₁.encode desc (P.G₁.generator desc)
          g1Tau := P.G₁.encode desc (τ • P.G₁.generator desc)
          d := spec.d n
          ω := spec.ω n desc
          table := spec.table n desc }
      (prover.run n pub).IsQueryBounded Q) :
    (plookupFSSoundGame P spec prover n).succProbability ≤
      (plookupKZGTranscriptBindGame P spec.tSrs spec.setup
        (plookupFSToTranscriptBind P spec prover) n).succProbability +
        (((Q + 4 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
          (((Q + 4 : ℕ) * (4 * spec.d n + 3 * spec.tSrs n + 3 * Q + 17) : ℕ) : ℝ≥0) *
            (BonehBoyenSig.qsdhGame P spec.tSrs spec.setup
              (BonehBoyenSig.qsdhGuessGen P) n).succProbability) := by
  let tSrs := spec.tSrs n
  let A : ℕ := (Q + 4) * (4 * spec.d n + 3 * tSrs + 3 * Q + 17)
  let ε : ℝ≥0∞ := ((Q + 4 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n
  let invSum : ℝ≥0∞ := ∑' desc : P.G₀.Desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹
  classical
  have hmass : (plookupFSSoundGame P spec prover n) true ≤
      (plookupKZGTranscriptBindGame P spec.tSrs spec.setup
        (plookupFSToTranscriptBind P spec prover) n) true +
      (ε + (A : ℝ≥0∞) * invSum) := by
    simp only [plookupFSSoundGame, plookupKZGTranscriptBindGame, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply, PMF.bind_apply]
    let fBind (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) : ℝ≥0∞ :=
      ((ProbComp.eval (plookupFSToTranscriptBind P spec prover n
        ⟨desc, P.G₀.powerTable desc tSrs τ,
          P.G₁.encode desc (τ • P.G₁.generator desc)⟩)).bind fun out =>
        PMF.pure (@decide (IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ out)
          (Classical.propDecidable _))) true
    let gBind (desc : P.G₀.Desc) : ℝ≥0∞ :=
      ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun τ =>
        (ProbComp.eval (plookupFSToTranscriptBind P spec prover n
          ⟨desc, P.G₀.powerTable desc tSrs τ,
            P.G₁.encode desc (τ • P.G₁.generator desc)⟩)).bind fun out =>
          PMF.pure (@decide (IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ out)
            (Classical.propDecidable _))) true
    have hmulA : (∑' desc : P.G₀.Desc,
        spec.setup n desc * ((A : ℝ≥0∞) * (P.G₀.order desc : ℝ≥0∞)⁻¹)) =
        (A : ℝ≥0∞) * invSum := by
      simp_rw [mul_left_comm (spec.setup n _)]
      exact ENNReal.tsum_mul_left
    have hsplit : (∑' desc : P.G₀.Desc, spec.setup n desc *
        (gBind desc + (ε + (A : ℝ≥0∞) * (P.G₀.order desc : ℝ≥0∞)⁻¹))) =
        (∑' desc : P.G₀.Desc, spec.setup n desc * gBind desc) +
        (ε + (A : ℝ≥0∞) * invSum) := by
      simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hmulA]
    change _ ≤ (∑' desc : P.G₀.Desc, spec.setup n desc * gBind desc) + (ε + (A : ℝ≥0∞) * invSum)
    rw [← hsplit]
    refine tsum_le_tsum fun desc => ?_
    by_cases hd : desc ∈ (spec.setup n).support
    · refine mul_le_mul_of_nonneg_left ?_ bot_le
      dsimp only [gBind]
      rw [PMF.bind_apply, PMF.bind_apply]
      change _ ≤ (∑' τ : ZMod (P.G₀.order desc),
          PMF.uniformOfFintype (ZMod (P.G₀.order desc)) τ * fBind desc τ) + _
      rw [← tsum_pmf_mul_add_const (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) (fBind desc)]
      refine tsum_le_tsum fun τ => mul_le_mul_of_nonneg_left ?_ bot_le
      have hbody := fsSoundBody_le_transcriptBindBody P spec prover n Q desc hd τ (hQ desc hd τ)
      simp only [ε, A, div_eq_mul_inv, tSrs, fBind]
      simp only [div_eq_mul_inv, fsPubInput] at hbody
      exact hbody
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hd]
  have hguess := BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true P spec.tSrs spec.setup n
  rw [← ENNReal.coe_le_coe]
  simp only [ENNReal.coe_add, ENNReal.coe_mul, Game.coe_succProbability_ennreal]
  refine hmass.trans_eq ?_
  dsimp only [ε, A, invSum, tSrs]
  rw [← hguess, ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_pow]
  simp only [ENNReal.coe_natCast, ENNReal.coe_ofNat]

end

private theorem fsPubInput_queryBound_of_descBound (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupFSAlgebraicProver P) (hprover : prover.IsPPT)
    {upper : ℕ → ℕ} (hupper : PolynomiallyBounded upper)
    (hdescLen : ∀ n, ∀ desc ∈ (spec.setup n).support, (P.G₀.encDesc desc).length ≤ upper n) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
      ∀ n, ∀ desc ∈ (spec.setup n).support, ∀ τ : ZMod (P.G₀.order desc),
        let pub : PlookupKZGPublicInput P :=
          { desc := desc
            g0Powers := P.G₀.powerTable desc (spec.tSrs n) τ
            g1Gen := P.G₁.encode desc (P.G₁.generator desc)
            g1Tau := P.G₁.encode desc (τ • P.G₁.generator desc)
            d := spec.d n
            ω := spec.ω n desc
            table := spec.table n desc }
        (prover.run n pub).IsQueryBounded (Q n) := by
  obtain ⟨c0, k0, hb0⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c1, k1, hb1⟩ := P.G₁.toFamily.exists_length_encode_le
  have hn : ComputableInPolyTime
      (fun x : ℕ × (P.G₀.Desc × List (List Bool) × List Bool) => x.1)
      (encProd encUnary (encProd P.G₀.encDesc (encProd (encList encBits) encBits))) encUnary := by
    realize_ppt
  have hpubPT : ComputableInPolyTime
      (fun x : ℕ × (P.G₀.Desc × List (List Bool) × List Bool) =>
        (x.1, fsPubInput P spec x.1 ⟨x.2.1, x.2.2.1, x.2.2.2⟩))
      (encProd encUnary (encProd P.G₀.encDesc (encProd (encList encBits) encBits)))
      (encProd encUnary (encPlookupKZGPublicInput P)) :=
    hn.prod (computableInPolyTime_fsPubInput P spec hn
      (BonehBoyenSig.encQSDHInput_mk_polyTime P (by realize_ppt) (by realize_ppt) (by realize_ppt)))
  obtain ⟨cPub, dPub, hpubLen⟩ := hpubPT.polyBounded_length.exists_le
  obtain ⟨cQ, dQ, hqB⟩ := hprover.query_bounds
  let bound0 : ℕ → ℕ := fun n => c0 * (upper n + 1) ^ k0
  let bound1 : ℕ → ℕ := fun n => c1 * (upper n + 1) ^ k1
  let inpLen : ℕ → ℕ := fun n =>
    2 * n + 1 + (2 * upper n + 1 +
      (2 * ((spec.tSrs n + 1) * (2 * bound0 n + 1)) + 1 + bound1 n))
  let pubCap : ℕ → ℕ := fun n => cPub * (inpLen n + 1) ^ dPub
  let Q : ℕ → ℕ := fun n => cQ * (pubCap n + 1) ^ dQ
  have hb0p : PolynomiallyBounded bound0 :=
    (PolynomiallyBounded.const c0).mul ((hupper.add (.const 1)).pow k0)
  have hpowp : PolynomiallyBounded (fun n => (spec.tSrs n + 1) * (2 * bound0 n + 1)) :=
    (spec.tSrs_poly.add (.const 1)).mul (((PolynomiallyBounded.const 2).mul hb0p).add (.const 1))
  have hinpP : PolynomiallyBounded inpLen :=
    (((PolynomiallyBounded.const 2).mul .id).add (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hupper).add (.const 1)).add
        ((((PolynomiallyBounded.const 2).mul hpowp).add (.const 1)).add
          ((PolynomiallyBounded.const c1).mul ((hupper.add (.const 1)).pow k1))))
  have hQpoly : PolynomiallyBounded Q :=
    (PolynomiallyBounded.const cQ).mul
      ((((PolynomiallyBounded.const cPub).mul ((hinpP.add (.const 1)).pow dPub)).add (.const 1)).pow
        dQ)
  refine ⟨Q, hQpoly, fun n desc hd τ => ?_⟩
  let powers := P.G₀.powerTable desc (spec.tSrs n) τ
  let uWord := P.G₁.encode desc (τ • P.G₁.generator desc)
  have hdu := hdescLen n desc hd
  have hpowList : (encList encBits powers).length ≤ (spec.tSrs n + 1) * (2 * bound0 n + 1) :=
    (length_encList_le encBits powers fun w hw => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      simpa [Turing.MultiTapeTM.encBits_apply] using
        (hb0 desc (τ ^ i • P.G₀.generator desc)).trans
          (Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (Nat.add_le_add_right hdu 1) k0))).trans
      (Nat.mul_le_mul_right _ (by simp [powers]))
  have huLen : uWord.length ≤ bound1 n :=
    (hb1 desc _).trans
      (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left (Nat.add_le_add_right hdu 1) k1))
  have hinpLe : (encProd encUnary (encProd P.G₀.encDesc (encProd (encList encBits) encBits))
      (n, desc, powers, uWord)).length ≤ inpLen n := by
    simp only [inpLen, length_encProd, encUnary_apply, List.length_replicate,
      Turing.MultiTapeTM.encBits_apply]
    omega
  have hpubLe : ((encProd encUnary (encPlookupKZGPublicInput P))
      (n, fsPubInput P spec n ⟨desc, powers, uWord⟩)).length ≤ pubCap n :=
    (hpubLen (n, desc, powers, uWord)).trans
      (Nat.mul_le_mul_left cPub (Nat.pow_le_pow_left (Nat.add_le_add_right hinpLe 1) dPub))
  exact (hqB (n, fsPubInput P spec n ⟨desc, powers, uWord⟩)).1.mono
    (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (Nat.add_le_add_right hpubLe 1) dQ))

public section

/-- Fiat–Shamir Plookup soundness in the random-oracle and algebraic group models under
`BonehBoyenSig.QSDHHard` and polynomially bounded setup descriptor lengths: no uniform strict-PPT
algebraic prover can cheat in `plookupFSSoundGame` except with negligible probability. -/
theorem plookupFSSound_of_qsdhHard (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (hdescPoly : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ desc ∈ (spec.setup n).support, (P.G₀.encDesc desc).length ≤ upper n)
    (hQSDH : BonehBoyenSig.QSDHHard P spec.setup) :
    PlookupFSSound P spec := by
  intro prover hprover
  obtain ⟨upper, hupper, hdescLen⟩ := hdescPoly
  obtain ⟨Q, hQpoly, hQ⟩ := fsPubInput_queryBound_of_descBound P spec prover hprover hupper hdescLen
  have hbind : Negligible fun n => (plookupKZGTranscriptBindGame P spec.tSrs spec.setup
      (plookupFSToTranscriptBind P spec prover) n).succProbability :=
    negligible_plookupKZGTranscriptBindGame_of_qsdhHard P spec.tSrs spec.tSrs_poly spec.setup
      hQSDH (isPPT_plookupFSToTranscriptBind P spec prover hprover)
  have hguess : Negligible fun n => (BonehBoyenSig.qsdhGame P spec.tSrs spec.setup
      (BonehBoyenSig.qsdhGuessGen P) n).succProbability :=
    hQSDH spec.tSrs spec.tSrs_poly (BonehBoyenSig.qsdhGuessGen P)
      (BonehBoyenSig.isPPT_qsdhGuessGen P)
  have hdPoly : PolynomiallyBounded spec.d :=
    spec.tSrs_poly.mono_of_le fun n => Nat.le_trans (Nat.le_succ _) (spec.d_le_tSrs n)
  have htSrsPoly : PolynomiallyBounded spec.tSrs := spec.tSrs_poly
  negligible using fun n => plookupFS_soundGame_le P spec prover n (Q n) (hQ n)

end

end SoundnessInROM

end Cslib.Crypto.Protocols.Plookup
