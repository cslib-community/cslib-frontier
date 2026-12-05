/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceCTR
public import CslibFrontier.Crypto.Game.Concrete
import all CslibFrontier.Crypto.Computational.Encryption.NonceCTR
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Concrete security of nonce-based counter mode

Concrete `(q, L)` and `(PPT, q, L)` security reductions for scaled nonce-based counter mode
(`nonceCTRCipher`) from pseudorandomness of the underlying function family (`prfRealGame` vs
`prfIdealGame`), together with explicit query-budget tracking for `nonceCTRToPRF`, asymptotic
recovery of `INDCPA`, and an arbitrary-resource concrete attack on `unscaledNonceCTRCipher`.

Note: `import all` on `CslibFrontier.Crypto.Computational.Encryption.NonceCTR` is used solely in
private proof terms (`isQueryBounded_nonceCTRToPRF`) to inspect the module-private definitions
`nonceCTRSimView` and `nonceCTRHandler` while keeping `NonceCTR.lean` unmodified.

## Main definitions

* `Cslib.Crypto.NonceCTRWithinQueries`: bounds on both the number of CPA oracle queries (`r.1`)
  and the bit length of every CPA query payload (`r.2`).
* `Cslib.Crypto.NonceCTRWithinPPTQueries`: combines uniform strict oracle PPT admissibility
  (`IsOraclePPT encBool`) with `NonceCTRWithinQueries`.

## Main results

* `Cslib.Crypto.isQueryBounded_ctrKeystreamQueries`: `ctrKeystreamQueries n iv blocks` makes at
  most `blocks` queries.
* `Cslib.Crypto.isQueryBounded_nonceCTRToPRF`: a CPA adversary making at most `Q` queries of
  payload length at most `L` yields a PRF distinguisher `nonceCTRToPRF nonceLen adversary` making at
  most `Q * L` PRF queries.
* `Cslib.Crypto.nonceCTR_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.nonceCTR_indistinguishableWithin_queries`,
  `Cslib.Crypto.nonceCTR_indistinguishableWithin_pptQueries`,
  `Cslib.Crypto.nonceCTR_indistinguishableWithin_isPPT`: concrete security transfer with factor
  `2` advantage loss and additive error `0`.
* `Cslib.Crypto.nonceCTR_indcpa_of_concrete`: asymptotic `INDCPA` recovery from concrete
  `(PPT, q)` PRF security.
* `Cslib.Crypto.isQueryBounded_unscaledNonceCTRAdversary`,
  `Cslib.Crypto.queriesSatisfy_unscaledNonceCTRAdversary`,
  `Cslib.Crypto.not_indistinguishableWithin_unscaledNonceCTRCipher`,
  `Cslib.Crypto.not_indistinguishableWithin_unscaledNonceCTRCipher_queries`,
  `Cslib.Crypto.not_indistinguishableWithin_unscaledNonceCTRCipher_pptQueries`: certified `2`-query
  counter-overlap refutation of unscaled counter mode for any resource class admitting
  `unscaledNonceCTRAdversary`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5.2 (printed p. 203).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Resource classes and monotonicity -/

/-- Query-count and query-payload-length resource bound for CPA adversaries against nonce-based
counter mode: at parameter `n`, the adversary makes at most `r.1` CPA queries on empty auxiliary
input, and every query payload has bit length at most `r.2`. -/
@[expose] def NonceCTRWithinQueries (n : ℕ) (r : ℕ × ℕ)
    (adversary : OracleDistinguisher) : Prop :=
  (adversary n []).IsQueryBounded r.1 ∧
    (adversary n []).QueriesSatisfy fun request => request.2.length ≤ r.2

/-- Resource monotonicity for `NonceCTRWithinQueries`. -/
theorem NonceCTRWithinQueries.mono {n : ℕ} {r₁ r₂ : ℕ × ℕ} (hq : r₁.1 ≤ r₂.1)
    (hl : r₁.2 ≤ r₂.2) {adversary : OracleDistinguisher}
    (h : NonceCTRWithinQueries n r₁ adversary) :
    NonceCTRWithinQueries n r₂ adversary := by
  refine ⟨h.1.mono hq, h.2.of_le fun q => ?_⟩
  cases q with
  | inl _ => simp
  | inr req =>
    simp only [Sum.elim_inr]
    by_cases h2 : req.2.length ≤ r₂.2
    · simp only [h2, ↓reduceIte]; exact Nat.zero_le _
    · simp only [h2, ↓reduceIte]
      have h1 : ¬ req.2.length ≤ r₁.2 := fun hle => h2 (hle.trans hl)
      simp only [h1, ↓reduceIte]; exact le_rfl

/-- Uniform strict oracle PPT admissibility paired with explicit `(q, L)` CPA query-count and
payload-length bounds. -/
@[expose] def NonceCTRWithinPPTQueries (n : ℕ) (r : ℕ × ℕ)
    (adversary : OracleDistinguisher) : Prop :=
  IsOraclePPT encBool adversary ∧ NonceCTRWithinQueries n r adversary

/-- Resource monotonicity for `NonceCTRWithinPPTQueries`. -/
theorem NonceCTRWithinPPTQueries.mono {n : ℕ} {r₁ r₂ : ℕ × ℕ} (hq : r₁.1 ≤ r₂.1)
    (hl : r₁.2 ≤ r₂.2) {adversary : OracleDistinguisher}
    (h : NonceCTRWithinPPTQueries n r₁ adversary) :
    NonceCTRWithinPPTQueries n r₂ adversary :=
  ⟨h.1, h.2.mono hq hl⟩

/-! ### Query-budget tracking for the PRF reduction -/

/-- Computing `blocks` keystream blocks issues at most `blocks` external PRF queries on every
execution path. -/
theorem isQueryBounded_ctrKeystreamQueries (n : ℕ) (iv : List Bool) (blocks : ℕ) :
    (ctrKeystreamQueries n iv blocks).IsQueryBounded blocks := by
  have hstep : ∀ st : ℕ × List Bool, (ctrKeystreamStep n iv st).IsQueryBounded 1 := fun st => by
    dsimp only [ctrKeystreamStep]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
  have hiter : ∀ k (st : ℕ × List Bool),
      ProbOracleComp.IsQueryBounded (OracleComp.iterate k (ctrKeystreamStep n iv) st) k := by
    intro k
    induction k with
    | zero => intro st; rw [OracleComp.iterate_zero]; exact .pure _ 0
    | succ k ih =>
      intro st
      rw [OracleComp.iterate_succ]
      exact OracleComp.IsCostBounded.bind (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (ih st) hstep
  dsimp only [ctrKeystreamQueries]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hiter blocks (0, []))

private theorem isCostBounded_of_isQueryBounded_queriesSatisfy
    {Query α : Type} {spec : OracleSpec Query} {p : Query → Prop} {cost : Query → ℕ}
    {program : ProbOracleComp spec α} {Q M : ℕ}
    (hq : program.IsQueryBounded Q) (hp : program.QueriesSatisfy p)
    (hcost : ∀ q, p q → cost q ≤ M) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) program (Q * M) := by
  induction hq with
  | pure a n => exact .pure a (n * M)
  | liftBind q cont n _ ih =>
    cases q with
    | inl k =>
      simp only [Sum.elim_inl, add_zero]
      refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨Nat.zero_le _, fun a => ?_⟩
      simp only [Sum.elim_inl, Nat.sub_zero]
      exact ih a ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 a)
    | inr req =>
      have ⟨hpreq, hpcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
      have hcm : cost req ≤ M := hcost req hpreq
      have hbind : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
          (OracleComp.query (Sum.inr req) >>= cont) (n * M + cost req) := by
        refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun a => ?_⟩
        · simp only [Sum.elim_inr]; exact Nat.le_add_left _ _
        · simp only [Sum.elim_inr, Nat.add_sub_cancel]
          exact ih a (hpcont a)
      exact hbind.mono (by simp only [Sum.elim_inr]; nlinarith)

private theorem msg₀_length_le_of_unitCPACodec {request : Unit × List Bool}
    {pair : MessagePair (List Bool)} {d : Unit} {nonce : List Bool}
    (hdec : NonceCipher.unitCPACodec.decodeQuery request = some (pair, d, nonce)) :
    pair.msg₀.length ≤ request.2.length := by
  dsimp only [NonceCipher.unitCPACodec] at hdec
  rcases h0 : NonceCipher.decodeFramed request.2 with _ | ⟨m₀, rest⟩ <;>
    simp only [h0] at hdec
  · cases hdec
  · rcases h1 : NonceCipher.decodeFramed rest with _ | ⟨m₁, nonce⟩ <;>
      simp only [h1] at hdec
    · cases hdec
    · simp only [Option.some.injEq, Prod.mk.injEq] at hdec
      obtain ⟨hpair, -, -⟩ := hdec
      rw [NonceCipher.decodeFramed_eq_some_iff] at h0
      have hlen0 : (delimit m₀).length + rest.length = request.2.length := by
        rw [← List.length_append, h0]
      have hlen : m₀.length ≤ (delimit m₀).length := by
        simp only [length_delimit]; omega
      have hsub : pair.msg₀ = m₀ := congrArg MessagePair.msg₀ hpair.symm
      rw [hsub]
      omega

/-- If a CPA adversary makes at most `Q` oracle queries and every CPA query payload has length at
most `L`, then `nonceCTRToPRF nonceLen adversary` makes at most `Q * L` PRF queries. -/
theorem isQueryBounded_nonceCTRToPRF (nonceLen : ℕ → ℕ)
    {adversary : OracleDistinguisher} {n Q L : ℕ}
    (hq : (adversary n []).IsQueryBounded Q)
    (hlen : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ L) :
    (nonceCTRToPRF nonceLen adversary n []).IsQueryBounded (Q * L) := by
  have hhandler : ∀ (b : Bool) (request : Unit × List Bool) (s : Bool × List (List Bool)),
      ((nonceCTRHandler nonceLen n b request).run s).IsQueryBounded request.2.length := by
    intro b request s
    dsimp only [nonceCTRHandler, StateT.run]
    cases hdec : NonceCipher.unitCPACodec.decodeQuery request with
    | none => exact .pure _ request.2.length
    | some dec =>
      rcases dec with ⟨pair, ⟨⟩, nonce⟩
      dsimp only
      split_ifs
      · have hdiv : pair.msg₀.length / n ≤ request.2.length :=
          (Nat.div_le_self _ _).trans (msg₀_length_le_of_unitCPACodec hdec)
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((isQueryBounded_ctrKeystreamQueries n _ _).mono hdiv)
      · exact .pure _ request.2.length
  have hview : ∀ b : Bool,
      (nonceCTRSimView nonceLen adversary b n []).IsQueryBounded (Q * L) := by
    intro b
    dsimp only [nonceCTRSimView]
    refine (OracleComp.IsCostBounded.bind (n := Q * L) (m := 0) ?_ ?_).mono (by omega)
    · exact ProbOracleComp.IsCostBounded.run_interpret
        (cost := fun req : Unit × List Bool => req.2.length) (hhandler b)
        (isCostBounded_of_isQueryBounded_queriesSatisfy hq hlen fun _ h => h) (true, [])
    · rintro ⟨guess, ok, _⟩
      exact .pure _ 0
  dsimp only [nonceCTRToPRF]
  refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨Nat.zero_le _, fun b => ?_⟩
  simp only [Sum.elim_inl, Nat.sub_zero]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hview _)

/-! ### Concrete security reductions -/

/-- Generic concrete reduction from `Game.IndistinguishableWithin` security of the underlying PRF
`(prfRealGame id family, prfIdealGame id id)` to `Game.IndistinguishableWithin` CPA security of
`nonceCTRCipher family`, under an arbitrary resource transformation preserving `nonceCTRToPRF`. -/
theorem nonceCTR_indistinguishableWithin_of_reduction_le
    {Resource TargetResource : Type*}
    {PRFWithin : ℕ → Resource → OracleDistinguisher → Prop}
    {CPAWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (nonceLen : ℕ → ℕ) (hs : ∀ n, nonceLen n ≤ n)
    {εPRF : ℕ → Resource → ℝ≥0} {εCPA : ℕ → TargetResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      PRFWithin εPRF)
    (toPRFResource : ℕ → TargetResource → Resource)
    (hWithin : ∀ n r adversary, CPAWithin n r adversary →
      PRFWithin n (toPRFResource n r) (nonceCTRToPRF nonceLen adversary))
    (hEps : ∀ n r, 2 * εPRF n (toPRFResource n r) ≤ εCPA n r) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) true))
      CPAWithin εCPA := by
  have hred := hPRF.of_reduction (nonceCTRToPRF nonceLen) toPRFResource
    (fun _ _ => 2) (fun _ _ => 0) hWithin fun n _ adversary _ => by
      rw [advantage_cpaExperiment_nonceCTRCipher_eq_two_mul hlen (hs n) adversary]
      simp
  exact hred.mono fun n r => by simpa using hEps n r

/-- Concrete `(q, L)` PRF-to-CPA transfer for `nonceCTRCipher`: a `q`-query CPA adversary with
payload length at most `L` loses at most `2 * εPRF n (q * L)` advantage against a PRF secure up
to `q * L` queries. -/
theorem nonceCTR_indistinguishableWithin_queries
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (nonceLen : ℕ → ℕ) (hs : ∀ n, nonceLen n ≤ n)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries εPRF) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) true))
      NonceCTRWithinQueries (fun n r => 2 * εPRF n (r.1 * r.2)) :=
  nonceCTR_indistinguishableWithin_of_reduction_le family hlen nonceLen hs hPRF
    (fun _ r => r.1 * r.2)
    (fun _ _ _ hadv => isQueryBounded_nonceCTRToPRF nonceLen hadv.1 hadv.2)
    fun _ _ => le_rfl

/-- Concrete `(PPT, q, L)` PRF-to-CPA transfer for `nonceCTRCipher`: when `nonceLen` is
computable in polynomial time, `NonceCTRWithinPPTQueries n (q, L)` maps to
`IsOraclePPT encBool ∧ Game.WithinQueries n (q * L)` with exact `2 * εPRF n (q * L)` loss. -/
theorem nonceCTR_indistinguishableWithin_pptQueries
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (nonceLen : ℕ → ℕ) (hs : ∀ n, nonceLen n ≤ n)
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      (fun n q adversary => IsOraclePPT encBool adversary ∧ Game.WithinQueries n q adversary)
      εPRF) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) true))
      NonceCTRWithinPPTQueries (fun n r => 2 * εPRF n (r.1 * r.2)) :=
  nonceCTR_indistinguishableWithin_of_reduction_le family hlen nonceLen hs hPRF
    (fun _ r => r.1 * r.2)
    (fun _ _ _ hadv => ⟨isOraclePPT_nonceCTRToPRF hnonceLen hadv.1,
      isQueryBounded_nonceCTRToPRF nonceLen hadv.2.1 hadv.2.2⟩)
    fun _ _ => le_rfl

/-- Concrete `IsOraclePPT` PRF-to-CPA transfer for `nonceCTRCipher` under an arbitrary resource
parameterization of the PRF error. -/
theorem nonceCTR_indistinguishableWithin_isPPT
    {Resource : Type*}
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (nonceLen : ℕ → ℕ) (hs : ∀ n, nonceLen n ≤ n)
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    {εPRF : ℕ → Resource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      (fun _ _ => IsOraclePPT encBool) εPRF) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) true))
      (fun _ _ => IsOraclePPT encBool) (fun n r => 2 * εPRF n r) :=
  nonceCTR_indistinguishableWithin_of_reduction_le family hlen nonceLen hs hPRF
    (fun _ r => r) (fun _ _ _ hadv => isOraclePPT_nonceCTRToPRF hnonceLen hadv)
    fun _ _ => le_rfl

/-! ### Asymptotic recovery -/

/-- Recover asymptotic `NonceCipher.INDCPA` security of `nonceCTRCipher family` directly from
concrete `(PPT, q)` indistinguishability of `(prfRealGame id family, prfIdealGame id id)` whenever
every polynomially bounded PRF query budget yields a negligible error. -/
theorem nonceCTR_indcpa_of_concrete
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (nonceLen : ℕ → ℕ) (hs : ∀ n, nonceLen n ≤ n)
    (hnonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (εPRF : ℕ → ℕ → ℝ≥0)
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      (fun n q adversary => IsOraclePPT encBool adversary ∧ Game.WithinQueries n q adversary)
      εPRF)
    (hNeg : ∀ Q : ℕ → ℕ, PolyBounded id Q → Negligible fun n => εPRF n (Q n)) :
    NonceCipher.INDCPA
      (fun n => nonceCTRCipher family n (nonceLen n))
      BitString.sampleList (nonceCTRValid nonceLen) (nonceCTRValidNonce nonceLen) := by
  have hcpa := nonceCTR_indistinguishableWithin_pptQueries family hlen nonceLen hs hnonceLen hPRF
  intro adversary hadv
  obtain ⟨t, ht, hcomp⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hadv
  have hwithin : ∀ n, NonceCTRWithinPPTQueries n (t n 0, t n 0) adversary := fun n =>
    ⟨hadv, hcomp.isQueryBounded n [], hcomp.on.queriesSatisfy_length_le (n, [])⟩
  have hbound : ∀ n,
      Game.advantage
        (ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
          (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
          (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
        (ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
          (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
          (NonceCipher.unitCPACodec.adapt (adversary n [])) true)) ≤ 2 * εPRF n (t n 0 * t n 0) :=
    fun n => hcpa n (t n 0, t n 0) adversary (hwithin n)
  have ht0 : PolyBounded id (fun n => t n 0) := by
    obtain ⟨c, d, hle⟩ := ht.exists_le
    exact PolyBounded.of_forall_le c d fun n => by
      simpa using hle (n, 0)
  have hq : PolyBounded id (fun n => t n 0 * t n 0) := ht0.mul ht0
  have hnegBound : Negligible fun n => 2 * εPRF n (t n 0 * t n 0) :=
    Negligible.const_mul (hNeg _ hq) 2
  negligible using fun n => hbound n

/-! ### Concrete counter-overlap refutation of unscaled nonce-CTR -/

/-- `unscaledNonceCTRAdversary` issues at most `2` CPA queries at every parameter `n`. -/
theorem isQueryBounded_unscaledNonceCTRAdversary (n : ℕ) :
    (unscaledNonceCTRAdversary n []).IsQueryBounded 2 := by
  dsimp only [unscaledNonceCTRAdversary]
  refine (OracleComp.IsCostBounded.bind (n := 1) (m := 1) ?_ fun _ => ?_).mono (by omega)
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · refine (OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => ?_).mono (by omega)
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact .pure _ 0

/-- Every CPA query payload of `unscaledNonceCTRAdversary` at parameter `n` has bit length at
most `9 * n + 2`. -/
theorem queriesSatisfy_unscaledNonceCTRAdversary (n : ℕ) :
    (unscaledNonceCTRAdversary n []).QueriesSatisfy
      fun request => request.2.length ≤ 9 * n + 2 := by
  dsimp only [unscaledNonceCTRAdversary]
  refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ => ?_
  · rw [OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => ?_⟩
    · simp only [List.length_append, length_delimit, List.length_replicate,
        BitString.length_lowBits, Sum.elim_inr]
      split_ifs <;> omega
    · simp only [Sum.elim_inr]
      split_ifs <;> exact .pure _ _
  · refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ => ?_
    · rw [OracleComp.isCostBounded_map_iff]
      refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => ?_⟩
      · simp only [List.length_append, length_delimit, List.length_replicate,
          BitString.length_lowBits, Sum.elim_inr]
        split_ifs <;> omega
      · simp only [Sum.elim_inr]
        split_ifs <;> exact .pure _ _
    · exact .pure _ 0

/-- Any resource class `Within` that admits `unscaledNonceCTRAdversary` at some `n ≥ 1` with
strictly sub-unit error `ε n r < 1` fails to hold for `unscaledNonceCTRCipher`. -/
theorem not_indistinguishableWithin_unscaledNonceCTRCipher
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (r : Resource) (n : ℕ) (hn : 1 ≤ n)
    (hAdmit : Within n r unscaledNonceCTRAdversary)
    {ε : ℕ → Resource → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher family m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) false))
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher family m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) true))
      Within ε := by
  intro h
  have hle := h n r unscaledNonceCTRAdversary hAdmit
  rw [advantage_cpaExperiment_unscaledNonceCTRAdversary hlen hn] at hle
  exact not_lt_of_ge hle hEps

/-- Specialization of `not_indistinguishableWithin_unscaledNonceCTRCipher` to
`NonceCTRWithinQueries` whenever `2 ≤ r.1` and `9 * n + 2 ≤ r.2`. -/
theorem not_indistinguishableWithin_unscaledNonceCTRCipher_queries
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (r : ℕ × ℕ) (n : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ r.1) (hl : 9 * n + 2 ≤ r.2)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher family m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) false))
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher family m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) true))
      NonceCTRWithinQueries ε :=
  not_indistinguishableWithin_unscaledNonceCTRCipher family hlen r n hn
    (NonceCTRWithinQueries.mono (r₁ := (2, 9 * n + 2)) hq hl
      ⟨isQueryBounded_unscaledNonceCTRAdversary n, queriesSatisfy_unscaledNonceCTRAdversary n⟩) hEps

/-- Specialization of `not_indistinguishableWithin_unscaledNonceCTRCipher` to
`NonceCTRWithinPPTQueries` whenever `2 ≤ r.1` and `9 * n + 2 ≤ r.2`. -/
theorem not_indistinguishableWithin_unscaledNonceCTRCipher_pptQueries
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (r : ℕ × ℕ) (n : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ r.1) (hl : 9 * n + 2 ≤ r.2)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher family m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) false))
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher family m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) true))
      NonceCTRWithinPPTQueries ε :=
  not_indistinguishableWithin_unscaledNonceCTRCipher family hlen r n hn
    (NonceCTRWithinPPTQueries.mono (r₁ := (2, 9 * n + 2)) hq hl
      ⟨isOraclePPT_unscaledNonceCTRAdversary,
        isQueryBounded_unscaledNonceCTRAdversary n,
        queriesSatisfy_unscaledNonceCTRAdversary n⟩) hEps

end Cslib.Crypto
