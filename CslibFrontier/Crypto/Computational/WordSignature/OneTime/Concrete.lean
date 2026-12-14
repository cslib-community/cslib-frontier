/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WordSignature.OneTime
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security and SUF/EUF separation for word-level one-time signatures

Complements `CslibFrontier.Crypto.Computational.WordSignature.OneTime` with finite concrete
transfers, zero-query universal forgery breaks, and `1`-query SUF-vs-EUF malleability
separations for `Cslib.Crypto.WordSignatureScheme`:

* **Concrete `1`-query EUF-from-SUF transfer
  (`succProbability_eufCma_le_sufOneTime_of_oneQuery`,
  `succWithin_eufCma_of_sufOneTime_oneQuery`)**: for any forger making at most `1` signing query
  (`IsQueryBounded 1` / `Game.WithinAllQueries n 1`), `WordSignatureScheme.eufCmaGame` accepts
  with probability at most `WordSignatureScheme.sufOneTimeGame`.
* **`1`-query SUF-vs-EUF separation witness (`tweakOneTimeForger`)**: queries `msg n` once and
  outputs `(msg n, tweak n pk sig)`. It unconditionally loses `eufCmaGame` (`PMF.pure false`)
  while winning `sufOneTimeGame` with probability `1` (`PMF.pure true`) whenever `tweak` yields a
  distinct verifying signature, refuting both concrete `Game.SuccWithin` (`< 1`) and asymptotic
  `OneTimeSUFCMA`.
* **`0`-query break (`constOneTimeForger`)**: breaks both `sufOneTimeGame` and `eufCmaGame` with
  probability `1` in `0` signing queries when verification accepts a fixed `(msg, sig)`.

## Main definitions

* `Cslib.Crypto.WordSignatureScheme.tweakOneTimeForger`: `1`-query signature-tweaking word forger.
* `Cslib.Crypto.WordSignatureScheme.constOneTimeForger`: `0`-query constant-pair word forger.

## Main results

* `Cslib.Crypto.WordSignatureScheme.succProbability_eufCma_le_sufOneTime_of_oneQuery`:
  `1`-query `eufCmaGame ≤ sufOneTimeGame` concrete inequality.
* `Cslib.Crypto.WordSignatureScheme.succWithin_eufCma_of_sufOneTime_oneQuery`:
  concrete `Game.WithinAllQueries n 1` transfer from `sufOneTimeGame` to `eufCmaGame`.
* `Cslib.Crypto.WordSignatureScheme.withinAllQueries_tweakOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.isOraclePPT_tweakOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.eval_eufCmaGame_tweakOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.eval_sufOneTimeGame_tweakOneTimeForger_eq_pure_true`,
  `Cslib.Crypto.WordSignatureScheme.not_succWithin_sufOneTimeGame_of_malleable`,
  `Cslib.Crypto.WordSignatureScheme.not_oneTimeSUFCMA_of_malleable`: `1`-query SUF-vs-EUF
  malleability separation.
* `Cslib.Crypto.WordSignatureScheme.withinAllQueries_constOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.isOraclePPT_constOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.not_succWithin_sufOneTimeGame_of_verify_const`: `0`-query
  universal forgery break.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 13.1.1 (Attack Game 13.2, Definition 13.3, p. 530) and
  Chapter 14 (Definition 14.2, p. 584).
-/

public section

namespace Cslib.Crypto.WordSignatureScheme

open Probability OracleComp Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete 1-query EUF-CMA transfer from `sufOneTimeGame` -/

private theorem succProb_run_euf_le_suf_aux (S : WordSignatureScheme) (pk sk : List Bool) :
    ∀ {bound : ℕ} (prog : FunctionOracleComp Unit (List Bool × List Bool)),
      bound ≤ 1 →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ : Unit × List Bool => 1)) prog
        bound →
      ∀ (s₁ : List (List Bool)) (s₂ : List (List Bool × List Bool)),
        (bound = 1 → s₁ = [] ∧ s₂ = []) →
        (∀ p : List Bool × List Bool, s₂.contains p = true → s₁.contains p.1 = true) →
        ((ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (S.signingOracle sk)) prog).run s₁)).bind
            (fun out => PMF.pure (!out.2.contains out.1.1 && S.verify pk out.1.1 out.1.2))) true ≤
        ((ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (S.oneTimeSigningPairOracle sk)) prog).run s₂)).bind
            (fun out => PMF.pure (!out.2.contains out.1 && S.verify pk out.1.1 out.1.2))) true := by
  intro bound prog hbound hc s₁ s₂ hs1 hrel
  induction hc generalizing s₁ s₂ with
  | pure x r =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      PMF.pure_apply, Bool.true_eq]
    by_cases hv : S.verify pk x.1 x.2 = true
    · by_cases hm : x.1 ∈ s₁
      · simp [hv, hm]
      · have hp : x ∉ s₂ := fun h => hm (of_decide_eq_true (by
          simpa [List.contains_eq_mem] using hrel x (by simp [List.contains_eq_mem, h])))
        simp [hv, hm, hp]
    · simp [hv]
  | @liftBind q cont rem hrem ih =>
    cases q with
    | inl k =>
      simp only [Sum.elim_inl, Nat.add_zero] at hbound hs1
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind]
      rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_le_tsum fun b =>
        mul_le_mul_of_nonneg_left (ih b hbound s₁ s₂ hs1 hrel) zero_le
    | inr req =>
      simp only [Sum.elim_inr] at hbound hs1
      have hrem0 : rem = 0 := by omega
      subst hrem0
      obtain ⟨rfl, rfl⟩ := hs1 rfl
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind]
      dsimp only [signingOracle, SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
        oneTimeSigningPairOracle, StateT.run]
      simp only [List.isEmpty_nil, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun sig =>
        mul_le_mul_of_nonneg_left (ih sig (by omega) [req.2] [(req.2, sig)] (by omega) ?_) zero_le
      intro p hp
      simp only [List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at hp ⊢
      exact congrArg Prod.fst hp

/-- For any `≤ 1`-query forger, `eufCmaGame` success probability is at most `sufOneTimeGame`
success probability. -/
theorem succProbability_eufCma_le_sufOneTime_of_oneQuery
    (S : WordSignatureScheme) (forger : Forger) (n : ℕ)
    (hq : ∀ pk, (forger n pk).IsQueryBounded 1) :
    Game.succProbability (ProbComp.eval (S.eufCmaGame forger n)) ≤
      Game.succProbability (ProbComp.eval (S.sufOneTimeGame forger n)) := by
  refine ENNReal.toNNReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (PMF.coe_le_one (ProbComp.eval (S.sufOneTimeGame forger n)) true)) ?_
  unfold eufCmaGame sufOneTimeGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
  refine tsum_le_tsum fun keys => mul_le_mul_of_nonneg_left ?_ zero_le
  exact succProb_run_euf_le_suf_aux S keys.1 keys.2 (forger n keys.1) le_rfl (hq keys.1)
    [] [] (fun _ => ⟨rfl, rfl⟩) (fun _ h => by simp at h)

/-- Concrete `Game.WithinAllQueries n 1` transfer: concrete `1`-query `sufOneTimeGame` security
implies concrete `1`-query `eufCmaGame` security. -/
theorem succWithin_eufCma_of_sufOneTime_oneQuery
    (S : WordSignatureScheme) {ε : ℕ → ℕ → ℝ≥0}
    (hsuf : Game.SuccWithin (fun forger n => ProbComp.eval (S.sufOneTimeGame forger n))
      Game.WithinAllQueries ε) :
    Game.SuccWithin (fun forger n => ProbComp.eval (S.eufCmaGame forger n))
      (fun n q f => q ≤ 1 ∧ Game.WithinAllQueries n q f) (fun n q => ε n q) := by
  rintro n q forger ⟨hq1, hq⟩
  exact (succProbability_eufCma_le_sufOneTime_of_oneQuery S forger n fun pk =>
    (hq pk).mono hq1).trans (hsuf n q forger hq)

/-! ### `1`-query SUF vs. EUF malleability separation witness (`tweakOneTimeForger`) -/

/-- A `1`-signing-query word forger that queries `msg n` once (reading up to `replyBound n` bits)
and outputs `(msg n, tweak n pk sig)`. -/
@[expose] def tweakOneTimeForger (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) : Forger :=
  fun n pk => do
    let sig ← List.take (replyBound n) <$> ProbOracleComp.query ((), msg n)
    return (msg n, tweak n pk sig)

/-- `tweakOneTimeForger` makes at most `1` signing query on every public key. -/
theorem withinAllQueries_tweakOneTimeForger (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    Game.WithinAllQueries n 1 (tweakOneTimeForger replyBound msg tweak) := fun _ =>
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query ((), msg n))).bind fun _ => .pure _ 0

/-- `tweakOneTimeForger` is uniformly strict oracle PPT whenever `replyBound`, `msg`, and
`tweak` are polynomial-time computable. -/
theorem isOraclePPT_tweakOneTimeForger {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary)
    {msg : ℕ → List Bool} (hmsg : ComputableInPolyTime msg encUnary encBits)
    {tweak : ℕ → List Bool → List Bool → List Bool}
    (htweak : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits) :
    IsOraclePPT (encProd encBits encBits) (tweakOneTimeForger replyBound msg tweak) := by
  realize_ppt [tweakOneTimeForger]

/-- `tweakOneTimeForger` unconditionally loses `eufCmaGame` (`PMF.pure false`) because its
output message `msg n` was queried to the signing oracle. -/
theorem eval_eufCmaGame_tweakOneTimeForger (S : WordSignatureScheme)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame (tweakOneTimeForger replyBound msg tweak) n) = PMF.pure false := by
  unfold eufCmaGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys _ => ?_
  simp only [tweakOneTimeForger, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
    OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure]
  dsimp only [signingOracle, SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
    StateT.run]
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    pmf_norm, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sig _ => ?_
  simp [List.contains_eq_mem]

/-- `tweakOneTimeForger` wins `sufOneTimeGame` with probability `1` (`PMF.pure true`) whenever for
every supported keypair `(pk, sk)` and signature `sig ← S.sign sk (msg n)`,
`sig.length ≤ replyBound n`, `tweak n pk sig ≠ sig`, and `S.verify pk (msg n) (tweak n pk sig)`.
-/
theorem eval_sufOneTimeGame_tweakOneTimeForger_eq_pure_true (S : WordSignatureScheme)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (htweak : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (msg n))).support,
        sig.length ≤ replyBound n ∧ tweak n keys.1 sig ≠ sig ∧
          S.verify keys.1 (msg n) (tweak n keys.1 sig) = true) :
    ProbComp.eval (S.sufOneTimeGame (tweakOneTimeForger replyBound msg tweak) n) =
      PMF.pure true := by
  unfold sufOneTimeGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  simp only [tweakOneTimeForger, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
    OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure]
  dsimp only [oneTimeSigningPairOracle, StateT.run]
  simp only [List.isEmpty_nil, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, pmf_norm, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sig hsig => ?_
  obtain ⟨hlen, hne, hv⟩ := htweak keys hkeys sig hsig
  rw [List.take_of_length_le hlen]
  simp [hne, hv, List.contains_eq_mem]

/-- Concrete `OneTimeSUFCMA` non-security from signature malleability: for any resource predicate
`Within` satisfied by `tweakOneTimeForger` at `(n, r)` with `ε n r < 1`, `Game.SuccWithin` fails
for `S.sufOneTimeGame`. -/
theorem not_succWithin_sufOneTimeGame_of_malleable {Resource : Type*}
    {S : WordSignatureScheme} {replyBound : ℕ → ℕ} {msg : ℕ → List Bool}
    {tweak : ℕ → List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (tweakOneTimeForger replyBound msg tweak))
    (htweak : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (msg n))).support,
        sig.length ≤ replyBound n ∧ tweak n keys.1 sig ≠ sig ∧
          S.verify keys.1 (msg n) (tweak n keys.1 sig) = true)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun forger k => ProbComp.eval (S.sufOneTimeGame forger k)) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (tweakOneTimeForger replyBound msg tweak) hwithin ?_
  rwa [Game.succProbability_eq_one_iff.mpr
    (eval_sufOneTimeGame_tweakOneTimeForger_eq_pure_true S replyBound msg tweak n htweak)]

/-- Asymptotic `¬ OneTimeSUFCMA` separation from polynomial-time signature tweaking. -/
theorem not_oneTimeSUFCMA_of_malleable {S : WordSignatureScheme}
    {replyBound : ℕ → ℕ} {msg : ℕ → List Bool} {tweak : ℕ → List Bool → List Bool → List Bool}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary)
    (hmsg : ComputableInPolyTime msg encUnary encBits)
    (htweakPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits)
    (htweak : ∃ᶠ n in Filter.atTop,
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (msg n))).support,
        sig.length ≤ replyBound n ∧ tweak n keys.1 sig ≠ sig ∧
          S.verify keys.1 (msg n) (tweak n keys.1 sig) = true) :
    ¬ S.OneTimeSUFCMA := by
  intro hsuf
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hsuf.negligible (tweakOneTimeForger replyBound msg tweak)
      (isOraclePPT_tweakOneTimeForger hbound hmsg htweakPoly))
  exact htweak.mono fun n hn => (Game.succProbability_eq_one_iff.mpr
    (eval_sufOneTimeGame_tweakOneTimeForger_eq_pure_true S replyBound msg tweak n hn)).ge

/-! ### `0`-query constant-pair break (`constOneTimeForger`) -/

/-- A `0`-signing-query word forger outputting `(msg n pk, sig n pk)`. -/
@[expose] def constOneTimeForger (msg sig : ℕ → List Bool → List Bool) : Forger :=
  fun n pk => pure (msg n pk, sig n pk)

/-- `constOneTimeForger` makes zero signing queries on every public key. -/
theorem withinAllQueries_constOneTimeForger (msg sig : ℕ → List Bool → List Bool) (n : ℕ) :
    Game.WithinAllQueries n 0 (constOneTimeForger msg sig) :=
  fun _ => .pure _ 0

/-- `constOneTimeForger` is uniformly strict oracle PPT when `msg` and `sig` are polynomial-time
computable. -/
theorem isOraclePPT_constOneTimeForger {msg sig : ℕ → List Bool → List Bool}
    (hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => msg p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hsig : ComputableInPolyTime (fun p : ℕ × List Bool => sig p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsOraclePPT (encProd encBits encBits) (constOneTimeForger msg sig) := by
  realize_ppt [constOneTimeForger]

/-- `constOneTimeForger` wins `sufOneTimeGame` with probability `1` (`PMF.pure true`) whenever
`S.verify pk (msg n pk) (sig n pk) = true` on every supported keypair. -/
theorem eval_sufOneTimeGame_constOneTimeForger_eq_pure_true (S : WordSignatureScheme)
    (msg sig : ℕ → List Bool → List Bool) (n : ℕ)
    (hver : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      S.verify keys.1 (msg n keys.1) (sig n keys.1) = true) :
    ProbComp.eval (S.sufOneTimeGame (constOneTimeForger msg sig) n) = PMF.pure true := by
  unfold sufOneTimeGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  simp [constOneTimeForger, hver keys hkeys, OracleComp.interpret_pure, StateT.run_pure,
    ProbComp.eval_pure]

/-- Concrete `0`-query `sufOneTimeGame` refutation whenever `constOneTimeForger` is admissible at
`(n, r)` with `ε n r < 1` and verification accepts `(msg n pk, sig n pk)`. -/
theorem not_succWithin_sufOneTimeGame_of_verify_const {Resource : Type*}
    {S : WordSignatureScheme} {msg sig : ℕ → List Bool → List Bool}
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hwithin : Within n r (constOneTimeForger msg sig))
    (hver : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      S.verify keys.1 (msg n keys.1) (sig n keys.1) = true)
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (fun forger k => ProbComp.eval (S.sufOneTimeGame forger k)) Within ε := by
  refine Game.SuccWithin.not_of_lt n r (constOneTimeForger msg sig) hwithin ?_
  rwa [Game.succProbability_eq_one_iff.mpr
    (eval_sufOneTimeGame_constOneTimeForger_eq_pure_true S msg sig n hver)]

end Cslib.Crypto.WordSignatureScheme
