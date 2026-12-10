/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSASignature
public import CslibFrontier.Crypto.Computational.RSASignatureAttacks
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security bounds and separations for RSA signatures

Pointwise probability bounds, domain-composition transfer, a `0`-query reduction to `RSAOneWay`,
and sharp computable forgery separations over `Cslib.Crypto.rsaSignature` and
`Cslib.Crypto.unhashedRSASignature` (`#4088`):

1. **Keyed EUF-CMA domain-map transfer (`rsaSignatureEufCmaGame`, `rsaSignatureMapForger`):**
   Precomposing `H₁ : M₁ → ℕ` with `f : M₂ → M₁` forwards queries via `rsaSignatureMapForger f A`,
   splitting EUF-CMA success into base forgery against `H₁` plus an explicit `f`-collision event
   `rsaDigestMapCollisionGame` (`succProbability_rsaSignatureEufCmaGame_comp_le_add`), with zero
   collision probability when `f` is injective (`rsaDigestMapCollisionGame_of_injective`),
   contrasted with exact `= 1` `2`-query multiplicative forgery
   (`succProbability_rsaSignatureEufCmaGame_multiplicative_eq_one`).
2. **Random-target `0`-query `RSAOneWay` security vs. `1`-query blinding (`rsaTargetEufCmaGame`):**
   Against a uniform challenge `m₀ : Fin pk.N` for `unhashedRSASignature`, any `0`-query adaptive
   target forger reduces with factor `1` to `rsaInversionGame`
   (`succProbability_rsaTargetEufCmaGame_le_of_isQueryBounded_zero`), yielding asymptotic `0`-query
   unforgeability under `RSAOneWay`
   (`RSAOneWay.negligible_rsaTargetEufCmaGame_of_isQueryBounded_zero`, certified via
   `isPPT_zeroQueryTargetToRSAInverter`). In contrast, `1`-query blinding via
   `rsaTargetBlindForger` (wrapping `unhashedRSAUniversalForger`) breaks `rsaTargetEufCmaGame` with
   probability `= 1` using `r = N - 1` and `= 1 - (N : ℝ≥0)⁻¹` using uniform unit blinding
   (`rsaUnitSampler`).

## Main definitions

* `Cslib.Crypto.rsaSignatureEufCmaGame`, `Cslib.Crypto.rsaSignatureMapForger`,
  `Cslib.Crypto.rsaDigestMapCollisionGame`: keyed RSA EUF-CMA game, digest-composition adapter, and
  distinct-message `f`-collision event.
* `Cslib.Crypto.rsaTargetEufCmaGame`, `Cslib.Crypto.rsaTargetWithinQueries`,
  `Cslib.Crypto.zeroQueryTargetToRSAInverter`: random-target EUF-CMA game, query budget, and
  `0`-query RSA inversion reduction.
* `Cslib.Crypto.rsaTargetBlindForger`, `Cslib.Crypto.rsaUnitSampler`: `1`-query random-target
  blinding attacker and uniform unit sampler.

## Main results

* `Cslib.Crypto.rsaDigestMapCollisionGame_of_injective`,
  `Cslib.Crypto.succProbability_rsaSignatureEufCmaGame_comp_le_add`,
  `Cslib.Crypto.isPPTOn_run_rsaSignatureMapForger`,
  `Cslib.Crypto.negligible_rsaSignatureEufCmaGame_comp_of_injective`: concrete and asymptotic
  hash-then-sign EUF-CMA domain-map transfer.
* `Cslib.Crypto.succProbability_rsaSignatureEufCmaGame_multiplicative_eq_one`: keyed `2`-query
  multiplicative break.
* `Cslib.Crypto.succProbability_rsaTargetEufCmaGame_le_of_isQueryBounded_zero`,
  `Cslib.Crypto.isPPT_zeroQueryTargetToRSAInverter`,
  `Cslib.Crypto.RSAOneWay.negligible_rsaTargetEufCmaGame_of_isQueryBounded_zero`: concrete and
  asymptotic `0`-query random-target security from RSA one-wayness.
* `Cslib.Crypto.isQueryBounded_rsaTargetBlindForger`,
  `Cslib.Crypto.succProbability_rsaTargetEufCmaGame_blindSubOne_eq_one`,
  `Cslib.Crypto.succProbability_rsaTargetEufCmaGame_uniformUnit_eq`: sharp `1`-query blinding
  separations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 13.1,
  13.3, and 13.6 (pp. 528–537, 547).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal ENNReal

section HashThenSignReduction

/-! ### Keyed RSA EUF-CMA game and domain-map transfer -/

/-- Keyed EUF-CMA game for `rsaSignature` under RSA key generator `gen : RSAGen` and digest map
`H : M → ℕ`, running `A n` against `(rsaSignature desc H).eufCmaExperiment`. -/
@[expose] noncomputable def rsaSignatureEufCmaGame {M : Type} [DecidableEq M]
    (gen : RSAGen) (H : M → ℕ)
    (A : ℕ → Signature.Forger RSAPublicKey M ℕ) (n : ℕ) : Game := do
  let desc ← gen n
  ProbComp.eval ((rsaSignature desc H).eufCmaExperiment (A n))

/-- Translate an `M₂`-forger `A` along a digest/message map `f : M₂ → M₁`, forwarding each query
`m₂` as `f m₂` and mapping the final candidate `(m₂*, σ*)` to `(f m₂*, σ*)`. -/
@[expose] def rsaSignatureMapForger {M₁ M₂ : Type} (f : M₂ → M₁)
    (A : Signature.Forger RSAPublicKey M₂ ℕ) : Signature.Forger RSAPublicKey M₁ ℕ :=
  fun pk =>
    Prod.map f id <$> OracleComp.interpret
      (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        (fun m => ProbOracleComp.query (spec := fun _ : M₁ => ℕ) (f m)))
      (A pk)

open Turing.MultiTapeTM in
/-- If `f` is polynomial-time computable and running `A` against `sign x ∘ f` is strict PPT,
then running `rsaSignatureMapForger f (A x)` against `sign x` is strict PPT. -/
theorem isPPTOn_run_rsaSignatureMapForger {M₁ M₂ ι : Type}
    {enc₁ : M₁ ↪ List Bool} {enc₂ : M₂ ↪ List Bool} {encIn : ι ↪ List Bool}
    {f : M₂ → M₁} (hf : ComputableInPolyTime f enc₂ enc₁)
    {sign : ι → M₁ → ProbComp ℕ}
    {A : ι → Signature.Forger RSAPublicKey M₂ ℕ}
    {k : ι → RSAPublicKey}
    (hA : IsPPTOn encIn (encProd enc₂ encNat)
      fun x => (A x (k x)).run fun m => sign x (f m)) :
    IsPPTOn encIn (encProd enc₁ encNat)
      fun x => (rsaSignatureMapForger f (A x) (k x)).run (sign x) := by
  refine (hA.map (f := fun p : M₂ × ℕ => (f p.1, p.2)) (by realize_ppt)).congr fun x => ?_
  rw [rsaSignatureMapForger, ProbOracleComp.run_map]
  refine congrArg (fun p => ProbComp.eval (Prod.map f id <$> p)) ?_
  simp only [ProbOracleComp.run, OracleComp.interpret_interpret]
  congr 1; funext q
  cases q with
  | inl m => exact (ProbOracleComp.run_sample (ProbComp.unifFin m) (sign x)).symm
  | inr m => exact (ProbOracleComp.run_query (spec := fun _ : M₁ => ℕ) (f m) (sign x)).symm

private theorem eval_runState_mapForger {M₁ M₂ α : Type} (sign : M₁ → ProbComp ℕ)
    (f : M₂ → M₁) (prog : ProbOracleComp (fun _ : M₂ => ℕ) α) (log : List (M₂ × ℕ)) :
    ProbComp.eval ((ProbOracleComp.runState
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
            (fun m => ProbOracleComp.query (spec := fun _ : M₁ => ℕ) (f m)))
          prog)
        (ProbOracleComp.logOracle (Signer.ofSign (fun (_ : Unit) => sign) ()))).run
        (log.map (Prod.map f id))) =
      (ProbComp.eval ((ProbOracleComp.runState prog
          (ProbOracleComp.logOracle (Signer.ofSign (fun (_ : Unit) m => sign (f m)) ()))).run
          log)).map (fun p => (p.1, p.2.map (Prod.map f id))) := by
  induction prog generalizing log with
  | pure x =>
    simp [ProbOracleComp.runState, StateT.run_pure, ProbComp.eval_pure]
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      change ProbComp.eval ((ProbOracleComp.runState (ProbOracleComp.sample (ProbComp.unifFin k) >>=
          fun r => OracleComp.interpret _ (cont r)) _).run (log.map (Prod.map f id))) =
        (ProbComp.eval ((ProbOracleComp.runState (ProbOracleComp.sample (ProbComp.unifFin k) >>=
          fun r => cont r) _).run log)).map _
      simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind,
        StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ih r log
    | inr m =>
      change ProbComp.eval ((ProbOracleComp.runState ((ProbOracleComp.query (f m) :
          ProbOracleComp (fun _ : M₁ => ℕ) ℕ) >>= fun σ => OracleComp.interpret _ (cont σ)) _).run
          (log.map (Prod.map f id))) =
        (ProbComp.eval ((ProbOracleComp.runState (ProbOracleComp.query m >>= fun σ =>
          cont σ) _).run log)).map _
      simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
        ProbOracleComp.logOracle_run, Signer.ofSign_apply, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.bind_map, PMF.map_bind, Function.comp_def]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun σ _ => by
        simpa [List.map_append] using ih σ (log ++ [(m, σ)])

/-- Explicit distinct-message `f`-collision event extracted from an adaptive EUF-CMA run of `A`
against `rsaSignature desc (H ∘ f)`: `A` outputs a fresh message `m* ∉ queried` whose mapped
message `f m*` collides with `f m` for some queried message `m ∈ queried`. -/
@[expose] noncomputable def rsaDigestMapCollisionGame {M₁ M₂ : Type} [DecidableEq M₁]
    [DecidableEq M₂] (gen : RSAGen) (H : M₁ → ℕ) (f : M₂ → M₁)
    (A : ℕ → Signature.Forger RSAPublicKey M₂ ℕ) (n : ℕ) : Game := do
  let desc ← gen n
  let ((m, σ), log) ← ProbComp.eval ((A n desc.publicKey).runLogWith
    (Signer.ofSign (rsaSignature desc (H ∘ f)).sign desc))
  return freshMessage m σ log && decide (f m ∈ (log.map Prod.fst).map f)

/-- When `f` is injective, `rsaDigestMapCollisionGame` has exact probability `0`. -/
theorem rsaDigestMapCollisionGame_of_injective {M₁ M₂ : Type} [DecidableEq M₁] [DecidableEq M₂]
    (gen : RSAGen) (H : M₁ → ℕ) {f : M₂ → M₁} (hf : Function.Injective f)
    (A : ℕ → Signature.Forger RSAPublicKey M₂ ℕ) (n : ℕ) :
    rsaDigestMapCollisionGame gen H f A n = PMF.pure false := by
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun desc _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨⟨m, σ⟩, log⟩ _ => ?_
  by_cases hm : m ∈ log.map Prod.fst
  · simp [freshMessage, hm]
  · have hfm : f m ∉ (log.map Prod.fst).map f := fun hmem =>
      let ⟨_, hm', heq⟩ := List.mem_map.mp hmem; hm (hf heq ▸ hm')
    simp [freshMessage, hm, decide_eq_false hfm]

/-- Pointwise EUF-CMA success probability union bound for `H ∘ f`: any forgery against
`rsaSignature desc (H ∘ f)` is either a fresh forgery against `rsaSignature desc H` via
`rsaSignatureMapForger f`, or a distinct `f`-collision in `rsaDigestMapCollisionGame`. -/
theorem succProbability_rsaSignatureEufCmaGame_comp_le_add {M₁ M₂ : Type} [DecidableEq M₁]
    [DecidableEq M₂] (gen : RSAGen) (H : M₁ → ℕ) (f : M₂ → M₁)
    (A : ℕ → Signature.Forger RSAPublicKey M₂ ℕ) (n : ℕ) :
    Game.succProbability (rsaSignatureEufCmaGame gen (H ∘ f) A n) ≤
      Game.succProbability
        (rsaSignatureEufCmaGame gen H (fun k => rsaSignatureMapForger f (A k)) n) +
      Game.succProbability (rsaDigestMapCollisionGame gen H f A n) := by
  unfold rsaSignatureEufCmaGame rsaDigestMapCollisionGame
  refine Game.succProbability_bind_le_add_on_support (gen n) fun desc _ => ?_
  have hle :
      ProbComp.eval ((rsaSignature desc (H ∘ f)).eufCmaExperiment (A n)) true ≤
        ProbComp.eval ((rsaSignature desc H).eufCmaExperiment
          (rsaSignatureMapForger f (A n))) true +
        (ProbComp.eval ((A n desc.publicKey).runLogWith
            (Signer.ofSign (rsaSignature desc (H ∘ f)).sign desc)) >>= fun p =>
          PMF.pure (freshMessage p.1.1 p.1.2 p.2 &&
            decide (f p.1.1 ∈ (p.2.map Prod.fst).map f))) true := by
    have hmap : ProbComp.eval ((rsaSignatureMapForger f (A n) desc.publicKey).runLogWith
          (Signer.ofSign (rsaSignature desc H).sign desc)) =
        (ProbComp.eval ((A n desc.publicKey).runLogWith
          (Signer.ofSign (rsaSignature desc (H ∘ f)).sign desc))).map
            (fun p => (Prod.map f id p.1, p.2.map (Prod.map f id))) := by
      rw [rsaSignatureMapForger, ProbOracleComp.runLogWith_map, ProbComp.eval_map,
        ProbOracleComp.runLogWith, ProbOracleComp.runLogWith]
      exact congrArg (PMF.map _) (eval_runState_mapForger _ f (A n desc.publicKey) []) |>.trans
        (PMF.map_comp _ _ _)
    have hkey {M' : Type} (H' : M' → ℕ) :
        (rsaSignature desc H').keyGen = pure (desc.publicKey, desc) := rfl
    simp only [forgeExperiment, hkey, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.pure_bind]
    rw [hmap, PMF.bind_map]
    simp only [PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun ⟨⟨m, σ⟩, log⟩ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, freshMessage, PMF.pure_apply]
    have hveq : (rsaSignature desc H).verify desc.publicKey (f m) σ =
        (rsaSignature desc (H ∘ f)).verify desc.publicKey m σ := by
      simp [rsaSignature]
    have hlog : (log.map (Prod.map f id)).map Prod.fst = log.map (f ∘ Prod.fst) := by
      simp [List.map_map, Function.comp_def]
    rw [hveq, hlog]
    by_cases hv : (rsaSignature desc (H ∘ f)).verify desc.publicKey m σ = true
    · by_cases hm : m ∈ log.map Prod.fst <;>
        by_cases hfm : f m ∈ log.map (f ∘ Prod.fst) <;>
        simp [hv, hm, hfm]
    · simp [hv]
  ennreal_to_nnreal [Game.succProbability] using hle

open Turing.MultiTapeTM in
/-- If `rsaSignatureEufCmaGame gen H` is EUF-CMA unforgeable against every `M₁`-forger whose
evaluation at `(pk n, sign n)` is strict PPT and `f : M₂ → M₁` is injective and computable in
polynomial time, then `rsaSignatureEufCmaGame gen (H ∘ f)` is unforgeable against every `M₂`-forger
whose evaluation at `(pk n, sign n ∘ f)` is strict PPT. -/
theorem negligible_rsaSignatureEufCmaGame_comp_of_injective {M₁ M₂ : Type}
    [DecidableEq M₁] [DecidableEq M₂] {enc₁ : M₁ ↪ List Bool} {enc₂ : M₂ ↪ List Bool}
    (gen : RSAGen) (H : M₁ → ℕ) {f : M₂ → M₁} (hf : Function.Injective f)
    (hf_poly : ComputableInPolyTime f enc₂ enc₁)
    (sign : ℕ → M₁ → ProbComp ℕ) (pk : ℕ → RSAPublicKey)
    (hH : ∀ B : ℕ → Signature.Forger RSAPublicKey M₁ ℕ,
      IsPPTOn encUnary (encProd enc₁ encNat) (fun n => (B n (pk n)).run (sign n)) →
      Negligible fun n => Game.succProbability (rsaSignatureEufCmaGame gen H B n))
    (A : ℕ → Signature.Forger RSAPublicKey M₂ ℕ)
    (hA : IsPPTOn encUnary (encProd enc₂ encNat) fun n =>
      (A n (pk n)).run fun m => sign n (f m)) :
    Negligible fun n => Game.succProbability (rsaSignatureEufCmaGame gen (H ∘ f) A n) := by
  refine negligible_of_le
    (hH (fun k => rsaSignatureMapForger f (A k))
      (isPPTOn_run_rsaSignatureMapForger hf_poly hA)) fun n => ?_
  have hcol := rsaDigestMapCollisionGame_of_injective gen H hf A n
  simpa [Game.succProbability, hcol] using
    succProbability_rsaSignatureEufCmaGame_comp_le_add gen H f A n

/-- Under any `gen : RSAGen` whose supported keys satisfy `H m₃ ≡ H m₁ * H m₂ [MOD desc.modulus]`
with `m₃ ≠ m₁` and `m₃ ≠ m₂`, the `2`-query multiplicative forger `rsaMultiplicativeForger`
achieves exact probability `1` in `rsaSignatureEufCmaGame gen H`. -/
theorem succProbability_rsaSignatureEufCmaGame_multiplicative_eq_one {M : Type} [DecidableEq M]
    (gen : RSAGen) (H : M → ℕ) (n : ℕ) {m₁ m₂ m₃ : M}
    (hH : ∀ desc ∈ (gen n).support, H m₃ ≡ H m₁ * H m₂ [MOD desc.modulus])
    (h₁ : m₃ ≠ m₁) (h₂ : m₃ ≠ m₂) :
    Game.succProbability
        (rsaSignatureEufCmaGame gen H (fun _ pk => rsaMultiplicativeForger pk m₁ m₂ m₃) n) = 1 := by
  have heq :
      rsaSignatureEufCmaGame gen H (fun _ pk => rsaMultiplicativeForger pk m₁ m₂ m₃) n =
        PMF.pure true :=
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun desc hdesc =>
      eval_eufCmaExperiment_rsaMultiplicativeForger desc H (hH desc hdesc) h₁ h₂
  simp [Game.succProbability, heq]

end HashThenSignReduction

section TargetSecurityAndBlinding

/-! ### Random-target `0`-query `RSAOneWay` reduction vs. `1`-query blinding -/

/-- Adaptive chosen-target forgery game on `unhashedRSASignature`: sample `desc ← gen n` and
uniform challenge `m₀ : Fin desc.modulus`, run `A n desc.publicKey m₀` with a signing oracle for
`unhashedRSASignature desc`, and accept iff `σ` verifies on `m₀` and `m₀` was never queried. -/
@[expose] noncomputable def rsaTargetEufCmaGame (gen : RSAGen)
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ)
    (n : ℕ) : Game := do
  let desc ← gen n
  let m₀ ← PMF.uniformOfFintype (Fin desc.modulus)
  let (σ, log) ← ProbComp.eval ((A n desc.publicKey m₀).runLogWith
    (Signer.ofSign (unhashedRSASignature desc).sign desc))
  return (unhashedRSASignature desc).verify desc.publicKey m₀ σ && freshMessage m₀ σ log

/-- Pathwise external query-count budget `q` for random-target oracle adversaries `A n`. -/
@[expose] def rsaTargetWithinQueries (n q : ℕ)
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ) : Prop :=
  ∀ (pk : RSAPublicKey) (m₀ : Fin pk.N), (A n pk m₀).IsQueryBounded q

/-- Key-only `RSAInverter` extracted by answering every signing query of `A` with `0`. -/
@[expose] def zeroQueryTargetToRSAInverter
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ) :
    RSAInverter :=
  fun n pk m₀ =>
    (fun σ => (⟨σ % pk.N, Nat.mod_lt _ m₀.pos⟩ : Fin pk.N)) <$> (A n pk m₀).run fun _ => pure 0

/-- A `0`-query adversary against `rsaTargetEufCmaGame` succeeds at most as often as
`zeroQueryTargetToRSAInverter A` in `rsaInversionGame`. -/
theorem succProbability_rsaTargetEufCmaGame_le_of_isQueryBounded_zero (gen : RSAGen)
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ)
    (n : ℕ) (hzero : rsaTargetWithinQueries n 0 A) :
    Game.succProbability (rsaTargetEufCmaGame gen A n) ≤
      Game.succProbability (rsaInversionGame gen (zeroQueryTargetToRSAInverter A) n) := by
  unfold rsaTargetEufCmaGame rsaInversionGame
  refine Game.succProbability_bind_mono_on_support (gen n) fun desc _ => ?_
  have hle :
      (do
        let m₀ ← PMF.uniformOfFintype (Fin desc.modulus)
        let __x ← ProbComp.eval ((A n desc.publicKey m₀).runLogWith
          (Signer.ofSign (unhashedRSASignature desc).sign desc))
        return (unhashedRSASignature desc).verify desc.publicKey m₀ __x.1 &&
          freshMessage m₀ __x.1 __x.2) true ≤
      ProbComp.eval (inversionExperiment (ProbComp.uniform (Fin desc.modulus))
        desc.publicKey.eval (zeroQueryTargetToRSAInverter A n desc.publicKey)) true := by
    let hbij : Fin desc.modulus ≃ Fin desc.modulus :=
      Equiv.ofBijective desc.publicKey.eval (rsaEval_bijective_fin desc)
    have hinner (m₀ : Fin desc.modulus) :
        (ProbComp.eval ((A n desc.publicKey m₀).runLogWith
            (Signer.ofSign (unhashedRSASignature desc).sign desc)) >>= fun out =>
          return (unhashedRSASignature desc).verify desc.publicKey m₀ out.1 &&
            freshMessage m₀ out.1 out.2) =
          ProbComp.eval ((A n desc.publicKey m₀).run fun _ => pure (0 : ℕ)) >>= fun σ =>
            return (unhashedRSASignature desc).verify desc.publicKey m₀ σ := by
      rw [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState,
        ProbOracleComp.runWith_of_isQueryBounded_zero _
          (fun (_ : Fin desc.modulus) (s : List (Fin desc.modulus × ℕ)) =>
            ProbComp.eval (StateT.lift (pure (0 : ℕ)) s))
          (hzero desc.publicKey m₀) [],
        ← ProbOracleComp.eval_runState (O := fun _ => StateT.lift (pure (0 : ℕ))),
        ProbOracleComp.runState_lift, ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.bind_map]
      simp [freshMessage, Function.comp_def, PMF.monad_pure_eq_pure]
    rw [congrArg (PMF.uniformOfFintype (Fin desc.modulus) >>= ·) (funext hinner)]
    simp only [inversionExperiment, zeroQueryTargetToRSAInverter, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_map, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def, PMF.bind_apply,
      PMF.uniformOfFintype_apply, Fintype.card_fin]
    conv_lhs => rw [← hbij.tsum_eq]
    refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun σ => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
    by_cases hσ : (unhashedRSASignature desc).verify desc.publicKey (hbij x) σ = true
    · have hv := (rsaSignature_verify_iff desc Fin.val desc.publicKey (hbij x) σ).mp hσ
      have hx : rsaEval desc.modulus desc.e (x : ℕ) < desc.modulus := (desc.publicKey.eval x).isLt
      have heq : desc.publicKey.eval ⟨σ % desc.modulus, Nat.mod_lt _ desc.modulus_pos⟩ =
          desc.publicKey.eval x :=
        Fin.ext (by simpa [hbij, RSAPublicKey.val_eval, Nat.mod_eq_of_lt hv.1,
          Nat.mod_eq_of_lt hx] using hv.2)
      simp [hσ, heq]
    · simp [hσ]
  ennreal_to_nnreal [Game.succProbability] using hle

open Turing.MultiTapeTM in
/-- If running `A` with the constant-`0` signing oracle is strict PPT on `RSAInput`,
`zeroQueryTargetToRSAInverter A` is a strict PPT `RSAInverter`. -/
theorem isPPT_zeroQueryTargetToRSAInverter
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ)
    (hA : IsPPTOn encRSAInput encNat fun x =>
      (A x.secParam x.publicKey x.challenge).run fun _ => pure 0) :
    (zeroQueryTargetToRSAInverter A).IsPPT := by
  refine (hA.map_with (f := fun x σ => σ % x.publicKey.N) (by realize_ppt)).congr fun x => ?_
  simp [zeroQueryTargetToRSAInverter, Functor.map_map]

open Turing.MultiTapeTM in
/-- Under `RSAOneWay gen`, every `0`-query random-target forger whose oracle-less evaluation is
strict PPT on `encRSAInput` has negligible success probability in `rsaTargetEufCmaGame`. -/
theorem RSAOneWay.negligible_rsaTargetEufCmaGame_of_isQueryBounded_zero {gen : RSAGen}
    (hRSA : RSAOneWay gen)
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ)
    (hzero : ∀ n, rsaTargetWithinQueries n 0 A)
    (hA : IsPPTOn encRSAInput encNat fun x =>
      (A x.secParam x.publicKey x.challenge).run fun _ => pure 0) :
    Negligible fun n => Game.succProbability (rsaTargetEufCmaGame gen A n) :=
  negligible_of_le (hRSA _ (isPPT_zeroQueryTargetToRSAInverter A hA))
    fun n => succProbability_rsaTargetEufCmaGame_le_of_isQueryBounded_zero gen A n (hzero n)

/-- Random-target `1`-query blinding attacker against `rsaTargetEufCmaGame`: wraps
`unhashedRSAUniversalForger` from `RSASignatureAttacks.lean`, projecting the forged signature. -/
@[expose] def rsaTargetBlindForger (pick : (pk : RSAPublicKey) → ProbComp ℕ) :
    ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ :=
  fun _ pk m => Prod.snd <$> unhashedRSAUniversalForger pk m (pick pk)

/-- `rsaTargetBlindForger pick` makes at most `1` external signing query on every key and target. -/
theorem isQueryBounded_rsaTargetBlindForger (pick : (pk : RSAPublicKey) → ProbComp ℕ) (n : ℕ) :
    rsaTargetWithinQueries n 1 (rsaTargetBlindForger pick) := fun pk m =>
  (OracleComp.isCostBounded_map_iff Prod.snd _ _).mpr
    (isQueryBounded_unhashedRSAUniversalForger pk m (pick pk))

private theorem fst_mem_support_runLogWith_universalForger (desc : RSADesc) (m₀ : Fin desc.modulus)
    (pick : ProbComp ℕ) {out : (Fin desc.modulus × ℕ) × List (Fin desc.modulus × ℕ)}
    (hout : out ∈ (ProbComp.eval ((unhashedRSAUniversalForger desc.publicKey m₀ pick).runLogWith
      (Signer.ofSign (unhashedRSASignature desc).sign desc))).support) :
    out.1.1 = m₀ := by
  unfold unhashedRSAUniversalForger at hout
  split_ifs at hout
  · simp only [ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbOracleComp.logOracle_run,
      Signer.ofSign_apply, rsaSignature, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind] at hout
    supp_cases hout
    rfl
  · simp only [ProbOracleComp.runLogWith, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure] at hout
    supp_cases hout
    rfl

private theorem eval_targetBlindForger_eq_eufCmaExperiment (desc : RSADesc) (pick : ProbComp ℕ)
    (n : ℕ) (m₀ : Fin desc.modulus) :
    (ProbComp.eval ((rsaTargetBlindForger (fun _ => pick) n desc.publicKey m₀).runLogWith
        (Signer.ofSign (unhashedRSASignature desc).sign desc)) >>= fun out =>
      PMF.pure ((unhashedRSASignature desc).verify desc.publicKey m₀ out.1 &&
        freshMessage m₀ out.1 out.2)) =
      ProbComp.eval ((unhashedRSASignature desc).eufCmaExperiment
        fun _ => unhashedRSAUniversalForger desc.publicKey m₀ pick) := by
  rw [rsaTargetBlindForger, ProbOracleComp.runLogWith_map, ProbComp.eval_map,
    PMF.monad_bind_eq_bind, PMF.bind_map]
  simp only [forgeExperiment, rsaSignature, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨a, b⟩, log⟩ hout => ?_
  have hfst : a = m₀ := fst_mem_support_runLogWith_universalForger desc m₀ pick hout
  subst hfst
  rfl

/-- With blinding factor `N - 1`, `rsaTargetBlindForger` makes at most `1` query and breaks
`rsaTargetEufCmaGame` with exact probability `1` for every `RSAGen`. -/
theorem succProbability_rsaTargetEufCmaGame_blindSubOne_eq_one (gen : RSAGen) (n : ℕ) :
    Game.succProbability
        (rsaTargetEufCmaGame gen (rsaTargetBlindForger fun pk => pure (pk.N - 1)) n) = 1 := by
  have heq : rsaTargetEufCmaGame gen (rsaTargetBlindForger fun pk => pure (pk.N - 1)) n =
      PMF.pure true := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun desc _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun m₀ _ => ?_
    change ((ProbComp.eval ((rsaTargetBlindForger (fun _ => pure (desc.publicKey.N - 1)) n
        desc.publicKey m₀).runLogWith
        (Signer.ofSign (unhashedRSASignature desc).sign desc))) >>= fun out =>
      PMF.pure ((unhashedRSASignature desc).verify desc.publicKey m₀ out.1 &&
        freshMessage m₀ out.1 out.2)) = PMF.pure true
    rw [eval_targetBlindForger_eq_eufCmaExperiment]
    exact eval_eufCmaExperiment_unhashedRSAUniversalForger_sub_one desc m₀
  simp [Game.succProbability, heq]

/-- Uniform unit blinding sampler over `(ZMod pk.N)ˣ` for any positive RSA modulus `0 < pk.N`. -/
@[expose] noncomputable def rsaUnitSampler (pk : RSAPublicKey) (hN : 0 < pk.N) : ProbComp ℕ :=
  haveI : NeZero pk.N := ⟨hN.ne'⟩
  (fun u : (ZMod pk.N)ˣ => (u : ZMod pk.N).val) <$> ProbComp.uniform (ZMod pk.N)ˣ

/-- On any fixed key `desc`, `1`-query uniform-unit blinding (`rsaTargetBlindForger`) achieves
exact success probability `1 - (desc.modulus : ℝ≥0)⁻¹` on `rsaTargetEufCmaGame` (`< 1`
non-trivial regime). -/
theorem succProbability_rsaTargetEufCmaGame_uniformUnit_eq (desc : RSADesc) (n : ℕ) :
    Game.succProbability
        (rsaTargetEufCmaGame (fun _ => PMF.pure desc)
          (rsaTargetBlindForger fun pk =>
            if hN : 0 < pk.N then rsaUnitSampler pk hN else pure 0) n) =
      1 - (desc.modulus : ℝ≥0)⁻¹ := by
  let game := rsaTargetEufCmaGame (fun _ => PMF.pure desc)
    (rsaTargetBlindForger fun pk => if hN : 0 < pk.N then rsaUnitSampler pk hN else pure 0) n
  let sampler := (fun u : (ZMod desc.modulus)ˣ => (desc.unitResidue u : ℕ)) <$>
    ProbComp.uniform (ZMod desc.modulus)ˣ
  have hfalse : game false = (desc.modulus : ℝ≥0∞)⁻¹ := by
    simp only [game, rsaTargetEufCmaGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
    trans ∑' m₀ : Fin desc.modulus, (desc.modulus : ℝ≥0∞)⁻¹ *
      if Nat.Coprime (m₀ : ℕ) desc.modulus then (desc.modulus.totient : ℝ≥0∞)⁻¹ else 0
    · refine tsum_congr fun m₀ => congrArg ((desc.modulus : ℝ≥0∞)⁻¹ * ·) ?_
      have hforger :
          rsaTargetBlindForger (fun pk => if hN : 0 < pk.N then rsaUnitSampler pk hN else pure 0)
            n desc.publicKey m₀ =
          rsaTargetBlindForger (fun _ => sampler) n desc.publicKey m₀ := by
        simp [rsaTargetBlindForger, desc.modulus_pos, sampler, rsaUnitSampler, RSADesc.unitResidue]
      rw [hforger]
      have hev := congrFun (congrArg DFunLike.coe
        (eval_targetBlindForger_eq_eufCmaExperiment desc sampler n m₀)) false
      simp only [PMF.monad_bind_eq_bind, PMF.bind_apply] at hev ⊢
      rw [hev]
      split_ifs with hm
      · exact eval_eufCmaExperiment_unhashedRSAUniversalForger_uniform desc hm
      · rw [eval_eufCmaExperiment_unhashedRSAUniversalForger_of_not_coprime desc hm sampler]
        simp
    · rw [ENNReal.tsum_mul_left, tsum_fintype, ← Finset.sum_filter
          (p := fun m₀ : Fin desc.modulus => Nat.Coprime (m₀ : ℕ) desc.modulus)
          (f := fun _ => (desc.modulus.totient : ℝ≥0∞)⁻¹)]
      have hcard :
          (Finset.univ.filter fun m₀ : Fin desc.modulus =>
            Nat.Coprime (m₀ : ℕ) desc.modulus).card = desc.modulus.totient := by
        rw [show (Finset.univ.filter fun m₀ : Fin desc.modulus =>
            Nat.Coprime (m₀ : ℕ) desc.modulus) = Finset.univ.image desc.unitResidue from by
          ext m₀; simpa [Set.mem_range] using (desc.mem_range_unitResidue_iff m₀).symm,
          Finset.card_image_of_injective _ desc.unitResidue_injective, Finset.card_univ,
          ZMod.card_units_eq_totient]
      have htot0 : (desc.modulus.totient : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr desc.modulus_pos).ne'
      rw [Finset.sum_const, nsmul_eq_mul, hcard,
        ENNReal.mul_inv_cancel htot0 (ENNReal.natCast_ne_top _), mul_one]
  have hsum : game true + (desc.modulus : ℝ≥0∞)⁻¹ = 1 :=
    hfalse ▸ PMF.apply_true_add_apply_false game
  ennreal_to_nnreal [Game.succProbability] at hsum
  exact eq_tsub_of_add_eq hsum

end TargetSecurityAndBlinding

end Cslib.Crypto
