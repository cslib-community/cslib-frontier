/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PointchevalSandersSig
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete security for Pointcheval–Sanders randomizable signatures

This module equips `CslibFrontier.Crypto.Computational.PointchevalSandersSig` with concrete
`Game.SuccWithin` and `Game.IndistinguishableWithin` security definitions, reductions,
asymptotic recovery bridges, and exact `= 1` malleability and key/pairing degeneracy attacks:

* **Typed `Signature.Scheme` & `IndexedScheme` instances (`psScheme`, `psIndexedScheme`,
  `psLeakedKeyScheme`)**: turns `PointchevalSandersSig.Params` over groups of prime order `q` into
  concrete `Signature.Scheme` (`eufCmaExperiment`, `sufCmaExperiment`, `oneTimeEufCmaExperiment`)
  and `Signature.IndexedScheme` (`counterEufCmaExperiment`) instances ([BonehShoup2023], Attack
  Game 13.1, Section 13.1.1, Section 14.6.4), proving `psScheme_correct`.
* **Concrete SUF-CMA → EUF-CMA, 1-time/counter reductions, and asymptotic recovery**: transfers
  concrete `(Within, ε)` SUF-CMA bounds to EUF-CMA (`succWithin_psEufCma_of_psSufCma`), transfers
  `WithinFamilyQueries` EUF-CMA bounds to `counterEufCmaExperiment` via `psCounterToEufForger`
  (`succWithin_psCounterEufCma_of_psEufCma_withinQueries`) and matches `oneTimeEufCmaExperiment` at
  `q ≤ 1`, equates SUF-CMA and EUF-CMA when `q = 2` under nondegeneracy
  (`psSufCmaGame_eq_psEufCmaGame_of_q_eq_two`),
  and bridges back to asymptotic `Negligible` (`psEufCma_negligible_of_withinQueries`,
  `psSufCma_negligible_of_withinQueries`).
* **Re-randomization unlinkability & commitment hiding (`Game.IndistinguishableWithin`, error
  `0`)**: `psRerandUnlinkability_indistinguishableWithin` and
  `psCommitHiding_indistinguishableWithin` across arbitrary distinguisher resource predicates
  `Within`.
* **Exact `= 1` malleability and degeneracy attacks**: `psRerandSufForger` makes `1` query, loses
  `psEufCmaGame` (`= PMF.pure false`), and wins `psSufCmaGame` (`= PMF.pure true`) whenever
  `2 < q n` and `g₁ n ≠ 0`, separating EUF-CMA from SUF-CMA; `psKnownSecretForger` (`0` queries
  against `psLeakedKeyEufCmaGame`) and `psZeroPairForger` (`0` queries when `pair = 0`) forge with
  probability `1`.

Note: only concrete query counts (`WithinFamilyQueries`) and arbitrary `Within` resource predicates
are treated; no uncertified machine-clock formula is claimed.
-/

@[expose] public section

namespace Cslib.Crypto.PointchevalSandersSig

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section SchemeInstances

/-- Canonical `Signature.Scheme` derived from `PointchevalSandersSig.Params` over a prime-order
pairing with base `g₁ : G₁`, uniform `(ZMod q)`/`(Fin r → ZMod q)` secret key, and uniform
`(ZMod q)ˣ` blinding base scalar. -/
noncomputable def psScheme {q r : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (g₁ : G₁) :
    Signature.Scheme (PublicKey G₂ r) (SecretKey q r) (Fin r → ZMod q) (Sig G₁) where
  keyGen := do
    let x ← ProbComp.uniform (ZMod q)
    let y ← ProbComp.uniform (Fin r → ZMod q)
    let sk : SecretKey q r := ⟨x, y⟩
    return (P.publicKey sk, sk)
  sign sk m :=
    (fun u : (ZMod q)ˣ => sign sk m ((u : ZMod q) • g₁)) <$> ProbComp.uniform (ZMod q)ˣ
  verify pk m s := decide (P.Verify pk m s)

/-- `psScheme` is correct whenever `g₁ ≠ 0`. -/
theorem psScheme_correct {q r : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) {g₁ : G₁} (hg₁ : g₁ ≠ 0) :
    (psScheme (r := r) P g₁).Correct := by
  intro keys hkeys m σ hσ
  simp only [psScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  rcases hkeys with ⟨x, -, y, -, rfl⟩
  simp only [psScheme, ProbComp.eval_map, ProbComp.eval_uniform, PMF.mem_support_map_iff] at hσ
  rcases hσ with ⟨u, -, rfl⟩
  simp only [psScheme, decide_eq_true_eq]
  exact P.verify_sign ⟨x, y⟩ m (smul_ne_zero u.ne_zero hg₁)

/-- Indexed counter-signing wrapper around `psScheme` with capacity `cap`. -/
noncomputable def psIndexedScheme {q r : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (g₁ : G₁) (cap : ℕ) :
    Signature.IndexedScheme (PublicKey G₂ r) (SecretKey q r) (Fin r → ZMod q) (Sig G₁) where
  keyGen := (psScheme (r := r) P g₁).keyGen
  capacity := cap
  sign sk _ m := (psScheme (r := r) P g₁).sign sk m
  verify pk _ m s := (psScheme (r := r) P g₁).verify pk m s

/-- Variant of `psScheme` whose public key exposes the secret key `sk` (modelling key leakage). -/
noncomputable def psLeakedKeyScheme {q r : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (g₁ : G₁) :
    Signature.Scheme (PublicKey G₂ r × SecretKey q r) (SecretKey q r) (Fin r → ZMod q)
      (Sig G₁) where
  keyGen := do
    let x ← ProbComp.uniform (ZMod q)
    let y ← ProbComp.uniform (Fin r → ZMod q)
    let sk : SecretKey q r := ⟨x, y⟩
    return ((P.publicKey sk, sk), sk)
  sign := (psScheme (r := r) P g₁).sign
  verify pk m s := (psScheme (r := r) P g₁).verify pk.1 m s

end SchemeInstances

section ConcreteForgeryGames

/-- Concrete EUF-CMA game family (`Game`) for `psScheme`. -/
noncomputable def psEufCmaGame {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
      (Sig (G₁ n))) (n : ℕ) : Game :=
  letI : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  ProbComp.eval ((psScheme (r := r n) (P n) (g₁ n)).eufCmaExperiment (A n))

/-- Concrete SUF-CMA game family (`Game`) for `psScheme`. -/
noncomputable def psSufCmaGame {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
      (Sig (G₁ n))) (n : ℕ) : Game :=
  letI : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  ProbComp.eval ((psScheme (r := r n) (P n) (g₁ n)).sufCmaExperiment (A n))

/-- Concrete 1-time EUF-CMA game family (`Game`) for `psScheme`. -/
noncomputable def psOneTimeEufCmaGame {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
      (Sig (G₁ n))) (n : ℕ) : Game :=
  letI : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  ProbComp.eval ((psScheme (r := r n) (P n) (g₁ n)).oneTimeEufCmaExperiment (A n))

/-- Concrete counter-stateful sequential EUF-CMA game family (`Game`) for `psIndexedScheme`. -/
noncomputable def psCounterEufCmaGame {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n) (cap : ℕ → ℕ)
    (A : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
      (ℕ × Sig (G₁ n))) (n : ℕ) : Game :=
  letI : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  ProbComp.eval ((psIndexedScheme (r := r n) (P n) (g₁ n) (cap n)).counterEufCmaExperiment (A n))

/-- Concrete EUF-CMA game family (`Game`) when key generation exposes `sk`. -/
noncomputable def psLeakedKeyEufCmaGame {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n) × SecretKey (q n) (r n))
      (Fin (r n) → ZMod (q n)) (Sig (G₁ n))) (n : ℕ) : Game :=
  letI : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  ProbComp.eval ((psLeakedKeyScheme (r := r n) (P n) (g₁ n)).eufCmaExperiment (A n))

/-- Concrete query-count resource predicate for families of typed `Signature.Forger`s: at
parameter `n`, every public-key execution makes at most `q` signing-oracle queries. -/
def WithinFamilyQueries (PK M Sig : ℕ → Type) (n q : ℕ)
    (A : ∀ n, Signature.Forger (PK n) (M n) (Sig n)) : Prop :=
  ∀ pk, (A n pk).IsQueryBounded q

/-- Concrete SUF-CMA implies concrete EUF-CMA over arbitrary resource predicate `Within`. -/
theorem succWithin_psEufCma_of_psSufCma {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    {P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)} {g₁ : ∀ n, G₁ n}
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
        (Sig (G₁ n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsuf : Game.SuccWithin (psSufCmaGame P g₁) Within ε) :
    Game.SuccWithin (psEufCmaGame P g₁) Within ε := by
  refine (Game.SuccWithin.of_reduction hsuf id (fun _ r => r) (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ hw => hw) fun n _ A _ => ?_).mono fun _ _ => by simp
  rw [one_mul, add_zero]
  let _ : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  exact Signature.Scheme.succProbability_eufCmaExperiment_le _ (A n)

/-- Relay handler for `psCounterToEufForger`, simulating `Signer.counter` on top of an unindexed
`M → Sig` signing oracle. -/
def psCounterRelay {M Sig : Type} [Inhabited Sig] (cap : ℕ) (m : M) :
    StateT ℕ (ProbOracleComp (fun _ : M => Sig)) (ℕ × Sig) := fun j =>
  if j < cap then
    (fun σ => ((j, σ), j + 1)) <$> ProbOracleComp.query m
  else
    pure ((0, default), j)

private theorem psCounterRelay_run {M Sig : Type} [Inhabited Sig] (cap : ℕ) (m : M) (j : ℕ) :
    (psCounterRelay (Sig := Sig) cap m).run j =
      if j < cap then (fun σ => ((j, σ), j + 1)) <$> ProbOracleComp.query m
      else pure ((0, default), j) := rfl

/-- Adapter converting a counter-oracle forger `(ℕ × Sig)` into an unindexed EUF-CMA forger. -/
noncomputable def psCounterToEufForger {PK M Sig : ℕ → Type} [∀ n, Inhabited (Sig n)]
    (cap : ℕ → ℕ) (A : ∀ n, Signature.Forger (PK n) (M n) (ℕ × Sig n)) :
    ∀ n, Signature.Forger (PK n) (M n) (Sig n) :=
  fun n pk =>
    (fun ((m, _, σ), _) => (m, σ)) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (psCounterRelay (cap n)))
        (A n pk)).run 0

private theorem psCounterRelay_step {SK M Sig : Type} [Inhabited Sig] (cap : ℕ)
    (sign : SK → M → ProbComp Sig) (sk : SK) (m : M) (log : List (M × (ℕ × Sig))) :
    (ProbComp.eval (ProbOracleComp.logOracle
        (Signer.counter cap (fun sk _ m => sign sk m) sk) m log)).map
      (fun (a, log') => (a, (log'.length, log'.map fun p => (p.1, p.2.2)))) =
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun m'' ext => ProbComp.eval (ProbOracleComp.logOracle (Signer.ofSign sign sk) m'' ext)))
      ((psCounterRelay cap m).run log.length)).run (log.map fun p => (p.1, p.2.2))).map
        (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) := by
  classical
  by_cases hlt : log.length < cap
  · simp only [ProbOracleComp.logOracle, Signer.counter, Signer.ofSign_apply, psCounterRelay_run,
      hlt, ↓reduceIte, interp_norm, pmf_norm, List.length_append, List.length_singleton,
      List.map_append, List.map_singleton]
    dsimp only [StateT.run]
    rw [PMF.map_comp]
    rfl
  · simp only [ProbOracleComp.logOracle, Signer.counter, psCounterRelay_run, hlt, ↓reduceIte,
      interp_norm, pmf_norm]
    rfl

private theorem isQueryBounded_psCounterToEufForger {PK M Sig : ℕ → Type} [∀ n, Inhabited (Sig n)]
    {cap : ℕ → ℕ} {A : ∀ n, Signature.Forger (PK n) (M n) (ℕ × Sig n)} {n q : ℕ}
    (pk : PK n) (hq : (A n pk).IsQueryBounded q) :
    (psCounterToEufForger cap A n pk).IsQueryBounded q := by
  dsimp only [psCounterToEufForger, ProbOracleComp.IsQueryBounded] at hq ⊢
  rw [OracleComp.isCostBounded_map_iff]
  exact hq.run_interpret (fun req s => by
    rcases req with k | m
    · rw [OracleComp.sumHandler_inl, ProbOracleComp.sample_unifFin, StateT.run_lift]
      exact ((OracleComp.IsCostBounded.query (Sum.inl k)).bind fun _ =>
        OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => 0) fun _ => 1) _ 0).mono
          (by simp)
    · dsimp only [OracleComp.sumHandler, psCounterRelay, StateT.run]
      split_ifs with hlt
      · rw [OracleComp.isCostBounded_map_iff]
        exact ProbOracleComp.IsQueryBounded.query m
      · exact OracleComp.IsCostBounded.pure _ _) 0

/-- **Concrete EUF-CMA implies counter-stateful sequential EUF-CMA** over `WithinFamilyQueries`
(and any resource predicate closed under `psCounterToEufForger`). -/
theorem succWithin_psCounterEufCma_of_within {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    {P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)} {g₁ : ∀ n, G₁ n} {cap : ℕ → ℕ}
    {SourceRes TargetRes : Type*}
    {SourceWithin : ℕ → SourceRes →
      (∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
        (Sig (G₁ n))) → Prop}
    {TargetWithin : ℕ → TargetRes →
      (∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
        (ℕ × Sig (G₁ n))) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (heuf : Game.SuccWithin (psEufCmaGame P g₁) SourceWithin ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ n req A, TargetWithin n req A →
      SourceWithin n (mapRes n req)
        (letI : ∀ n, Inhabited (Sig (G₁ n)) := fun _ => ⟨⟨0, 0⟩⟩; psCounterToEufForger cap A))
    : Game.SuccWithin (psCounterEufCmaGame P g₁ cap) TargetWithin
        (fun n req => ε n (mapRes n req)) := by
  let _ : ∀ n, Inhabited (Sig (G₁ n)) := fun _ => ⟨⟨0, 0⟩⟩
  refine (Game.SuccWithin.of_reduction heuf (psCounterToEufForger cap) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ A _ => ?_).mono fun _ _ => by simp
  rw [one_mul, add_zero]
  refine Game.succProbability_mono ?_
  dsimp only [psCounterEufCmaGame, psEufCmaGame, psIndexedScheme,
    Signature.IndexedScheme.counterEufCmaExperiment, Signature.Scheme.eufCmaExperiment]
  simp only [eval_forgeExperiment_eq, psCounterToEufForger]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun keys _ => ?_
  rcases keys with ⟨pk, sk⟩
  dsimp only
  have hrun := ProbOracleComp.run_interpret_run_interpret
    (psCounterRelay (cap n))
    (fun m'' ext => ProbComp.eval (ProbOracleComp.logOracle
      (Signer.ofSign (psScheme (r := r n) (P n) (g₁ n)).sign sk) m'' ext))
    (A n pk) 0 []
  have hmap := ProbOracleComp.run_interpret_map_state
    (fun m log => ProbComp.eval (ProbOracleComp.logOracle
      (Signer.counter (cap n) (fun sk _ => (psScheme (r := r n) (P n) (g₁ n)).sign sk) sk) m log))
    (fun m' state => ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun m'' ext => ProbComp.eval (ProbOracleComp.logOracle
          (Signer.ofSign (psScheme (r := r n) (P n) (g₁ n)).sign sk) m'' ext)))
      ((psCounterRelay (cap n) m').run state.1)).run state.2).map
        (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)))
    (fun log : List ((Fin (r n) → ZMod (q n)) × (ℕ × Sig (G₁ n))) =>
      (log.length, log.map fun p => (p.1, p.2.2)))
    (fun m log => psCounterRelay_step (cap n) _ sk m log) (A n pk) []
  have hrepr :
      ProbComp.eval (ProbOracleComp.runLogWith
        ((OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (psCounterRelay (cap n))) (A n pk)).run 0)
        (Signer.ofSign (psScheme (r := r n) (P n) (g₁ n)).sign sk)) =
      ((ProbComp.eval (ProbOracleComp.runLogWith (A n pk)
        (Signer.counter (cap n) (fun sk _ => (psScheme (r := r n) (P n) (g₁ n)).sign sk) sk))).map
          fun (a, log') =>
            (a, (log'.length, log'.map fun p : _ × (ℕ × _) => (p.1, p.2.2)))).map
            fun ⟨a, b, c⟩ => ((a, b), c) := by
    simp only [List.length_nil, List.map_nil] at hmap
    rw [ProbOracleComp.runLogWith, ProbOracleComp.runState, ProbOracleComp.eval_run_interpret,
      hrun, ← hmap]
    simp [ProbOracleComp.runLogWith, ProbOracleComp.runState, ProbOracleComp.eval_run_interpret,
      PMF.map_comp, Function.comp_def]
  rw [ProbOracleComp.runLogWith_map, ProbComp.eval_map, hrepr, PMF.map_comp, PMF.map_comp,
    PMF.map_comp, ProbOracleComp.runLogWith, ProbOracleComp.runState,
    ProbOracleComp.eval_run_interpret]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨⟨m, u, σ⟩, log⟩ _ => ?_
  dsimp only [Function.comp_def, Prod.map_apply]
  by_cases hwin : (decide (u < cap n) && (psScheme (P n) (g₁ n)).verify pk m σ &&
      freshMessage m (u, σ) log) = true
  · have hwin' := hwin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin'
    rcases hwin' with ⟨⟨_, hv⟩, hfresh⟩
    have hfr : freshMessage m σ (id (List.map (fun p => (p.1, p.2.2)) log)) = true := by
      simp only [freshMessage, id_eq, List.map_map, Function.comp_def, decide_eq_true_eq]
        at hfresh ⊢
      exact hfresh
    rw [hwin, hv, hfr, Bool.true_and]
  · simp [Bool.eq_false_iff.mpr hwin, PMF.pure_apply]

/-- Counter EUF-CMA specialized to `WithinFamilyQueries`. -/
theorem succWithin_psCounterEufCma_of_psEufCma_withinQueries {q r : ℕ → ℕ}
    [∀ n, Fact (q n).Prime] {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    {P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)} {g₁ : ∀ n, G₁ n} (cap : ℕ → ℕ)
    {ε : ℕ → ℕ → ℝ≥0}
    (heuf : Game.SuccWithin (psEufCmaGame P g₁)
      (WithinFamilyQueries (fun n => PublicKey (G₂ n) (r n)) (fun n => Fin (r n) → ZMod (q n))
        (fun n => Sig (G₁ n))) ε) :
    Game.SuccWithin (psCounterEufCmaGame P g₁ cap)
      (WithinFamilyQueries (fun n => PublicKey (G₂ n) (r n)) (fun n => Fin (r n) → ZMod (q n))
        (fun n => ℕ × Sig (G₁ n))) ε := by
  let _ : ∀ n, Inhabited (Sig (G₁ n)) := fun _ => ⟨⟨0, 0⟩⟩
  exact succWithin_psCounterEufCma_of_within heuf (fun _ b => b) fun n _ A hq pk =>
    isQueryBounded_psCounterToEufForger (PK := fun n => PublicKey (G₂ n) (r n))
      (M := fun n => Fin (r n) → ZMod (q n)) (Sig := fun n => Sig (G₁ n)) (cap := cap)
      (A := A) (n := n) pk (hq pk)

/-- When `q n = 2` and the pairing is nondegenerate at `g₂` with `g₁` generating `G₁`, SUF-CMA and
EUF-CMA coincide exactly (`(ZMod 2)ˣ = {1}`). -/
theorem psSufCmaGame_eq_psEufCmaGame_of_q_eq_two {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    {P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)} {g₁ : ∀ n, G₁ n}
    (hq2 : ∀ n, q n = 2)
    (hnd : ∀ n (a : G₁ n), (P n).pair a (P n).g₂ = 0 → a = 0)
    (hgen : ∀ n (a : G₁ n), ∃ u : ZMod (q n), a = u • g₁ n)
    (hg₁ : ∀ n, g₁ n ≠ 0)
    (A : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
      (Sig (G₁ n))) (n : ℕ) :
    psSufCmaGame P g₁ A n = psEufCmaGame P g₁ A n := by
  let _ : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  dsimp only [psSufCmaGame, psEufCmaGame]
  refine Signature.Scheme.sufCmaExperiment_eq_eufCmaExperiment
    (psScheme_correct (P n) (hg₁ n)) (fun keys hkeys m σ σ' hσ hσ' => ?_) (A n)
  simp only [psScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  rcases hkeys with ⟨x, -, y, -, rfl⟩
  simp only [psScheme, decide_eq_true_eq] at hσ hσ'
  obtain ⟨u, rfl⟩ := ((P n).verify_iff_exists_sign (hnd n) (hg₁ n) (hgen n) ⟨x, y⟩ m σ).mp hσ
  obtain ⟨u', rfl⟩ := ((P n).verify_iff_exists_sign (hnd n) (hg₁ n) (hgen n) ⟨x, y⟩ m σ').mp hσ'
  have hu2 : ∀ w : (ZMod (q n))ˣ, w = 1 := fun w => by
    have : NeZero (q n) := ⟨Nat.Prime.ne_zero Fact.out⟩
    have hlt : (w : ZMod (q n)).val < 2 := (hq2 n) ▸ ZMod.val_lt (w : ZMod (q n))
    have hnz : (w : ZMod (q n)).val ≠ 0 := fun hz =>
      w.ne_zero (by simpa [hz] using (ZMod.natCast_zmod_val (w : ZMod (q n))).symm)
    have h1 : (w : ZMod (q n)).val = 1 := by omega
    exact Units.ext (by simpa [h1] using (ZMod.natCast_zmod_val (w : ZMod (q n))).symm)
  rw [hu2 u, hu2 u']

/-- Concrete-to-asymptotic recovery for `WithinFamilyQueries` EUF-CMA: if `psEufCmaGame` is
bounded by `ε n q` with `n ↦ ε n (Q n)` negligible for every polynomial `Q`, then every
polynomially query-bounded family succeeds with negligible probability. -/
theorem psEufCma_negligible_of_withinQueries {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    {P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)} {g₁ : ∀ n, G₁ n}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.SuccWithin (psEufCmaGame P g₁)
      (WithinFamilyQueries (fun n => PublicKey (G₂ n) (r n)) (fun n => Fin (r n) → ZMod (q n))
        (fun n => Sig (G₁ n))) ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible fun n => ε n (Q n)) :
    Game.Indistinguishable (psEufCmaGame P g₁) (fun _ _ => PMF.pure false)
      (fun A => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n,
        WithinFamilyQueries (fun n => PublicKey (G₂ n) (r n)) (fun n => Fin (r n) → ZMod (q n))
          (fun n => Sig (G₁ n)) n (Q n) A) :=
  Game.SuccWithin.indistinguishable_pure_false PolynomiallyBounded hsec
    (fun _ ⟨Q, hQ, hW⟩ => ⟨Q, hQ, hW⟩) hneg

/-- Concrete-to-asymptotic recovery for `WithinFamilyQueries` SUF-CMA. -/
theorem psSufCma_negligible_of_withinQueries {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    {P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)} {g₁ : ∀ n, G₁ n}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.SuccWithin (psSufCmaGame P g₁)
      (WithinFamilyQueries (fun n => PublicKey (G₂ n) (r n)) (fun n => Fin (r n) → ZMod (q n))
        (fun n => Sig (G₁ n))) ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible fun n => ε n (Q n)) :
    Game.Indistinguishable (psSufCmaGame P g₁) (fun _ _ => PMF.pure false)
      (fun A => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n,
        WithinFamilyQueries (fun n => PublicKey (G₂ n) (r n)) (fun n => Fin (r n) → ZMod (q n))
          (fun n => Sig (G₁ n)) n (Q n) A) :=
  Game.SuccWithin.indistinguishable_pure_false PolynomiallyBounded hsec
    (fun _ ⟨Q, hQ, hW⟩ => ⟨Q, hQ, hW⟩) hneg

end ConcreteForgeryGames

section UnlinkabilityAndHiding

/-- Re-randomization unlinkability game: draws a uniform nonzero scalar `t` and feeds `rerand t s`
to distinguisher `D n`. -/
noncomputable def psRerandUnlinkabilityGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    (s : ∀ n, Sig (G₁ n)) (D : ∀ n, Sig (G₁ n) → ProbComp Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))ˣ).bind fun t =>
    ProbComp.eval (D n (rerand (t : ZMod (q n)) (s n)))

/-- **Concrete `0`-error signature re-randomization unlinkability (`Game.IndistinguishableWithin`,
error `0`)** over arbitrary distinguisher resource predicate `Within`. -/
theorem psRerandUnlinkability_indistinguishableWithin {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    (hnd : ∀ n (a : G₁ n), (P n).pair a (P n).g₂ = 0 → a = 0)
    (hgen : ∀ n (a : G₁ n), ∃ u : ZMod (q n), a = u • g₁ n)
    (sk : ∀ n, SecretKey (q n) (r n)) (m : ∀ n, Fin (r n) → ZMod (q n))
    (s₀ s₁ : ∀ n, Sig (G₁ n))
    (hs₀ : ∀ n, (P n).Verify ((P n).publicKey (sk n)) (m n) (s₀ n))
    (hs₁ : ∀ n, (P n).Verify ((P n).publicKey (sk n)) (m n) (s₁ n))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, Sig (G₁ n) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (psRerandUnlinkabilityGame (q := q) s₀)
      (psRerandUnlinkabilityGame (q := q) s₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hbind (s : Sig (G₁ n)) :
      (PMF.uniformOfFintype (ZMod (q n))ˣ).bind
        (fun t => ProbComp.eval (D n (rerand (t : ZMod (q n)) s))) =
      ((PMF.uniformOfFintype (ZMod (q n))ˣ).map
        fun t : (ZMod (q n))ˣ => rerand (t : ZMod (q n)) s).bind
          (fun sig => ProbComp.eval (D n sig)) := by
    simp only [PMF.bind_map, Function.comp_def]
  have hdist : psRerandUnlinkabilityGame (q := q) s₀ D n =
      psRerandUnlinkabilityGame (q := q) s₁ D n := by
    dsimp only [psRerandUnlinkabilityGame]
    rw [hbind (s₀ n), hbind (s₁ n),
      (P n).map_rerand_eq_map_rerand (hnd n) (hgen n) (sk n) (m n) (hs₀ n) (hs₁ n)]
  rw [hdist, Game.advantage_self]

/-- Commitment hiding game: draws uniform `s : ZMod (q n)` and feeds `commit g₁ Y₁ s m` to
distinguisher `D n`. -/
noncomputable def psCommitHidingGame {q r : ℕ → ℕ} [∀ n, NeZero (q n)]
    {G₁ : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    (g₁ : ∀ n, G₁ n) (y : ∀ n, Fin (r n) → ZMod (q n)) (m : ∀ n, Fin (r n) → ZMod (q n))
    (D : ∀ n, G₁ n → ProbComp Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun s =>
    ProbComp.eval (D n (commit (g₁ n) (fun i => y n i • g₁ n) s (m n)))

/-- **Concrete `0`-error commitment hiding (`Game.IndistinguishableWithin`, error `0`)** over
arbitrary distinguisher resource predicate `Within` and modulus `q n ≠ 0`. -/
theorem psCommitHiding_indistinguishableWithin {q r : ℕ → ℕ} [∀ n, NeZero (q n)]
    {G₁ : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    (g₁ : ∀ n, G₁ n) (y m₀ m₁ : ∀ n, Fin (r n) → ZMod (q n))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, G₁ n → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (psCommitHidingGame g₁ y m₀) (psCommitHidingGame g₁ y m₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hbind (m : Fin (r n) → ZMod (q n)) :
      (PMF.uniformOfFintype (ZMod (q n))).bind
        (fun s => ProbComp.eval (D n (commit (g₁ n) (fun i => y n i • g₁ n) s m))) =
      ((PMF.uniformOfFintype (ZMod (q n))).map
        fun s => commit (g₁ n) (fun i => y n i • g₁ n) s m).bind
          (fun c => ProbComp.eval (D n c)) := by
    simp only [PMF.bind_map, Function.comp_def]
  have hdist : psCommitHidingGame g₁ y m₀ D n = psCommitHidingGame g₁ y m₁ D n := by
    dsimp only [psCommitHidingGame]
    rw [hbind (m₀ n), hbind (m₁ n), map_commit (g₁ n) (y n) (m₀ n), map_commit (g₁ n) (y n) (m₁ n)]
  rw [hdist, Game.advantage_self]

end UnlinkabilityAndHiding

section SharpnessAndMalleabilityAttacks

/-- `1`-query re-randomization forger: queries `m = 0` once and outputs `(0, rerand 2 σ)`. -/
def psRerandSufForger {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] :
    ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n)) (Sig (G₁ n)) :=
  fun n _ => do
    let σ ← ProbOracleComp.query (0 : Fin (r n) → ZMod (q n))
    return (0, rerand (2 : ZMod (q n)) σ)

/-- `psRerandSufForger` makes at most `1` signing query (`WithinFamilyQueries _ n 1`). -/
theorem withinFamilyQueries_psRerandSufForger {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] (n : ℕ) :
    WithinFamilyQueries (fun n => PublicKey (G₂ n) (r n)) (fun n => Fin (r n) → ZMod (q n))
      (fun n => Sig (G₁ n)) n 1 (psRerandSufForger (q := q) (r := r) (G₁ := G₁) (G₂ := G₂)) := by
  intro pk
  dsimp only [psRerandSufForger, WithinFamilyQueries, ProbOracleComp.IsQueryBounded]
  exact ((ProbOracleComp.IsQueryBounded.query _).bind fun σ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem runLogWith_psRerandSufForger {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, Inhabited (Sig (G₁ n))]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n) (n : ℕ)
    (pk : PublicKey (G₂ n) (r n)) (sk : SecretKey (q n) (r n)) :
    ProbComp.eval ((psRerandSufForger (q := q) (r := r)
        (G₁ := G₁) (G₂ := G₂) n pk).runLogWith
        (Signer.ofSign (psScheme (r := r n) (P n) (g₁ n)).sign sk)) =
      (PMF.uniformOfFintype (ZMod (q n))ˣ).map fun u : (ZMod (q n))ˣ =>
        let σ := sign sk 0 ((u : ZMod (q n)) • g₁ n)
        ((0, rerand (2 : ZMod (q n)) σ), [(0, σ)]) := by
  dsimp only [psRerandSufForger, ProbOracleComp.runLogWith, ProbOracleComp.runState,
    ProbOracleComp.query]
  simp only [interp_norm, ProbOracleComp.logOracle_run, Signer.ofSign_apply, psScheme, pmf_norm,
    ProbComp.eval_uniform, List.nil_append]
  rfl

/-- `psRerandSufForger` always loses `psEufCmaGame` (`= PMF.pure false`), because its queried
message `0` appears in the signing log. -/
theorem psEufCmaGame_psRerandSufForger_eq_pure_false {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n) (n : ℕ) :
    psEufCmaGame (r := r) P g₁ (psRerandSufForger (r := r)) n = PMF.pure false := by
  let _ : ∀ k, Inhabited (Sig (G₁ k)) := fun _ => ⟨⟨0, 0⟩⟩
  dsimp only [psEufCmaGame, Signature.Scheme.eufCmaExperiment]
  rw [eval_forgeExperiment_eq]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ _ => ?_
  have hrun := runLogWith_psRerandSufForger P g₁ n pk sk
  refine Probability.PMF.map_eq_pure_iff.mpr fun ⟨⟨m, σ⟩, log⟩ hlog => ?_
  rw [hrun, PMF.mem_support_map_iff] at hlog
  rcases hlog with ⟨u, -, hu⟩
  have hm : m = 0 := congrArg (Prod.fst ∘ Prod.fst) hu.symm
  have hlogEq : log = [(0, sign sk 0 ((u : ZMod (q n)) • g₁ n))] := congrArg Prod.snd hu.symm
  simp [freshMessage, hm, hlogEq]

/-- When `2 < q n` and `g₁ n ≠ 0`, `psRerandSufForger` wins `psSufCmaGame` with probability `1`
(`= PMF.pure true`), separating `psSufCmaGame` from `psEufCmaGame` in `1` query. -/
theorem psSufCmaGame_psRerandSufForger_eq_pure_true {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) {g₁ : ∀ n, G₁ n}
    {n : ℕ} (hq : 2 < q n) (hg₁ : g₁ n ≠ 0) :
    psSufCmaGame (r := r) P g₁ (psRerandSufForger (r := r)) n = PMF.pure true := by
  let _ : ∀ k, Inhabited (Sig (G₁ k)) := fun _ => ⟨⟨0, 0⟩⟩
  dsimp only [psSufCmaGame, Signature.Scheme.sufCmaExperiment]
  rw [eval_forgeExperiment_eq]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkey => ?_
  simp only [psScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
  rcases hkey with ⟨x, -, y, -, hpair⟩
  obtain ⟨rfl, rfl⟩ := hpair
  have hrun := runLogWith_psRerandSufForger P g₁ n ((P n).publicKey ⟨x, y⟩) ⟨x, y⟩
  refine Probability.PMF.map_eq_pure_iff.mpr fun ⟨⟨m, σ⟩, log⟩ hlog => ?_
  rw [hrun, PMF.mem_support_map_iff] at hlog
  rcases hlog with ⟨u, -, hu⟩
  rcases Prod.mk.inj hu with ⟨hpair, rfl⟩
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  have : NeZero (q n) := ⟨Nat.Prime.ne_zero (Fact.out)⟩
  have h2ne0 : (2 : ZMod (q n)) ≠ 0 := by
    intro h0
    have hdvd : q n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (q n)).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2ne1 : (2 : ZMod (q n)) ≠ 1 := by
    intro h1
    have hsub : (1 : ZMod (q n)) = 0 := by
      calc (1 : ZMod (q n)) = (2 : ZMod (q n)) - 1 := by norm_num
        _ = 1 - 1 := by rw [h1]
        _ = 0 := sub_self 1
    have hdvd : q n ∣ 1 :=
      (ZMod.natCast_eq_zero_iff 1 (q n)).mp ((Nat.cast_one (R := ZMod (q n))).trans hsub)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hu0 : ((u : ZMod (q n)) • g₁ n) ≠ 0 := smul_ne_zero u.ne_zero hg₁
  have hv : (psScheme (r := r n) (P n) (g₁ n)).verify ((P n).publicKey ⟨x, y⟩) 0
      (rerand (2 : ZMod (q n)) (sign ⟨x, y⟩ 0 ((u : ZMod (q n)) • g₁ n))) = true := by
    simp only [psScheme, decide_eq_true_eq]
    exact ((P n).verify_rerand_iff h2ne0 ((P n).publicKey ⟨x, y⟩) 0 _).mpr
      ((P n).verify_sign ⟨x, y⟩ 0 hu0)
  have hfresh : freshPair (0 : Fin (r n) → ZMod (q n))
      (rerand (2 : ZMod (q n)) (sign ⟨x, y⟩ 0 ((u : ZMod (q n)) • g₁ n)))
      [(0, sign ⟨x, y⟩ 0 ((u : ZMod (q n)) • g₁ n))] = true := by
    simp only [freshPair, decide_eq_true_eq, List.mem_singleton, Prod.mk.injEq, true_and]
    intro heq
    have h1 := congrArg Sig.σ₁ heq
    dsimp only [rerand, sign] at h1
    have hsub : ((2 : ZMod (q n)) - 1) • ((u : ZMod (q n)) • g₁ n) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h1
    rcases smul_eq_zero.mp hsub with hzero | hbase
    · exact h2ne1 (sub_eq_zero.mp hzero)
    · exact hu0 hbase
  dsimp only
  rw [hv, Bool.true_and]
  exact hfresh

/-- **Concrete `Game.SuccWithin` SUF-CMA refutation via `psRerandSufForger`**: over any resource
predicate `Within` admitting `psRerandSufForger` with `2 < q n`, `g₁ n ≠ 0`, and `ε n req < 1`,
`psSufCmaGame` is not `(Within, ε)`-secure (and in particular fails `WithinFamilyQueries _ 1`). -/
theorem not_psSufCma_succWithin_of_rerand {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
        (Sig (G₁ n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ n req, 2 < q n ∧ g₁ n ≠ 0 ∧ ε n req < 1 ∧ Within n req psRerandSufForger) :
    ¬ Game.SuccWithin (psSufCmaGame P g₁) Within ε := by
  intro hsec
  obtain ⟨n, req, hq, hg₁, hε, hw⟩ := hwitness
  have hprob := hsec n req psRerandSufForger hw
  rw [psSufCmaGame_psRerandSufForger_eq_pure_true (r := r) P hq hg₁] at hprob
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hprob
  exact (not_le_of_gt hε) hprob

/-- `0`-query forger exploiting a leaked secret key in `psLeakedKeyScheme`. -/
def psKnownSecretForger {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] (g₁ : ∀ n, G₁ n) :
    ∀ n, Signature.Forger (PublicKey (G₂ n) (r n) × SecretKey (q n) (r n))
      (Fin (r n) → ZMod (q n)) (Sig (G₁ n)) :=
  fun n pk => pure (0, sign pk.2 0 (g₁ n))

/-- `psKnownSecretForger` makes `0` signing queries. -/
theorem withinFamilyQueries_psKnownSecretForger {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] (g₁ : ∀ n, G₁ n) (n : ℕ) :
    WithinFamilyQueries (fun n => PublicKey (G₂ n) (r n) × SecretKey (q n) (r n))
      (fun n => Fin (r n) → ZMod (q n)) (fun n => Sig (G₁ n)) n 0 (psKnownSecretForger g₁) :=
  fun _ => OracleComp.IsCostBounded.pure _ _

/-- **Exact `= 1` known-secret-key EUF-CMA break**: `psKnownSecretForger` makes `0` queries and
forges with probability `1` against `psLeakedKeyEufCmaGame`, refuting `Game.SuccWithin _ Within ε`
whenever `ε < 1`. -/
theorem not_psLeakedKeyEufCma_succWithin {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ n, Signature.Forger (PublicKey (G₂ n) (r n) × SecretKey (q n) (r n))
        (Fin (r n) → ZMod (q n)) (Sig (G₁ n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ n req, g₁ n ≠ 0 ∧ ε n req < 1 ∧ Within n req (psKnownSecretForger g₁)) :
    ¬ Game.SuccWithin (psLeakedKeyEufCmaGame P g₁) Within ε := by
  intro hsec
  obtain ⟨n, req, hg₁, hε, hw⟩ := hwitness
  let _ : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  have hgame : psLeakedKeyEufCmaGame (r := r) P g₁ (psKnownSecretForger (r := r) g₁) n =
      PMF.pure true := by
    dsimp only [psLeakedKeyEufCmaGame, Signature.Scheme.eufCmaExperiment]
    rw [eval_forgeExperiment_eq]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkey => ?_
    simp only [psLeakedKeyScheme, psScheme, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
    rcases hkey with ⟨x, -, y, -, hpair⟩
    obtain ⟨rfl, rfl⟩ := hpair
    dsimp only [psKnownSecretForger]
    simp only [ProbOracleComp.runLogWith, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure]
    dsimp only [PMF.map]
    rw [PMF.pure_bind]
    have hv : (psLeakedKeyScheme (r := r n) (P n) (g₁ n)).verify
        ((P n).publicKey ⟨x, y⟩, ⟨x, y⟩) 0 (sign ⟨x, y⟩ 0 (g₁ n)) = true := by
      simp only [psLeakedKeyScheme, psScheme, decide_eq_true_eq]
      exact (P n).verify_sign ⟨x, y⟩ 0 hg₁
    simp [hv, freshMessage]
  have hprob := hsec n req (psKnownSecretForger g₁) hw
  rw [hgame] at hprob
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hprob
  exact (not_le_of_gt hε) hprob

/-- `0`-query universal forger outputting `(0, ⟨g₁ n, 0⟩)` against a degenerate zero pairing. -/
def psZeroPairForger {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] (g₁ : ∀ n, G₁ n) :
    ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n)) (Sig (G₁ n)) :=
  fun n _ => pure (0, ⟨g₁ n, 0⟩)

/-- **Exact `= 1` degenerate-pairing break**: when `(P n).pair = 0` and `g₁ n ≠ 0`,
`psZeroPairForger` makes `0` queries and wins `psEufCmaGame` with probability `1`. -/
theorem not_psEufCma_succWithin_of_zeroPair {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
        (Sig (G₁ n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ n req, (P n).pair = 0 ∧ g₁ n ≠ 0 ∧ ε n req < 1 ∧
      Within n req (psZeroPairForger g₁)) :
    ¬ Game.SuccWithin (psEufCmaGame P g₁) Within ε := by
  intro hsec
  obtain ⟨n, req, hpair, hg₁, hε, hw⟩ := hwitness
  let _ : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  have hgame : psEufCmaGame (r := r) P g₁ (psZeroPairForger (r := r) g₁) n = PMF.pure true := by
    dsimp only [psEufCmaGame, Signature.Scheme.eufCmaExperiment]
    rw [eval_forgeExperiment_eq]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ _ => ?_
    dsimp only [psZeroPairForger]
    simp only [ProbOracleComp.runLogWith, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure]
    dsimp only [PMF.map]
    rw [PMF.pure_bind]
    simp [psScheme, Params.Verify, hpair, hg₁, freshMessage]
  have hprob := hsec n req (psZeroPairForger g₁) hw
  rw [hgame] at hprob
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hprob
  exact (not_le_of_gt hε) hprob

end SharpnessAndMalleabilityAttacks

end Cslib.Crypto.PointchevalSandersSig
