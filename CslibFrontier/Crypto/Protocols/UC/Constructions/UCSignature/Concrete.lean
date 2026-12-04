/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Converse
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerCertificate
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerComparison
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Bidirectional Concrete Security for UC Signatures (`sigProtocol` ↔ `EUFCMA`)

This module proves bidirectional concrete security theorems between `WordSignatureScheme.EUFCMA`
and UC realization of `fsig` by `sigProtocol S` (`#11047`, `#6043`, `#4088`), built additively on
`UCSignature.Realize`, `UCSignature.ForgerCertificate`, `UCSignature.ForgerComparison`, and
`UCSignature.Converse` with zero edits to existing UC files:

* **Concrete EUF-CMA predicate & asymptotic bridge:** `ForgerWithin auxLen` tracks halting
  steps `r.1` and signing queries `r.2` on all verification keys of length `≤ auxLen n`.
  `eufCma_of_forgerWithin` recovers `S.EUFCMA` whenever `ε` is negligible along polynomially
  bounded `(T, Q)`.
* **Forward direction (`EUF-CMA → UC`):**
  - `sig_advantage_le_of_forgerWithin`: from `Game.SuccWithin ... (ForgerWithin auxLen) ε`,
    any `(A, C, Z, draw)` with `(absorbAdversary C A Z).IsPPT`, `SigReplyFit`, and `draw.IsPPTOn`
    has UC distinguishing advantage `0` when signer `0 ∈ C` and at most `ε κ (T κ, Q κ)` for
    polynomially bounded `(T, Q)` when `0 ∉ C`.
  - `sig_advantage_le_of_querySuccWithin` and `sig_indistinguishableWithin_of_querySuccWithin`:
    pure `1:1` query-bounded concrete `Game.IndistinguishableWithin` transfer (`q ↦ q`) using
    `ucForger` (`isQueryBounded_ucForger`).
  - `sig_emulatesOn_of_forgerWithin`: asymptotic `Computational.EmulatesOn` corollary.
* **Converse direction (`UC → EUF-CMA`):**
  - `sigForgerEnv_isQueryBounded`: `sigForgerEnv forger` issues at most `3 * q + 6` UC queries
    whenever `forger` makes at most `q` signing queries.
  - `eufCma_succWithin_of_ucQueryWithin`: concrete query-bounded UC security at `C = ∅`
    transfers to concrete EUF-CMA security with `q ↦ 3 * q + 6`.
  - `eufCma_concrete_of_ucWithinTime` and `eufCma_of_ucWithinTime`: concrete `Game.WithinTime`
    UC security transfers to concrete and asymptotic `S.EUFCMA`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ForgerWithin`: concrete `(t, q)` admissibility predicate on
  `Forger` up to auxiliary key length `auxLen n`.
* `Cslib.Crypto.Protocols.UC.SigUCQueryWithin`: `q`-query UC tester admissibility predicate for
  query-bounded forward UC security.

## Main results

* `Cslib.Crypto.Protocols.UC.eufCma_of_forgerWithin`: concrete-to-asymptotic EUF-CMA bridge.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_ucForger`,
  `Cslib.Crypto.Protocols.UC.sig_advantage_le_of_forgerWithin`,
  `Cslib.Crypto.Protocols.UC.sig_advantage_le_of_querySuccWithin`,
  `Cslib.Crypto.Protocols.UC.sig_indistinguishableWithin_of_querySuccWithin`,
  `Cslib.Crypto.Protocols.UC.sig_emulatesOn_of_forgerWithin`: forward (`EUF-CMA → UC`)
  concrete and asymptotic theorems.
* `Cslib.Crypto.Protocols.UC.sigForgerEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.eufCma_succWithin_of_ucQueryWithin`,
  `Cslib.Crypto.Protocols.UC.eufCma_concrete_of_ucWithinTime`,
  `Cslib.Crypto.Protocols.UC.eufCma_of_ucWithinTime`: converse (`UC → EUF-CMA`) concrete and
  asymptotic theorems.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision, Sections 2.2 and 2.3, Theorem 2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 3.11 and 13.1 (Attack Game 13.1 and Definition 13.2).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete EUF-CMA predicate and asymptotic bridge -/

/-- Concrete `(t, q)` admissibility predicate for `Forger`: there exists a uniform oracle machine
halting within `r.1` steps on all keys of length at most `auxLen n`, and `forger n aux` issues at
most `r.2` signing queries on all keys of length at most `auxLen n`. -/
@[expose] def ForgerWithin (auxLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ) (forger : Forger) : Prop :=
  Game.WithinOracleTimeUpTo (encProd encBits encBits) auxLen n r.1 forger ∧
    ∀ aux, aux.length ≤ auxLen n → (forger n aux).IsQueryBounded r.2

private theorem forgerWithin_of_isOraclePPT {auxLen : ℕ → ℕ} (haux : PolynomiallyBounded auxLen)
    {forger : Forger} (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    ∃ T Q : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded Q ∧
      ∀ n, ForgerWithin auxLen n (T n, Q n) forger := by
  obtain ⟨T₀, Q₀, hT₀, hQ₀, hcomp, hqueries⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp hforger
  obtain ⟨ct, dt, hlet⟩ := hT₀.exists_le
  obtain ⟨cq, dq, hleq⟩ := hQ₀.exists_le
  let T : ℕ → ℕ := fun n => ct * (n + auxLen n + 1) ^ dt
  let Q : ℕ → ℕ := fun n => cq * (n + auxLen n + 1) ^ dq
  have hbase : PolynomiallyBounded (fun n => n + auxLen n + 1) :=
    (PolynomiallyBounded.id.add haux).add (.const 1)
  have hT : PolynomiallyBounded T := (PolynomiallyBounded.const ct).mul (hbase.pow dt)
  have hQ : PolynomiallyBounded Q := (PolynomiallyBounded.const cq).mul (hbase.pow dq)
  refine ⟨T, Q, hT, hQ, fun n => ⟨⟨T₀, fun m hm => ?_, hcomp⟩, fun aux hlen => ?_⟩⟩
  · exact (hlet (n, m)).trans
      (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt))
  · refine (hqueries n aux).mono ?_
    exact (hleq (n, aux.length)).trans
      (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))

/-- Concrete `(ForgerWithin auxLen, ε)` security implies asymptotic `S.EUFCMA` whenever `auxLen`
is polynomially bounded and `ε` is negligible along all polynomially bounded `(T, Q)`. -/
theorem eufCma_of_forgerWithin {S : WordSignatureScheme} {auxLen : ℕ → ℕ}
    (haux : PolynomiallyBounded auxLen) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hEUF : Game.SuccWithin (fun forger n => ProbComp.eval (S.eufCmaGame forger n))
      (ForgerWithin auxLen) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    S.EUFCMA := by
  refine WordSignatureScheme.EUFCMA.of_negligible fun forger hforger => ?_
  obtain ⟨T, Q, hT, hQ, hW⟩ := forgerWithin_of_isOraclePPT haux hforger
  exact negligible_of_le (hneg T Q hT hQ) fun n => hEUF n (T n, Q n) forger (hW n)

/-! ### Query-bound helpers for `ucForger` (`1:1`) and `sigForgerEnv` (`3 * q + 6`) -/

private theorem isCostBounded_mul_of_isQueryBounded {Query α : Type} {spec : Query → Type}
    {prog : ProbOracleComp spec α} {q : ℕ} (k : ℕ) (hq : prog.IsQueryBounded q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => k)) prog (k * q) := by
  induction hq with
  | pure a n => exact OracleComp.IsCostBounded.pure a (k * n)
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      simpa using (OracleComp.IsCostBounded.query (Sum.inl m)).bind fun a => ih a
    | inr r =>
      refine ((OracleComp.IsCostBounded.query (Sum.inr r)).bind fun a => ih a).mono ?_
      simp only [Sum.elim_inr, mul_add, mul_one, Nat.add_comm]
      exact le_rfl

private theorem isQueryBounded_machine_runFrom {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (hM : ∀ q s, ((M.handle q).run s).IsQueryBounded 1)
    {prog : ProbOracleComp E α} {q : ℕ} (hq : prog.IsQueryBounded q) (s : M.State) :
    (M.runFrom prog s).IsQueryBounded q := by
  rw [Machine.runFrom]
  exact ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (cost' := fun _ => 1)
    hM hq s

private theorem sigForgeMachine_isQueryBounded_one (S : WordSignatureScheme) (pk : List Bool)
    (q : SigResQ) (f : ForgeState) :
    (((sigForgeMachine S pk).handle q).run f).IsQueryBounded 1 := by
  cases q with
  | getKey | register | verify _ _ _ =>
    exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  | sign msg =>
    dsimp only [sigForgeMachine, StateT.run]
    split_ifs
    · refine ((ProbOracleComp.IsQueryBounded.query ((), msg)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_refl 1)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

private theorem sigHybrid_isQueryBounded_one (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
    (s : (sigHybrid.toMachine κ C).State) :
    (((routeCorrupt C (sigHybrid.toMachine κ C)).handle q).run s).IsQueryBounded 1 := by
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | netq⟩
  · rw [routeCorrupt_handle_inl]
    split_ifs
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    · exact ((ProbOracleComp.IsQueryBounded.query SigResQ.getKey).bind (m := 0) fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_refl 1)
  · erw [routeCorrupt_handle_inr_inl]
    split_ifs
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [HybridFunctionality.toMachine, sigHybrid, StateT.run]
      exact ((ProbOracleComp.IsQueryBounded.query SigResQ.getKey).bind (m := 0) fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_refl 1)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · erw [routeCorrupt_handle_inr_inr]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [HybridFunctionality.toMachine, sigHybrid, StateT.run] at s ⊢
    cases netq with
    | tickKeyGen =>
      dsimp only
      split_ifs
      · exact ((ProbOracleComp.IsQueryBounded.query SigResQ.register).bind (m := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_refl 1)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    | tickSign =>
      dsimp only
      cases s.pendingSign with
      | none => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      | some msg =>
        dsimp only
        exact ((ProbOracleComp.IsQueryBounded.query (SigResQ.sign msg)).bind (m := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_refl 1)
    | tickVerify =>
      dsimp only
      cases s.pendingVerify with
      | none => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      | some v =>
        dsimp only
        exact ((ProbOracleComp.IsQueryBounded.query (SigResQ.verify v.1 v.2.1 v.2.2)).bind (m := 0)
          fun _ => OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_refl 1)

/-- Exact `1:1` query preservation for `ucForger`: whenever `Z κ z` makes at most `q` UC queries for
every `z`, `ucForger S C Z draw κ pk` makes at most `q` signing queries. -/
theorem isQueryBounded_ucForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) (κ q : ℕ) (pk : List Bool)
    (hZ : ∀ z, (Z κ z).IsQueryBounded q) :
    (ucForger S C Z draw κ pk).IsQueryBounded q := by
  dsimp only [ucForger]
  refine ((ProbOracleComp.IsQueryBounded.sample (draw κ)).bind (m := q) fun z => ?_).mono
    (by omega)
  have hlink :
      ((routeCorrupt C (sigHybrid.toMachine κ C)).link (Z κ z)).IsQueryBounded q := by
    rw [Machine.link]
    refine ((ProbOracleComp.IsQueryBounded.sample
      ((routeCorrupt C (sigHybrid.toMachine κ C)).init)).bind (m := q) fun s0 => ?_).mono
        (by omega)
    simp only [OracleComp.isCostBounded_map_iff]
    exact isQueryBounded_machine_runFrom _ (sigHybrid_isQueryBounded_one κ C) (hZ z) s0
  refine ((isQueryBounded_machine_runFrom (sigForgeMachine S pk)
    (sigForgeMachine_isQueryBounded_one S pk) hlink {}).bind (m := 0) fun _ => ?_).mono (by omega)
  exact OracleComp.IsCostBounded.pure _ 0

/-! ### Forward direction (`EUF-CMA → UC`) -/

private theorem sig_advantage_of_signerCorrupt (S : WordSignatureScheme)
    {Q R : Type} (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 SigInput SigOutput Q R) (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec (sigProtocol S) A C Z) draw κ)
      (Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C Z) draw κ) = 0 := by
  have heq : Computational.sampled (exec (sigProtocol S) A C Z) draw κ =
      Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C Z) draw κ :=
    congrArg ((draw κ).eval.bind ·) (funext fun z =>
      eval_exec_sigProtocol_of_mem S A h0 Z κ z)
  rw [heq, Game.advantage_self]

/-- **Concrete `(t, q)` UC security for `sigProtocol S` (`EUF-CMA → UC`):** from concrete
`Game.SuccWithin ... (ForgerWithin auxLen) ε`, any `(A, C, Z, draw)` with `absorbAdversary`
strict PPT, `SigReplyFit`, and `draw.IsPPTOn` admits polynomially bounded `(T, Q)` such that the
UC distinguishing advantage is `0` when signer `0 ∈ C` and at most `ε κ (T κ, Q κ)` when
`0 ∉ C`. -/
theorem sig_advantage_le_of_forgerWithin {S : WordSignatureScheme} {auxLen : ℕ → ℕ}
    (haux : PolynomiallyBounded auxLen) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hEUF : Game.SuccWithin (fun forger n => ProbComp.eval (S.eufCmaGame forger n))
      (ForgerWithin auxLen) ε)
    {Q R : Type} (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SigInput SigOutput Q R)
    (hZ : (absorbAdversary C A Z).IsPPT sigPartyPort sigRealNetPort)
    (hfit : SigReplyFit S C (absorbAdversary C A Z))
    (draw : Computational.Sampler) (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ T QRed : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded QRed ∧ ∀ κ : ℕ,
      Game.advantage
          (Computational.sampled (exec (sigProtocol S) A C Z) draw κ)
          (Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C Z) draw κ) ≤
        if (0 : Fin 2) ∈ C then 0 else ε κ (T κ, QRed κ) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · refine ⟨fun _ => 0, fun _ => 0, .const 0, .const 0, fun κ => ?_⟩
    simp only [h0, ↓reduceIte, sig_advantage_of_signerCorrupt S A h0 Z draw κ, le_rfl]
  · obtain ⟨cap, hcap, fit⟩ := hfit
    have hredPPT : IsOraclePPT (encProd encBits encBits)
        (sigCutForger S C (absorbAdversary C A Z) draw cap cap) :=
      isOraclePPT_sigCutForger S C hZ hdraw hcap hcap
    obtain ⟨T, QRed, hT, hQ, hW⟩ := forgerWithin_of_isOraclePPT haux hredPPT
    refine ⟨T, QRed, hT, hQ, fun κ => ?_⟩
    simp only [h0, ↓reduceIte]
    refine (advantage_sigProtocol_le_eufCma S A h0 Z draw κ).trans ?_
    rw [congrArg Game.succProbability
      (eval_eufCmaGame_sigCutForger S C (absorbAdversary C A Z) draw cap fit κ)]
    exact hEUF κ (T κ, QRed κ) _ (hW κ)

/-- **Concrete `1:1` query-bounded UC signature bound (`EUF-CMA → UC`):** from query-bounded
concrete EUF-CMA security, any `(A, C, Z, draw)` whose absorbed execution makes at most `q` UC
queries has UC distinguishing advantage `0` when `0 ∈ C` and at most `εQ κ q` when `0 ∉ C`. -/
theorem sig_advantage_le_of_querySuccWithin {S : WordSignatureScheme} {εQ : ℕ → ℕ → ℝ≥0}
    (hEUF : Game.SuccWithin (fun forger n => ProbComp.eval (S.eufCmaGame forger n))
      (fun n q forger => ∀ pk, (forger n pk).IsQueryBounded q) εQ)
    {Q R : Type} (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SigInput SigOutput Q R)
    (draw : Computational.Sampler) (κ q : ℕ)
    (hZ : (0 : Fin 2) ∉ C → ∀ z, (absorbAdversary C A Z κ z).IsQueryBounded q) :
    Game.advantage
        (Computational.sampled (exec (sigProtocol S) A C Z) draw κ)
        (Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C Z) draw κ) ≤
      if (0 : Fin 2) ∈ C then 0 else εQ κ q := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, sig_advantage_of_signerCorrupt S A h0 Z draw κ, le_rfl]
  · simp only [h0, ↓reduceIte]
    refine (advantage_sigProtocol_le_eufCma S A h0 Z draw κ).trans ?_
    exact hEUF κ q (ucForger S C (absorbAdversary C A Z) draw) fun pk =>
      isQueryBounded_ucForger S C (absorbAdversary C A Z) draw κ q pk (hZ h0)

/-- Query-budget admissibility predicate on `(Z, draw)` testers for UC signatures. -/
@[expose] def SigUCQueryWithin {Q R : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R) (C : Finset (Fin 2))
    (κ q : ℕ) (tester : Environment 2 SigInput SigOutput Q R × Computational.Sampler) : Prop :=
  (0 : Fin 2) ∉ C → ∀ z, (absorbAdversary C A tester.1 κ z).IsQueryBounded q

/-- **`Game.IndistinguishableWithin` transfer for UC Signatures (`1:1` query map `q ↦ q`):**
packages `sig_advantage_le_of_querySuccWithin` directly as `Game.IndistinguishableWithin`. -/
theorem sig_indistinguishableWithin_of_querySuccWithin {S : WordSignatureScheme}
    {εQ : ℕ → ℕ → ℝ≥0}
    (hEUF : Game.SuccWithin (fun forger n => ProbComp.eval (S.eufCmaGame forger n))
      (fun n q forger => ∀ pk, (forger n pk).IsQueryBounded q) εQ)
    {Q R : Type} (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun tester κ => Computational.sampled (exec (sigProtocol S) A C tester.1) tester.2 κ)
      (fun tester κ =>
        Computational.sampled (exec fsig.toProtocol (compSim (sigSim S) A) C tester.1)
          tester.2 κ)
      (SigUCQueryWithin A C) (fun κ q => if (0 : Fin 2) ∈ C then 0 else εQ κ q) :=
  fun κ q tester hq => sig_advantage_le_of_querySuccWithin hEUF A C tester.1 tester.2 κ q hq

/-- Asymptotic `Computational.EmulatesOn` for `sigProtocol S` realizing `fsig` derived directly
from concrete `ForgerWithin` EUF-CMA security. -/
theorem sig_emulatesOn_of_forgerWithin (S : WordSignatureScheme) {auxLen : ℕ → ℕ}
    (haux : PolynomiallyBounded auxLen) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hEUF : Game.SuccWithin (fun forger n => ProbComp.eval (S.eufCmaGame forger n))
      (ForgerWithin auxLen) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n)))
    {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn sigPartyPort ctl (sigSource S ctl) (sigTarget Q R)
      (sigProtocol S) fsig.toProtocol :=
  sig_emulatesOn S (eufCma_of_forgerWithin haux hEUF hneg) ctl

/-! ### Converse direction (`UC → EUF-CMA`) -/

private theorem sigForgerSignHandler_isQueryBounded_three (req : Unit × List Bool)
    (log : List (List Bool)) :
    (sigForgerSignHandler req log).IsQueryBounded 3 := by
  dsimp only [sigForgerSignHandler]
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun _ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ => ?_
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- Exact `3 * q + 6` query bound for `sigForgerEnv forger`: key generation uses `3` UC
queries, each signing query translates via `sigForgerSignHandler` into `3` UC queries, and final
verification uses `3` UC queries. -/
theorem sigForgerEnv_isQueryBounded (forger : Forger) (κ q : ℕ)
    (hf : ∀ pk, (forger κ pk).IsQueryBounded q) (z : List Bool) :
    (sigForgerEnv forger κ z).IsQueryBounded (3 * q + 6) := by
  dsimp only [sigForgerEnv]
  refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 3 * q + 5) fun _ =>
    ((ProbOracleComp.IsQueryBounded.query _).bind (m := 3 * q + 4) fun _ =>
      ((ProbOracleComp.IsQueryBounded.query _).bind (m := 3 * q + 3) fun keyReply => ?_).mono
        (by omega)).mono (by omega)).mono (by omega)
  cases keyReply with
  | none => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | some kout =>
    cases kout with
    | signature _ | verified _ =>
      exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | key pk =>
      have hloop : ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            sigForgerSignHandler) (forger κ pk)).run []).IsQueryBounded (3 * q) :=
        ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 3) (cost' := fun _ => 1)
          sigForgerSignHandler_isQueryBounded_three (isCostBounded_mul_of_isQueryBounded 3 (hf pk))
          []
      refine (hloop.bind (m := 3) fun out => ?_).mono (by omega)
      split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      · refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 2) fun _ =>
          ((ProbOracleComp.IsQueryBounded.query _).bind (m := 1) fun _ =>
            ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)).mono
            (by omega)

private theorem sigReal_repliesFit_pure {S : WordSignatureScheme} {κ b cap : ℕ} {State : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {sO : State} {q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ}
    {r : execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) q}
    {s0 s1 : (corruptRouter ∅ (sigProtocol S κ ∅)).State}
    {cont : execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) q →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit)) Bool}
    (hstep : Machine.closeEval (((corruptRouter ∅ (sigProtocol S κ ∅)).handle q).run s0) =
      PMF.pure (r, s1))
    (hlen : ((WordInterface.exec sigPartyPort sigRealNetPort).reply q r).length ≤ cap)
    (hnext : RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle (cont r) s1 sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (ProbOracleComp.query q >>= cont) s0 sO := by
  refine .query (fun x hx => ?_) (fun x hx => ?_)
  · rw [runWith_lowerWith_empty, hstep, PMF.pure_map] at hx
    obtain ⟨h1, _⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hx)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact hlen
  · rw [runWith_lowerWith_empty, hstep, PMF.pure_map] at hx
    obtain ⟨h1, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hx)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact hnext

private theorem sigReal_tickSign_closeEval (S : WordSignatureScheme) (κ : ℕ)
    (pk sk msg : List Bool) :
    Machine.closeEval (((corruptRouter ∅ (sigProtocol S κ ∅)).handle
      (.inr (.inr .tickSign))).run
      (({ pendingSign := some msg, sigOut := none }, (pk, sk), true) :
        SigSlots × (List Bool × List Bool) × Bool)) =
      (S.sign sk msg).eval.map fun sig =>
        (.inr (), (({ sigOut := some sig }, (pk, sk), true) :
          SigSlots × (List Bool × List Bool) × Bool)) := by
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  unfold sigProtocol HybridFunctionality.close HybridFunctionality.toMachine sigHybrid sigResource
    Machine.comp
  simp only [StateT.run, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    ↓reduceIte, map_pure, map_bind, pure_bind, bind_assoc]
  erw [Machine.closeEval_map, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun sig => ?_)).trans (PMF.bind_pure_comp _ _)
  erw [Machine.closeEval_pure, PMF.pure_map]
  rfl

local macro "sig_real_pure" : tactic => `(tactic| (
  simp only [sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
    sigResource, Machine.comp, corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _),
    corruptRouter_handle_inr_inr, StateT.run_map, StateT.run, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_pure, Machine.closeEval_map, Machine.closeEval_bind,
    Machine.closeEval_pure, ProbComp.eval_pure, SigSlots.onInput, SigSlots.onSigner,
    SigSlots.onVerifier, map_pure, map_bind, pure_bind, bind_assoc, PMF.map_bind, PMF.pure_map,
    PMF.pure_bind, PMF.bind_bind, Function.comp_def, Bool.false_eq_true, ↓reduceIte,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero] <;> rfl))

private theorem sigReal_repliesFit_sign_step {α : Type} (S : WordSignatureScheme)
    (κ b cap msgCap sigCap : ℕ) (pk sk : List Bool)
    {State : Type} (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State)
    (hsig : ∀ m, m.length ≤ msgCap → ∀ sig ∈ (S.sign sk m).eval.support, sig.length ≤ sigCap)
    (hcap : sigCap + 3 ≤ cap) (req : Unit × List Bool) (hq : req.2.length ≤ msgCap)
    (c : List Bool → WordOracleComp Unit α) (log : List (List Bool)) (so : Option (List Bool))
    (cont : α × List (List Bool) →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit)) Bool)
    (ih : ∀ a, RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        sigForgerSignHandler) (c a)).run (req.2 :: log)) >>= cont)
      (({ sigOut := some a }, (pk, sk), true) : SigSlots × (List Bool × List Bool) × Bool) sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        sigForgerSignHandler) (ProbOracleComp.query req >>= c)).run log) >>= cont)
      (({ sigOut := so }, (pk, sk), true) : SigSlots × (List Bool × List Bool) × Bool) sO := by
  simp only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.interpret_query,
    bind_assoc]
  refine sigReal_repliesFit_pure (q := .inl (0, .sign req.2)) (r := none)
    (s1 := (({ pendingSign := some req.2 }, (pk, sk), true) :
      SigSlots × (List Bool × List Bool) × Bool))
    (by sig_real_pure) (Nat.zero_le _) ?_
  refine .query (fun x hx => ?_) (fun x hx => ?_)
  · rw [runWith_lowerWith_empty] at hx
    erw [sigReal_tickSign_closeEval, PMF.map_comp] at hx
    obtain ⟨sig, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    change ([true] : List Bool).length ≤ cap
    simp only [List.length_cons, List.length_nil]; omega
  · rw [runWith_lowerWith_empty] at hx
    erw [sigReal_tickSign_closeEval, PMF.map_comp] at hx
    obtain ⟨sig, hsigM, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    refine sigReal_repliesFit_pure (q := .inl (0, .pollSign)) (r := some (.signature sig))
      (s1 := (({ sigOut := some sig }, (pk, sk), true) :
        SigSlots × (List Bool × List Bool) × Bool))
      (by sig_real_pure)
      (by have := hsig req.2 hq sig hsigM
          change (true :: true :: false :: sig).length ≤ cap
          simp only [List.length_cons]; omega)
      (ih sig)

private theorem sigReal_repliesFit_loop {α : Type} (S : WordSignatureScheme)
    (κ b cap msgCap sigCap : ℕ) (pk sk : List Bool)
    {State : Type} (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State)
    (hsig : ∀ m, m.length ≤ msgCap → ∀ sig ∈ (S.sign sk m).eval.support, sig.length ≤ sigCap)
    (hcap : sigCap + 3 ≤ cap) {prog : WordOracleComp Unit α}
    (hsat : prog.QueriesSatisfy fun req => req.2.length ≤ msgCap)
    (cont : α × List (List Bool) →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit)) Bool)
    (hcont : ∀ out so, RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle (cont out)
      (({ sigOut := so }, (pk, sk), true) : SigSlots × (List Bool × List Bool) × Bool) sO)
    (log : List (List Bool)) (so : Option (List Bool)) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        sigForgerSignHandler) prog).run log) >>= cont)
      (({ sigOut := so }, (pk, sk), true) : SigSlots × (List Bool × List Bool) × Bool) sO := by
  induction prog generalizing log so with
  | pure a => exact hcont (a, log) so
  | liftBind q c ih =>
    obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hsat
    rcases q with k | req
    · have hq' : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Unit × List Bool) c =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= c) := rfl
      rw [hq']
      simp only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.interpret_sample,
        ProbComp.unifFin, OracleComp.interpret_query, StateT.run_lift, bind_assoc, pure_bind]
      exact .coin fun a => ih a (hc a) log so
    · exact sigReal_repliesFit_sign_step S κ b cap msgCap sigCap pk sk oracle sO hsig hcap req
        hq c log so cont fun sig => ih sig (hc sig) (req.2 :: log) (some sig)

private theorem sigReal_repliesFit_verify (S : WordSignatureScheme) (κ b cap : ℕ)
    (pk sk msg sig : List Bool) (log : List (List Bool)) (so : Option (List Bool))
    {State : Type} (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State) (hcap : 4 ≤ cap) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (if log.contains msg then pure false else do
        let _ ← queryParty 1 (.verify pk msg sig)
        let _ ← queryAdv (.inr .tickVerify)
        let verReply ← queryParty 1 .pollVerify
        return match verReply with | some (.verified ok) => ok | _ => false)
      (({ sigOut := so }, (pk, sk), true) : SigSlots × (List Bool × List Bool) × Bool) sO := by
  cases log.contains msg
  · simp only [Bool.false_eq_true, ↓reduceIte, queryParty, queryAdv]
    refine sigReal_repliesFit_pure (q := .inl (1, .verify pk msg sig)) (r := none)
      (s1 := (({ sigOut := so, pendingVerify := some (pk, msg, sig) }, (pk, sk), true) :
        SigSlots × (List Bool × List Bool) × Bool))
      (by sig_real_pure) (Nat.zero_le _) ?_
    refine sigReal_repliesFit_pure (q := .inr (.inr .tickVerify)) (r := .inr ())
      (s1 := (({ sigOut := so, verifyOut := some (S.verify pk msg sig) }, (pk, sk), true) :
        SigSlots × (List Bool × List Bool) × Bool))
      (by sig_real_pure) (by change ([true] : List Bool).length ≤ cap; simp; omega) ?_
    exact sigReal_repliesFit_pure (q := .inl (1, .pollVerify))
      (r := some (.verified (S.verify pk msg sig)))
      (s1 := (({ sigOut := so, verifyOut := some (S.verify pk msg sig) }, (pk, sk), true) :
        SigSlots × (List Bool × List Bool) × Bool))
      (by sig_real_pure)
      (by change ([true, true, true, S.verify pk msg sig] : List Bool).length ≤ cap
          simp; omega) (.pure _ _ _)
  · exact .pure false _ _

private theorem sigForger_wordCap_bounds (S : WordSignatureScheme) {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    ∃ K M L : ℕ → ℕ, ComputableInPolyTime (fun e : EnvParam => K e.secParam + L e.secParam + 4)
        encEnvParam encUnary ∧
      ∀ (κ : ℕ) (pk sk : List Bool), (pk, sk) ∈ (S.keyGen κ).eval.support →
        pk.length ≤ K κ ∧ sk.length ≤ K κ ∧
          ((forger κ pk).QueriesSatisfy fun req => req.2.length ≤ M κ) ∧
          (∀ msg, msg.length ≤ M κ →
            ∀ sig ∈ (S.sign sk msg).eval.support, sig.length ≤ L κ) := by
  obtain ⟨ck, dk, hkeyLen⟩ := S.keyGen_ppt.length_le
  obtain ⟨cq, dq, hqBound⟩ := hforger.query_bounds
  obtain ⟨cs, ds, hsigLen⟩ := S.sign_ppt.length_le
  let K : ℕ → ℕ := fun κ => ck * (κ + 1) ^ dk
  let M : ℕ → ℕ := fun κ => cq * (κ + K κ + 2) ^ dq
  let L : ℕ → ℕ := fun κ => cs * (2 * K κ + M κ + 2) ^ ds
  refine ⟨K, M, L, by dsimp only [K, M, L]; fun_prop, fun κ pk sk hkeys => ?_⟩
  have hpksk := hkeyLen κ (pk, sk) hkeys
  simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at hpksk
  refine ⟨by dsimp only [K]; omega, by dsimp only [K]; omega,
    (hqBound κ pk).2.mono fun _ hlen =>
      hlen.trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by dsimp only [K]; omega) dq)),
    fun msg hmsg sig hsig => ?_⟩
  have hs := hsigLen (sk, msg) sig hsig
  simp only [length_encProd, encBits_apply] at hs
  exact hs.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by dsimp only [K]; omega) ds))

private theorem sigForgerEnv_tests_dummy (S : WordSignatureScheme) {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
      (dummyAdversary 2 _ _) ∅ (sigForgerEnv forger) := by
  refine ⟨isPPT_sigForgerEnv hforger, ?_, ?_⟩
  · apply Computational.ReplyCap.of_global
    simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
      (Machine.isReplyBounded_id (n := 2) (WordInterface.exec sigPartyPort sigRealNetPort))
  · rw [absorbAdversary_dummy]
    obtain ⟨K, M, L, hcapPoly, hbounds⟩ := sigForger_wordCap_bounds S hforger
    refine ⟨fun e => K e.secParam + L e.secParam + 4, hcapPoly, fun e State oracle sO s0 hs0 => ?_⟩
    change s0 ∈ ((corruptRouter ∅ (sigProtocol S e.secParam ∅)).init.eval :
      PMF (SigSlots × (List Bool × List Bool) × Bool)).support at hs0
    simp only [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, sigHybrid, sigResource, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind] at hs0
    obtain ⟨⟨pk, sk⟩, hkeys, hpure⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs0
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hpure
    obtain ⟨hpk, _, hsat, hsigCap⟩ := hbounds e.secParam pk sk hkeys
    unfold sigForgerEnv
    simp only [queryParty, queryAdv]
    refine sigReal_repliesFit_pure (q := .inl (0, .keyGen)) (r := none)
      (s1 := (({ keyGenPending := true }, (pk, sk), false) :
        SigSlots × (List Bool × List Bool) × Bool))
      (by sig_real_pure) (Nat.zero_le _) ?_
    refine sigReal_repliesFit_pure (q := .inr (.inr .tickKeyGen)) (r := .inr ())
      (s1 := (({}, (pk, sk), true) : SigSlots × (List Bool × List Bool) × Bool))
      (by sig_real_pure)
      (by change ([true] : List Bool).length ≤ K e.secParam + L e.secParam + 4
          simp only [List.length_cons, List.length_nil]; omega) ?_
    refine sigReal_repliesFit_pure (q := .inl (0, .pollKey)) (r := some (.key pk))
      (s1 := (({}, (pk, sk), true) : SigSlots × (List Bool × List Bool) × Bool))
      (by sig_real_pure)
      (by change (true :: false :: pk).length ≤ K e.secParam + L e.secParam + 4
          simp only [List.length_cons]; omega) ?_
    refine sigReal_repliesFit_loop S e.secParam e.replyBound (K e.secParam + L e.secParam + 4)
      (M e.secParam) (L e.secParam) pk sk oracle sO hsigCap (by omega) hsat _ ?_ [] none
    intro ⟨⟨msg, sig⟩, log⟩ so
    exact sigReal_repliesFit_verify S e.secParam e.replyBound (K e.secParam + L e.secParam + 4)
      pk sk msg sig log so oracle sO (by omega)

/-- **Concrete query-bounded converse (`UC → EUF-CMA`):** if `sigProtocol S` concretely
distinguishes within `εUC κ qUC` against `dummyAdversary` at `C = ∅` for every strict-PPT tester
in `sigSource S sigRealNetPort` making at most `qUC` UC queries, then any `IsOraclePPT` forger
making at most `q` signing queries succeeds with probability at most `εUC κ (3 * q + 6)`. -/
theorem eufCma_succWithin_of_ucQueryWithin (S : WordSignatureScheme) {εUC : ℕ → ℕ → ℝ≥0}
    (hUC : ∀ (κ qUC : ℕ)
      (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit))
      (draw : Computational.Sampler),
      (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
        (dummyAdversary 2 _ _) ∅ Z →
      IsPPTOn encUnary encBits draw →
      (∀ z, (Z κ z).IsQueryBounded qUC) →
      ∃ sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
        (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit),
        Game.advantage
          (Computational.sampled (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z) draw κ)
          (Computational.sampled (exec fsig.toProtocol sim ∅ Z) draw κ) ≤ εUC κ qUC) :
    Game.SuccWithin (fun forger n => ProbComp.eval (S.eufCmaGame forger n))
      (fun n q forger =>
        IsOraclePPT (encProd encBits encBits) forger ∧ ∀ pk, (forger n pk).IsQueryBounded q)
      (fun κ q => εUC κ (3 * q + 6)) := by
  intro κ q forger ⟨hforger, hf⟩
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  obtain ⟨sim, hadv⟩ := hUC κ (3 * q + 6) (sigForgerEnv forger) (fun _ => pure [])
    (sigForgerEnv_tests_dummy S hforger) hdraw (sigForgerEnv_isQueryBounded forger κ q hf)
  simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    eval_exec_sigProtocol_sigForgerEnv, eval_exec_fsig_sigForgerEnv,
    Game.advantage_pure_false] using hadv

/-- **Concrete `WithinTime` converse (`UC → EUF-CMA`):** if `sigProtocol S` concretely
distinguishes within `εUC κ t` whenever the real UC execution halts within `t` steps
(`Game.WithinTime`), then every `IsOraclePPT` forger admits a polynomially bounded `T` with
EUF-CMA success probability at most `εUC κ (T κ)`. -/
theorem eufCma_concrete_of_ucWithinTime (S : WordSignatureScheme) {εUC : ℕ → ℕ → ℝ≥0}
    (hUC : ∀ (κ t : ℕ)
      (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit))
      (draw : Computational.Sampler),
      (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
        (dummyAdversary 2 _ _) ∅ Z →
      IsPPTOn encUnary encBits draw →
      Game.WithinTime encBool κ t
        (fun κ z => exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z κ z) →
      ∃ sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
        (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit),
        Game.advantage
          (Computational.sampled (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z) draw κ)
          (Computational.sampled (exec fsig.toProtocol sim ∅ Z) draw κ) ≤ εUC κ t)
    (forger : Forger) (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ κ, Game.succProbability (ProbComp.eval (S.eufCmaGame forger κ)) ≤ εUC κ (T κ) := by
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  obtain ⟨T₀, hT₀, hcomp⟩ :=
    isPPT_iff_exists_polyBounded_computesInTime.mp (S.isPPT_eufCmaGame hforger)
  have hcomp' : ComputesInTime encBool T₀
      (fun κ z => exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ (sigForgerEnv forger) κ z) :=
    ComputesInTimeOn.congr hcomp fun x =>
      (eval_exec_sigProtocol_sigForgerEnv S forger x.1 x.2).symm
  obtain ⟨c, d, hle⟩ := hT₀.exists_le
  let T : ℕ → ℕ := fun n => c * (n + 1) ^ d
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  refine ⟨T, hT, fun κ => ?_⟩
  have hwt : Game.WithinTime encBool κ (T κ)
      (fun κ z => exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ (sigForgerEnv forger) κ z) :=
    Game.withinTime_iff.mpr ⟨T₀, by simpa [T] using hle (κ, 0), hcomp'⟩
  obtain ⟨sim, hadv⟩ := hUC κ (T κ) (sigForgerEnv forger) (fun _ => pure [])
    (sigForgerEnv_tests_dummy S hforger) hdraw hwt
  simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    eval_exec_sigProtocol_sigForgerEnv, eval_exec_fsig_sigForgerEnv,
    Game.advantage_pure_false] using hadv

/-- Asymptotic `S.EUFCMA` derived from concrete `WithinTime` UC security whenever `εUC` is
negligible along every polynomially bounded schedule. -/
theorem eufCma_of_ucWithinTime (S : WordSignatureScheme) {εUC : ℕ → ℕ → ℝ≥0}
    (hUC : ∀ (κ t : ℕ)
      (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit))
      (draw : Computational.Sampler),
      (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
        (dummyAdversary 2 _ _) ∅ Z →
      IsPPTOn encUnary encBits draw →
      Game.WithinTime encBool κ t (fun κ z => exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z κ z) →
      ∃ sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
        (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit),
        Game.advantage
          (Computational.sampled (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z) draw κ)
          (Computational.sampled (exec fsig.toProtocol sim ∅ Z) draw κ) ≤ εUC κ t)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => εUC n (T n))) :
    S.EUFCMA := by
  refine WordSignatureScheme.EUFCMA.of_negligible fun forger hforger => ?_
  obtain ⟨T, hT, hbound⟩ := eufCma_concrete_of_ucWithinTime S hUC forger hforger
  exact negligible_of_le (hneg T hT) hbound

end Cslib.Crypto.Protocols.UC
