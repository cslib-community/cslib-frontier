/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Concrete Query-Bounded Security for UC Symmetric Authenticated Encryption

Original library infrastructure (no cited theorem) proving `1:1` concrete query-budget transfers
for `aeProtocol E` realizing `faeFixedLen` in this library's static-corruption, single-session,
pull-based word-port UC model (`#11047`, `#6043`, `#4088`), built additively on `UCSymmetricAE` and
`UCSymmetricAE.Reduction`:

* `aeReductionHandler_isQueryBounded_one` and `isQueryBounded_ucToAEAdversary`: every UC activation
  handled by `aeReductionHandler` makes at most `1` primitive AE oracle query, so any absorbed UC
  environment making at most `q` queries lowers to `ucToAEAdversary` making at most `q` AE queries.
* `uc_ae_advantage_le_of_queryWithin` and `uc_ae_indistinguishableWithin_of_queryWithin`: concrete
  `1:1` (`q ↦ q`) query-bounded `Game.IndistinguishableWithin` transfer (`εQ κ q` for `C = ∅`, and
  unconditional `0` for `C.Nonempty`).

Because `Game.WithinQueries` counts external oracle queries only and leaves finite control and local
runtime unbounded (like `CslibFrontier/Crypto/Computational/MAC/Concrete.lean`), fixed-key
computational ciphers can be broken by unbounded-time key search under `Game.WithinQueries`; the
non-trivial regime for `Game.WithinQueries` is information-theoretic bounded-query AE (e.g.,
`0`-query bounds and query-preservation accounting ahead of `#5285`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AEUCQueryWithin`: `q`-query UC tester admissibility predicate for
  query-bounded concrete UC AE security.

## Main results

* `Cslib.Crypto.Protocols.UC.aeReductionHandler_isQueryBounded_one`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_ucToAEAdversary`: exact `1:1` query preservation from
  the absorbed UC environment to `ucToAEAdversary`.
* `Cslib.Crypto.Protocols.UC.uc_ae_advantage_le_of_queryWithin`,
  `Cslib.Crypto.Protocols.UC.uc_ae_indistinguishableWithin_of_queryWithin`: `1:1` query-bounded
  `Game.IndistinguishableWithin` UC security (`0` when `C.Nonempty`, `εQ κ q` when `C = ∅`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation context.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], §5.2.1,
  Definition 5.4 and Theorem 5.5 (Real/Ideal Authenticated Encryption).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11, and 9.4 (concrete reduction accounting).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Concrete AE `1:1` query preservation -/

private theorem isQueryBounded_lowerWith_ae {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) {program : ProbOracleComp E α} {q : ℕ} (hq : program.IsQueryBounded q) :
    (program.lowerWith I limit).IsQueryBounded q := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine hq.interpret fun x => ?_
  rcases x with m | r
  · rw [OracleComp.sumHandler_inl]
    exact (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)).mono (Nat.zero_le _)
  · rw [OracleComp.sumHandler_inr]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))

/-- Each UC activation processed by `aeReductionHandler` issues at most one external query to the
primitive AE oracle. -/
theorem aeReductionHandler_isQueryBounded_one (n ctB : ℕ)
    (req : aeExecWire.Channel × List Bool) (st : AERedState) :
    ((aeReductionHandler n ctB req).run st).IsQueryBounded 1 := by
  rcases req with ⟨c | c, w⟩
  · rcases c with ⟨⟩
    dsimp only [aeReductionHandler, StateT.run]
    split_ifs
    · split
      · split_ifs <;> exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    · split
      · split
        · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
        · split
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
          · exact ProbOracleComp.isCostBounded_query_map_bind
              (cost := fun _ : Bool × List Bool => 1) fun _ => OracleComp.IsCostBounded.pure _ 0
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · rcases c with ⟨⟩
    dsimp only [aeReductionHandler, StateT.run]
    cases aeRealNetPort.queryDecoder.decode w with
    | inl _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    | inr netq =>
      cases netq with
      | deliverSend =>
        cases st.pending0 with
        | none => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
        | some m =>
          dsimp only
          split_ifs
          · exact ProbOracleComp.isCostBounded_query_map_bind
              (cost := fun _ : Bool × List Bool => 1) fun _ => OracleComp.IsCostBounded.pure _ 0
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      | deliverRecv _ | getKey =>
        exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- Exact `1:1` query preservation: if `absorbAdversary ∅ A Z κ z` makes at most `q` UC queries
for every `z`, then `ucToAEAdversary ctBound A Z draw κ []` makes at most `q` primitive AE
queries. -/
theorem isQueryBounded_ucToAEAdversary {Q R : Type} (ctBound : ℕ → ℕ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler)
    (κ q : ℕ) (hZ : ∀ z, (absorbAdversary ∅ A Z κ z).IsQueryBounded q) :
    (ucToAEAdversary ctBound A Z draw κ []).IsQueryBounded q := by
  dsimp only [ucToAEAdversary]
  refine ProbOracleComp.isCostBounded_sample_bind fun z => ?_
  exact (ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (cost' := fun _ => 1)
    (aeReductionHandler_isQueryBounded_one κ (ctBound κ))
    (isQueryBounded_lowerWith_ae aeExecWire (aeReplyCap ctBound κ) (hZ z)) {}).bind_pure

/-! ### Query-bounded concrete UC realizations -/

/-- **Concrete `1:1` query-bounded UC AE bound:** from query-bounded real/ideal AE security
(`Game.WithinQueries`), any `(A, Z, draw)` whose absorbed execution `absorbAdversary ∅ A Z κ z`
makes at most `q` UC queries has UC distinguishing advantage at most `εQ κ q` when `C = ∅` and
`0` when `C.Nonempty`. -/
theorem uc_ae_advantage_le_of_queryWithin {Q R : Type} {E : SymmetricCipher}
    {εQ : ℕ → ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinQueries (α := Bool)) εQ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler)
    (C : Finset (Fin 2)) (κ q : ℕ)
    (hZ : C = ∅ → ∀ z, (absorbAdversary ∅ A Z κ z).IsQueryBounded q) :
    Game.advantage
        (Computational.sampled (exec (aeProtocol E) A C Z) draw κ)
        (Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C Z) draw κ) ≤
      if C = ∅ then εQ κ q else 0 := by
  by_cases hC : C.Nonempty
  · have heq : Computational.sampled (exec (aeProtocol E) A C Z) draw κ =
        Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C Z) draw κ :=
      congrArg ((draw κ).eval.bind ·) (funext fun z =>
        eval_exec_aeProtocol_of_nonempty E A hC Z κ z)
    simp only [Finset.ne_empty_iff_nonempty.mpr hC, ↓reduceIte, heq, Game.advantage_self, le_rfl]
  · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    subst hCe
    simp only [↓reduceIte]
    obtain ⟨ctBound, -, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
    rw [advantage_uc_ae_eq_realIdealAE E ctBound hct A Z draw κ]
    exact hAE κ q (ucToAEAdversary ctBound A Z draw)
      (isQueryBounded_ucToAEAdversary ctBound A Z draw κ q (hZ rfl))

/-- Query-budget admissibility predicate on `(Z, draw)` testers for `AEUC` security. -/
@[expose] def AEUCQueryWithin {Q R : Type}
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (C : Finset (Fin 2)) (κ q : ℕ)
    (tester : Environment 2 AEInput AEOutput Q R × Computational.Sampler) : Prop :=
  C = ∅ → ∀ z, (absorbAdversary ∅ A tester.1 κ z).IsQueryBounded q

/-- **`Game.IndistinguishableWithin` transfer for UC Symmetric AE (`1:1` query map `q ↦ q`):**
packages `uc_ae_advantage_le_of_queryWithin` as a concrete `Game.IndistinguishableWithin`
statement over `(Z, draw)` testers. -/
theorem uc_ae_indistinguishableWithin_of_queryWithin {Q R : Type} {E : SymmetricCipher}
    {εQ : ℕ → ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinQueries (α := Bool)) εQ)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R) (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun tester κ => Computational.sampled (exec (aeProtocol E) A C tester.1) tester.2 κ)
      (fun tester κ =>
        Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C tester.1)
          tester.2 κ)
      (AEUCQueryWithin A C) (fun κ q => if C = ∅ then εQ κ q else 0) :=
  fun κ q tester hq => uc_ae_advantage_le_of_queryWithin hAE A tester.1 tester.2 C κ q hq

end Cslib.Crypto.Protocols.UC
