/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Concrete `(t, q)` Security for UC Symmetric Authenticated Encryption

This module provides concrete security theorems for `aeProtocol E` realizing `faeFixedLen` in
this library's static-corruption, single-session, pull-based word-port UC model (`#11047`,
`#6043`, `#4088`), built additively on top of `UCSymmetricAE` and `UCSymmetricAE.Reduction`
with zero modifications to existing UC files:

* From concrete `(WithinTimeAndQueries, ε)` real/ideal AE security,
  `uc_ae_advantage_le_of_within` transfers any eligible `(A, Z, draw)` to polynomially bounded
  schedules `(T, Q)` with UC distinguishing advantage `0` when `C.Nonempty` and `ε κ (T κ, Q κ)`
  when `C = ∅`.
* From pure query-bounded real/ideal AE security (`Game.WithinQueries`),
  `uc_ae_indistinguishableWithin_of_queryWithin` gives a `Game.IndistinguishableWithin`
  reduction with exact `1:1` query overhead (`q ↦ q`), because `aeReductionHandler` issues at
  most one primitive AE oracle call per UC activation (`aeReductionHandler_isQueryBounded_one`).
* `realIdealAE_of_within` and `uc_ae_emulatesOn_of_within` recover asymptotic `RealIdealAE` and
  `Computational.EmulatesOn` via `Game.Indistinguishable.of_timeAndQueryBounded`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AEUCQueryWithin`: `q`-query UC tester admissibility predicate for
  query-bounded concrete UC AE security.

## Main results

* `Cslib.Crypto.Protocols.UC.realIdealAE_of_within`: concrete-to-asymptotic AE bridge.
* `Cslib.Crypto.Protocols.UC.aeReductionHandler_isQueryBounded_one`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_ucToAEAdversary`: exact `1:1` query preservation from
  the absorbed UC environment to `ucToAEAdversary`.
* `Cslib.Crypto.Protocols.UC.uc_ae_advantage_le_of_within`: concrete `(t, q)` UC distinguishing
  advantage bound across all static corruption sets.
* `Cslib.Crypto.Protocols.UC.uc_ae_advantage_le_of_queryWithin`,
  `Cslib.Crypto.Protocols.UC.uc_ae_indistinguishableWithin_of_queryWithin`: `1:1` query-bounded
  `Game.IndistinguishableWithin` UC security.
* `Cslib.Crypto.Protocols.UC.uc_ae_emulatesOn_of_within`: asymptotic `Computational.EmulatesOn`
  corollary from concrete `(WithinTimeAndQueries, ε)` AE security.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC emulation context.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], §5.2.1,
  Definition 5.4 and Theorem 5.5 (Real/Ideal Authenticated Encryption).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11, and 9.4 (concrete reduction accounting).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete AE security and `1:1` query preservation -/

/-- Concrete `(WithinTimeAndQueries, ε)` AE security implies asymptotic `RealIdealAE`
whenever `ε n (T n, Q n)` is negligible along every pair of polynomially bounded `(T, Q)`. -/
theorem realIdealAE_of_within {E : SymmetricCipher} {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    E.RealIdealAE :=
  Game.Indistinguishable.of_timeAndQueryBounded ε hAE hneg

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
          · refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.IsQueryBounded.query (true, _))).bind (m := 0) fun _ =>
                OracleComp.IsCostBounded.pure _ 0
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
          · refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
              (ProbOracleComp.IsQueryBounded.query (false, m))).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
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
  refine ((ProbOracleComp.IsQueryBounded.sample (draw κ)).bind (m := q) fun z => ?_).mono (by omega)
  refine ((ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (cost' := fun _ => 1)
    (aeReductionHandler_isQueryBounded_one κ (ctBound κ))
    (isQueryBounded_lowerWith_ae aeExecWire (aeReplyCap ctBound κ) (hZ z)) {}).bind (m := 0)
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-! ### Concrete `(t, q)` and query-bounded UC realizations -/

private theorem uc_ae_advantage_of_nonempty {Q R : Type} {E : SymmetricCipher}
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (Z : Environment 2 AEInput AEOutput Q R) (draw : Computational.Sampler)
    {C : Finset (Fin 2)} (hC : C.Nonempty) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec (aeProtocol E) A C Z) draw κ)
      (Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C Z) draw κ) =
      0 := by
  have heq : Computational.sampled (exec (aeProtocol E) A C Z) draw κ =
      Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C Z) draw κ :=
    congrArg ((draw κ).eval.bind ·) (funext fun z =>
      eval_exec_aeProtocol_of_nonempty E A hC Z κ z)
  rw [heq, Game.advantage_self]

private theorem polySchedule_withinTimeAndQueries {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool} {program : ℕ → List Bool → WordOracleComp Operation β}
    (hppt : IsOraclePPT output program) :
    ∃ T Q : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded Q ∧
      ∀ κ, Game.WithinTimeAndQueries output κ (T κ, Q κ) program := by
  obtain ⟨T₀, Q₀, hT₀, hQ₀, hcomp, hq⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp hppt
  obtain ⟨ct, dt, hlet⟩ := hT₀.exists_le
  obtain ⟨cq, dq, hleq⟩ := hQ₀.exists_le
  refine ⟨fun n => ct * (n + 1) ^ dt, fun n => cq * (n + 1) ^ dq,
    (PolynomiallyBounded.const ct).mul ((PolynomiallyBounded.id.add (.const 1)).pow dt),
    (PolynomiallyBounded.const cq).mul ((PolynomiallyBounded.id.add (.const 1)).pow dq),
    fun κ => ⟨⟨T₀, by simpa using hlet (κ, 0), hcomp⟩, (hq κ []).mono (by simpa using hleq (κ, 0))⟩⟩

/-- **Concrete `(t, q)` UC security for `aeProtocol`:** from concrete `(WithinTimeAndQueries, ε)`
real/ideal AE security, every strict-PPT `(A, Z)` satisfying `Computational.AdversaryCap` and every
strict-PPT sampler `draw` admit polynomially bounded `(T, Q)` such that the UC distinguishing
advantage against `faeFixedLen.toProtocol` with simulator `compSim (aeSim E) A` is at most
`ε κ (T κ, Q κ)` when `C = ∅` and `0` when `C.Nonempty`. -/
theorem uc_ae_advantage_le_of_within {Q R : Type} {E : SymmetricCipher}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinTimeAndQueries encBool) ε)
    (control : WordPort Q R)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : A.IsPPT aeRealNetPort control)
    (Z : Environment 2 AEInput AEOutput Q R) (hZ : Z.IsPPT aePartyPort control)
    (hCap : Computational.AdversaryCap aePartyPort aeRealNetPort control A ∅ Z)
    (draw : Computational.Sampler) (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ T QRed : ℕ → ℕ, PolynomiallyBounded T ∧ PolynomiallyBounded QRed ∧
      ∀ (C : Finset (Fin 2)) (κ : ℕ),
        Game.advantage
            (Computational.sampled (exec (aeProtocol E) A C Z) draw κ)
            (Computational.sampled (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C Z)
              draw κ) ≤
          if C = ∅ then ε κ (T κ, QRed κ) else 0 := by
  obtain ⟨ctBound, hctPoly, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨T, QRed, hT, hQ, hW⟩ := polySchedule_withinTimeAndQueries
    (isOraclePPT_ucToAEAdversary control ctBound hctPoly A hA Z hZ hCap draw hdraw)
  refine ⟨T, QRed, hT, hQ, fun C κ => ?_⟩
  by_cases hC : C.Nonempty
  · simp only [Finset.ne_empty_iff_nonempty.mpr hC, ↓reduceIte,
      uc_ae_advantage_of_nonempty A Z draw hC κ, le_rfl]
  · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    subst hCe
    simp only [↓reduceIte]
    rw [advantage_uc_ae_eq_realIdealAE E ctBound hct A Z draw κ]
    exact hAE κ (T κ, QRed κ) (ucToAEAdversary ctBound A Z draw) (hW κ)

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
  · simp only [Finset.ne_empty_iff_nonempty.mpr hC, ↓reduceIte,
      uc_ae_advantage_of_nonempty A Z draw hC κ, le_rfl]
  · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    subst hCe
    simp only [↓reduceIte]
    obtain ⟨ctBound, -, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
    rw [advantage_uc_ae_eq_realIdealAE E ctBound hct A Z draw κ]
    exact hAE κ q (ucToAEAdversary ctBound A Z draw)
      (isQueryBounded_ucToAEAdversary ctBound A Z draw κ q (hZ rfl))

/-- Query-budget admissibility predicate on `(Z, draw)` pairs for `AEUC` security. -/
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

/-- Asymptotic `Computational.EmulatesOn` for `aeProtocol E` realizing `faeFixedLen` derived
directly from concrete `(WithinTimeAndQueries, ε)` AE security. -/
theorem uc_ae_emulatesOn_of_within {Q R : Type} {E : SymmetricCipher}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n)))
    (control : WordPort Q R) :
    Computational.EmulatesOn aePartyPort control (aeSourceProfile control) (aeTargetProfile Q R)
      (aeProtocol E) faeFixedLen.toProtocol :=
  emulatesOn_aeProtocol E control (realIdealAE_of_within hAE hneg)

end Cslib.Crypto.Protocols.UC
