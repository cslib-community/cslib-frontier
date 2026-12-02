/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Tactic.PolyTime

/-!
# Client checks for `UCPKE` saved-coin 1CCA reduction (`Replay`, `Adversary`, `Reduction`)

Exercises through public exports alone:

1. `WordPKEScheme.validPair`, `WordPKEScheme.LeakagePPT`, `WordPKEScheme.validPair_dummy`, and
   `WordPKEScheme.IsPPT` on a concrete deterministic scheme with non-trivial emptiness leakage
   (both an admissible dummy pair and a rejected mismatched pair).
2. `map_fst_run_interpret_splitFullOracle` on a concrete two-query deterministic oracle tree that
   logs a prefix reply, triggers at query two, and injects a challenge word.
3. End-to-end reduction composition on a concrete lowered distinguishing program:
   `isPPT_pkeCCA2Adversary`, `eval_runWith_hybridOracle_eq_hybridWordGame`,
   `succProbability_hybridWordGame_sub_eq` (recovering exact signed gap `1` at `split = 0`), and
   `eval_cca2GameOn_pkeCCA2Adversary` (recovering exact uniform-split law at `hops = 1`).
4. Decryption-path boundary check exercising both `coreDeliver0`'s table-miss oracle branch (under
   a tight `decBound`) and post-injection decryption of the challenge ciphertext via the table.
-/

namespace CslibFrontierTests.Crypto.UCPKEReduction

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

-- 1. Concrete `WordPKEScheme` with non-trivial leakage (`[]` vs `[false]`): `IsPPT`, `LeakagePPT`,
--    positive `validPair_dummy` witness, and negative `validPair = false` witness.
example (κ : ℕ) :
    let idPKE : WordPKEScheme :=
      { keyGen := fun _ => pure ([true], [true])
        encrypt := fun _ _ m => pure m
        decrypt := fun _ _ c => some c
        validMsg := fun _ _ => true
        dummy := fun _ m => if m.isEmpty then [] else [false] }
    idPKE.IsPPT ∧ idPKE.LeakagePPT ∧
      idPKE.validPair κ [true] [true, false] (idPKE.dummy κ [true, false]) = true ∧
      idPKE.validPair κ [true] [] [true] = false := by
  intro idPKE
  have hPPT : idPKE.IsPPT :=
    { keyGen := (ComputableInPolyTime.const ([true], [true])).isPPTOn
      encrypt := (by polytime : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.2) (encKeyedInput encBits) encBits).isPPTOn
      decrypt := by polytime }
  have hLeak : idPKE.LeakagePPT :=
    { validMsg := .const true
      dummy := by polytime
      dummy_valid := fun _ _ _ => rfl
      dummy_idem := fun _ m _ => by cases m <;> rfl }
  exact ⟨hPPT, hLeak, idPKE.validPair_dummy hLeak [true] rfl, rfl⟩

-- 2. Concrete two-query deterministic oracle tree for `map_fst_run_interpret_splitFullOracle`:
--    query 1 logs `[false]` while advancing state `0 ↦ 1`; query 2 triggers at state `1`, injects
--    `[true]`, and returns the concatenation `[false, true]`.
example :
    let step : Unit → ℕ → PMF (List Bool × ℕ) := fun _ s => PMF.pure ([false], s + 1)
    let trig : Unit → ℕ → Option Unit := fun _ s => if s = 1 then some () else none
    let inject : Unit → ℕ → Unit → List Bool → List Bool × ℕ := fun _ s _ ct => (ct, s + 1)
    let chal : Unit → PMF (List Bool) := fun _ => PMF.pure [true]
    let t : OracleComp (fun _ : Unit => List Bool) (List Bool) := do
      let r₁ ← OracleComp.query (spec := fun _ : Unit => List Bool) ()
      let r₂ ← OracleComp.query (spec := fun _ : Unit => List Bool) ()
      pure (r₁ ++ r₂)
    runSplit chal step (fun _ => step) trig trig inject t 0 = PMF.pure [false, true] := by
  intro step trig inject chal t
  have hrep := map_fst_run_interpret_splitFullOracle chal step (fun _ => step) trig trig inject
    (fun _ s => 2 ≤ s) (fun _ _ _ h => h)
    (fun _ s _ _ h => by dsimp only [trig] at h; split_ifs at h with hs; dsimp only [inject]; omega)
    (fun _ s hs _ => by dsimp only [trig]; split_ifs with h <;> [omega; rfl])
    (fun _ _ _ _ => rfl)
    (fun _ s hs _ _ s' hm => by
      dsimp only [step] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
      omega) t 0
  rw [← hrep]
  change ((splitFullOracle chal step trig inject () 0).bind fun p =>
    (splitFullOracle chal step trig inject () p.2).bind fun q =>
      PMF.pure (p.1 ++ q.1, q.2)).map Prod.fst = PMF.pure [false, true]
  simp only [splitFullOracle, trig, step, inject, chal, show ¬(0 = 1) by decide, ↓reduceIte,
    PMF.pure_bind, PMF.pure_map, List.cons_append, List.nil_append]

-- 3. End-to-end reduction check: extract a saved-coin `MultiTapePTM` for a concrete 6-query
--    lowered distinguishing program on `idPKE`, certify `pkeCCA2Adversary.IsPPT`, evaluate
--    `hybridWordGame` at `split = 0` (`true`) vs `split = 1` (`false`), recover signed 1CCA gap `1`
--    via `succProbability_hybridWordGame_sub_eq`, and confirm `eval_cca2GameOn_pkeCCA2Adversary`.
example (κ : ℕ) :
    let idPKE : WordPKEScheme :=
      { keyGen := fun _ => pure ([true], [true])
        encrypt := fun _ _ m => pure m
        decrypt := fun _ _ c => some c
        validMsg := fun _ _ => true
        dummy := fun _ m => if m.isEmpty then [] else [false] }
    let draw : ℕ → ProbComp (List Bool) := fun _ => pure []
    let decBound : ℕ → List Bool → ℕ := fun _ c => c.length + 1
    let hops : ℕ → ℕ := fun _ => 1
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
      (clk : ℕ → List Bool → ℕ),
      (pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops).IsPPT ∧
      hybridWordGame idPKE ∅ draw clk machine 0 κ = PMF.pure true ∧
      hybridWordGame idPKE ∅ draw clk machine 1 κ = PMF.pure false ∧
      (Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
        idPKE.encrypt idPKE.decrypt
        (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine 0) false κ).eval : ℝ) -
        Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
          idPKE.encrypt idPKE.decrypt
          (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine 0) true κ).eval = 1 ∧
      ∀ bit : Bool,
        (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen idPKE.encrypt idPKE.decrypt
          (pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops) bit κ).eval =
        (PMF.uniformOfFintype (Fin (dyadicSize (hops κ)))).bind fun i =>
          if i.val < hops κ then
            (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen idPKE.encrypt idPKE.decrypt
              (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine i.val) bit κ).eval
          else PMF.pure false := by
  intro idPKE draw decBound hops
  have hPPT : idPKE.IsPPT :=
    { keyGen := (ComputableInPolyTime.const ([true], [true])).isPPTOn
      encrypt := (by polytime : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.2) (encKeyedInput encBits) encBits).isPPTOn
      decrypt := by polytime }
  have hLeak : idPKE.LeakagePPT :=
    { validMsg := .const true
      dummy := by polytime
      dummy_valid := fun _ _ _ => rfl
      dummy_idem := fun _ m _ => by cases m <;> rfl }
  let qStep (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) :=
    ProbOracleComp.lowerWith pkeExecWire 12
      (ProbOracleComp.query (spec := execSpec 2 PKEInput PKEOutput _ _) q)
  let prog : ℕ × List Bool → WordOracleComp pkeExecWire.Channel Bool := fun _ => do
    let _ ← qStep (.inl (0, .keyGen))
    let _ ← qStep (.inr (.inr .deliver0))
    let _ ← qStep (.inl (0, .poll))
    let _ ← qStep (.inl (1, .encrypt [true] [true, false]))
    let _ ← qStep (.inr (.inr .deliver1))
    let ctOut ← qStep (.inl (1, .poll))
    pure (decide (ctOut = some (.ciphertext [true, false])))
  have hQStep (q) : IsOraclePPTOn (Operation := pkeExecWire.Channel)
      (encProd encUnary encBits) (pkeExecWire.reply q) (fun _ => qStep q) :=
    pkeExecWire.isOraclePPTOn_lowerWith_query (query := fun _ : ℕ × List Bool => q)
      (limit := fun _ => 12) (.const _) (.const _) (.const 12)
  have seq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
      {f : ℕ × List Bool → WordOracleComp pkeExecWire.Channel α}
      {g : ℕ × List Bool → WordOracleComp pkeExecWire.Channel β}
      (hf : IsOraclePPTOn (encProd encUnary encBits) eA f)
      (hg : IsOraclePPTOn (encProd encUnary encBits) eB g) :
      IsOraclePPTOn (encProd encUnary encBits) eB (fun p => f p >>= fun _ => g p) :=
    hf.bind_with (hg.preprocess (ComputableInPolyTime.fst (encProd encUnary encBits) eA))
  have hPoll := (hQStep (.inl (1, .poll))).map
    (ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.ciphertext [true, false]))))
  have hProg : IsOraclePPTOn (encProd encUnary encBits) encBool prog :=
    (seq (hQStep (.inl (0, .keyGen))) (seq (hQStep (.inr (.inr .deliver0)))
      (seq (hQStep (.inl (0, .poll))) (seq (hQStep (.inl (1, .encrypt [true] [true, false])))
        (seq (hQStep (.inr (.inr .deliver1))) hPoll))))).congr fun _ _ o s => by
      simp only [prog, map_eq_bind_pure_comp, Function.comp_def]
  obtain ⟨k, Control, hFin, machine, c, d, _, hsaved⟩ := hProg.exists_savedCoins
  have : Finite Control := hFin
  let clk (n : ℕ) (aux : List Bool) : ℕ := c * ((encProd encUnary encBits (n, aux)).length + 1) ^ d
  have hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encProd encUnary encBits) encUnary := by
    have := ComputableInPolyTime.encoding_length (encProd encUnary encBits); polytime
  have hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary := by polytime
  have hAdvPPT := isPPT_pkeCCA2Adversary hPPT hLeak ∅ machine
    (draw := draw) (clk := clk) (decBound := decBound) (hops := hops)
    (ComputableInPolyTime.const []).isPPTOn hclk hdecB (.const 1)
  have hstep {sp : ℕ} (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ)
      (s : HybridPKEState) {r} (s' : HybridPKEState)
      {cont : _ → WordOracleComp pkeExecWire.Channel Bool}
      (hq : hybridOracle idPKE sp κ ∅ q s = PMF.pure (r, s'))
      (hlen : (pkeExecWire.reply q r).length ≤ 12) :
      ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE sp κ ∅))
        (qStep q >>= cont) s =
      ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE sp κ ∅))
        (cont r) s' := by
    dsimp only [qStep]
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, pkeExecWire.encodeOracle_apply, pkeExecWire.decodeQuery_request,
      hq, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    simp only [Prod.map, id_eq, List.take_of_length_le hlen, pkeExecWire.decodeReply_reply]
  let s1 : HybridPKEState := { pending0 := some .keyGen }
  let s2 : HybridPKEState :=
    { keys := some ([true], [true]), ready0 := some (.publicKey [true]) }
  let s3 : HybridPKEState := { s2 with pending1 := some ([true], [true, false]) }
  let s4_0 : HybridPKEState :=
    { s2 with ready1 := some (.ciphertext [true, false])
              table := [([true, false], [true, false])], encCount := 1 }
  let s4_1 : HybridPKEState :=
    { s2 with ready1 := some (.ciphertext [false])
              table := [([false], [true, false])], encCount := 1 }
  have hhyb0 : hybridWordGame idPKE ∅ draw clk machine 0 κ = PMF.pure true := by
    rw [← eval_runWith_hybridOracle_eq_hybridWordGame idPKE ∅ draw clk machine prog
      (fun n aux => hsaved (n, aux)) 0 κ]
    simp only [draw, ProbComp.eval_pure, PMF.pure_bind]
    have hr : ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE 0 κ ∅))
        (prog (κ, [])) {} = PMF.pure (true, s4_0) := by
      dsimp only [prog]
      rw [hstep _ _ s1 rfl (by decide), hstep _ _ s2 rfl (by decide),
        hstep _ _ s2 rfl (by decide), hstep _ _ s3 rfl (by decide),
        hstep _ _ s4_0 rfl (by decide),
        hstep _ _ s4_0 (r := some (.ciphertext [true, false])) rfl (by decide)]
      exact ProbOracleComp.runWith_pure _ true s4_0
    rw [hr, PMF.pure_map]
  have hhyb1 : hybridWordGame idPKE ∅ draw clk machine 1 κ = PMF.pure false := by
    rw [← eval_runWith_hybridOracle_eq_hybridWordGame idPKE ∅ draw clk machine prog
      (fun n aux => hsaved (n, aux)) 1 κ]
    simp only [draw, ProbComp.eval_pure, PMF.pure_bind]
    have hr : ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE 1 κ ∅))
        (prog (κ, [])) {} = PMF.pure (false, s4_1) := by
      dsimp only [prog]
      rw [hstep _ _ s1 rfl (by decide), hstep _ _ s2 rfl (by decide),
        hstep _ _ s2 rfl (by decide), hstep _ _ s3 rfl (by decide),
        hstep _ _ s4_1 rfl (by decide),
        hstep _ _ s4_1 (r := some (.ciphertext [false])) rfl (by decide)]
      exact ProbOracleComp.runWith_pure _ false s4_1
    rw [hr, PMF.pure_map]
  have hgap := (succProbability_hybridWordGame_sub_eq hLeak ∅ draw clk decBound machine
    (fun _ _ _ ct => by simp [idPKE, decBound]) 0 κ).symm
  rw [hhyb0, hhyb1] at hgap
  simp only [Game.coe_succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false,
    ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero] at hgap
  exact ⟨k, Control, hFin, machine, clk, hAdvPPT, hhyb0, hhyb1, hgap,
    fun bit => eval_cca2GameOn_pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops bit κ⟩

-- 4. Decryption-path boundary check: after encrypting `[true, false]` (`ct = [true, false]` at
--    `split = 0` vs `ct = [false]` at `split = 1`), party `0` decrypts `[false]`: at `split = 0`
--    this misses the table and invokes `cca2Phase2Oracle` under tight `decBound` (`c.length + 1`),
--    while at `split = 1` it hits the table for `ct = [false]` without querying `cca2Phase2Oracle`.
example (κ : ℕ) :
    let idPKE : WordPKEScheme :=
      { keyGen := fun _ => pure ([true], [true])
        encrypt := fun _ _ m => pure m
        decrypt := fun _ _ c => some c
        validMsg := fun _ _ => true
        dummy := fun _ m => if m.isEmpty then [] else [false] }
    let draw : ℕ → ProbComp (List Bool) := fun _ => pure []
    let decBound : ℕ → List Bool → ℕ := fun _ c => c.length + 1
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
      (clk : ℕ → List Bool → ℕ),
      hybridWordGame idPKE ∅ draw clk machine 0 κ = PMF.pure true ∧
      hybridWordGame idPKE ∅ draw clk machine 1 κ = PMF.pure false ∧
      (Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
        idPKE.encrypt idPKE.decrypt
        (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine 0) false κ).eval : ℝ) -
        Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
          idPKE.encrypt idPKE.decrypt
          (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine 0) true κ).eval = 1 := by
  intro idPKE draw decBound
  have hLeak : idPKE.LeakagePPT :=
    { validMsg := .const true
      dummy := by polytime
      dummy_valid := fun _ _ _ => rfl
      dummy_idem := fun _ m _ => by cases m <;> rfl }
  let qStep (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) :=
    ProbOracleComp.lowerWith pkeExecWire 20
      (ProbOracleComp.query (spec := execSpec 2 PKEInput PKEOutput _ _) q)
  let prog : ℕ × List Bool → WordOracleComp pkeExecWire.Channel Bool := fun _ => do
    let _ ← qStep (.inl (0, .keyGen))
    let _ ← qStep (.inr (.inr .deliver0))
    let _ ← qStep (.inl (1, .encrypt [true] [true, false]))
    let _ ← qStep (.inr (.inr .deliver1))
    let _ ← qStep (.inl (0, .decrypt [false]))
    let _ ← qStep (.inr (.inr .deliver0))
    let ptOut ← qStep (.inl (0, .poll))
    pure (decide (ptOut = some (.plaintext (some [false]))))
  have hQStep (q) : IsOraclePPTOn (Operation := pkeExecWire.Channel)
      (encProd encUnary encBits) (pkeExecWire.reply q) (fun _ => qStep q) :=
    pkeExecWire.isOraclePPTOn_lowerWith_query (query := fun _ : ℕ × List Bool => q)
      (limit := fun _ => 20) (.const _) (.const _) (.const 20)
  have seq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
      {f : ℕ × List Bool → WordOracleComp pkeExecWire.Channel α}
      {g : ℕ × List Bool → WordOracleComp pkeExecWire.Channel β}
      (hf : IsOraclePPTOn (encProd encUnary encBits) eA f)
      (hg : IsOraclePPTOn (encProd encUnary encBits) eB g) :
      IsOraclePPTOn (encProd encUnary encBits) eB (fun p => f p >>= fun _ => g p) :=
    hf.bind_with (hg.preprocess (ComputableInPolyTime.fst (encProd encUnary encBits) eA))
  have hPoll := (hQStep (.inl (0, .poll))).map
    (ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.plaintext (some [false])))))
  have hProg : IsOraclePPTOn (encProd encUnary encBits) encBool prog :=
    (seq (hQStep (.inl (0, .keyGen))) (seq (hQStep (.inr (.inr .deliver0)))
      (seq (hQStep (.inl (1, .encrypt [true] [true, false])))
        (seq (hQStep (.inr (.inr .deliver1))) (seq (hQStep (.inl (0, .decrypt [false])))
          (seq (hQStep (.inr (.inr .deliver0))) hPoll)))))).congr fun _ _ o s => by
      simp only [prog, map_eq_bind_pure_comp, Function.comp_def]
  obtain ⟨k, Control, hFin, machine, c, d, _, hsaved⟩ := hProg.exists_savedCoins
  let clk (n : ℕ) (aux : List Bool) : ℕ := c * ((encProd encUnary encBits (n, aux)).length + 1) ^ d
  have hstep {sp : ℕ} (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ)
      (s : HybridPKEState) {r} (s' : HybridPKEState)
      {cont : _ → WordOracleComp pkeExecWire.Channel Bool}
      (hq : hybridOracle idPKE sp κ ∅ q s = PMF.pure (r, s'))
      (hlen : (pkeExecWire.reply q r).length ≤ 20) :
      ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE sp κ ∅))
        (qStep q >>= cont) s =
      ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE sp κ ∅))
        (cont r) s' := by
    dsimp only [qStep]
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, pkeExecWire.encodeOracle_apply, pkeExecWire.decodeQuery_request,
      hq, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    simp only [Prod.map, id_eq, List.take_of_length_le hlen, pkeExecWire.decodeReply_reply]
  let s1 : HybridPKEState := { pending0 := some .keyGen }
  let s2 : HybridPKEState :=
    { keys := some ([true], [true]), ready0 := some (.publicKey [true]) }
  let s3 : HybridPKEState := { s2 with pending1 := some ([true], [true, false]) }
  let s4_0 : HybridPKEState :=
    { s2 with ready1 := some (.ciphertext [true, false])
              table := [([true, false], [true, false])], encCount := 1 }
  let s5_0 : HybridPKEState := { s4_0 with pending0 := some (.decrypt [false]) }
  let s6_0 : HybridPKEState := { s4_0 with ready0 := some (.plaintext [false] (some [false])) }
  let s4_1 : HybridPKEState :=
    { s2 with ready1 := some (.ciphertext [false])
              table := [([false], [true, false])], encCount := 1 }
  let s5_1 : HybridPKEState := { s4_1 with pending0 := some (.decrypt [false]) }
  let s6_1 : HybridPKEState := { s4_1 with ready0 := some (.decryptTable [false]) }
  have hhyb0 : hybridWordGame idPKE ∅ draw clk machine 0 κ = PMF.pure true := by
    rw [← eval_runWith_hybridOracle_eq_hybridWordGame idPKE ∅ draw clk machine prog
      (fun n aux => hsaved (n, aux)) 0 κ]
    simp only [draw, ProbComp.eval_pure, PMF.pure_bind]
    have hr : ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE 0 κ ∅))
        (prog (κ, [])) {} = PMF.pure (true, s6_0) := by
      dsimp only [prog]
      rw [hstep _ _ s1 rfl (by decide), hstep _ _ s2 rfl (by decide),
        hstep _ _ s3 rfl (by decide), hstep _ _ s4_0 rfl (by decide),
        hstep _ _ s5_0 rfl (by decide), hstep _ _ s6_0 rfl (by decide),
        hstep _ _ s6_0 (r := some (.plaintext (some [false]))) rfl (by decide)]
      exact ProbOracleComp.runWith_pure _ true s6_0
    rw [hr, PMF.pure_map]
  have hhyb1 : hybridWordGame idPKE ∅ draw clk machine 1 κ = PMF.pure false := by
    rw [← eval_runWith_hybridOracle_eq_hybridWordGame idPKE ∅ draw clk machine prog
      (fun n aux => hsaved (n, aux)) 1 κ]
    simp only [draw, ProbComp.eval_pure, PMF.pure_bind]
    have hr : ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE 1 κ ∅))
        (prog (κ, [])) {} = PMF.pure (false, s6_1) := by
      dsimp only [prog]
      rw [hstep _ _ s1 rfl (by decide), hstep _ _ s2 rfl (by decide),
        hstep _ _ s3 rfl (by decide), hstep _ _ s4_1 rfl (by decide),
        hstep _ _ s5_1 rfl (by decide), hstep _ _ s6_1 rfl (by decide),
        hstep _ _ s6_1 (r := some (.plaintext (some [true, false]))) rfl (by decide)]
      exact ProbOracleComp.runWith_pure _ false s6_1
    rw [hr, PMF.pure_map]
  have hgap := (succProbability_hybridWordGame_sub_eq hLeak ∅ draw clk decBound machine
    (fun _ _ _ ct => by simp [idPKE, decBound]) 0 κ).symm
  rw [hhyb0, hhyb1] at hgap
  simp only [Game.coe_succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false,
    ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero] at hgap
  exact ⟨k, Control, hFin, machine, clk, hhyb0, hhyb1, hgap⟩

end CslibFrontierTests.Crypto.UCPKEReduction
