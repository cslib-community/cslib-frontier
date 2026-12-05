/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
public import CslibFrontier.Crypto.Game.Concrete
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyZeroSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete `(t, q, ε)` ROM forking security for Schnorr signatures

This module proves conditional concrete `(t, q, ε)` EUF-CMA security transfers in the
random-oracle model for `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNativeROMScheme` from
concrete discrete-logarithm bounds via `Cslib.Crypto.Game.SuccWithin`.

Given a forger realized by a multi-tape PTM `machine` running in at most `t` steps and making at
most `q` total signing-plus-hash queries on keys of length at most `pkLen n`, we construct a
query-capped explicit-coin forger `Cslib.Crypto.PrimeOrderGroupFamily.concreteCoinForger` and a
parameter-explicit concrete forking adversary
`Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteForkingAdversary` that draws `2 * q` simulated
transcripts, `q + 1` uniform challenges, and `t` private coins. Using `OutputPrefix` and
`almostConstTM`, its discrete-log running time is bounded by `C * (n + |d| + pkLen n + t + q + 1)^D`
with constants `(C, D)` depending only on `(machine, F, width)`. The resulting concrete forgery
probability bound is `√((q + 1) * ε_DL(Φ(n, t, q))) + (3 * q + 1) / 2 ^ n +
(2 * q^2 + q + 1) / 2 ^ m`.

Note on resource model: `Cslib.Crypto.PrimeOrderGroupFamily.WithinDiscreteLogTime` covers every
actual encoded discrete-log input `F.encode (description n) u`, contains no reduction witness, and
charges actual halting transitions `T n ... ≤ t` on a per-parameter `MultiTapePTM` without bounding
finite-control size `(k, |Control|)`. Similarly `WithinMachineTimeAndQueries` and
`WithinSchnorrTimeAndQueries` bound transitions and queries on all keys up to `pkLen n` (proved to
cover `keyGen.support` when `pkLen` bounds `F.encode`). Accordingly, these results are conditional
concrete transfers rather than asymptotic `ROMSignature.EUFCMA` recovery from per-parameter
`SuccWithin`; asymptotic `ROMSignature.EUFCMA` holds via uniform strict-PPT in
`CslibFrontier.Crypto.Computational.SchnorrSignature.Security`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.encDiscreteLogInput`: encoding for discrete-log inputs.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDiscreteLogTime`: concrete `(n, t)` runtime predicate
  for discrete-log adversaries against a deterministic group-description family.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinMachineTimeAndQueries`: concrete `(t, q)` runtime and
  query-budget predicate for a fixed native oracle machine `machine`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinSchnorrTimeAndQueries`: existential `(t, q)` predicate
  over all uniform halting native oracle machines.
* `Cslib.Crypto.PrimeOrderGroupFamily.concreteCoinForger`: query-capped explicit-coin forger.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteForkPass`: single query-capped forking pass.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteForkingAdversary`: concrete forking solver.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteError`: concrete `(q, n, m, ε_DL)` error term.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_schnorrNativeROM_eufCma_concrete_of_machine`:
  conditional concrete `Game.SuccWithin` ROM EUF-CMA transfer over `WithinMachineTimeAndQueries`.
* `PrimeOrderGroupFamily.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le_concrete`:
  conditional pointwise concrete `(t, q, ε)` EUF-CMA bound for `WithinSchnorrTimeAndQueries`.

## References

* [D. Pointcheval, J. Stern,
  *Security Arguments for Digital Signatures and Blind Signatures*][PointchevalStern2000]
* [M. Bellare, G. Neven,
  *Multi-Signatures in the Plain Public-Key Model and a General Forking Lemma*][BellareNeven2006]
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.SigmaProtocol
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

section ConcretePredicates

/-- Encoding for discrete-logarithm adversary inputs `(secParam, desc, encodedGroupElement)`. -/
abbrev encDiscreteLogInput (F : PrimeOrderGroupFamily) :
    (ℕ × F.Desc × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)

/-- Concrete `(n, t)` runtime predicate for discrete-logarithm adversaries: `adversary` is realized
by a uniform halting machine taking at most `t` steps on `(n, description n, F.encode _ u)` for
every group element `u`. -/
def WithinDiscreteLogTime (F : PrimeOrderGroupFamily) (description : ℕ → F.Desc)
    (n t : ℕ) (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) : Prop :=
  ∃ T : ℕ → F.Desc × List Bool → ℕ,
    (∀ u : F.Carrier (description n), T n (description n, F.encode (description n) u) ≤ t) ∧
    ComputesInTimeOn F.encDiscreteLogInput encBits
      (fun p => T p.1 p.2) (fun p => adversary p.1 p.2)

/-- Concrete `(t, q)` runtime and query-budget predicate for a fixed native oracle machine
`machine` on public keys of length at most `pkLen n`. -/
def WithinMachineTimeAndQueries {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (pkLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (adversary : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) : Prop :=
  ∃ T : ℕ → ℕ → ℕ,
    (∀ m ≤ pkLen n, T n m ≤ r.1) ∧
    (∀ a : ℕ × List Bool, ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary a.1 a.2) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle (T a.1 a.2.length) (encProd encUnary encBits a)) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom (T a.1 a.2.length)
            (machine.initialConfig (encProd encUnary encBits a))) s).support,
        final.1.tapes.state = none) ∧
    (∀ pk : List Bool, pk.length ≤ pkLen n → (adversary n pk).IsQueryBounded r.2)

/-- Existential concrete `(t, q)` runtime and query-budget predicate for native word forgers on
public keys of length at most `pkLen n`. -/
def WithinSchnorrTimeAndQueries (pkLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (adversary : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) : Prop :=
  Game.WithinOracleTimeUpTo (encProd encBits encBits) pkLen n r.1 adversary ∧
  ∀ pk : List Bool, pk.length ≤ pkLen n → (adversary n pk).IsQueryBounded r.2

end ConcretePredicates

section QueryCappedReplay

/-- Truncates every external oracle path of a raw-word computation to at most `q` queries,
answering queries beyond the budget with `[]`. -/
def capRawWord {α : Type} : ℕ → OracleComp RawWordSpec α → OracleComp RawWordSpec α
  | _, .pure a => .pure a
  | 0, .liftBind _ cont => capRawWord 0 (cont [])
  | n + 1, .liftBind q cont => .liftBind q fun ans => capRawWord n (cont ans)

private theorem isQueryBounded_capRawWord {α : Type} (q : ℕ) (p : OracleComp RawWordSpec α) :
    (capRawWord q p).IsQueryBounded q := by
  induction p generalizing q with
  | pure a => exact .pure a q
  | liftBind req cont ih =>
    cases q with
    | zero => exact ih [] 0
    | succ n => exact .liftBind req (fun ans => capRawWord n (cont ans)) n (fun ans => ih ans n)

private noncomputable def countOracle {State : Type}
    (oracle : Bool × List Bool → StateT State PMF (List Bool)) :
    Bool × List Bool → StateT (ℕ × State) PMF (List Bool) :=
  fun req (c, st) => (oracle req st).map fun (r, st') => (r, c + 1, st')

private theorem liftBind_eq_query_bind {ι : Type} {spec : OracleSpec ι} {α : Type}
    (q : ι) (cont : spec q → OracleComp spec α) :
    (PFunctor.FreeM.liftBind q cont : OracleComp spec α) = OracleComp.query q >>= cont := rfl

private theorem countOracle_mono {α State : Type}
    (oracle : Bool × List Bool → StateT State PMF (List Bool))
    {p : OracleComp RawWordSpec α} {k : ℕ} {s : State} {out : α} {c' : ℕ} {s' : State}
    (h : (out, (c', s')) ∈ ((OracleComp.interpret (countOracle oracle) p).run (k, s)).support) :
    k ≤ c' := by
  induction p generalizing k s with
  | pure a =>
    change (out, (c', s')) ∈
      ((OracleComp.interpret (countOracle oracle) (pure a)).run (k, s)).support at h
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    omega
  | liftBind req cont ih =>
    rw [liftBind_eq_query_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind] at h
    simp only [countOracle, StateT.run, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    rcases h with ⟨⟨r, c₁, st₁⟩, ⟨⟨r', st'⟩, _, heq⟩, hcont⟩
    cases heq
    exact Nat.le_trans (Nat.le_succ k) (ih r' hcont)

private theorem runWith_capRawWord_eq_of_queryCount {α State : Type}
    (oracle : Bool × List Bool → StateT State PMF (List Bool)) :
    ∀ {p : OracleComp RawWordSpec α} {q k : ℕ} {s : State},
      (∀ out c' s', (out, (c', s')) ∈
          ((OracleComp.interpret (countOracle oracle) p).run (k, s)).support → c' ≤ k + q) →
      (OracleComp.interpret oracle (capRawWord q p)).run s =
        (OracleComp.interpret oracle p).run s := by
  intro p
  induction p with
  | pure a => intro q k s _; rfl
  | liftBind req cont ih =>
    intro q k s hbound
    cases q with
    | zero =>
      exfalso
      obtain ⟨⟨r, s'⟩, hrs⟩ := (oracle req s).support_nonempty
      obtain ⟨⟨out, c', s''⟩, hcont⟩ :=
        ((OracleComp.interpret (countOracle oracle) (cont r)).run (k + 1, s')).support_nonempty
      have hmem : (out, (c', s'')) ∈
          ((OracleComp.interpret (countOracle oracle) (PFunctor.FreeM.liftBind req cont)).run
            (k, s)).support := by
        rw [liftBind_eq_query_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
          StateT.run_bind]
        simp only [countOracle, StateT.run, PMF.monad_bind_eq_bind,
          PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
        exact ⟨(r, k + 1, s'), ⟨(r, s'), hrs, rfl⟩, hcont⟩
      have := hbound out c' s'' hmem
      have := countOracle_mono oracle hcont
      omega
    | succ q' =>
      change (OracleComp.interpret oracle (OracleComp.query req >>= fun ans =>
          capRawWord q' (cont ans))).run s =
        (OracleComp.interpret oracle (OracleComp.query req >>= cont)).run s
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        PMF.monad_bind_eq_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hrs => ?_
      refine ih r (q := q') (k := k + 1) (s := s') fun out c' s'' hmem => ?_
      have hle : c' ≤ k + (q' + 1) := by
        refine hbound out c' s'' ?_
        rw [liftBind_eq_query_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
          StateT.run_bind]
        simp only [countOracle, StateT.run, PMF.monad_bind_eq_bind,
          PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
        exact ⟨(r, k + 1, s'), ⟨(r, s'), hrs, rfl⟩, hmem⟩
      omega

private theorem countOracle_le_of_isQueryBounded {α State : Type}
    (oracle : Bool × List Bool → StateT State PMF (List Bool)) :
    ∀ {p : WordOracleComp Bool α} {q k : ℕ} {s : State} {out : α} {c' : ℕ} {s' : State},
      p.IsQueryBounded q →
      (out, (c', s')) ∈ (ProbOracleComp.runWith (countOracle oracle) p (k, s)).support →
      c' ≤ k + q := by
  intro p q k s out c' s' hq hmem
  induction hq generalizing k s with
  | pure a n =>
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    omega
  | liftBind req cont n _ ih =>
    rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
      OracleComp.interpret_query, StateT.run_bind] at hmem
    cases req with
    | inl m =>
      simp only [StateT.lift, StateT.run, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
      rcases hmem with ⟨⟨r, c₁, st₁⟩, ⟨r', _, rfl, rfl, rfl⟩, h2⟩
      change (out, (c', s')) ∈ ((OracleComp.interpret (OracleComp.sumHandler
        (fun n => StateT.lift (ProbComp.unifOracle n)) (countOracle oracle))
        (cont r)).run (k, s)).support at h2
      rw [← ProbOracleComp.runWith_eq_run_interpret] at h2
      have hih := ih r h2
      simp only [Sum.elim_inl]
      omega
    | inr rw =>
      simp only [countOracle, StateT.run, PMF.monad_bind_eq_bind,
        PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨⟨r, c₁, st₁⟩, ⟨⟨r', st'⟩, _, heq⟩, h2⟩
      cases heq
      change (out, (c', s')) ∈ ((OracleComp.interpret (OracleComp.sumHandler
        (fun n => StateT.lift (ProbComp.unifOracle n)) (countOracle oracle))
        (cont r')).run (k + 1, st')).support at h2
      rw [← ProbOracleComp.runWith_eq_run_interpret] at h2
      have hih := ih r' h2
      simp only [Sum.elim_inr]
      omega

private theorem runWith_machine_runOracle_eq_bind_runCoins {k : ℕ} {Control State : Type}
    (machine : MultiTapePTM k Bool Control Bool)
    (oracle : Bool × List Bool → StateT State PMF (List Bool))
    (clock : ℕ) (input : List Bool) (s : State) :
    ProbOracleComp.runWith oracle (machine.runOracle clock input) s =
      (BitString.uniformList clock).bind fun coins =>
        (OracleComp.interpret oracle (machine.runCoins (fun op word =>
          OracleComp.query (spec := RawWordSpec) (op, word)) coins input)).run s := by
  have hcoin : ∀ st : State,
      (OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        oracle) (ProbOracleComp.sample (ProbComp.uniform Bool))).run st =
        PMF.map (fun bit => (bit, st)) (PMF.uniformOfFintype Bool) := fun st => by
    rw [← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_sample,
      ProbComp.eval_uniform]
  have hstep := run_interpret_runConfigFrom_eq_coins machine
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
    hcoin clock (machine.initialConfig input) s
  rw [ProbOracleComp.runWith_eq_run_interpret]
  simp only [MultiTapePTM.runOracle, MultiTapePTM.run, MultiTapePTM.runFrom, runCoins, runFromCoins,
    OracleComp.interpret_map, StateT.run_map]
  have hsub : ∀ (coins : List Bool) {inp : List Bool}
      (cfg : MultiTapeMachine.Config k Bool Control Bool inp) (st : State),
      (OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        oracle) (machine.runConfigFromCoins (fun op word => ProbOracleComp.query (op, word))
          coins cfg)).run st =
        (OracleComp.interpret oracle (machine.runConfigFromCoins (fun op word =>
          OracleComp.query (spec := RawWordSpec) (op, word)) coins cfg)).run st := by
    intro coins
    induction coins with
    | nil => intro inp cfg st; rfl
    | cons bit coins ih =>
      intro inp cfg st
      simp only [runConfigFromCoins_cons, OracleComp.interpret_bind, StateT.run_bind]
      cases hs : cfg.tapes.state with
      | none =>
        simp only [runConfigFrom, MultiTapeMachine.runConfigFrom, hs, OracleComp.interpret_pure,
          StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
        exact ih _ _
      | some state =>
        simp only [runConfigFrom, MultiTapeMachine.runConfigFrom, hs, map_pure, pure_bind]
        cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols bit with
        | step action symbol move =>
          simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, PMF.pure_bind]
          exact ih _ _
        | query op next =>
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
            ProbOracleComp.query, StateT.run_bind,
            OracleComp.interpret_pure, StateT.run_pure, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ans, st'⟩ _ => ?_
          exact ih _ _
  rw [hstep, PMF.monad_map_eq_map, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  rw [← PMF.monad_map_eq_map, hsub]

private theorem runWith_eq_bind_capRawWord {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool)
    {adv : WordOracleComp Bool (List Bool × List Bool)} {input : List Bool} {clock q : ℕ}
    (hq : adv.IsQueryBounded q)
    (hadv : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv) s =
        ProbOracleComp.runWith oracle (machine.runOracle clock input) s)
    {State : Type} (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv) s =
      (BitString.uniformList clock).bind fun coins =>
        (OracleComp.interpret oracle (capRawWord q
          (machine.runCoins (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
            coins input))).run s := by
  rw [hadv State oracle s, runWith_machine_runOracle_eq_bind_runCoins]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun coins hmem => ?_
  symm
  refine runWith_capRawWord_eq_of_queryCount oracle (k := 0) fun out c' s' hout => ?_
  have hcnt : (out, (c', s')) ∈ (ProbOracleComp.runWith (countOracle oracle)
      ((encProd encBits encBits) <$> adv) (0, s)).support := by
    rw [hadv (ℕ × State) (countOracle oracle) (0, s),
      runWith_machine_runOracle_eq_bind_runCoins, PMF.mem_support_bind_iff]
    exact ⟨coins, hmem, hout⟩
  have hq_map : ((encProd encBits encBits) <$> adv).IsQueryBounded q :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hq
  exact countOracle_le_of_isQueryBounded oracle hq_map hcnt

private theorem isCostBounded_interpret_wordQuery {Digest α : Type}
    (digestEncoding : Digest ↪ List Bool)
    (cost : List Bool ⊕ List Bool → ℕ)
    (hcost : ∀ op word,
      OracleComp.IsCostBounded cost (wordQuery digestEncoding op word) 1)
    {p : OracleComp RawWordSpec α} {q : ℕ} (hp : p.IsQueryBounded q) :
    OracleComp.IsCostBounded cost
      (OracleComp.interpret (fun req : Bool × List Bool => wordQuery digestEncoding req.1 req.2)
        p) q := by
  induction hp with
  | pure a n =>
    change OracleComp.IsCostBounded cost
      (OracleComp.interpret (fun req : Bool × List Bool => wordQuery digestEncoding req.1 req.2)
        (pure a)) n
    simpa only [OracleComp.interpret_pure] using OracleComp.IsCostBounded.pure a n
  | liftBind req cont n _ ih =>
    change OracleComp.IsCostBounded cost
      (OracleComp.interpret (fun r => wordQuery digestEncoding r.1 r.2)
        (OracleComp.query req >>= cont)) (n + 1)
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, Nat.add_comm]
    exact (hcost _ _).bind ih

/-- Query-capped explicit-coin forger backed by a fixed native oracle machine `machine`, drawing
`clock` private coin bits and forwarding at most `q` external oracle calls on keys of length at most
`pkLen`. -/
noncomputable def concreteCoinForger {Digest : Type} {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (digestEncoding : Digest ↪ List Bool)
    (pkLen clock q n : ℕ) : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest where
  Coins := List Bool
  coins := BitString.uniformList clock
  forge pk coins :=
    if pk.length ≤ pkLen then
      (Decoder.bits.pair Decoder.bits).decode <$>
        OracleComp.interpret (fun req => wordQuery digestEncoding req.1 req.2)
          (capRawWord q (machine.runCoins (fun op word =>
            OracleComp.query (spec := RawWordSpec) (op, word))
            coins (encProd encUnary encBits (n, pk))))
    else pure ([], [])

/-- Every concrete query-capped forger satisfies `(q, q)` call bounds unconditionally. -/
theorem callBounded_concreteCoinForger {Digest : Type} {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (digestEncoding : Digest ↪ List Bool)
    (pkLen clock q n : ℕ) :
    (concreteCoinForger machine digestEncoding pkLen clock q n).CallBounded q q := by
  intro pk coins
  dsimp only [concreteCoinForger]
  split_ifs
  · have hq := isQueryBounded_capRawWord q (machine.runCoins
      (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
      coins (encProd encUnary encBits (n, pk)))
    have hi : ∀ (op : Bool) (word : List Bool),
        OracleComp.IsCostBounded signingCost (wordQuery digestEncoding op word) 1 := by
      intro op word
      cases op
      · exact (@OracleComp.IsCostBounded.query _ _ signingCost (Sum.inl word)).mono (by
          simp [signingCost])
      · unfold wordQuery
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (@OracleComp.IsCostBounded.query _ _ signingCost (Sum.inr word))).mono (by
            simp [signingCost])
    have hj : ∀ (op : Bool) (word : List Bool),
        OracleComp.IsCostBounded hashCost (wordQuery digestEncoding op word) 1 := by
      intro op word
      cases op
      · exact (@OracleComp.IsCostBounded.query _ _ hashCost (Sum.inl word)).mono (by
          simp [hashCost])
      · unfold wordQuery
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (@OracleComp.IsCostBounded.query _ _ hashCost (Sum.inr word))).mono (by
            simp [hashCost])
    exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_interpret_wordQuery digestEncoding signingCost hi hq),
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_interpret_wordQuery digestEncoding hashCost hj hq)⟩
  · exact ⟨.pure _ q, .pure _ q⟩

/-- Exact equality between the native `wordEufCmaGame` of a query-bounded oracle machine and
the explicit-coin `eufCmaGame` of `concreteCoinForger` whenever every generated public key has
length at most `pkLen`. -/
theorem wordEufCmaGame_eq_concreteCoinForger {Digest SK : Type}
    [Fintype Digest] [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    {pkLen clock q n : ℕ}
    (hpk : ∀ keys ∈ scheme.keyGen.support, keys.1.length ≤ pkLen)
    {adv : List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hq : ∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q)
    (hadv : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pk))) s) :
    wordEufCmaGame digestEncoding scheme adv =
      eufCmaGame scheme (concreteCoinForger machine digestEncoding pkLen clock q n) := by
  rw [wordEufCmaGame, eufCmaGame_eq_worldGame, worldGame]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hklen := hpk keys hkeys
  rw [eval_worldRealize_eq_bind scheme keys.1 keys.2 (routeWordProgram digestEncoding (adv keys.1))
    (BitString.uniformList clock)
    (fun coins =>
      (concreteCoinForger machine digestEncoding pkLen clock q n).forge keys.1 coins)]
  · simp only [concreteCoinForger, Probability.PMF.monad_bind_eq_bind]
    refine congrArg _ (funext fun r => congrArg _ (congrArg _ (funext fun v =>
      funext fun x => funext fun pairs => ?_)))
    congr 1
    exact congrArg (!·) (Bool.eq_iff_iff.mpr (by simp))
  intro Store h s
  dsimp only [concreteCoinForger]
  have hdec : (fun p : List Bool × List Bool =>
      (Decoder.bits.pair Decoder.bits).decode (encProd encBits encBits p)) = id := by
    funext p; exact (Decoder.bits.pair Decoder.bits).decode_enc p
  have hrw : adv keys.1 = (Decoder.bits.pair Decoder.bits).decode <$>
      ((encProd encBits encBits) <$> adv keys.1) := by
    simp only [Functor.map_map, hdec, id_map]
  rw [run_interpret_routeWordProgram, hrw, ProbOracleComp.runWith_map]
  have hcap := runWith_eq_bind_capRawWord machine (hq keys.1 hklen) (hadv keys.1 hklen)
    (fun req => OracleComp.interpret h (wordQuery digestEncoding req.1 req.2)) s
  have hmap_cap : ProbOracleComp.runWith
      (fun req => OracleComp.interpret h (wordQuery digestEncoding req.1 req.2))
      ((encProd encBits encBits) <$> adv keys.1) s =
      (BitString.uniformList clock).bind fun coins =>
        (OracleComp.interpret h (OracleComp.interpret
          (fun req => wordQuery digestEncoding req.1 req.2)
          (capRawWord q (machine.runCoins (fun op word =>
            OracleComp.query (spec := RawWordSpec) (op, word))
            coins (encProd encUnary encBits (n, keys.1)))))).run s := by
    rw [hcap]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
    rw [OracleComp.interpret_interpret]
  rw [hmap_cap, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  simp only [hklen, ite_true]
  have hrun_dec : ∀ (p : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
      (List Bool)),
      PMF.map (Prod.map (Decoder.bits.pair Decoder.bits).decode id)
        ((OracleComp.interpret h p).run s) =
        ProbOracleComp.runWith h
          (liftOracleForger ((Decoder.bits.pair Decoder.bits).decode <$> p)) s := by
    intro p
    rw [ProbOracleComp.runWith_eq_run_interpret]
    unfold liftOracleForger
    rw [OracleComp.interpret_interpret]
    simp only [OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map]
    have hfn : (fun q => OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) h)
        (ProbOracleComp.query q)) = h := by
      funext q_spec
      simp [ProbOracleComp.query, OracleComp.interpret_query]
    rw [hfn]
    rfl
  exact hrun_dec _

end QueryCappedReplay

section ConcreteForkPass

/-- Input record for one query-capped Schnorr forking pass (`schnorrConcreteForkPass`). -/
structure SchnorrConcretePassInput where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Private coin and step clock `t`. -/
  clock : ℕ
  /-- Total signing-plus-hash query budget `q`. -/
  queryBound : ℕ
  /-- Public-key length guard `pkLen`. -/
  pkLen : ℕ
  /-- Target encoded public key word. -/
  publicKey : List Bool
  /-- Private coin tape prefix. -/
  tape : List Bool
  /-- Pre-sampled signing transcript and challenge answer banks. -/
  banks : SchnorrForkBanks

/-- Canonical bit-string encoding for `SchnorrConcretePassInput`. -/
enc_structure encSchnorrConcretePassInput : SchnorrConcretePassInput where
  secParam : encUnary, clock : encUnary, queryBound : encUnary, pkLen : encUnary,
  publicKey : encBits, tape : encBits, banks : encSchnorrForkBanks

/-- Query-capped transition step wrapping `schnorrForkStep`: forwards at most `q` external
queries and replies `[]` without touching the state once `state.used ≥ q`. -/
def schnorrConcreteForkStep (q : ℕ) (banks : SchnorrForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  if state.used < q then schnorrForkStep banks request state else ([], state)

private theorem computableInPolyTime_schnorrConcreteForkStep :
    ComputableInPolyTime
      (fun x : (ℕ × SchnorrForkBanks) × (Bool × List Bool) × SchnorrForkState =>
        schnorrConcreteForkStep x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encUnary encSchnorrForkBanks)
        (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) := by
  have hused : ComputableInPolyTime
      (fun x : (ℕ × SchnorrForkBanks) × (Bool × List Bool) × SchnorrForkState =>
        x.2.2.used)
      (encProd (encProd encUnary encSchnorrForkBanks)
        (encProd (encProd encBool encBits) encSchnorrForkState)) encUnary := by
    fun_prop
  have hq : ComputableInPolyTime
      (fun x : (ℕ × SchnorrForkBanks) × (Bool × List Bool) × SchnorrForkState => x.1.1)
      (encProd (encProd encUnary encSchnorrForkBanks)
        (encProd (encProd encBool encBits) encSchnorrForkState)) encUnary := by
    fun_prop
  have hcond : ComputableInPolyTime
      (fun x : (ℕ × SchnorrForkBanks) × (Bool × List Bool) × SchnorrForkState =>
        decide (x.2.2.used < x.1.1))
      (encProd (encProd encUnary encSchnorrForkBanks)
        (encProd (encProd encBool encBits) encSchnorrForkState)) encBool := by
    fun_prop
  have hstep : ComputableInPolyTime
      (fun x : (ℕ × SchnorrForkBanks) × (Bool × List Bool) × SchnorrForkState =>
        schnorrForkStep x.1.2 x.2.1 x.2.2)
      (encProd (encProd encUnary encSchnorrForkBanks)
        (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) :=
    computableInPolyTime_schnorrForkStep.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hfallback : ComputableInPolyTime
      (fun x : (ℕ × SchnorrForkBanks) × (Bool × List Bool) × SchnorrForkState =>
        (([] : List Bool), x.2.2))
      (encProd (encProd encUnary encSchnorrForkBanks)
        (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) := by
    fun_prop
  simpa only [schnorrConcreteForkStep, decide_eq_true_eq] using hcond.ite hstep hfallback

/-- Deterministic query-capped forking run on a fixed coin tape `input.tape.take input.clock` and
key length guard `input.publicKey.length ≤ input.pkLen`. -/
noncomputable def schnorrConcreteForkRun {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (input : SchnorrConcretePassInput) :
    ProbComp ((List Bool × List Bool) × SchnorrForkState) :=
  if input.publicKey.length ≤ input.pkLen then
    let run := (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        fun req st => pure (schnorrConcreteForkStep input.queryBound input.banks req st))
      (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        (input.tape.take input.clock)
        (encProd encUnary encBits (input.secParam, input.publicKey)))).run
      { table := [], log := [], count := 0, used := 0 }
    (fun (raw, st) => ((Decoder.bits.pair Decoder.bits).decode raw, st)) <$> run
  else pure (([], []), { table := [], log := [], count := 0, used := 0 })

/-- Single query-capped Schnorr forking pass. -/
noncomputable def schnorrConcreteForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (d : F.Desc)
    (input : SchnorrConcretePassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  F.schnorrForkFinish d input.publicKey input.banks.answers <$>
    schnorrConcreteForkRun machine input

private def ForkInvariant (banks : SchnorrForkBanks) (state : SchnorrForkState) : Prop :=
  ∀ entry ∈ state.table, entry.challenge.length ≤ (encSchnorrForkBanks banks).length

private theorem forkInvariant_schnorrForkStep_false (banks : SchnorrForkBanks) (word : List Bool)
    (state : SchnorrForkState) (h : ForkInvariant banks state) :
    ForkInvariant banks (schnorrForkStep banks (false, word) state).2 ∧
      (schnorrForkStep banks (false, word) state).1.length ≤
        2 * (encSchnorrForkBanks banks).length + 1 ∧
      (encSchnorrForkState (schnorrForkStep banks (false, word) state).2).length ≤
        (encSchnorrForkState state).length +
          40 * ((encSchnorrForkBanks banks).length + word.length + 1) := by
  have hbanks : (encList (encProd encBits (encProd encBits encBits)) banks.transcripts).length ≤
      (encSchnorrForkBanks banks).length := by
    enc_len [encSchnorrForkBanks_apply]
  have hmem : (encProd encBits (encProd encBits encBits)
      (banks.transcripts.getD state.used ([], [], []))).length ≤
      (encList (encProd encBits (encProd encBits encBits)) banks.transcripts).length + 2 := by
    rw [List.getD_eq_getElem?_getD]
    cases hget : banks.transcripts[state.used]? with
    | none => simp
    | some tr =>
      have := length_le_encList_of_mem (encProd encBits (encProd encBits encBits))
        (List.mem_of_getElem? hget)
      simp only [Option.getD_some]
      omega
  simp only [schnorrForkStep, Bool.false_eq_true, ite_false]
  generalize banks.transcripts.getD state.used ([], [], []) = tr at hmem ⊢
  obtain ⟨t, ch, z⟩ := tr
  refine ⟨fun entry hentry => ?_, ?_, ?_⟩
  · simp only [List.mem_cons] at hentry
    rcases hentry with rfl | hentry
    · dsimp only; enc_len at hmem ⊢
    · exact h entry hentry
  · enc_len at hmem ⊢
  · enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply] at hmem ⊢

private theorem forkInvariant_schnorrForkStep_true (banks : SchnorrForkBanks) (word : List Bool)
    (state : SchnorrForkState) (h : ForkInvariant banks state) :
    ForkInvariant banks (schnorrForkStep banks (true, word) state).2 ∧
      (schnorrForkStep banks (true, word) state).1.length ≤
        2 * (encSchnorrForkBanks banks).length + 1 ∧
      (encSchnorrForkState (schnorrForkStep banks (true, word) state).2).length ≤
        (encSchnorrForkState state).length +
          40 * ((encSchnorrForkBanks banks).length + word.length + 1) := by
  have hbanks : (encList encBits banks.answers).length ≤ (encSchnorrForkBanks banks).length := by
    enc_len [encSchnorrForkBanks_apply]
  simp only [schnorrForkStep, ite_true]
  cases hfind : state.table.find? (fun entry => entry.point == word) with
  | some entry =>
    have hch := h _ (List.mem_of_find?_eq_some hfind)
    exact ⟨h, by dsimp only at hch ⊢; omega, by enc_len [encSchnorrForkState_apply]⟩
  | none =>
    cases hget : banks.answers[state.count]? with
    | none => exact ⟨h, by simp, by enc_len [encSchnorrForkState_apply]⟩
    | some ch =>
      have hch := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
      simp only [encBits_apply] at hch
      have hcount : state.count < banks.answers.length := (List.getElem?_eq_some_iff.mp hget).1
      have hlen := length_le_length_encList encBits banks.answers
      refine ⟨fun entry hentry => ?_, by dsimp only; omega, ?_⟩
      · simp only [List.mem_cons] at hentry
        rcases hentry with rfl | hentry
        · dsimp only; omega
        · exact h entry hentry
      · enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply] at hch ⊢

private theorem forkInvariant_schnorrConcreteForkStep (q : ℕ) (banks : SchnorrForkBanks)
    (request : Bool × List Bool) (state : SchnorrForkState) (h : ForkInvariant banks state) :
    ForkInvariant banks (schnorrConcreteForkStep q banks request state).2 ∧
      (schnorrConcreteForkStep q banks request state).1.length ≤
        2 * (encSchnorrForkBanks banks).length + 1 ∧
      (encSchnorrForkState (schnorrConcreteForkStep q banks request state).2).length ≤
        (encSchnorrForkState state).length +
          40 * ((encSchnorrForkBanks banks).length + request.2.length + 1) := by
  dsimp only [schnorrConcreteForkStep]
  split_ifs
  · obtain ⟨op, word⟩ := request
    cases op
    · exact forkInvariant_schnorrForkStep_false banks word state h
    · exact forkInvariant_schnorrForkStep_true banks word state h
  · exact ⟨h, by simp, by simp⟩

private theorem isPPTOn_schnorrConcreteForkRunRaw {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn encSchnorrConcretePassInput (encProd encBits encSchnorrForkState)
      (fun input : SchnorrConcretePassInput =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            fun req st => pure (schnorrConcreteForkStep input.queryBound input.banks req st))
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            (input.tape.take input.clock)
            (encProd encUnary encBits (input.secParam, input.publicKey)))).run
          { table := [], log := [], count := 0, used := 0 }) := by
  have hhandler : IsPPTOn
      (encProd encSchnorrConcretePassInput (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState)
      (fun (caller, request, state) =>
        pure (schnorrConcreteForkStep caller.queryBound caller.banks request state)) :=
    (computableInPolyTime_schnorrConcreteForkStep.comp
      (show ComputableInPolyTime
        (fun x : SchnorrConcretePassInput × (Bool × List Bool) × SchnorrForkState =>
          ((x.1.queryBound, x.1.banks), x.2.1, x.2.2)) _ _ by fun_prop)).isPPTOn
  have htake : ComputableInPolyTime (fun x : SchnorrConcretePassInput => x.tape.take x.clock)
      encSchnorrConcretePassInput encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop)
  have hprep : ComputableInPolyTime
      (fun caller : SchnorrConcretePassInput =>
        (caller.tape.take caller.clock,
          encProd encUnary encBits (caller.secParam, caller.publicKey)))
      encSchnorrConcretePassInput (encProd encBits encBits) := by
    refine htake.prod (ComputableInPolyTime.encoding_comp ?_)
    fun_prop
  exact machine.isOraclePPTOn_runCoins.run_interpret_preprocess
    (input := encSchnorrConcretePassInput) (operationEncoding := encBool)
    (stateEncoding := encSchnorrForkState)
    (handler := fun caller request state =>
      pure (schnorrConcreteForkStep caller.queryBound caller.banks request state))
    (prepare := fun caller : SchnorrConcretePassInput =>
      (caller.tape.take caller.clock,
        encProd encUnary encBits (caller.secParam, caller.publicKey)))
    (initial := fun _ => (⟨[], [], 0, 0⟩ : SchnorrForkState))
    (resources := fun caller word =>
      40 * ((encSchnorrConcretePassInput caller).length + word.length + 1))
    hprep hhandler (ComputableInPolyTime.const _)
    (fun caller state => ForkInvariant caller.banks state) (fun _ _ => by simp)
    (by fun_prop) (fun caller request state hstate result hresult => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
      subst hresult
      obtain ⟨hinv, hreply, hgrowth⟩ :=
        forkInvariant_schnorrConcreteForkStep caller.queryBound caller.banks request state hstate
      have hbanks : (encSchnorrForkBanks caller.banks).length ≤
          (encSchnorrConcretePassInput caller).length := by
        enc_len [encSchnorrConcretePassInput_apply]
      exact ⟨hinv, by omega, by omega⟩)

/-- **The query-capped forking run is strict PPT** in `SchnorrConcretePassInput`. -/
theorem isPPTOn_schnorrConcreteForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn encSchnorrConcretePassInput (encProd (encProd encBits encBits) encSchnorrForkState)
      (schnorrConcreteForkRun machine) := by
  have hrun := isPPTOn_schnorrConcreteForkRunRaw machine
  have hdecode : ComputableInPolyTime
      (fun p : (List Bool × SchnorrForkState) =>
        ((Decoder.bits.pair Decoder.bits).decode p.1, p.2))
      (encProd encBits encSchnorrForkState)
      (encProd (encProd encBits encBits) encSchnorrForkState) :=
    ((Decoder.bits.pair Decoder.bits).computableInPolyTime.comp (by fun_prop)).prod (by fun_prop)
  have hthen : IsPPTOn encSchnorrConcretePassInput
      (encProd (encProd encBits encBits) encSchnorrForkState)
      (fun input : SchnorrConcretePassInput =>
        (fun (raw, st) => ((Decoder.bits.pair Decoder.bits).decode raw, st)) <$>
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              fun req st => pure (schnorrConcreteForkStep input.queryBound input.banks req st))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (input.tape.take input.clock)
              (encProd encUnary encBits (input.secParam, input.publicKey)))).run
            { table := [], log := [], count := 0, used := 0 }) :=
    hrun.map_with (f := fun _ p => ((Decoder.bits.pair Decoder.bits).decode p.1, p.2))
      (hdecode.comp (ComputableInPolyTime.snd _ _))
  have helse : IsPPTOn encSchnorrConcretePassInput
      (encProd (encProd encBits encBits) encSchnorrForkState)
      (fun _ => pure (([], []), ({ table := [], log := [], count := 0, used := 0 } :
        SchnorrForkState))) :=
    (ComputableInPolyTime.const _).isPPTOn
  have hcond : ComputableInPolyTime
      (fun input : SchnorrConcretePassInput => decide (input.publicKey.length ≤ input.pkLen))
      encSchnorrConcretePassInput encBool := by fun_prop
  exact IsPPTOn.ite hcond hthen helse

/-- **One query-capped forking pass is strict PPT** in `(d, input)`. -/
theorem isPPTOn_schnorrConcreteForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn (encProd F.encDesc encSchnorrConcretePassInput)
      (encProd encUnary (encProd encBits encBits))
      (fun (d, input) => F.schnorrConcreteForkPass machine d input) := by
  have hrun := (isPPTOn_schnorrConcreteForkRun machine).preprocess
    (input := encProd F.encDesc encSchnorrConcretePassInput)
    (prepare := fun x : F.Desc × SchnorrConcretePassInput => x.2) (by fun_prop)
  have hprep : ComputableInPolyTime
      (fun p : (F.Desc × SchnorrConcretePassInput) × ((List Bool × List Bool) × SchnorrForkState) =>
        ((p.1.1, p.1.2.publicKey, p.1.2.banks.answers), p.2))
      (encProd (encProd F.encDesc encSchnorrConcretePassInput)
        (encProd (encProd encBits encBits) encSchnorrForkState))
      (encProd (encProd F.encDesc (encProd encBits (encList encBits)))
        (encProd (encProd encBits encBits) encSchnorrForkState)) := by fun_prop
  exact (hrun.map_with (F.computableInPolyTime_schnorrForkFinish.comp hprep)).congr fun _ => rfl

end ConcreteForkPass

section Agreement

open OracleComp

private theorem eval_interpret_runConfigFromCoins_sumHandler {k : ℕ} {Control State : Type}
    (machine : MultiTapePTM k Bool Control Bool)
    (h : Bool × List Bool → StateT State ProbComp (List Bool)) :
    ∀ (coins : List Bool) {inp : List Bool}
      (cfg : MultiTapeMachine.Config k Bool Control Bool inp) (st : State),
      ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h)
          (machine.runConfigFromCoins (fun op word => ProbOracleComp.query (op, word))
            coins cfg)).run st) =
        ProbComp.eval ((OracleComp.interpret h (machine.runConfigFromCoins
          (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          coins cfg)).run st) := by
  intro coins
  induction coins with
  | nil => intro inp cfg st; rfl
  | cons bit coins ih =>
    intro inp cfg st
    simp only [runConfigFromCoins_cons, OracleComp.interpret_bind, StateT.run_bind,
      ProbComp.eval_bind]
    cases hs : cfg.tapes.state with
    | none =>
      simp only [runConfigFrom, MultiTapeMachine.runConfigFrom, hs, OracleComp.interpret_pure,
        StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      exact ih cfg st
    | some state =>
      simp only [runConfigFrom, MultiTapeMachine.runConfigFrom, hs, map_pure, pure_bind]
      cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action symbol move =>
        simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
        exact ih _ st
      | query op next =>
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, ProbOracleComp.query,
          StateT.run_bind, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind,
          ProbComp.eval_pure]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ans, st'⟩ _ => ?_
        exact ih _ st'

private theorem eval_interpret_runCoins_sumHandler {k : ℕ} {Control State : Type}
    (machine : MultiTapePTM k Bool Control Bool)
    (h : Bool × List Bool → StateT State ProbComp (List Bool))
    (coins input : List Bool) (st : State) :
    ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) h)
        (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input)).run st) =
      ProbComp.eval ((OracleComp.interpret h (machine.runCoins
        (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        coins input)).run st) := by
  rw [runCoins, runFromCoins, runCoins, runFromCoins]
  simp only [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map]
  exact congrArg (PMF.map (Prod.map
      (fun final : MultiTapeMachine.Config k Bool Control Bool input => final.tapes.output) id))
    (eval_interpret_runConfigFromCoins_sumHandler machine h coins (machine.initialConfig input) st)

private theorem schnorrForkStep_used (banks : SchnorrForkBanks) (req : Bool × List Bool)
    (st : SchnorrForkState) :
    (schnorrForkStep banks req st).2.used = st.used + 1 := by
  obtain ⟨hash, word⟩ := req
  cases hash with
  | false => rfl
  | true =>
    simp only [schnorrForkStep, ite_true]
    cases st.table.find? (fun entry => entry.point == word) <;>
      cases banks.answers[st.count]? <;> rfl

private theorem run_interpret_schnorrConcreteForkStep_eq_capRawWord {α : Type}
    (q : ℕ) (banks : SchnorrForkBanks) (p : OracleComp RawWordSpec α) (st : SchnorrForkState) :
    (OracleComp.interpret (m := StateT SchnorrForkState ProbComp)
        (fun req s => pure (schnorrConcreteForkStep q banks req s)) p).run st =
      (OracleComp.interpret (m := StateT SchnorrForkState ProbComp)
        (fun req s => pure (schnorrForkStep banks req s))
        (capRawWord (q - st.used) p)).run st := by
  induction p generalizing st with
  | pure a => rfl
  | liftBind req cont ih =>
    by_cases hlt : st.used < q
    · have hsub : q - st.used = (q - (st.used + 1)) + 1 := by omega
      have hhead : schnorrConcreteForkStep q banks req st = schnorrForkStep banks req st := by
        rw [schnorrConcreteForkStep, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      rw [hsub, capRawWord, liftBind_eq_query_bind, liftBind_eq_query_bind]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      change ((pure (schnorrConcreteForkStep q banks req st) : ProbComp _).bind fun p => _) =
        ((pure (schnorrForkStep banks req st) : ProbComp _).bind fun p => _)
      rw [hhead]
      change ((OracleComp.interpret (m := StateT SchnorrForkState ProbComp) _
          (cont (schnorrForkStep banks req st).1)).run (schnorrForkStep banks req st).2) =
        ((OracleComp.interpret (m := StateT SchnorrForkState ProbComp) _
          (capRawWord (q - (st.used + 1))
            (cont (schnorrForkStep banks req st).1))).run (schnorrForkStep banks req st).2)
      rw [← schnorrForkStep_used banks req st]
      exact ih _ _
    · have hzero : q - st.used = 0 := by omega
      have hhead : schnorrConcreteForkStep q banks req st = ([], st) := by
        rw [schnorrConcreteForkStep, ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      rw [hzero, capRawWord, liftBind_eq_query_bind]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      change ((pure (schnorrConcreteForkStep q banks req st) : ProbComp _).bind fun p => _) = _
      rw [hhead, ← hzero]
      change (OracleComp.interpret (m := StateT SchnorrForkState ProbComp) _ (cont [])).run st =
        (OracleComp.interpret (m := StateT SchnorrForkState ProbComp) _
          (capRawWord (q - st.used) (cont []))).run st
      exact ih [] st

private abbrev TypedForkState (m : ℕ) :=
  ForkingReduction.State (List Bool) (BitString m) (List Bool) (List Bool × BitString m × List Bool)

private def concretePositionTag : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

private def concreteNativeEntry {m : ℕ} : List Bool × BitString m × Option ℕ → SchnorrForkEntry
  | (x, c, position) => ⟨x, List.ofFn c, concretePositionTag position⟩

private def concreteNativeState {m : ℕ} (st : TypedForkState m) (used : ℕ) : SchnorrForkState :=
  ⟨st.table.map concreteNativeEntry, st.log, st.count, used⟩

private noncomputable def concreteTypedRawStep {m : ℕ} (request : Bool × List Bool) :
    StateT (TypedForkState m) (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  interpret (ForkingReduction.handler (FiatShamir.signer (encProd encBits encBits)))
    (interpret (sumHandler
      (fun msg => encProd encBits encBits <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool × List Bool)
          (BitString m)) (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (List Bool × List Bool) (BitString m)) (Sum.inr word)))
      (wordQuery (encBitString m) request.1 request.2))

private theorem find?_concreteNativeTable {m : ℕ}
    (table : List (List Bool × BitString m × Option ℕ)) (word : List Bool) :
    (table.map concreteNativeEntry).find? (fun entry => entry.point == word) =
      (@List.lookup _ _ instBEqOfDecidableEq word table).map
        fun (c, position) => concreteNativeEntry (word, c, position) := by
  induction table with
  | nil => rfl
  | cons entry table ih =>
    obtain ⟨x, c, position⟩ := entry
    by_cases hx : x = word
    · subst hx; simp [concreteNativeEntry]
    · have hx' : @BEq.beq _ instBEqOfDecidableEq word x = false := by simpa using Ne.symm hx
      simp [concreteNativeEntry, List.lookup_cons, hx, hx', ih]

private theorem schnorrForkStep_concreteNativeState {m : ℕ}
    (trs : List (List Bool × BitString m × List Bool)) (answers : List (BitString m))
    (default : BitString m) (st : TypedForkState m) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used < trs.length)
    (hcount : st.count < answers.length) (request : Bool × List Bool) :
    let run := runWithAnswers default ((concreteTypedRawStep request).run st)
      (answers.drop st.count)
    schnorrForkStep ⟨trs.map transcriptWords, answers.map List.ofFn⟩ request
        (concreteNativeState st used) =
      (run.1.1, concreteNativeState run.1.2 (used + 1)) ∧
      run.1.2.samples = trs.drop (used + 1) ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ 1 := by
  obtain ⟨tr, htr⟩ : ∃ tr, trs[used]? = some tr := ⟨trs[used], List.getElem?_eq_getElem hused⟩
  have hhead : st.samples.headD (FiatShamir.signer (Z := List Bool)
      (encProd encBits encBits)).fallback = tr := by
    rw [hsamples, List.headD_eq_head?_getD, List.head?_drop, htr, Option.getD_some]
  have htail : st.samples.tail = trs.drop (used + 1) := by rw [hsamples, List.tail_drop]
  obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
    ⟨answers[st.count], List.getElem?_eq_getElem hcount⟩
  have hnext : (answers.drop st.count).headD default = answer := by
    rw [List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
  obtain ⟨op, word⟩ := request
  obtain ⟨t, c, z⟩ := tr
  cases op with
  | false =>
    have hget : (trs.map transcriptWords).getD used ([], [], []) = (t, List.ofFn c, z) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, htr]; rfl
    have hhead₀ : st.samples.headD (Classical.arbitrary _) = (t, c, z) := hhead
    have hstep_f : concreteTypedRawStep (m := m) (false, word) = encProd encBits encBits <$>
        ForkingReduction.handler (FiatShamir.signer (encProd encBits encBits)) (Sum.inl word) := by
      simp only [concreteTypedRawStep, wordQuery, interp_norm]
    simp only [hstep_f, StateT.run_map, OracleComp.runWithAnswers_map]
    simp only [ForkingReduction.handler, StateT.run, runWithAnswers_pure, FiatShamir.signer,
      ForkingReduction.State.record]
    rw [hhead₀]
    simp only [schnorrForkStep, Bool.false_eq_true, ite_false, concreteNativeState, hget,
      List.map_cons, concreteNativeEntry]
    exact ⟨rfl, htail, by simp, by simp⟩
  | true =>
    have hstep_t : concreteTypedRawStep (m := m) (true, word) = List.ofFn <$>
        ForkingReduction.handler (FiatShamir.signer (encProd encBits encBits)) (Sum.inr word) := by
      simp only [concreteTypedRawStep, wordQuery, interp_norm]; rfl
    simp only [hstep_t, StateT.run_map, OracleComp.runWithAnswers_map]
    have hfind := find?_concreteNativeTable st.table word
    cases hlookup : @List.lookup _ _ instBEqOfDecidableEq word st.table with
    | some entry =>
      obtain ⟨c', position⟩ := entry
      have hrun : (ForkingReduction.handler (FiatShamir.signer (Z := List Bool)
          (encProd encBits encBits)) (Sum.inr word)).run st =
          pure (c', { st with samples := st.samples.tail }) := by
        simp only [ForkingReduction.handler, StateT.run, hlookup]
      rw [hrun, runWithAnswers_pure]
      refine ⟨?_, htail, by simp, by simp⟩
      rw [hlookup] at hfind
      simp only [schnorrForkStep, ite_true, concreteNativeState, hfind, Option.map_some,
        concreteNativeEntry]
    | none =>
      have hrun : (ForkingReduction.handler (FiatShamir.signer (Z := List Bool)
          (encProd encBits encBits)) (Sum.inr word)).run st =
          (fun c => (c, ⟨(word, c, some st.count) :: st.table, st.log, st.count + 1,
            st.samples.tail⟩)) <$> OracleComp.query word := by
        simp only [ForkingReduction.handler, StateT.run, hlookup]
      rw [hrun, runWithAnswers_map_query, hnext]
      refine ⟨?_, htail, by simp, by simp⟩
      rw [hlookup] at hfind
      have hget : (answers.map List.ofFn)[st.count]? = some (List.ofFn answer) := by
        rw [List.getElem?_map, hanswer]; rfl
      simp only [schnorrForkStep, ite_true, concreteNativeState, hfind, Option.map_none, hget,
        List.map_cons, concreteNativeEntry, concretePositionTag]

private theorem run_concreteNativeHandler {m : ℕ}
    (trs : List (List Bool × BitString m × List Bool)) (answers : List (BitString m))
    (default : BitString m) {α : Type} {program : OracleComp RawWordSpec α} {k : ℕ}
    (hk : IsQueryBounded program k) (st : TypedForkState m) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used + k ≤ trs.length)
    (hcount : st.count + k ≤ answers.length) :
    let run := runWithAnswers default ((interpret concreteTypedRawStep program).run st)
      (answers.drop st.count)
    ∃ used', ProbComp.eval ((interpret (m := StateT SchnorrForkState ProbComp)
        (fun req s => pure (schnorrForkStep ⟨trs.map transcriptWords, answers.map List.ofFn⟩ req s))
        program).run (concreteNativeState st used)) =
        PMF.pure (run.1.1, concreteNativeState run.1.2 used') ∧
      run.1.2.samples = trs.drop used' ∧ run.1.2.count = st.count + run.2.length ∧
      run.2.length ≤ k := by
  induction hk generalizing st used with
  | pure a n => exact ⟨used, by simp [ProbComp.eval_pure], hsamples, by simp, by simp⟩
  | liftBind q cont n hcont ih =>
    obtain ⟨hstep, hsamples₁, hcount₁, hlen₁⟩ := schnorrForkStep_concreteNativeState trs answers
      default st used hsamples (by omega) (by omega) q
    generalize hrun₁ : runWithAnswers default ((concreteTypedRawStep q).run st)
      (answers.drop st.count) = run₁ at hstep hsamples₁ hcount₁ hlen₁
    obtain ⟨⟨reply, st₁⟩, queries₁⟩ := run₁
    dsimp only at hstep hsamples₁ hcount₁ hlen₁
    obtain ⟨used', heval, hsamples', hcount', hlen'⟩ :=
      ih reply st₁ (used + 1) hsamples₁ (by omega) (by omega)
    refine ⟨used', ?_, ?_, ?_, ?_⟩
    · rw [OracleComp.interpret_bind, OracleComp.interpret_query,
        StateT.run_bind, ProbComp.eval_bind]
      have hq : (pure (schnorrForkStep ⟨trs.map transcriptWords, answers.map List.ofFn⟩ q
          (concreteNativeState st used)) :
          ProbComp (List Bool × SchnorrForkState)) =
          pure (reply, concreteNativeState st₁ (used + 1)) := by
        rw [hstep]
      change (ProbComp.eval (pure (schnorrForkStep ⟨trs.map transcriptWords,
          answers.map List.ofFn⟩ q (concreteNativeState st used)))).bind _ = _
      rw [hq, ProbComp.eval_pure, PMF.pure_bind, heval]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁]
    · simpa only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁, Nat.add_comm] using hsamples'
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁, hcount']; omega
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁]; omega

private theorem forkIndexCode_validIndex_concrete (q count j : ℕ) (won : Bool) :
    forkIndexCode (OracleComp.validIndex q count (if won = true then some j else none)) =
      if (won && decide (0 < j + 1) && decide (j + 1 ≤ q) && decide (j + 1 ≤ count)) = true
      then j + 1 else 0 := by
  cases won
  · simp [OracleComp.validIndex, forkIndexCode]
  · by_cases h : j < q ∧ j < count <;> simp [OracleComp.validIndex, forkIndexCode, h]

private theorem schnorrForkFinish_concreteNativeState (F : PrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d) (answers : List (BitString m))
    (default : BitString m) (msg sig : List Bool) (st : TypedForkState m) (used : ℕ)
    (queries : List (List Bool)) (hcount : st.count = queries.length)
    (hlt : st.count < answers.length) :
    let fin := OracleComp.runWithAnswers default
      (ForkingReduction.finish (FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d hm)
        y) ((msg, (Decoder.bits.pair Decoder.bits).decode sig), st))
      (answers.drop queries.length)
    F.schnorrForkFinish d (F.encode d y) (answers.map List.ofFn)
        ((msg, sig), concreteNativeState st used) =
      (forkIndexCode (OracleComp.validIndex answers.length (queries ++ fin.2).length fin.1.1),
        List.ofFn fin.1.2.challenge, fin.1.2.response) := by
  have hcontains (log : List (List Bool)) :
      @List.contains _ instBEqOfDecidableEq log msg = log.contains msg :=
    Bool.eq_iff_iff.mpr (by simp)
  generalize htz : (Decoder.bits.pair Decoder.bits).decode sig = tz
  obtain ⟨t, z⟩ := tz
  have hfind := find?_concreteNativeTable st.table (encProd encBits encBits (msg, t))
  simp only [schnorrForkFinish, htz, concreteNativeState]
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq (encProd encBits encBits (msg, t))
      st.table with
  | some entry =>
    obtain ⟨ch, position⟩ := entry
    rw [hlookup] at hfind
    have hrun : ForkingReduction.finish (FiatShamir.check (encProd encBits encBits)
        (F.schnorrWordSigma d hm) y) ((msg, t, z), st) =
        pure (ForkingReduction.verdict (FiatShamir.check (encProd encBits encBits)
          (F.schnorrWordSigma d hm) y) ((msg, t, z), st) ch position) := by
      simp only [ForkingReduction.finish, FiatShamir.check, hlookup]
    simp only [hfind, Option.map_some, Option.elim_some, concreteNativeEntry, hrun,
      OracleComp.runWithAnswers_pure, List.append_nil]
    simp only [ForkingReduction.verdict, FiatShamir.check, schnorrWordSigma, schnorrSigVerifyBits,
      hcontains]
    cases position with
    | none => simp [concretePositionTag, forkIndexCode, OracleComp.validIndex]
    | some j =>
      simp only [concretePositionTag, List.length_map, ← hcount, forkIndexCode_validIndex_concrete]
      congr 4
  | none =>
    rw [hlookup] at hfind
    obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
      ⟨answers[st.count], List.getElem?_eq_getElem hlt⟩
    have hnext : (answers.drop queries.length).headD default = answer := by
      rw [← hcount, List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
    have hget : (answers.map List.ofFn).getD st.count [] = List.ofFn answer := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hanswer]; rfl
    have hrun : ForkingReduction.finish (FiatShamir.check (encProd encBits encBits)
        (F.schnorrWordSigma d hm) y) ((msg, t, z), st) =
        (fun c => ForkingReduction.verdict (FiatShamir.check (encProd encBits encBits)
          (F.schnorrWordSigma d hm) y) ((msg, t, z), st) c (some st.count)) <$>
          OracleComp.query (encProd encBits encBits (msg, t)) := by
      simp only [ForkingReduction.finish, FiatShamir.check, hlookup]
    simp only [hfind, Option.map_none, Option.elim_none, hrun, OracleComp.runWithAnswers_map_query,
      hnext, hget]
    simp only [ForkingReduction.verdict, FiatShamir.check, schnorrWordSigma, schnorrSigVerifyBits,
      hcontains, List.length_map, List.length_append, List.length_singleton, ← hcount,
      forkIndexCode_validIndex_concrete]

private theorem interpret_schnorrDecodedForger_concrete (F : PrimeOrderGroupFamily) {m k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (pkLen clock q n : ℕ)
    (d : F.Desc) (y : F.Carrier d)
    (hpk : (F.encode d y).length ≤ pkLen) (coins : List Bool) (st₀ : TypedForkState m) :
    (OracleComp.interpret
        (ForkingReduction.handler (FiatShamir.signer (Z := List Bool) (encProd encBits encBits)))
        ((F.schnorrDecodedForger d
          (concreteCoinForger machine (encBitString m) pkLen clock q n)).forge y coins)).run
        st₀ =
      (fun (raw', st') =>
        (let p := (Decoder.bits.pair Decoder.bits).decode raw'
         (p.1, (Decoder.bits.pair Decoder.bits).decode p.2), st')) <$>
        (OracleComp.interpret concreteTypedRawStep
          (capRawWord q (machine.runCoins (fun op word =>
            OracleComp.query (spec := RawWordSpec) (op, word))
            coins (encProd encUnary encBits (n, F.encode d y))))).run st₀ := by
  simp only [schnorrDecodedForger, concreteCoinForger, hpk, ite_true]
  have hinner : OracleComp.interpret
      (sumHandler (fun msg => encProd encBits encBits <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool × List Bool)
          (BitString m)) (Sum.inl msg))
        (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (List Bool × List Bool) (BitString m)) (Sum.inr word)))
      (OracleComp.interpret (fun req => wordQuery (encBitString m) req.1 req.2)
        (capRawWord q (machine.runCoins (fun op word =>
          OracleComp.query (spec := RawWordSpec) (op, word))
          coins (encProd encUnary encBits (n, F.encode d y))))) =
      OracleComp.interpret (fun req => OracleComp.interpret
        (sumHandler (fun msg => encProd encBits encBits <$>
          OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool × List Bool)
            (BitString m)) (Sum.inl msg))
          (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
            (List Bool × List Bool) (BitString m)) (Sum.inr word)))
        (wordQuery (encBitString m) req.1 req.2))
        (capRawWord q (machine.runCoins (fun op word =>
          OracleComp.query (spec := RawWordSpec) (op, word))
          coins (encProd encUnary encBits (n, F.encode d y)))) :=
    OracleComp.interpret_interpret _ _ _
  simp only [interpret_map]
  rw [hinner, interpret_interpret]
  simp only [StateT.run_map, Functor.map_map, Prod.map, id_eq]
  rfl

/-- **One query-capped native pass agrees with the typed forking program**
of `concreteCoinForger`. -/
theorem eval_schnorrConcreteForkPass (F : PrimeOrderGroupFamily) {m k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (pkLen clock q n : ℕ) (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d) (hpk : (F.encode d y).length ≤ pkLen)
    (coins : List Bool) (hcoins : coins.length = clock)
    (trs : List (List Bool × BitString m × List Bool)) (htrs : q ≤ trs.length)
    (answers : Fin (q + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (F.schnorrConcreteForkPass machine d ⟨n, clock, q, pkLen, F.encode d y, coins,
        ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (q + 1)
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm)
          (F.schnorrDecodedForger d
            (concreteCoinForger machine (encBitString m) pkLen clock q n)))
        (y, coins, trs) answers)) := by
  let rawProg := capRawWord q (machine.runCoins (fun op word =>
    OracleComp.query (spec := RawWordSpec) (op, word))
    coins (encProd encUnary encBits (n, F.encode d y)))
  have hR : rawProg.IsQueryBounded q := isQueryBounded_capRawWord q _
  let st₀ : TypedForkState m := ⟨[], [], 0, trs⟩
  obtain ⟨used, heval, -, hcount, hlen⟩ := run_concreteNativeHandler trs (List.ofFn answers)
    default hR st₀ 0 (by simp [st₀]) (by simpa using htrs) (by simp [st₀])
  generalize hrun : OracleComp.runWithAnswers default
    ((OracleComp.interpret concreteTypedRawStep rawProg).run st₀)
    ((List.ofFn answers).drop st₀.count) = run at heval hcount hlen
  obtain ⟨⟨raw, st⟩, queries⟩ := run
  dsimp only at heval hcount hlen
  let msg := ((Decoder.bits.pair Decoder.bits).decode raw).1
  let sig := ((Decoder.bits.pair Decoder.bits).decode raw).2
  have htake : coins.take clock = coins := by rw [← hcoins, List.take_length]
  have hnative : ProbComp.eval (F.schnorrConcreteForkPass machine d
      ⟨n, clock, q, pkLen, F.encode d y,
      coins, ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (F.schnorrForkFinish d (F.encode d y) ((List.ofFn answers).map List.ofFn)
        ((msg, sig), concreteNativeState st used)) := by
    simp only [schnorrConcreteForkPass, ProbComp.eval_map, schnorrConcreteForkRun, hpk, ite_true,
      htake, eval_interpret_runCoins_sumHandler,
      run_interpret_schnorrConcreteForkStep_eq_capRawWord,
      Nat.sub_zero]
    rw [show (⟨[], [], 0, 0⟩ : SchnorrForkState) = concreteNativeState st₀ 0 from rfl]
    change PMF.map (F.schnorrForkFinish d (F.encode d y) ((List.ofFn answers).map List.ofFn))
      (PMF.map (fun (raw', st') => ((Decoder.bits.pair Decoder.bits).decode raw', st'))
        (ProbComp.eval ((OracleComp.interpret (m := StateT SchnorrForkState ProbComp)
          (fun req s => pure (schnorrForkStep ⟨trs.map transcriptWords,
            (List.ofFn answers).map List.ofFn⟩ req s)) rawProg).run
          (concreteNativeState st₀ 0)))) = _
    rw [heval, PMF.pure_map, PMF.pure_map]
  have hforge := interpret_schnorrDecodedForger_concrete F machine pkLen clock q n d y hpk
    coins st₀
  rw [hnative]
  dsimp only [OracleComp.forkingAlgorithm, FiatShamir.forkingProgram, ForkingReduction.program]
  rw [OracleComp.runWithAnswers_bind, hforge, OracleComp.runWithAnswers_map]
  simp only [st₀, List.drop_zero] at hrun
  rw [hrun]
  have hfin := schnorrForkFinish_concreteNativeState F d hm y (List.ofFn answers) default msg sig st
    used queries (by simpa [st₀] using hcount)
    (by simp only [st₀, zero_add, List.length_ofFn] at hcount ⊢; omega)
  rw [List.length_ofFn] at hfin
  change PMF.pure (F.schnorrForkFinish d (F.encode d y) ((List.ofFn answers).map List.ofFn)
    (((Decoder.bits.pair Decoder.bits).decode raw), concreteNativeState st used)) = _
  rw [show (Decoder.bits.pair Decoder.bits).decode raw = (msg, sig) from rfl, hfin]
  dsimp only [msg, sig]
  simp only [OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput, forkRunWords]

end Agreement

section ConcreteAdversary

private abbrev ForkCoreArgs (F : PrimeOrderGroupFamily) :=
  ((((((ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool)) × List Bool) ×
    List (List Bool × List Bool × List Bool)) × List (List Bool)) × List (List Bool))

/-- Core concrete forking adversary parameterized by `(clock, queryBound, pkLen)` together with
`(n, d, pk)`. -/
noncomputable def schnorrConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (input : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool)) : ProbComp (List Bool) := do
  let ((clock, queryBound, pkLen), (n, d, pk)) := input
  let tape ← BitString.sampleList clock
  let transcripts ← OracleComp.replicate (queryBound + queryBound)
    (F.schnorrSimulatedTranscript n d pk (width n))
  let answers ← OracleComp.replicate (queryBound + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (queryBound + 1) (BitString.sampleList (width n))
  let first ← F.schnorrConcreteForkPass machine d
    ⟨n, clock, queryBound, pkLen, pk, tape, ⟨transcripts, answers⟩⟩
  let second ← F.schnorrConcreteForkPass machine d
    ⟨n, clock, queryBound, pkLen, pk, tape,
      ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.schnorrForkOutput d answers answers' first second

/-- Concrete `(clock, queryBound, pkLen)`-bounded discrete-logarithm forking adversary. -/
noncomputable def schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock queryBound pkLen : ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.schnorrConcreteForkCore machine width ((clock, queryBound, pkLen), (n, input))

private abbrev encForkTailInput (F : PrimeOrderGroupFamily) : ForkCoreArgs F ↪ List Bool :=
  encProd (encProd (encProd (encProd (encProd (encProd encUnary (encProd encUnary encUnary))
    (encProd encUnary (encProd F.encDesc encBits))) encBits)
    (encList (encProd encBits (encProd encBits encBits)))) (encList encBits)) (encList encBits)

private theorem computableInPolyTime_mkConcretePassInput :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × List Bool × List Bool ×
          (List (List Bool × List Bool × List Bool) × List (List Bool)) =>
        (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
          ⟨p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩⟩ : SchnorrConcretePassInput))
      (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encBits (encProd encBits (encProd
          (encList (encProd encBits (encProd encBits encBits))) (encList encBits))))))))
      encSchnorrConcretePassInput := by
  fun_prop

private theorem computableInPolyTime_forkTailCoreProjs (F : PrimeOrderGroupFamily) :
    let encCore := encProd (encProd encUnary (encProd encUnary encUnary))
      (encProd encUnary (encProd F.encDesc encBits))
    ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.2.2.1)
      encCore F.encDesc ∧
    ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.2.1)
      encCore encUnary ∧
    ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.1.1)
      encCore encUnary ∧
    ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.1.2.1)
      encCore encUnary ∧
    ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.1.2.2)
      encCore encUnary ∧
    ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.2.2.2)
      encCore encBits := by
  refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

private theorem computableInPolyTime_forkTailArg1 (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : ForkCoreArgs F =>
        (p.1.1.1.1.2.2.1, (⟨p.1.1.1.1.2.1, p.1.1.1.1.1.1, p.1.1.1.1.1.2.1,
          p.1.1.1.1.1.2.2, p.1.1.1.1.2.2.2, p.1.1.1.2, ⟨p.1.1.2, p.1.2⟩⟩ :
          SchnorrConcretePassInput)))
      (encForkTailInput F) (encProd F.encDesc encSchnorrConcretePassInput) := by
  let encCore := encProd (encProd encUnary (encProd encUnary encUnary))
    (encProd encUnary (encProd F.encDesc encBits))
  let encTr := encProd encBits (encProd encBits encBits)
  let E₃ := encProd (encProd (encProd encCore encBits) (encList encTr)) (encList encBits)
  let E₂ := encProd (encProd encCore encBits) (encList encTr)
  let E₁ := encProd encCore encBits
  have hf1 := ComputableInPolyTime.fst E₃ (encList encBits)
  have hf2 := (ComputableInPolyTime.fst E₂ (encList encBits)).comp hf1
  have hf3 := (ComputableInPolyTime.fst E₁ (encList encTr)).comp hf2
  have h0123 := (ComputableInPolyTime.fst encCore encBits).comp hf3
  have htape := (ComputableInPolyTime.snd encCore encBits).comp hf3
  have htrs := (ComputableInPolyTime.snd E₁ (encList encTr)).comp hf2
  have hans := (ComputableInPolyTime.snd E₂ (encList encBits)).comp hf1
  have hd : ComputableInPolyTime (fun p : ForkCoreArgs F => p.1.1.1.1.2.2.1) _ F.encDesc :=
    (show ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.2.2.1)
      encCore F.encDesc by fun_prop).comp h0123
  have hn : ComputableInPolyTime (fun p : ForkCoreArgs F => p.1.1.1.1.2.1) _ encUnary :=
    (show ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.2.1)
      encCore encUnary by fun_prop).comp h0123
  have hclk : ComputableInPolyTime (fun p : ForkCoreArgs F => p.1.1.1.1.1.1) _ encUnary :=
    (show ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.1.1)
      encCore encUnary by fun_prop).comp h0123
  have hq : ComputableInPolyTime (fun p : ForkCoreArgs F => p.1.1.1.1.1.2.1) _ encUnary :=
    (show ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.1.2.1)
      encCore encUnary by fun_prop).comp h0123
  have hpkL : ComputableInPolyTime (fun p : ForkCoreArgs F => p.1.1.1.1.1.2.2) _ encUnary :=
    (show ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.1.2.2)
      encCore encUnary by fun_prop).comp h0123
  have hpk : ComputableInPolyTime (fun p : ForkCoreArgs F => p.1.1.1.1.2.2.2) _ encBits :=
    (show ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.2.2.2)
      encCore encBits by fun_prop).comp h0123
  exact hd.prod (computableInPolyTime_mkConcretePassInput.comp
    (hn.prod (hclk.prod (hq.prod (hpkL.prod (hpk.prod (htape.prod (htrs.prod hans))))))))

private theorem computableInPolyTime_forkTailArg2Projs (F : PrimeOrderGroupFamily) :
    let E := encForkTailInput F
    let E₅ := encProd E (encProd encUnary (encProd encBits encBits))
    let encCore := encProd (encProd encUnary (encProd encUnary encUnary))
      (encProd encUnary (encProd F.encDesc encBits))
    let encTr := encProd encBits (encProd encBits encBits)
    ComputableInPolyTime (fun p : ForkCoreArgs F × (ℕ × List Bool × List Bool) =>
        p.1.1.1.1.1) E₅ encCore ∧
      ComputableInPolyTime (fun p : ForkCoreArgs F × (ℕ × List Bool × List Bool) =>
        p.1.1.1.1.2) E₅ encBits ∧
      ComputableInPolyTime (fun p : ForkCoreArgs F × (ℕ × List Bool × List Bool) =>
        p.1.1.1.2) E₅ (encList encTr) ∧
      ComputableInPolyTime (fun p : ForkCoreArgs F × (ℕ × List Bool × List Bool) =>
        p.1.1.2) E₅ (encList encBits) ∧
      ComputableInPolyTime (fun p : ForkCoreArgs F × (ℕ × List Bool × List Bool) =>
        p.1.2) E₅ (encList encBits) := by
  let E := encForkTailInput F
  let encCore := encProd (encProd encUnary (encProd encUnary encUnary))
    (encProd encUnary (encProd F.encDesc encBits))
  let encTr := encProd encBits (encProd encBits encBits)
  let E₃ := encProd (encProd (encProd encCore encBits) (encList encTr)) (encList encBits)
  let E₂ := encProd (encProd encCore encBits) (encList encTr)
  let E₁ := encProd encCore encBits
  have hfst₅ := ComputableInPolyTime.fst E (encProd encUnary (encProd encBits encBits))
  have hf1 := (ComputableInPolyTime.fst E₃ (encList encBits)).comp hfst₅
  have hf2 := (ComputableInPolyTime.fst E₂ (encList encBits)).comp hf1
  have hf3 := (ComputableInPolyTime.fst E₁ (encList encTr)).comp hf2
  exact ⟨(ComputableInPolyTime.fst encCore encBits).comp hf3,
    (ComputableInPolyTime.snd encCore encBits).comp hf3,
    (ComputableInPolyTime.snd E₁ (encList encTr)).comp hf2,
    (ComputableInPolyTime.snd E₂ (encList encBits)).comp hf1,
    (ComputableInPolyTime.snd E₃ (encList encBits)).comp hfst₅⟩

private theorem computableInPolyTime_forkTailArg2 (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : ForkCoreArgs F × (ℕ × List Bool × List Bool) =>
        (p.1.1.1.1.1.2.2.1, (⟨p.1.1.1.1.1.2.1, p.1.1.1.1.1.1.1, p.1.1.1.1.1.1.2.1,
          p.1.1.1.1.1.1.2.2, p.1.1.1.1.1.2.2.2, p.1.1.1.1.2,
          ⟨p.1.1.1.2, p.1.1.2.take (p.2.1 - 1) ++ p.1.2.drop (p.2.1 - 1)⟩⟩ :
          SchnorrConcretePassInput)))
      (encProd (encForkTailInput F) (encProd encUnary (encProd encBits encBits)))
      (encProd F.encDesc encSchnorrConcretePassInput) := by
  let E₅ := encProd (encForkTailInput F) (encProd encUnary (encProd encBits encBits))
  obtain ⟨h0123, htape, htrs, hans, hans'⟩ := F.computableInPolyTime_forkTailArg2Projs
  have hindex : ComputableInPolyTime
      (fun p : ForkCoreArgs F × (ℕ × List Bool × List Bool) => p.2.1 - 1) E₅ encUnary := by
    fun_prop
  have htake := ComputableInPolyTime.listTakeWithInput hans hindex
  have hdrop := ComputableInPolyTime.listDropWithInput hans' hindex
  have happ := (ComputableInPolyTime.listAppend encBits).comp (htake.prod hdrop)
  obtain ⟨hd₀, hn₀, hclk₀, hq₀, hpkL₀, hpk₀⟩ := F.computableInPolyTime_forkTailCoreProjs
  exact (hd₀.comp h0123).prod (computableInPolyTime_mkConcretePassInput.comp
    ((hn₀.comp h0123).prod ((hclk₀.comp h0123).prod ((hq₀.comp h0123).prod ((hpkL₀.comp h0123).prod
      ((hpk₀.comp h0123).prod (htape.prod (htrs.prod happ))))))))

private theorem computableInPolyTime_forkTailOut (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : (ForkCoreArgs F × (ℕ × List Bool × List Bool)) × (ℕ × List Bool × List Bool) =>
        (p.1.1.1.1.1.1.2.2.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2))
      (encProd (encProd (encForkTailInput F) (encProd encUnary (encProd encBits encBits)))
        (encProd encUnary (encProd encBits encBits)))
      (encProd F.encDesc (encProd (encList encBits) (encProd (encList encBits)
        (encProd (encProd encUnary (encProd encBits encBits))
          (encProd encUnary (encProd encBits encBits)))))) := by
  let E := encForkTailInput F
  let E₅ := encProd E (encProd encUnary (encProd encBits encBits))
  let encRes := encProd encUnary (encProd encBits encBits)
  have hfst₆ := ComputableInPolyTime.fst E₅ encRes
  obtain ⟨h0123, -, -, hans, hans'⟩ := F.computableInPolyTime_forkTailArg2Projs
  obtain ⟨hd₀, _⟩ := F.computableInPolyTime_forkTailCoreProjs
  have hd := hd₀.comp (h0123.comp hfst₆)
  have hfirst := (ComputableInPolyTime.snd E encRes).comp hfst₆
  have hsecond := ComputableInPolyTime.snd E₅ encRes
  exact hd.prod ((hans.comp hfst₆).prod ((hans'.comp hfst₆).prod (hfirst.prod hsecond)))

private theorem isPPTOn_schnorrConcreteForkTail_of (F : PrimeOrderGroupFamily)
    (pass : F.Desc × SchnorrConcretePassInput → ProbComp (ℕ × List Bool × List Bool))
    (hpass : IsPPTOn (encProd F.encDesc encSchnorrConcretePassInput)
      (encProd encUnary (encProd encBits encBits)) pass) :
    IsPPTOn (encForkTailInput F) encBits fun p : ForkCoreArgs F =>
      pass (p.1.1.1.1.2.2.1,
        ⟨p.1.1.1.1.2.1, p.1.1.1.1.1.1, p.1.1.1.1.1.2.1, p.1.1.1.1.1.2.2,
          p.1.1.1.1.2.2.2, p.1.1.1.2, ⟨p.1.1.2, p.1.2⟩⟩) >>= fun first =>
      pass (p.1.1.1.1.2.2.1,
        ⟨p.1.1.1.1.2.1, p.1.1.1.1.1.1, p.1.1.1.1.1.2.1, p.1.1.1.1.1.2.2,
          p.1.1.1.1.2.2.2, p.1.1.1.2,
          ⟨p.1.1.2, p.1.2.take (first.1 - 1) ++ p.2.drop (first.1 - 1)⟩⟩) >>= fun second =>
      pure (F.schnorrForkOutput p.1.1.1.1.2.2.1 p.1.2 p.2 first second) := by
  refine IsPPTOn.bind_with (hpass.preprocess (F.computableInPolyTime_forkTailArg1)) ?_
  refine IsPPTOn.bind_with (hpass.preprocess (F.computableInPolyTime_forkTailArg2)) ?_
  exact (F.computableInPolyTime_schnorrForkOutput.comp
    (F.computableInPolyTime_forkTailOut)).isPPTOn

private theorem isPPTOn_schnorrConcreteForkTail (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn (encForkTailInput F) encBits fun p : ForkCoreArgs F =>
      F.schnorrConcreteForkPass machine p.1.1.1.1.2.2.1
        ⟨p.1.1.1.1.2.1, p.1.1.1.1.1.1, p.1.1.1.1.1.2.1, p.1.1.1.1.1.2.2,
          p.1.1.1.1.2.2.2, p.1.1.1.2, ⟨p.1.1.2, p.1.2⟩⟩ >>= fun first =>
      F.schnorrConcreteForkPass machine p.1.1.1.1.2.2.1
        ⟨p.1.1.1.1.2.1, p.1.1.1.1.1.1, p.1.1.1.1.1.2.1, p.1.1.1.1.1.2.2,
          p.1.1.1.1.2.2.2, p.1.1.1.2,
          ⟨p.1.1.2, p.1.2.take (first.1 - 1) ++ p.2.drop (first.1 - 1)⟩⟩ >>= fun second =>
      pure (F.schnorrForkOutput p.1.1.1.1.2.2.1 p.1.2 p.2 first second) :=
  F.isPPTOn_schnorrConcreteForkTail_of
    (fun x : F.Desc × SchnorrConcretePassInput => F.schnorrConcreteForkPass machine x.1 x.2)
    ((F.isPPTOn_schnorrConcreteForkPass machine).congr fun _ => rfl)

/-- `schnorrConcreteForkCore` is uniform strict PPT in its full input,
including `(clock, q, pkLen)`. -/
theorem isPPTOn_schnorrConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd (encProd encUnary (encProd encUnary encUnary)) F.encDiscreteLogInput)
      encBits (F.schnorrConcreteForkCore machine width) := by
  let E := encProd (encProd encUnary (encProd encUnary encUnary))
    (encProd encUnary (encProd F.encDesc encBits))
  have hclk : ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.1.1)
      E encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.2.1)
      E encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.2.2.1)
      E F.encDesc := by fun_prop
  have hpk : ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => a.2.2.2)
      E encBits := by fun_prop
  have hm : ComputableInPolyTime (fun a : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool) => width a.2.1)
      E encUnary := hwidth.comp hn
  have htape : IsPPTOn E encBits fun a => BitString.sampleList a.1.1 := hclk.sampleList
  refine IsPPTOn.bind_with htape ?_
  have htr0 : IsPPTOn (encProd E encBits) (encProd encBits (encProd encBits encBits))
      (fun p => F.schnorrSimulatedTranscript p.1.2.1 p.1.2.2.1 p.1.2.2.2 (width p.1.2.1)) :=
    F.isPPTOn_schnorrSimulatedTranscript (hn.comp (.fst E encBits))
      (hd.comp (.fst E encBits)) (hpk.comp (.fst E encBits)) (hm.comp (.fst E encBits))
  have htr : IsPPTOn (encProd E encBits)
      (encList (encProd encBits (encProd encBits encBits))) _ :=
    IsPPTOn.replicate htr0 (count := fun p => p.1.1.2.1 + p.1.1.2.1) (by fun_prop)
  refine IsPPTOn.bind_with htr ?_
  let encTr := encProd encBits (encProd encBits encBits)
  let E₂ := encProd (encProd E encBits) (encList encTr)
  have hfst₂ : ComputableInPolyTime (fun p : (((ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool)) ×
      List Bool) × List (List Bool × List Bool × List Bool) => p.1.1) E₂ E := by fun_prop
  have hans0 : IsPPTOn E₂ encBits (fun p => BitString.sampleList (width p.1.1.2.1)) :=
    ComputableInPolyTime.sampleList (hm.comp hfst₂)
  have hans : IsPPTOn E₂ (encList encBits) _ :=
    IsPPTOn.replicate hans0 (count := fun p => p.1.1.1.2.1 + 1) (by fun_prop)
  refine IsPPTOn.bind_with hans ?_
  let E₃ := encProd E₂ (encList encBits)
  have hfst₃ : ComputableInPolyTime (fun p : ((((ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool)) ×
      List Bool) × List (List Bool × List Bool × List Bool)) × List (List Bool) => p.1.1.1)
      E₃ E := by fun_prop
  have hans0' : IsPPTOn E₃ encBits (fun p => BitString.sampleList (width p.1.1.1.2.1)) :=
    ComputableInPolyTime.sampleList (hm.comp hfst₃)
  have hans' : IsPPTOn E₃ (encList encBits) _ :=
    IsPPTOn.replicate hans0' (count := fun p => p.1.1.1.1.2.1 + 1) (by fun_prop)
  exact IsPPTOn.bind_with hans' (F.isPPTOn_schnorrConcreteForkTail machine)

private theorem computesInTimeOn_prependConst {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (v : α) :
    ComputesInTimeOn encB (encProd encA encB)
      (fun b => 2 * (2 * (encA v).length + 3) + 2 + (2 * (encB b).length + 4))
      (fun b => pure (v, b)) := by
  let pre := delimit (encA v)
  let idBits := Function.Embedding.refl (List Bool)
  have hconst := computableInTimeAndSpace_almostConstTime (encIn := idBits) (encOut := idBits)
    (fun _ : List Bool => pre) ∅ pre (fun _ _ => rfl)
  obtain ⟨State₀, hfin₀, tm₀, htm₀⟩ := hconst.exists_no_work_tapes
  have hconst_len : ∀ e₁ e₂ : List Bool ↪ List Bool,
      almostConstTime e₁ e₂ (fun _ : List Bool => pre) ∅ pre = pre.length + 2 := by
    intro _ _; simp [almostConstTime]; omega
  let prepare := tm₀.seq (rewindInput Bool)
  let pTime := 2 * (pre.length + 2) + 2
  have hprep_run (inp : List Bool) :
      prepare.runFrom (prepare.initCfg inp) pTime = wordsCfg inp none (fun _ => []) pre := by
    have htidy := (htm₀ inp).computesTidily_seq_rewindInput
    simpa only [prepare, pTime, hconst_len, idBits, Function.Embedding.coe_refl, id_eq] using
      htidy.runFrom_initCfg_eq
  refine ⟨0, _, inferInstance,
    (MultiTapePTM.ofDeterministic prepare).seq (MultiTapePTM.ofDeterministic (tidyCopy Bool)),
    fun b => ?_⟩
  have hcopy : ∀ final ∈ (ProbComp.eval
      ((MultiTapePTM.ofDeterministic (tidyCopy Bool)).runClosedConfigFrom
        (2 * (encB b).length + 4)
        ((MultiTapePTM.ofDeterministic (tidyCopy Bool)).initialConfig (encB b)))).support,
      final.tapes.state = none := by
    intro final hfinal
    rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hfinal
    rw [hfinal]
    exact (computesTidily_tidyCopy (encB b)).runFrom_initCfg.1
  have heval := MultiTapePTM.eval_seq_prependOutput prepare
    (MultiTapePTM.ofDeterministic (tidyCopy Bool))
    (encB b) pre pTime (2 * (encB b).length + 4) (hprep_run (encB b)) hcopy
  have hhalt := MultiTapePTM.seq_prependOutput_halted prepare
    (MultiTapePTM.ofDeterministic (tidyCopy Bool))
    (encB b) pre pTime (2 * (encB b).length + 4) (hprep_run (encB b)) hcopy
  have hcopy_out : ProbComp.eval ((MultiTapePTM.ofDeterministic (tidyCopy Bool)).runClosed
      (2 * (encB b).length + 4) (encB b)) = PMF.pure (encB b) := by
    rw [MultiTapePTM.eval_runClosed_ofDeterministic]
    exact congrArg PMF.pure (computesTidily_tidyCopy (encB b)).runFrom_initCfg.2
  have hpre_len : pre.length = 2 * (encA v).length + 1 := by simp [pre, length_delimit]
  have hstep_eq : 2 * (2 * (encA v).length + 3) + 2 + (2 * (encB b).length + 4) =
      pTime + (2 * (encB b).length + 4) := by
    simp only [pTime, hpre_len]
  dsimp only
  rw [hstep_eq]
  refine ⟨?_, hhalt⟩
  rw [heval, hcopy_out, PMF.pure_map, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-- **Explicit parameter-independent runtime bound** for `schnorrConcreteForkingAdversary`:
there exist constants `(C, D)` depending only on `(machine, F, width)` such that for every
`(clock, queryBound, pkLen)`, `schnorrConcreteForkingAdversary` halts within
`C * (n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1) ^ D` steps. -/
theorem exists_computesInTimeOn_schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ C D : ℕ, ∀ clock queryBound pkLen : ℕ,
      ComputesInTimeOn F.encDiscreteLogInput encBits
        (fun (n, d, pk) =>
          C * (n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1) ^ D)
        (fun (n, d, pk) =>
          F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen n (d, pk)) := by
  obtain ⟨Tcore, hTcore, hcore⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
      (F.isPPTOn_schnorrConcreteForkCore machine hwidth)
  obtain ⟨c₀, d₀, hle₀⟩ := hTcore.exists_le
  let D := max 1 d₀
  let C := 60 * (c₀ * 10 ^ D + 1)
  refine ⟨C, D, fun clock queryBound pkLen => ?_⟩
  let encP := encProd encUnary (encProd encUnary encUnary)
  let params := (clock, queryBound, pkLen)
  have hprep := computesInTimeOn_prependConst encP
    (encProd encUnary (encProd F.encDesc encBits)) params
  have hcomp := hprep.bind hcore (fun b b' hb' => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb'
    subst hb'
    exact le_rfl)
  refine (hcomp.congr fun (n, d, pk) => by
    dsimp only [schnorrConcreteForkingAdversary, params]; rfl).mono ?_
  intro (n, d, pk)
  let L := n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1
  have hfull : (encProd encP (encProd encUnary (encProd F.encDesc encBits))
      (params, (n, d, pk))).length + 1 ≤ 10 * L := by
    enc_len [encP, params]
  have henc_p : (encP params).length = 2 * clock + 2 * queryBound + pkLen + 2 := by
    enc_len [encP, params]
  have henc_b : (encProd encUnary (encProd F.encDesc encBits) (n, d, pk)).length =
      2 * n + 2 * (F.encDesc d).length + pk.length + 2 := by
    enc_len
  have hcore_le : Tcore (params, (n, d, pk)) ≤ c₀ * 10 ^ D * L ^ D := by
    refine (hle₀ (params, (n, d, pk))).trans ?_
    calc c₀ * ((encProd encP (encProd encUnary (encProd F.encDesc encBits))
            (params, (n, d, pk))).length + 1) ^ d₀
        ≤ c₀ * ((encProd encP (encProd encUnary (encProd F.encDesc encBits))
            (params, (n, d, pk))).length + 1) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right 1 d₀))
      _ ≤ c₀ * (10 * L) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfull D)
      _ = c₀ * 10 ^ D * L ^ D := by rw [mul_pow, mul_assoc]
  have hL : 1 ≤ L ^ D := Nat.one_le_pow _ _ (by omega)
  have hLpow : L ≤ L ^ D := Nat.le_self_pow (by omega) L
  have hprep_le : 2 * (2 * (encP params).length + 3) + 2 +
      (2 * (encProd encUnary (encProd F.encDesc encBits) (n, d, pk)).length + 4) ≤ 25 * L := by
    rw [henc_p, henc_b]; omega
  have hmul : c₀ * 10 ^ D * L ^ D ≤ (c₀ * 10 ^ D + 1) * L ^ D :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h1 : 50 * L ≤ 50 * (c₀ * 10 ^ D + 1) * L ^ D := by nlinarith
  have h2 : 4 ≤ 4 * (c₀ * 10 ^ D + 1) * L ^ D := by nlinarith
  calc 2 * (2 * (2 * (encP params).length + 3) + 2 +
        (2 * (encProd encUnary (encProd F.encDesc encBits) (n, d, pk)).length + 4)) +
        Tcore (params, (n, d, pk)) + 4
      ≤ 50 * L + c₀ * 10 ^ D * L ^ D + 4 := by omega
    _ ≤ 50 * (c₀ * 10 ^ D + 1) * L ^ D + (c₀ * 10 ^ D + 1) * L ^ D +
        4 * (c₀ * 10 ^ D + 1) * L ^ D := by linarith
    _ ≤ 55 * (c₀ * 10 ^ D + 1) * L ^ D := by linarith
    _ ≤ C * L ^ D := Nat.mul_le_mul_right _ (by simp only [C]; omega)

end ConcreteAdversary

section ConcreteSecurity

/-- **The concrete forking adversary is uniform strict PPT** for any fixed
`(clock, queryBound, pkLen)`. -/
theorem isPPTOn_schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (clock queryBound pkLen : ℕ) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen
        input.1 input.2) := by
  let E := encProd encUnary (encProd F.encDesc encBits)
  have hp : ComputableInPolyTime
      (fun a : ℕ × F.Desc × List Bool => ((clock, queryBound, pkLen), a))
      E (encProd (encProd encUnary (encProd encUnary encUnary)) E) := by fun_prop
  exact ((F.isPPTOn_schnorrConcreteForkCore machine hwidth).preprocess hp).congr
    fun _ => rfl

/-- Concrete ROM EUF-CMA security error bound for Schnorr signatures with query budget `q`,
scalar-sampling parameter `n`, challenge bit-width `m`, and concrete discrete-logarithm bound
`ε_DL`: `√((q + 1) * ε_DL) + (3 * q + 1) / 2 ^ n + (2 * q ^ 2 + q + 1) / 2 ^ m`. -/
noncomputable def schnorrConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) : ℝ≥0 :=
  NNReal.sqrt ((q + 1 : ℝ≥0) * ε_DL) +
    ((3 * q + 1 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
    ((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0)

private theorem coe_schnorrConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) :
    (schnorrConcreteError q n m ε_DL : ℝ) =
      √(((q + 1 : ℕ) : ℝ) * (ε_DL : ℝ)) +
        ((3 * q + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((2 * q ^ 2 + q + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) := by
  have hsq : (NNReal.sqrt ((q + 1 : ℝ≥0) * ε_DL) : ℝ) =
      √(((q + 1 : ℕ) : ℝ) * (ε_DL : ℝ)) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (NNReal.coe_nonneg _), ← NNReal.coe_pow,
      NNReal.sq_sqrt]
    push_cast
    rfl
  simp only [schnorrConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, hsq]

private theorem eufCmaGame_schnorrWord_eq (F : PrimeOrderGroupFamily) {m : ℕ} (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString m)) :
    eufCmaGame (F.schnorrWordROMScheme d hm) A =
      (schnorrKeyGen (F.generator d)).bind fun key : ZMod (F.order d) × F.Carrier d =>
        A.coins.bind fun s =>
          ((OracleComp.interpret
              (ROMSignature.handler (F.schnorrWordROMScheme d hm) key)
              (A.forge key.2 s)).run ([], [])).bind
            (ForkingReduction.finishGame
              (FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d hm) key.2)) := by
  simp only [eufCmaGame, schnorrWordROMScheme, fiatShamir, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map]
  refine congrArg (schnorrKeyGen (F.generator d)).bind (funext fun key =>
    congrArg A.coins.bind (funext fun s =>
      congrArg (PMF.bind _) (funext fun _ => ?_)))
  simp only [ForkingReduction.finishGame, FiatShamir.check, OracleComp.interpret_map,
    OracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map, PMF.bind_map]
  rfl

private theorem handler_schnorrWord_eq_lazy (F : PrimeOrderGroupFamily) {m : ℕ} (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d) (key : ZMod (F.order d) × F.Carrier d) :
    ROMSignature.handler (F.schnorrWordROMScheme d hm) key =
      RandomOracle.lazyProgramHandler (Reply := fun _ : List Bool => List Bool × List Bool)
        (PMF.uniformOfFintype (BitString m)) (fun _ : List Bool => true)
        (fun _ h _ => Bool.noConfusion h)
        (fun _ => (F.schnorrWordSigma d hm).commit key.1 key.2)
        (fun msg ts => encProd encBits encBits (msg, ts.1))
        (fun msg ts c signed =>
          ((ts.1, (F.schnorrWordSigma d hm).respond key.1 key.2 ts.2 c), msg :: signed)) := by
  have hbeq : (@List.instBEq Bool inferInstance : BEq (List Bool)) = instBEqOfDecidableEq := by
    ext a b
    suffices h : a.beq b = decide (a = b) by simpa [BEq.beq] using h
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
        have hxy : (x == y) = decide (x = y) := by cases x <;> cases y <;> rfl
        simp [List.beq, ih, hxy]
  funext q ⟨cache, signed⟩
  cases q with
  | inl msg =>
    simp only [ROMSignature.handler, schnorrWordROMScheme, fiatShamir,
      RandomOracle.lazyProgramHandler, ↓reduceDIte, OracleComp.interpret_map,
      OracleComp.interpret_query, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ts => ?_)
    change ((StateT.run ((fun c => (ts.1, (F.schnorrWordSigma d hm).respond key.1 key.2 ts.2 c)) <$>
        ROMSignature.oracle (BitString m) (encProd encBits encBits (msg, ts.1))) cache).bind
      fun x => PMF.pure (x.1, x.2, msg :: signed)) = _
    rw [StateT.run_map, PMF.monad_map_eq_map, ← PMF.bind_pure_comp, PMF.bind_bind]
    simp only [ROMSignature.oracle, Function.comp_apply, PMF.pure_bind, StateT.run]
    rw [hbeq]
  | inr _ =>
    simp only [pmf_norm, ROMSignature.handler,
      RandomOracle.lazyProgramHandler, ROMSignature.oracle]
    rw [hbeq]
    exact (PMF.bind_pure_comp (fun x : BitString m × List (List Bool × BitString m) =>
      (x.1, x.2, signed)) _).symm

private theorem overwrite_eq_gameHandler_schnorrWord (F : PrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    {key : ZMod (F.order d) × F.Carrier d} (hkey : key.1 • F.generator d = key.2) :
    RandomOracle.overwriteProgramHandler (Reply := fun _ : List Bool => List Bool × List Bool)
        (PMF.uniformOfFintype (BitString m)) (fun _ : List Bool => true)
        (fun _ h _ => Bool.noConfusion h)
        (fun _ => (F.schnorrWordSigma d hm).commit key.1 key.2)
        (fun msg ts => encProd encBits encBits (msg, ts.1))
        (fun msg ts c signed =>
          ((ts.1, (F.schnorrWordSigma d hm).respond key.1 key.2 ts.2 c), msg :: signed)) =
      fun q st => (SigmaProtocol.simulateConversation (F.schnorrWordSimulate d hm) key.2).bind
        fun v => ForkingReduction.gameHandler
          (FiatShamir.signer (encProd encBits encBits)) v q st := by
  have hzk := F.schnorrWordSigma_specialHVZK d hm
  have hbeq : (@List.instBEq Bool inferInstance : BEq (List Bool)) = instBEqOfDecidableEq := by
    ext a b
    suffices h : a.beq b = decide (a = b) by simpa [BEq.beq] using h
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
        have hxy : (x == y) = decide (x = y) := by cases x <;> cases y <;> rfl
        simp [List.beq, ih, hxy]
  funext q ⟨cache, signed⟩
  cases q with
  | inl _ =>
    simp only [pmf_norm, RandomOracle.overwriteProgramHandler, ↓reduceDIte,
      ForkingReduction.gameHandler, FiatShamir.signer, ForkingReduction.recordGame,
      SigmaProtocol.simulateConversation, hzk.transcript_eq key.1 key.2 hkey,
      SigmaProtocol.transcript]
    rw [PMF.bind_comm]
  | inr _ =>
    simp only [RandomOracle.overwriteProgramHandler, ForkingReduction.gameHandler,
      PMF.bind_const, ROMSignature.oracle]
    rw [hbeq]

private theorem concrete_run_bind_finishGame_le (F : PrimeOrderGroupFamily) {m : ℕ} (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d) {key : ZMod (F.order d) × F.Carrier d}
    (hkey : key.1 • F.generator d = key.2)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString m))
    {q : ℕ} (hA : A.CallBounded q q) (c : A.Coins) :
    ((OracleComp.interpret (ROMSignature.handler (F.schnorrWordROMScheme d hm) key)
        (A.forge key.2 c)).run ([], [])).bind
        (ForkingReduction.finishGame
          (FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d hm) key.2)) true ≤
      ((PMF.iid (SigmaProtocol.simulateConversation (F.schnorrWordSimulate d hm) key.2)
          (q + q)).map List.ofFn).bind (fun trs =>
        ((OracleComp.interpret OracleComp.countingUniform
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm)
            A (key.2, c, trs))).run 0).map fun ((_, outcome), _) => outcome.won) true +
        (q * (q + q) : ℕ) * (F.order d : ℝ≥0∞)⁻¹ := by
  have hq : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  have hcommit : ∀ t : List Bool,
      ((F.schnorrWordSigma d hm).commit key.1 key.2).map Prod.fst t ≤
        (F.order d : ℝ≥0∞)⁻¹ := fun t => F.schnorrWordSigma_commit_map_fst_le d hm key.1 key.2 t
  have hclose :=
    RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded
      (Reply := fun _ : List Bool => List Bool × List Bool)
      (PMF.uniformOfFintype (BitString m)) (fun _ : List Bool => true)
      (fun _ h _ => Bool.noConfusion h)
      (fun _ => (F.schnorrWordSigma d hm).commit key.1 key.2)
      (fun msg ts => encProd encBits encBits (msg, ts.1))
      (fun msg ts c signed =>
        ((ts.1, (F.schnorrWordSigma d hm).respond key.1 key.2 ts.2 c), msg :: signed))
      (fun _ _ => RandomOracle.map_comp_apply_le_of_injective
        (fun _ _ h => (Prod.mk.inj ((encProd encBits encBits).injective h)).2) hcommit)
      ((hA key.2 c).1.of_le fun q' => by cases q' <;> rfl) (hA.isQueryBounded key.2 c) [] []
  rw [handler_schnorrWord_eq_lazy]
  have hle := (hclose.bind_left (ForkingReduction.finishGame
    (FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d hm) key.2))) {true}
  simp only [PMF.toOuterMeasure_apply_singleton, List.length_nil, zero_add] at hle
  refine hle.trans_eq ?_
  rw [overwrite_eq_gameHandler_schnorrWord F d hm hkey,
    ← (hA.isQueryBounded key.2 c).run_interpret_presample
      (SigmaProtocol.simulateConversation (F.schnorrWordSimulate d hm) key.2)
      (FiatShamir.signer (encProd encBits encBits)).fallback
      (ForkingReduction.gameHandler (FiatShamir.signer (encProd encBits encBits))) ([], []),
    PMF.bind_bind]
  refine congrArg (· + (q * (q + q) : ℕ) * (F.order d : ℝ≥0∞)⁻¹) ?_
  refine congrArg (fun p : PMF Bool => p true) (congrArg (PMF.bind _) (funext fun _ => ?_))
  rw [PMF.bind_map, FiatShamir.forkingProgram, ForkingReduction.map_run_program]
  rfl

private theorem concrete_word_eufCma_le_add_sqrt_fork (F : PrimeOrderGroupFamily) {n m : ℕ}
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString m))
    {q : ℕ} (hA : A.CallBounded q q) {succ : ℝ≥0∞} (hsucc : succ ≠ ⊤)
    (hfork : (Probability.Forking.fork
        ((schnorrKeyGen (F.generator d)).bind fun key : ZMod (F.order d) × F.Carrier d =>
          FiatShamir.coins (schnorrSampledSimulate n d) A (q + q) key.2)
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A))).map
        Option.isSome true ≤ succ) :
    (Game.succProbability (eufCmaGame (F.schnorrWordROMScheme d hm) A) : ℝ) ≤
      (q * (q + q) : ℕ) / (F.order d : ℝ) + ((q + q : ℕ) : ℝ) / (2 ^ n : ℝ) +
        (q + 1 : ℕ) / (2 ^ m : ℝ) + √((q + 1 : ℕ) * succ.toReal) := by
  classical
  let first := (schnorrKeyGen (F.generator d)).bind
    fun key : ZMod (F.order d) × F.Carrier d =>
      FiatShamir.coins (schnorrSampledSimulate n d) A (q + q) key.2
  let err₁ : ENNReal := (q * (q + q) : ℕ) * (F.order d : ℝ≥0∞)⁻¹
  let err₂ : ENNReal := (q + q : ℕ) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)
  have hord_ne : (F.order d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  have herr₁ : err₁ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr hord_ne)
  have herr₂ : err₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  have herr : err₁ + err₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨herr₁, herr₂⟩
  have hA' : eufCmaGame (F.schnorrWordROMScheme d hm) A true ≤
      first.bind (fun s => ((OracleComp.interpret OracleComp.countingUniform
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm)
          A s)).run 0).map fun ((_, outcome), _) => outcome.won) true + (err₁ + err₂) := by
    rw [eufCmaGame_schnorrWord_eq]
    simp only [first, FiatShamir.coins, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_le_add_const_on_support _ _ fun key hkey =>
      Probability.PMF.bind_apply_le_add_const_on_support _ _ fun c _ => ?_
    have hrun := concrete_run_bind_finishGame_le F d hm (mem_support_schnorrKeyGen hkey) A hA c
    have hsim := (((F.closeTo_simulateConversation_schnorrSampledSimulate n d hm key.2).iid
      (q + q)).map List.ofFn).bind_left (fun trs =>
        ((OracleComp.interpret OracleComp.countingUniform
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm)
            A (key.2, c, trs))).run 0).map fun ((_, outcome), _) => outcome.won) {true}
    simp only [PMF.toOuterMeasure_apply_singleton] at hsim
    calc
      _ ≤ _ + err₁ := hrun
      _ ≤ (_ + err₂) + err₁ := add_le_add_left hsim err₁
      _ = _ := by rw [add_assoc, add_comm err₂ err₁]
  have h := ForkingReduction.toReal_le_add_sqrt_fork_of_le first
    (FiatShamir.signer (encProd encBits encBits))
    (fun s => FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d hm) s.1)
    (fun _ => FiatShamir.rejectsProgrammed (encProd encBits encBits) _ _)
    (fun s => A.forge s.1 s.2.1) (fun s => s.2.2) (fun s => (hA s.1 s.2.1).2) herr hA'
    hfork hsucc
  simp only [ENNReal.toReal_add herr₁ herr₂, err₁, err₂, Game.succProbability,
    ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.coe_toReal, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h ⊢
  push_cast at h ⊢
  simp only [← div_eq_mul_inv, mul_one_div] at h
  linarith

private theorem take_append_drop_forkRunWords_concrete {q m : ℕ}
    (r : Option (Fin (q + 1)) × ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool)
      (BitString m) (List Bool)) × List (List Bool)))
    (answers answers' : Fin (q + 1) → BitString m) :
    ((List.ofFn answers).map List.ofFn).take ((forkRunWords r).1 - 1) ++
        ((List.ofFn answers').map List.ofFn).drop ((forkRunWords r).1 - 1) =
      (List.ofFn (Probability.Forking.splice (r.1.getD 0) answers answers')).map List.ofFn := by
  obtain ⟨index, _, _⟩ := r
  rw [Probability.Forking.ofFn_splice, List.map_append, List.map_take, List.map_drop]
  cases index <;> simp [forkRunWords, forkIndexCode]

private theorem onTapes_some_sound (F : PrimeOrderGroupFamily) {m q : ℕ}
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString m))
    (u : F.Carrier d) (coins : A.Coins)
    (trs : List (List Bool × BitString m × List Bool))
    (answers answers' : Fin (q + 1) → BitString m)
    (j : Fin (q + 1)) (default : BitString m)
    (hidx₁ : (OracleComp.forkingAlgorithm default (q + 1) (FiatShamir.forkingProgram
      (encProd encBits encBits) (F.schnorrWordSigma d hm) A) (u, coins, trs) answers).1 = some j)
    (hidx₂ : (OracleComp.forkingAlgorithm default (q + 1) (FiatShamir.forkingProgram
      (encProd encBits encBits) (F.schnorrWordSigma d hm) A) (u, coins, trs)
      (Probability.Forking.splice j answers answers')).1 = some j) :
    let run₁ := OracleComp.runWithAnswers default (FiatShamir.forkingProgram
      (encProd encBits encBits) (F.schnorrWordSigma d hm) A (u, coins, trs)) (List.ofFn answers)
    let run₂ := OracleComp.runWithAnswers default (FiatShamir.forkingProgram
      (encProd encBits encBits) (F.schnorrWordSigma d hm) A (u, coins, trs))
      (List.ofFn (Probability.Forking.splice j answers answers'))
    run₁.1.2.commitment = run₂.1.2.commitment ∧
      run₁.1.2.challenge = answers j ∧
      run₂.1.2.challenge = answers' j ∧
      (F.schnorrWordSigma d hm).verify u run₁.1.2.commitment run₁.1.2.challenge
        run₁.1.2.response = true ∧
      (F.schnorrWordSigma d hm).verify u run₂.1.2.commitment run₂.1.2.challenge
        run₂.1.2.response = true := by
  dsimp only
  obtain ⟨hpos₁, -⟩ := OracleComp.validIndex_eq_some hidx₁
  obtain ⟨hpos₂, -⟩ := OracleComp.validIndex_eq_some hidx₂
  obtain ⟨hq₁, hc₁, hv₁⟩ := (ForkingReduction.runWithAnswers_program default
    (FiatShamir.signer (Z := List Bool) (encProd encBits encBits))
    (FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d hm) u)
    (FiatShamir.rejectsProgrammed (encProd encBits encBits) _ u) (A.forge u coins) trs
    (List.ofFn answers) rfl).2 j hpos₁
  obtain ⟨hq₂, hc₂, hv₂⟩ := (ForkingReduction.runWithAnswers_program default
    (FiatShamir.signer (Z := List Bool) (encProd encBits encBits))
    (FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d hm) u)
    (FiatShamir.rejectsProgrammed (encProd encBits encBits) _ u) (A.forge u coins) trs
    (List.ofFn (Probability.Forking.splice j answers answers')) rfl).2 j hpos₂
  have hagree : (List.ofFn answers).take j.val =
      (List.ofFn (Probability.Forking.splice j answers answers')).take j.val := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_take, List.length_ofFn] at hi
    simp only [List.getElem_take, List.getElem_ofFn, Probability.Forking.splice]
    simp only [Fin.mk_lt_of_lt_val (by omega : i < j.val), ↓reduceIte]
  have htake := congrArg (·[j.val]?) (OracleComp.take_runWithAnswers default
    (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A
      (u, coins, trs)) hagree)
  simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] at htake
  have hpt := Option.some.inj (hq₁.symm.trans (htake.trans hq₂))
  simp only [FiatShamir.check] at hpt hv₁ hv₂
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_true,
    Option.getD_some, Probability.Forking.splice, lt_irrefl, ↓reduceIte] at hc₁ hc₂
  exact ⟨congrArg Prod.snd ((encProd encBits encBits).injective hpt),
    hc₁.symm, hc₂.symm, hv₁, hv₂⟩

private theorem schnorrForkOutput_eq_of_onTapes_some (F : PrimeOrderGroupFamily) {m q : ℕ}
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString m))
    (α : ZMod (F.order d)) (coins : A.Coins)
    (trs : List (List Bool × BitString m × List Bool))
    (answers answers' : Fin (q + 1) → BitString m)
    (j : Fin (q + 1)) (pos₁ pos₂ : Option ℕ)
    (outcome₁ outcome₂ : ForkingReduction.Outcome (List Bool) (List Bool) (BitString m) (List Bool))
    (queries₁ queries₂ : List (List Bool))
    (hon : Probability.Forking.onTapes
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m))
        (q + 1) (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A))
        (α • F.generator d, coins, trs) answers answers' =
      some (j, ((pos₁, outcome₁), queries₁), ((pos₂, outcome₂), queries₂))) :
    (ofBits (F.schnorrForkOutput d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn)
        (forkRunWords (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A)
          (α • F.generator d, coins, trs) answers))
        (forkRunWords (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A)
          (α • F.generator d, coins, trs) (Probability.Forking.splice j answers answers')))) :
        ZMod (F.order d)) = α := by
  dsimp only [Probability.Forking.onTapes] at hon
  generalize hr₁_def : OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
    (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A)
    (α • F.generator d, coins, trs) answers = r₁ at hon
  rcases r₁ with ⟨_ | j₁, ⟨pos₁', outcome₁'⟩, queries₁'⟩
  · simp at hon
  · dsimp only at hon
    generalize hr₂_def : OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
      (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A)
      (α • F.generator d, coins, trs) (Probability.Forking.splice j₁ answers answers') = r₂ at hon
    rcases r₂ with ⟨idx₂, ⟨pos₂', outcome₂'⟩, queries₂'⟩
    dsimp only at hon
    split_ifs at hon with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hon
    obtain ⟨hj_eq, -, -⟩ := hon
    subst hj_eq
    obtain ⟨hcom, hc₁, hc₂, hv₁, hv₂⟩ := onTapes_some_sound F d hm A (α • F.generator d) coins trs
      answers answers' j₁ (Classical.arbitrary _) (by rw [hr₁_def])
      (by rw [hr₂_def]; exact hcond.1)
    have hget (a : Fin (q + 1) → BitString m) :
        ((List.ofFn a).map List.ofFn).getD (forkIndexCode (some j₁) - 1) [] = List.ofFn (a j₁) := by
      simp only [forkIndexCode, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_ofFn, j₁.isLt, dite_true, Option.map_some,
        Option.getD_some]
    have hr₁_out : (OracleComp.runWithAnswers (Classical.arbitrary (BitString m))
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A
          (α • F.generator d, coins, trs)) (List.ofFn answers)).1.2 = outcome₁' :=
      congrArg (fun r => r.2.1.2) hr₁_def
    have hr₂_out : (OracleComp.runWithAnswers (Classical.arbitrary (BitString m))
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A
          (α • F.generator d, coins, trs))
        (List.ofFn (Probability.Forking.splice j₁ answers answers'))).1.2 = outcome₂' :=
      congrArg (fun r => r.2.1.2) hr₂_def
    rw [hr₁_out] at hcom hc₁ hv₁
    rw [hr₂_out] at hcom hc₂ hv₂
    have hne_list : ¬ List.ofFn (answers j₁) = List.ofFn (answers' j₁) :=
      fun h => hcond.2 (List.ofFn_injective h)
    rw [hr₂_def, hcond.1]
    simp only [schnorrForkOutput, forkRunWords, hget]
    simp only [forkIndexCode, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, true_and,
      hne_list, ↓reduceIte]
    simp only [ofBits_bits]
    have hne : outcome₁'.challenge ≠ outcome₂'.challenge := by
      rw [hc₁, hc₂]; exact hcond.2
    have hdiff : ((ofBits (List.ofFn outcome₁'.challenge) : ℕ) : ZMod (F.order d)) ≠
        ofBits (List.ofFn outcome₂'.challenge) :=
      (F.challengeEmbedding d hm).injective.ne hne
    rw [extractNat_cast hdiff]
    rw [← hcom] at hv₂
    have hss := F.smul_generator_injective d (F.schnorrWordSigma_specialSoundness d hm
      (α • F.generator d) outcome₁'.commitment outcome₁'.challenge outcome₁'.response
      outcome₂'.challenge outcome₂'.response hne hv₁ hv₂)
    simp only [schnorrWordExtract, linearExtract, smul_eq_mul] at hss
    exact hss

private theorem discreteLogGame_schnorrConcreteForkingAdversary_eq (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (n clock q pkLen : ℕ) (d : F.Desc) :
    F.discreteLogGame (fun _ => PMF.pure d)
        (F.schnorrConcreteForkingAdversary machine width clock q pkLen) n =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (BitString.uniformList clock).bind fun tape =>
          (PMF.iid (SigmaProtocol.simulateConversation (schnorrSampledSimulate n d (m := width n))
              (α • F.generator d)) (q + q)).bind fun trs =>
            (PMF.uniformOfFintype (Fin (q + 1) → BitString (width n))).bind fun answers =>
              (PMF.uniformOfFintype (Fin (q + 1) → BitString (width n))).bind fun answers' =>
                (ProbComp.eval (F.schnorrConcreteForkPass machine d
                    ⟨n, clock, q, pkLen, F.encode d (α • F.generator d), tape,
                      ⟨(List.ofFn trs).map transcriptWords,
                        (List.ofFn answers).map List.ofFn⟩⟩)).bind
                  fun first =>
                    (ProbComp.eval (F.schnorrConcreteForkPass machine d
                        ⟨n, clock, q, pkLen, F.encode d (α • F.generator d), tape,
                          ⟨(List.ofFn trs).map transcriptWords,
                            ((List.ofFn answers).map List.ofFn).take (first.1 - 1) ++
                              ((List.ofFn answers').map List.ofFn).drop (first.1 - 1)⟩⟩)).map
                      fun second => decide ((ofBits (F.schnorrForkOutput d
                        ((List.ofFn answers).map List.ofFn) ((List.ofFn answers').map List.ofFn)
                        first second) : ZMod (F.order d)) = α) := by
  simp only [discreteLogGame, schnorrConcreteForkingAdversary, schnorrConcreteForkCore,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    eval_replicate_schnorrSimulatedTranscript, ProbComp.eval_replicate_sampleList,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    PMF.bind_bind, Function.comp_def, ← PMF.bind_pure_comp]

private theorem concreteFork_le_discreteLogGame (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ) (n clock q pkLen : ℕ)
    (d : F.Desc) (hm : 2 ^ width n ≤ F.order d)
    (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) :
    let A := F.schnorrDecodedForger d
      (concreteCoinForger machine (encBitString (width n)) pkLen clock q n)
    (Probability.Forking.fork
        ((schnorrKeyGen (F.generator d)).bind fun key : ZMod (F.order d) × F.Carrier d =>
          FiatShamir.coins (schnorrSampledSimulate n d) A (q + q) key.2)
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (q + 1)
          (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A))).map
        Option.isSome true ≤
      F.discreteLogGame (fun _ => PMF.pure d)
        (F.schnorrConcreteForkingAdversary machine width clock q pkLen) n true := by
  let A := F.schnorrDecodedForger d
    (concreteCoinForger machine (encBitString (width n)) pkLen clock q n)
  let prog := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (q + 1)
    (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d hm) A)
  have hL : (Probability.Forking.fork
        ((schnorrKeyGen (F.generator d)).bind fun key : ZMod (F.order d) × F.Carrier d =>
          FiatShamir.coins (schnorrSampledSimulate n d (m := width n)) A (q + q) key.2) prog).map
        Option.isSome =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (BitString.uniformList clock).bind fun tape =>
          (PMF.iid (SigmaProtocol.simulateConversation (schnorrSampledSimulate n d (m := width n))
              (α • F.generator d)) (q + q)).bind fun trs =>
            (PMF.uniformOfFintype (Fin (q + 1) → BitString (width n))).bind fun answers =>
              (PMF.uniformOfFintype (Fin (q + 1) → BitString (width n))).bind fun answers' =>
                PMF.pure (Probability.Forking.onTapes prog (α • F.generator d, tape, List.ofFn trs)
                  answers answers').isSome := by
    simp only [Probability.Forking.fork, schnorrKeyGen, FiatShamir.coins,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.bind_bind,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map, Function.comp_def]
    rfl
  dsimp only
  rw [show (PMF.map Option.isSome (Probability.Forking.fork
      ((schnorrKeyGen (F.generator d)).bind fun key : ZMod (F.order d) × F.Carrier d =>
        FiatShamir.coins (schnorrSampledSimulate n d (m := width n)) A (q + q) key.2) prog)) =
      _ from hL, discreteLogGame_schnorrConcreteForkingAdversary_eq]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun α _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun tape htape =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun trs _ =>
        Probability.PMF.bind_apply_mono_on_support _ _ fun answers _ =>
          Probability.PMF.bind_apply_mono_on_support _ _ fun answers' _ => ?_
  obtain ⟨bs, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htape
  have hpass₁ := eval_schnorrConcreteForkPass F machine pkLen clock q n d hm (α • F.generator d)
    (hpk (α • F.generator d)) (List.ofFn bs) (by simp) (List.ofFn trs) (by simp)
    answers (Classical.arbitrary _)
  rw [hpass₁, PMF.pure_bind, take_append_drop_forkRunWords_concrete]
  have hpass₂ := eval_schnorrConcreteForkPass F machine pkLen clock q n d hm (α • F.generator d)
    (hpk (α • F.generator d)) (List.ofFn bs) (by simp) (List.ofFn trs) (by simp)
    (Probability.Forking.splice
      ((prog (α • F.generator d, List.ofFn bs, List.ofFn trs) answers).1.getD 0)
      answers answers') (Classical.arbitrary _)
  rw [hpass₂, PMF.pure_map]
  rcases hon : Probability.Forking.onTapes prog
      (α • F.generator d, List.ofFn bs, List.ofFn trs) answers answers' with
      _ | ⟨j, ⟨⟨pos₁, outcome₁⟩, queries₁⟩, ⟨⟨pos₂, outcome₂⟩, queries₂⟩⟩
  · simp
  · have hj_eq : (prog (α • F.generator d, List.ofFn bs, List.ofFn trs) answers).1.getD 0 = j := by
      simp only [Probability.Forking.onTapes] at hon
      cases h1 : (prog (α • F.generator d, List.ofFn bs, List.ofFn trs) answers).1 with
      | none => simp [h1] at hon
      | some j₁ =>
        simp only [h1] at hon
        split_ifs at hon
        simp only [Option.some.injEq, Prod.mk.injEq] at hon
        rw [hon.1]; rfl
    have heq := schnorrForkOutput_eq_of_onTapes_some F d hm A α (List.ofFn bs) (List.ofFn trs)
      answers answers' j pos₁ pos₂ outcome₁ outcome₂ queries₁ queries₂ hon
    rw [hj_eq, heq]
    simp

private theorem withinMachineTime_runOracle_eq {k : ℕ} {Control : Type}
    {machine : MultiTapePTM k Bool Control Bool} {pkLen : ℕ → ℕ} {n clock q : ℕ}
    {adv : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hadv : WithinMachineTimeAndQueries machine pkLen n (clock, q) adv)
    (pk : List Bool) (hpk : pk.length ≤ pkLen n)
    (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv n pk) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle clock (encProd encUnary encBits (n, pk))) s := by
  obtain ⟨T, hTle, hmach, _⟩ := hadv
  obtain ⟨hlaw, hhalt⟩ := hmach (n, pk) State oracle s
  have hcfg := run_interpret_runOracleConfigFrom_eq_of_halted machine oracle
    (machine.initialConfig (encProd encUnary encBits (n, pk))) (hTle pk.length hpk) s hhalt
  rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, hcfg]

private theorem keyGen_length_le_of_encode_le (F : PrimeOrderGroupFamily) (n m pkLen : ℕ)
    (d : F.Desc) (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) :
    ∀ keys ∈ (F.schnorrNativeROMScheme n d m).keyGen.support, keys.1.length ≤ pkLen := by
  intro keys hkeys
  change keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support at hkeys
  rw [F.eval_schnorrSigKeyGen] at hkeys
  obtain ⟨α, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  exact hpk (α • F.generator d)

/-- **Concrete `(t, q, ε)` ROM EUF-CMA security of Schnorr signatures for a fixed native
oracle machine.** Every `WithinMachineTimeAndQueries machine pkLen` forger succeeds against
`schnorrNativeROMScheme` with probability at most
`schnorrConcreteError q n (width n) (ε_DL n (Φ n (t, q)))`, where
`Φ n (t, q) = C * (n + (F.encDesc (description n)).length + pkLen n + t + q + pkLen n + 1) ^ D`
with constants `(C, D)` depending only on `(machine, F, width)`. -/
theorem exists_schnorrNativeROM_eufCma_concrete_of_machine (F : PrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    {pkLen : ℕ → ℕ}
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {ε_DL : ℕ → ℕ → ℝ≥0}
    (hDL : Game.SuccWithin (F.discreteLogGame (fun n => PMF.pure (description n)))
      (WithinDiscreteLogTime F description) ε_DL) :
    ∃ C D : ℕ,
      let Φ : ℕ → ℕ × ℕ → ℕ := fun n r =>
        C * (n + (F.encDesc (description n)).length + pkLen n + r.1 + r.2 + pkLen n + 1) ^ D
      Game.SuccWithin
        (fun adv n => wordEufCmaGame (encBitString (width n))
          (F.schnorrNativeROMScheme n (description n) (width n)) (adv n))
        (WithinMachineTimeAndQueries machine pkLen)
        (fun n r => schnorrConcreteError r.2 n (width n) (ε_DL n (Φ n r))) := by
  obtain ⟨C, D, htime⟩ := F.exists_computesInTimeOn_schnorrConcreteForkingAdversary machine hwidth
  refine ⟨C, D, fun n r adv hadv => ?_⟩
  rcases r with ⟨clock, q⟩
  dsimp only
  let d := description n
  let A := concreteCoinForger machine (encBitString (width n)) (pkLen n) clock q n
  let Adec := F.schnorrDecodedForger d A
  have hkg : ∀ keys ∈ (F.schnorrNativeROMScheme n d (width n)).keyGen.support,
      keys.1.length ≤ pkLen n := keyGen_length_le_of_encode_le F n (width n) (pkLen n) d (hpk n)
  obtain ⟨T, hTle, hmach, hq_bd⟩ := hadv
  have heq := wordEufCmaGame_eq_concreteCoinForger (encBitString (width n))
    (F.schnorrNativeROMScheme n d (width n)) machine hkg (adv := adv n) hq_bd
    (withinMachineTime_runOracle_eq ⟨T, hTle, hmach, hq_bd⟩)
  have hclose := F.closeTo_eufCmaGame_schnorrNativeROMScheme d n (width n) (hwq n) A
    (callBounded_concreteCoinForger machine (encBitString (width n)) (pkLen n) clock q n)
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hdl_le : Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrConcreteForkingAdversary machine width clock q (pkLen n)) n) ≤
      ε_DL n (C * (n + (F.encDesc d).length + pkLen n + clock + q + pkLen n + 1) ^ D) := by
    refine hDL n _ _ ⟨fun n' p =>
      C * (n' + (F.encDesc p.1).length + p.2.length + clock + q + pkLen n + 1) ^ D,
      fun u => ?_, (htime clock q (pkLen n)).congr (fun _ => rfl)⟩
    refine Nat.mul_le_mul_left C (Nat.pow_le_pow_left ?_ D)
    have hu := hpk n u
    dsimp only [d]
    omega
  have hfork_le := concreteFork_le_discreteLogGame F machine width n clock q (pkLen n) d (hwq n)
    (hpk n)
  have hfs := concrete_word_eufCma_le_add_sqrt_fork F d (hwq n) Adec
    (F.callBounded_schnorrDecodedForger d
      (callBounded_concreteCoinForger machine (encBitString (width n)) (pkLen n) clock q n))
    (PMF.apply_ne_top _ _) hfork_le
  have hdl_real : (F.discreteLogGame (fun _ => PMF.pure d)
      (F.schnorrConcreteForkingAdversary machine width clock q (pkLen n)) n true).toReal ≤
      (ε_DL n (C * (n + (F.encDesc d).length + pkLen n + clock + q + pkLen n + 1) ^ D) : ℝ) := by
    change (Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
      (F.schnorrConcreteForkingAdversary machine width clock q (pkLen n)) n) : ℝ) ≤ _
    exact NNReal.coe_le_coe.mpr hdl_le
  have hsqrt_le : √((q + 1 : ℕ) * (F.discreteLogGame (fun _ => PMF.pure d)
        (F.schnorrConcreteForkingAdversary machine width clock q (pkLen n)) n true).toReal) ≤
      √(((q + 1 : ℕ) : ℝ) *
        (ε_DL n (C * (n + (F.encDesc d).length + pkLen n + clock + q + pkLen n + 1) ^ D) : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdl_real (by positivity))
  have hord : ((q * (q + q) : ℕ) : ℝ) / (F.order d : ℝ) ≤ (2 * q ^ 2 : ℕ) / (2 ^ width n : ℝ) := by
    have hq_le : ((q * (q + q) : ℕ) : ℝ) ≤ ((2 * q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (show q * (q + q) ≤ 2 * q ^ 2 by nlinarith)
    exact div_le_div₀ (by positivity) hq_le (by positivity) (by exact_mod_cast hwq n)
  have hδ : ((((q + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) = (q + 1 : ℕ) / (2 ^ n : ℝ) := by
    push_cast; ring
  rw [← NNReal.coe_le_coe, heq, coe_schnorrConcreteError]
  rw [hδ] at hworld
  have hdiv_n : ((q + q : ℕ) : ℝ) / (2 ^ n : ℝ) + ((q + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) =
      ((3 * q + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
    push_cast; ring
  have hdiv_m : ((2 * q ^ 2 : ℕ) : ℝ) / (2 ^ width n : ℝ) + ((q + 1 : ℕ) : ℝ) / (2 ^ width n : ℝ) =
      ((2 * q ^ 2 + q + 1 : ℕ) : ℝ) / (2 ^ width n : ℝ) := by
    push_cast; ring
  linarith

/-- **Pointwise concrete `(t, q, ε)` ROM EUF-CMA bound for any `WithinSchnorrTimeAndQueries`
word forger.** Given a concrete discrete-logarithm bound `ε_DL` against `WithinDiscreteLogTime`,
any word forger running in time `t` and making at most `q` queries on keys of length at most
`pkLen n` has forgery probability at most `schnorrConcreteError q n (width n) (ε_DL n t_DL)`
for an explicit polynomial discrete-log runtime `t_DL = C * (...) ^ D`. -/
theorem succProbability_wordEufCmaGame_schnorrNativeROMScheme_le_concrete
    (F : PrimeOrderGroupFamily) {description : ℕ → F.Desc} {width : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    {pkLen : ℕ → ℕ}
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {ε_DL : ℕ → ℕ → ℝ≥0}
    (hDL : Game.SuccWithin (F.discreteLogGame (fun n => PMF.pure (description n)))
      (WithinDiscreteLogTime F description) ε_DL)
    {n t q : ℕ} {adv : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hadv : WithinSchnorrTimeAndQueries pkLen n (t, q) adv) :
    ∃ C D : ℕ,
      let t_DL := C * (n + (F.encDesc (description n)).length + pkLen n + t + q + pkLen n + 1) ^ D
      Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.schnorrNativeROMScheme n (description n) (width n)) (adv n)) ≤
        schnorrConcreteError q n (width n) (ε_DL n t_DL) := by
  rcases hadv with ⟨⟨T, hTle, _, k, Control, hfin, machine, hmach⟩, hq⟩
  obtain ⟨C, D, hwithin⟩ := F.exists_schnorrNativeROM_eufCma_concrete_of_machine hwidth hwq hpk
    machine hDL
  refine ⟨C, D, hwithin n (t, q) adv ⟨T, hTle, fun a State oracle s => ?_, hq⟩⟩
  simpa only [ProbOracleComp.runWith_map] using hmach a State oracle s

end ConcreteSecurity

end Cslib.Crypto.PrimeOrderGroupFamily
