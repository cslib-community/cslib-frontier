/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IVStream.Reduction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.StatelessHandler
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete time-and-query bounds for the random-IV PRF reduction

This module equips `Cslib.Crypto.ivModeToPrfDistinguisher` with explicit `(t, q, ε)` resource
preservation over `Cslib.Crypto.Game.WithinTimeAndQueries encBool`.

**Resource convention.** `Game.WithinTimeAndQueries encBool n (t, q)` bounds the adversary's
halting runtime `t` and oracle query count `q` at security parameter `n`, without charging encoded
program description size in the parameter tuple `(t, q)`. Reductions therefore quantify
existentially over fixed reduction constants outside the per-parameter advantage bound, which
supports finite concrete reductions without directly yielding uniform-machine asymptotic recovery.
For per-adversary uniform asymptotic security, see
`Cslib.Crypto.isOraclePPT_ivModeToPrfDistinguisher_blockLen` in
`CslibFrontier/Crypto/Computational/Encryption/IVStream/Reduction.lean`.

**Essential `hb` hypothesis.** Because `IsOraclePPTOn` provides only an abstract step bound for
`bodyQueries` rather than its mode-specific oracle query rate, the concrete query theorems take
`hb : ∀ w iv msg, (bodyQueries w iv msg).IsQueryBounded (msg.length / w)` explicitly.

The machine-level simulation itself is factored into
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/StatelessHandler.lean`
(`Turing.MultiTapePTM.exists_statelessHandlerSim`), keeping this file focused on instantiating that
generic stateless-handler simulator on `ivModePrfHandler`.

## Main definitions

* `Cslib.Crypto.ivModeReductionQueries`: concrete PRF/PRP query bound `q * (t / w n)` for an
  adversary within time `t` and queries `q`.
* `Cslib.Crypto.ivModeReductionTime`: concrete reduction runtime bound `t_red` polynomial in
  `(n, t, q)` with zero dependence on the target adversary's machine size.

## Main results

* `Cslib.Crypto.isQueryBounded_ivModeToPrfDistinguisher`,
  `Cslib.Crypto.isQueryBounded_ivModeToPrfDistinguisher_blockLen`: explicit query-count
  preservation under `IsQueryBounded q` and `QueriesSatisfy (·.2.length ≤ L)`.
* `Cslib.Crypto.polynomiallyBounded_ivModeReductionTime`: polynomial closure of
  `ivModeReductionTime`.
* `Cslib.Crypto.computesOracleInTime_ivModeToPrfDistinguisher_blockLen`: explicit halting-time
  machine simulation for `ivModeToPrfDistinguisher` at block width `blockLen n`.
* `Cslib.Crypto.exists_ivModeReductionSchedule`: existence of fixed body/block-width parameters for
  a concrete `(t, q)` reduction schedule.
* `Cslib.Crypto.withinTimeAndQueries_ivModeToPrfDistinguisher_blockLen`: combined concrete
  `(t, q) ↦ (t_red, q_red)` resource-mapping theorem for `Game.WithinTimeAndQueries`.
* `Cslib.Crypto.withinTimeAndQueries_ivModeToPrfDistinguisher`: specialization to block length `n`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 5.3 (printed p. 191) and Section 5.4.3.
-/

public section

namespace Cslib.Crypto

open Probability _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapePTM

/-! ### Query-count bounds -/

/-- Concrete oracle query budget of `ivModeToPrfDistinguisher`: each encryption oracle call
from a `q`-query CPA adversary that spends total length budget `t` issues at most `t / w`
PRF/PRP queries per message block of width `w`, giving `q * (t / w)` queries in total. -/
@[expose] public def ivModeReductionQueries (q t w : ℕ) : ℕ := q * (t / w)

section QueryBounds

open Cslib.Probability Cslib.Encoding

private theorem isQueryBounded_bind_word {α β : Type} {p : WordOracleComp Unit α}
    {next : α → WordOracleComp Unit β} {n m : ℕ}
    (hp : p.IsQueryBounded n) (hnext : ∀ a, (next a).IsQueryBounded m) :
    (p >>= next).IsQueryBounded (n + m) :=
  OracleComp.IsCostBounded.bind hp hnext

private theorem isQueryBounded_simulate_of_queriesSatisfy {α : Type}
    {p : Unit × List Bool → Prop} {handler : Unit × List Bool → WordOracleComp Unit (List Bool)}
    {q c : ℕ} (hc : ∀ req, p req → (handler req).IsQueryBounded c)
    {prog : WordOracleComp Unit α} (hq : prog.IsQueryBounded q)
    (hsat : prog.QueriesSatisfy p) :
    (ProbOracleComp.simulate handler prog).IsQueryBounded (q * c) := by
  induction hq with
  | pure a n =>
    rw [ProbOracleComp.simulate_pure]
    exact OracleComp.IsCostBounded.pure a (n * c)
  | liftBind u cont n _ ih =>
    change ProbOracleComp.QueriesSatisfy p (PFunctor.FreeM.liftBind u cont) at hsat
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hsat
    change ProbOracleComp.IsQueryBounded
      (ProbOracleComp.simulate handler (OracleComp.query u >>= cont))
      ((n + Sum.elim (fun _ => 0) (fun _ => 1) u) * c)
    rw [ProbOracleComp.simulate_bind]
    rcases u with coin | req
    · simp only [Sum.elim_inl, add_zero]
      rw [show n * c = 0 + n * c by omega]
      refine isQueryBounded_bind_word ?_ fun a => ih a (hsat.2 a)
      rw [ProbOracleComp.simulate.eq_1, OracleComp.substitute_query, OracleComp.sumHandler_inl]
      exact ProbOracleComp.IsQueryBounded.sample _
    · simp only [Sum.elim_inr]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      refine isQueryBounded_bind_word ?_ fun a => ih a (hsat.2 a)
      exact ProbOracleComp.simulate_query handler req ▸ hc req hsat.1

private theorem isQueryBounded_ivModeHandler_of_le
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)}
    (hb : ∀ w iv msg, (bodyQueries w iv msg).IsQueryBounded (msg.length / w))
    {w L : ℕ} (bit : Bool) (req : Unit × List Bool) (hL : req.2.length ≤ L) :
    (ivModePrfHandler bodyQueries w bit req).IsQueryBounded (L / w) := by
  unfold ivModePrfHandler
  dsimp only
  by_cases hvalid : blockPairValid w (undelimit req.2) (dropDelimited req.2) = true
  · simp only [hvalid, ↓reduceIte]
    rw [show L / w = 0 + L / w by omega]
    refine isQueryBounded_bind_word (ProbOracleComp.IsQueryBounded.sample _) fun iv => ?_
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    refine OracleComp.IsCostBounded.mono (hb w iv _) (Nat.div_le_div_right ?_)
    cases bit
    · simpa using le_trans (Turing.MultiTapeTM.length_undelimit_le _) hL
    · simpa using le_trans (Turing.MultiTapeTM.length_dropDelimited_le _) hL
  · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure [] (L / w)

/-- Concrete query bound on `ivModeToPrfDistinguisher` when invoked on `adversary w []`. -/
public theorem isQueryBounded_ivModeToPrfDistinguisher
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)}
    (hb : ∀ w iv msg, (bodyQueries w iv msg).IsQueryBounded (msg.length / w))
    {adversary : OracleDistinguisher} {bit : Bool} {w Q L : ℕ} {aux : List Bool}
    (hq : (adversary w []).IsQueryBounded Q)
    (hL : (adversary w []).QueriesSatisfy fun req => req.2.length ≤ L) :
    (ivModeToPrfDistinguisher bodyQueries adversary bit w aux).IsQueryBounded
      (ivModeReductionQueries Q L w) := by
  rw [ivModeToPrfDistinguisher_eq]
  dsimp only [ivModeReductionQueries]
  exact isQueryBounded_simulate_of_queriesSatisfy
    (fun req hreq => isQueryBounded_ivModeHandler_of_le hb bit req hreq) hq hL

/-- Block-length variant of `isQueryBounded_ivModeToPrfDistinguisher`. -/
public theorem isQueryBounded_ivModeToPrfDistinguisher_blockLen
    {blockLen : ℕ → ℕ}
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)}
    (hb : ∀ w iv msg, (bodyQueries w iv msg).IsQueryBounded (msg.length / w))
    {adversary : OracleDistinguisher} {bit : Bool} {n Q L : ℕ} {aux : List Bool}
    (hq : (adversary n []).IsQueryBounded Q)
    (hL : (adversary n []).QueriesSatisfy fun req => req.2.length ≤ L) :
    (ivModeToPrfDistinguisher bodyQueries (fun _ _ => adversary n []) bit
      (blockLen n) aux).IsQueryBounded (ivModeReductionQueries Q L (blockLen n)) :=
  isQueryBounded_ivModeToPrfDistinguisher hb (adversary := fun _ _ => adversary n [])
    (w := blockLen n) hq hL

end QueryBounds

/-! ### Explicit halting-time concrete simulation -/

section SimConcrete

open _root_.Turing Cslib.Probability Cslib.Encoding Cslib.Crypto.Game

/-- Explicit concrete reduction runtime schedule `t_red` for `ivModeToPrfDistinguisher`,
parameterized by fixed body/block-width constants `(cH, dH, cW, dW)` and evaluated at
`(n, (t, q))`. It has zero dependence on the target adversary's tape count or state space size. -/
@[expose] public def ivModeReductionTime (cH dH cW dW : ℕ) (n : ℕ) (r : ℕ × ℕ) : ℕ :=
  (2 * (cW * (n + 1) ^ dW) + 4) + (6 * n + 5 * (cW * (n + 1) ^ dW) + 15) + r.1 +
    r.2 * (1 + (7 * (cH * (2 * (cW * (n + 1) ^ dW) + r.1 + 3) ^ dH) +
      11 * r.1 + 12 * (cW * (n + 1) ^ dW) + 34))

/-- `ivModeReductionTime` is polynomially bounded along every pair of polynomially bounded
schedules `T, Q`. -/
public theorem polynomiallyBounded_ivModeReductionTime (cH dH cW dW : ℕ)
    {T Q : ℕ → ℕ} (hT : PolynomiallyBounded T) (hQ : PolynomiallyBounded Q) :
    PolynomiallyBounded (fun n => ivModeReductionTime cH dH cW dW n (T n, Q n)) := by
  unfold ivModeReductionTime
  growth_poly

private theorem ivModePair_cnt_le
    {handler : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    {kA n blk : ℕ} {StateA : Type} (MA : MultiTapePTM kA Bool StateA Unit)
    {adversary : OracleDistinguisher} {T Q : ℕ}
    {State : Type} (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State)
    (hQ : ProbOracleComp.IsQueryBounded (adversary n []) Q)
    (hMA : ∀ State' (orc : Unit × List Bool → StateT State' PMF (List Bool)) s',
      ProbOracleComp.runWith orc (encBool <$> adversary n []) s' =
        ProbOracleComp.runWith orc (MA.runOracle T (delimit (encUnary n))) s') :
    let hOracle : Unit × List Bool → StateT State PMF (List Bool) :=
      fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st
    ∀ x ∈ (ProbOracleComp.runWith (countingOracle hOracle)
        (MA.runOracleConfigFrom T (MA.initialConfig (delimit (encUnary n)))) (s, 0)).support,
      x.2.2 ≤ Q := by
  intro hOracle ⟨f, st', cnt⟩ hx
  have hcnt := hMA (State × ℕ) (countingOracle hOracle) (s, 0)
  have hm : (f.tapes.output, st', cnt) ∈ (ProbOracleComp.runWith (countingOracle hOracle)
      (MA.runOracle T (delimit (encUnary n))) (s, 0)).support := by
    rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(f, st', cnt), hx, rfl⟩
  rw [← hcnt, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hm
  obtain ⟨⟨b, sb, cb⟩, hb, heq⟩ := hm
  have hcb : cb = cnt := congrArg (fun z => z.2.2) heq
  rw [← hcb]
  exact mem_support_countingOracle_le hOracle hQ hb

private theorem ivModePair_run_eq
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)}
    {kSim kA : ℕ} {StateA StateSim : Type}
    (MA : MultiTapePTM kA Bool StateA Unit)
    (Msim : MultiTapePTM kSim Bool StateSim Unit)
    (bit : Bool) (cH dH n blk : ℕ)
    (adversary : OracleDistinguisher) (T Q : ℕ)
    (hQ : ProbOracleComp.IsQueryBounded (adversary n []) Q)
    (hMA : ∀ State (orc : Unit × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith orc (encBool <$> adversary n []) s =
          ProbOracleComp.runWith orc (MA.runOracle T (delimit (encUnary n))) s ∧
        ∀ final ∈ (ProbOracleComp.runWith orc
            (MA.runOracleConfigFrom T (MA.initialConfig (delimit (encUnary n)))) s).support,
          final.1.tapes.state = none)
    (hsim : ∀ {OracleState : Type}
        (oracle : Unit × List Bool → StateT OracleState PMF (List Bool)) (s : OracleState),
      (∀ final ∈ (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle
            (ivModePrfHandler bodyQueries blk bit ((), req.2)) st)
          (MA.runOracleConfigFrom T (MA.initialConfig (delimit (encUnary n)))) s).support,
        final.1.tapes.state = none) →
      (∀ a s' cnt, (a, (s', cnt)) ∈ (ProbOracleComp.runWith
          (countingOracle (fun req st => ProbOracleComp.runWith oracle
            (ivModePrfHandler bodyQueries blk bit ((), req.2)) st))
          (MA.runOracleConfigFrom T (MA.initialConfig (delimit (encUnary n)))) (s, 0)).support →
        cnt ≤ Q) →
      ((ProbOracleComp.runWith oracle (Msim.runOracleConfigFrom
          (statelessHandlerSimTime cH dH n blk T Q)
          (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).map
          (fun (f, s') => (f.tapes.output, s')) =
        (ProbOracleComp.runWith
          (fun req st => ProbOracleComp.runWith oracle
            (ivModePrfHandler bodyQueries blk bit ((), req.2)) st)
          (MA.runOracleConfigFrom T (MA.initialConfig (delimit (encUnary n)))) s).map
          (fun (f, s') => (f.tapes.output, s'))) ∧
      ∀ f ∈ (ProbOracleComp.runWith oracle (Msim.runOracleConfigFrom
          (statelessHandlerSimTime cH dH n blk T Q)
          (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).support,
        f.1.tapes.state = none) :
    ∀ State (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle
          (encBool <$> ivModeToPrfDistinguisher bodyQueries (fun _ _ => adversary n []) bit blk [])
          s =
        ProbOracleComp.runWith oracle
          (Msim.runOracle (statelessHandlerSimTime cH dH n blk T Q)
            (encProd encUnary encUnary (n, blk))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (Msim.runOracleConfigFrom (statelessHandlerSimTime cH dH n blk T Q)
            (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).support,
        final.1.tapes.state = none := by
  intro State oracle s
  let handler : ℕ × List Bool → WordOracleComp Unit (List Bool) :=
    fun p => ivModePrfHandler bodyQueries p.1 bit ((), p.2)
  let hOracle : Unit × List Bool → StateT State PMF (List Bool) :=
    fun req st => ProbOracleComp.runWith oracle (handler (blk, req.2)) st
  have hMA_halt := (hMA State hOracle s).2
  have hMA_law := (hMA State hOracle s).1
  have hMA_cnt := ivModePair_cnt_le (handler := handler) (blk := blk)
    MA oracle s hQ fun State' orc s' => (hMA State' orc s').1
  obtain ⟨hlawSim, hhaltSim⟩ := hsim oracle s hMA_halt fun a s' cnt hx => hMA_cnt (a, s', cnt) hx
  refine ⟨?_, hhaltSim⟩
  calc ProbOracleComp.runWith oracle
        (encBool <$>
          ivModeToPrfDistinguisher bodyQueries (fun _ _ => adversary n []) bit blk []) s
      = ProbOracleComp.runWith oracle
          (ProbOracleComp.simulate (ivModePrfHandler bodyQueries blk bit)
            (encBool <$> adversary n [])) s := by
          rw [ivModeToPrfDistinguisher_eq, ← ProbOracleComp.simulate_map]
    _ = ProbOracleComp.runWith hOracle (encBool <$> adversary n []) s := by
          have hfun : (fun req : Unit × List Bool => handler (blk, req.2)) =
              ivModePrfHandler bodyQueries blk bit := funext fun ⟨⟨⟩, _⟩ => rfl
          rw [← hfun, ProbOracleComp.runWith_simulate_eta]
    _ = ProbOracleComp.runWith hOracle (MA.runOracle T (delimit (encUnary n))) s := hMA_law
    _ = (ProbOracleComp.runWith hOracle
          (MA.runOracleConfigFrom T (MA.initialConfig (delimit (encUnary n)))) s).map
          (fun (f, s') => (f.tapes.output, s')) := by
          rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]; congr 1
    _ = (ProbOracleComp.runWith oracle
          (Msim.runOracleConfigFrom (statelessHandlerSimTime cH dH n blk T Q)
            (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).map
          (fun (f, s') => (f.tapes.output, s')) := hlawSim.symm
    _ = ProbOracleComp.runWith oracle
          (Msim.runOracle (statelessHandlerSimTime cH dH n blk T Q)
            (encProd encUnary encUnary (n, blk))) s := by
          rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]; congr 1

private theorem ivModePair_computesOracleInTimeOn_bit
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)} (bit : Bool)
    {cH dH cMax dMax : ℕ} (hc : cH ≤ cMax) (hd : dH ≤ dMax)
    (hsimGen : ∀ {c' d' : ℕ}, cH ≤ c' → dH ≤ d' →
      ∀ {kA : ℕ} {StateA : Type} [Finite StateA] (MA : MultiTapePTM kA Bool StateA Unit),
        ∃ (kSim : ℕ) (StateSim : Type) (_ : Finite StateSim)
          (Msim : MultiTapePTM kSim Bool StateSim Unit),
          ∀ {n blk tA qA : ℕ} {OracleState : Type}
            (oracle : Unit × List Bool → StateT OracleState PMF (List Bool)) (s : OracleState),
            (∀ final ∈ (ProbOracleComp.runWith
                (fun req st => ProbOracleComp.runWith oracle
                  (ivModePrfHandler bodyQueries blk bit ((), req.2)) st)
                (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) s).support,
              final.1.tapes.state = none) →
            (∀ a s' cnt, (a, (s', cnt)) ∈ (ProbOracleComp.runWith
                (countingOracle (fun req st => ProbOracleComp.runWith oracle
                  (ivModePrfHandler bodyQueries blk bit ((), req.2)) st))
                (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n))))
                (s, 0)).support →
              cnt ≤ qA) →
            ((ProbOracleComp.runWith oracle (Msim.runOracleConfigFrom
                (statelessHandlerSimTime c' d' n blk tA qA)
                (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).map
                (fun (f, s') => (f.tapes.output, s')) =
              (ProbOracleComp.runWith
                (fun req st => ProbOracleComp.runWith oracle
                  (ivModePrfHandler bodyQueries blk bit ((), req.2)) st)
                (MA.runOracleConfigFrom tA (MA.initialConfig (delimit (encUnary n)))) s).map
                (fun (f, s') => (f.tapes.output, s'))) ∧
            ∀ f ∈ (ProbOracleComp.runWith oracle (Msim.runOracleConfigFrom
                (statelessHandlerSimTime c' d' n blk tA qA)
                (Msim.initialConfig (encProd encUnary encUnary (n, blk)))) s).support,
              f.1.tapes.state = none)
    (adversary : OracleDistinguisher) (T : ℕ → ℕ → ℕ) (Q : ℕ → ℕ)
    (hT : ComputesOracleInTime encBool T adversary)
    (hQ : ∀ n, (adversary n []).IsQueryBounded (Q n)) :
    ComputesOracleInTimeOn (encProd encUnary encUnary) encBool
      (fun p => statelessHandlerSimTime cMax dMax p.1 p.2 (T p.1 0) (Q p.1))
      (fun p =>
        ivModeToPrfDistinguisher bodyQueries (fun _ _ => adversary p.1 []) bit p.2 []) := by
  obtain ⟨_, kA, StateA, hfinA, MA, hMA⟩ := hT
  obtain ⟨kSim, StateSim, hfinSim, Msim, hsim⟩ := hsimGen hc hd MA
  refine ⟨inferInstance, kSim, StateSim, hfinSim, Msim, ?_⟩
  intro ⟨n, blk⟩ State oracle s
  have hMA_run : ∀ State' (orc : Unit × List Bool → StateT State' PMF (List Bool)) s',
      ProbOracleComp.runWith orc (encBool <$> adversary n []) s' =
          ProbOracleComp.runWith orc (MA.runOracle (T n 0) (delimit (encUnary n))) s' ∧
        ∀ final ∈ (ProbOracleComp.runWith orc
            (MA.runOracleConfigFrom (T n 0) (MA.initialConfig (delimit (encUnary n)))) s').support,
          final.1.tapes.state = none := by
    intro State' orc s'
    have h0 := hMA (n, []) State' orc s'
    dsimp only at h0
    simp only [List.length_nil] at h0
    have hMA_in : encProd encUnary MultiTapeTM.encBits (n, []) = delimit (encUnary n) := by
      simp [Cslib.Encoding.encProd_apply, MultiTapeTM.encBits]
    refine ⟨by simpa only [hMA_in] using h0.1, ?_⟩
    let P : List Bool → Prop := fun inp => ∀ final ∈ (ProbOracleComp.runWith orc
        (MA.runOracleConfigFrom (T n 0) (MA.initialConfig inp)) s').support,
      final.1.tapes.state = none
    exact (congrArg P hMA_in).mp h0.2
  exact ivModePair_run_eq MA Msim bit cMax dMax n blk adversary (T n 0) (Q n) (hQ n)
    hMA_run (fun oracle' s' hhalt hcnt => hsim oracle' s' hhalt hcnt) State oracle s

private theorem ivModePair_computesOracleInTimeOn
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)}
    (hbody : IsOraclePPTOn (encKeyedInput Cslib.Encoding.encBits) Cslib.Encoding.encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => bodyQueries n iv msg)) :
    ∃ cH dH : ℕ, ∀ (bit : Bool) (adversary : OracleDistinguisher) (T : ℕ → ℕ → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTime encBool T adversary →
      (∀ n, (adversary n []).IsQueryBounded (Q n)) →
      ComputesOracleInTimeOn (encProd encUnary encUnary) encBool
        (fun p => statelessHandlerSimTime cH dH p.1 p.2 (T p.1 0) (Q p.1))
        (fun p =>
          ivModeToPrfDistinguisher bodyQueries (fun _ _ => adversary p.1 []) bit p.2 []) := by
  obtain ⟨cH0, dH0, hsim0⟩ := exists_statelessHandlerSim (isOraclePPTOn_ivModeHandler hbody false)
  obtain ⟨cH1, dH1, hsim1⟩ := exists_statelessHandlerSim (isOraclePPTOn_ivModeHandler hbody true)
  refine ⟨max cH0 cH1, max dH0 dH1, fun bit adversary T Q hT hQ => ?_⟩
  cases bit
  · exact ivModePair_computesOracleInTimeOn_bit false
      (le_max_left cH0 cH1) (le_max_left dH0 dH1) hsim0 adversary T Q hT hQ
  · exact ivModePair_computesOracleInTimeOn_bit true
      (le_max_right cH0 cH1) (le_max_right dH0 dH1) hsim1 adversary T Q hT hQ

/-- Concrete halting-time machine realization for `ivModeToPrfDistinguisher` at unary
polynomial-time block width `blockLen`. -/
public theorem computesOracleInTime_ivModeToPrfDistinguisher_blockLen
    {blockLen : ℕ → ℕ} (hblock : ComputableInPolyTime blockLen encUnary encUnary)
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)}
    (hbody : IsOraclePPTOn (encKeyedInput Cslib.Encoding.encBits) Cslib.Encoding.encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => bodyQueries n iv msg)) :
    ∃ cH dH cW dW : ℕ, ∀ (bit : Bool) (adversary : OracleDistinguisher) (T : ℕ → ℕ → ℕ)
      (Q : ℕ → ℕ),
      ComputesOracleInTime encBool T adversary →
      (∀ n, (adversary n []).IsQueryBounded (Q n)) →
      ComputesOracleInTime encBool
        (fun n m =>
          let blk := cW * (n + 1) ^ dW
          let tH := cH * (2 * blk + T n 0 + 3) ^ dH
          2 * (cW * (n + m + 1) ^ dW) + (6 * n + 5 * blk + 15) + T n 0 +
            Q n * (1 + (7 * tH + 11 * T n 0 + 12 * blk + 34)) + 4)
        fun n aux =>
          ivModeToPrfDistinguisher bodyQueries (fun _ _ => adversary n []) bit
            (blockLen n) aux := by
  obtain ⟨cH, dH, hpair⟩ := ivModePair_computesOracleInTimeOn hbody
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, blockLen p.1))
      (encProd encUnary Cslib.Encoding.encBits) (encProd encUnary encUnary) := by fun_prop
  obtain ⟨tw, sw, htw, -, hcw⟩ := hprep
  obtain ⟨ctw, dtw, htw_le⟩ := polynomiallyBounded_iff_le.mp htw
  refine ⟨cH, dH, ctw * 3 ^ dtw, dtw, fun bit adversary T Q hT hQ => ?_⟩
  have hpre := (hpair bit adversary T Q hT hQ).preprocess hcw
  refine (hpre.mono fun ⟨n, aux⟩ => ?_).congr fun ⟨n, aux⟩ State oracle s => by
    simp only [ivModeToPrfDistinguisher_eq]
  have htw_bound : tw (encProd encUnary Cslib.Encoding.encBits (n, aux)).length ≤
      ctw * 3 ^ dtw * (n + aux.length + 1) ^ dtw := by
    have hlen :
        (encProd encUnary Cslib.Encoding.encBits (n, aux)).length + 1 ≤
          3 * (n + aux.length + 1) := by
      simp [Cslib.Encoding.encProd_apply, encUnary_apply, Cslib.Encoding.encBits_apply,
        length_delimit]
      omega
    calc tw (encProd encUnary Cslib.Encoding.encBits (n, aux)).length
        ≤ ctw * ((encProd encUnary Cslib.Encoding.encBits (n, aux)).length + 1) ^ dtw := htw_le _
      _ ≤ ctw * (3 * (n + aux.length + 1)) ^ dtw :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _)
      _ = ctw * 3 ^ dtw * (n + aux.length + 1) ^ dtw := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hblk_bound : blockLen n ≤ ctw * 3 ^ dtw * (n + 1) ^ dtw := by
    have hlen_out :
        2 * n + 1 + blockLen n = (encProd encUnary encUnary (n, blockLen n)).length := by
      simp [Cslib.Encoding.encProd_apply, encUnary_apply, length_delimit]
    have hlen_in :
        (encProd encUnary Cslib.Encoding.encBits (n, [])).length + 1 ≤ 3 * (n + 1) := by
      simp [Cslib.Encoding.encProd_apply, encUnary_apply, Cslib.Encoding.encBits_apply,
        length_delimit]
      omega
    have hle := hcw.length_le (n, [])
    dsimp only at hle
    calc blockLen n ≤ (encProd encUnary encUnary (n, blockLen n)).length := by omega
      _ ≤ tw (encProd encUnary Cslib.Encoding.encBits (n, [])).length := hle
      _ ≤ ctw * ((encProd encUnary Cslib.Encoding.encBits (n, [])).length + 1) ^ dtw := htw_le _
      _ ≤ ctw * (3 * (n + 1)) ^ dtw := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_in _)
      _ = ctw * 3 ^ dtw * (n + 1) ^ dtw := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hsim := statelessHandlerSimTime_mono (cH := cH) (dH := dH) (n := n)
    (t₁ := T n 0) (t₂ := T n 0) (q₁ := Q n) (q₂ := Q n) hblk_bound le_rfl le_rfl
  dsimp only [statelessHandlerSimTime, statelessHandlerQueryPhaseBound] at hsim ⊢
  omega

/-- Concrete existence of fixed body/block-width schedule parameters `(cH, dH, cW, dW)` for
`ivModeToPrfDistinguisher` over `Game.WithinTimeAndQueries`. -/
public theorem exists_ivModeReductionSchedule
    {blockLen : ℕ → ℕ} (hblock : ComputableInPolyTime blockLen encUnary encUnary)
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)}
    (hbody : IsOraclePPTOn (encKeyedInput Cslib.Encoding.encBits) Cslib.Encoding.encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => bodyQueries n iv msg)) :
    ∃ cH dH cW dW : ℕ, ∀ (bit : Bool) (adversary : OracleDistinguisher) (n t q : ℕ),
      WithinTimeAndQueries encBool n (t, q) adversary →
      WithinOracleTime encBool n (ivModeReductionTime cH dH cW dW n (t, q))
        fun n' aux =>
          ivModeToPrfDistinguisher bodyQueries (fun _ _ => adversary n' []) bit
            (blockLen n') aux := by
  obtain ⟨cH, dH, cW, dW, hcomp⟩ :=
    computesOracleInTime_ivModeToPrfDistinguisher_blockLen hblock hbody
  refine ⟨cH, dH, cW, dW, fun bit adversary n t q ⟨ht, hq⟩ => ?_⟩
  obtain ⟨T, hTn, hTcomp⟩ := withinOracleTime_iff.mp ht
  let Qsched : ℕ → ℕ := fun m => if m = n then q else T m 0
  have hQsched : ∀ m, (adversary m []).IsQueryBounded (Qsched m) := fun m => by
    by_cases hm : m = n
    · subst hm; simpa [Qsched, WithinQueries] using hq
    · simpa [Qsched, hm] using hTcomp.isQueryBounded m []
  refine withinOracleTime_iff.mpr ⟨_, ?_, hcomp bit adversary T Qsched hTcomp hQsched⟩
  dsimp only [ivModeReductionTime, Qsched]
  simp only [↓reduceIte, add_zero]
  have hTn0 : T n 0 ≤ t := hTn
  have hmul : q * (1 + (7 * (cH * (2 * (cW * (n + 1) ^ dW) + T n 0 + 3) ^ dH) +
        11 * T n 0 + 12 * (cW * (n + 1) ^ dW) + 34)) ≤
      q * (1 + (7 * (cH * (2 * (cW * (n + 1) ^ dW) + t + 3) ^ dH) +
        11 * t + 12 * (cW * (n + 1) ^ dW) + 34)) := by gcongr
  omega

/-- **Concrete `(t, q)` resource transfer for `ivModeToPrfDistinguisher` at block width
`blockLen`.** Given `WithinTimeAndQueries encBool n (t, q) adversary`, the reduction satisfies
`WithinTimeAndQueries encBool n (ivModeReductionTime cH dH cW dW n (t, q),
ivModeReductionQueries q t (blockLen n))`. -/
public theorem withinTimeAndQueries_ivModeToPrfDistinguisher_blockLen
    {blockLen : ℕ → ℕ} (hblock : ComputableInPolyTime blockLen encUnary encUnary)
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)}
    (hb : ∀ w iv msg, (bodyQueries w iv msg).IsQueryBounded (msg.length / w))
    (hbody : IsOraclePPTOn (encKeyedInput Cslib.Encoding.encBits) Cslib.Encoding.encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => bodyQueries n iv msg)) :
    ∃ cH dH cW dW : ℕ, ∀ (bit : Bool) (adversary : OracleDistinguisher) (n t q : ℕ),
      WithinTimeAndQueries encBool n (t, q) adversary →
      WithinTimeAndQueries encBool n
        (ivModeReductionTime cH dH cW dW n (t, q), ivModeReductionQueries q t (blockLen n))
        fun n' aux =>
          ivModeToPrfDistinguisher bodyQueries (fun _ _ => adversary n' []) bit
            (blockLen n') aux := by
  obtain ⟨cH, dH, cW, dW, htime⟩ := exists_ivModeReductionSchedule hblock hbody
  refine ⟨cH, dH, cW, dW, fun bit adversary n t q hw => ⟨htime bit adversary n t q hw, ?_⟩⟩
  obtain ⟨T, hTn, hTcomp⟩ := withinOracleTime_iff.mp hw.1
  have hqb : (adversary n []).IsQueryBounded q := hw.2
  have hsat : (adversary n []).QueriesSatisfy fun req => req.2.length ≤ t :=
    (hTcomp.on.query_bounds (n, [])).2.mono fun req hreq => hreq.trans hTn
  exact isQueryBounded_ivModeToPrfDistinguisher_blockLen hb hqb hsat

/-- **Concrete `(t, q)` resource transfer for `ivModeToPrfDistinguisher` at block width `n`.** -/
public theorem withinTimeAndQueries_ivModeToPrfDistinguisher
    {bodyQueries : ℕ → List Bool → List Bool → WordOracleComp Unit (List Bool)}
    (hb : ∀ w iv msg, (bodyQueries w iv msg).IsQueryBounded (msg.length / w))
    (hbody : IsOraclePPTOn (encKeyedInput Cslib.Encoding.encBits) Cslib.Encoding.encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => bodyQueries n iv msg)) :
    ∃ cH dH cW dW : ℕ, ∀ (bit : Bool) (adversary : OracleDistinguisher) (n t q : ℕ),
      WithinTimeAndQueries encBool n (t, q) adversary →
      WithinTimeAndQueries encBool n
        (ivModeReductionTime cH dH cW dW n (t, q), ivModeReductionQueries q t n)
        (ivModeToPrfDistinguisher bodyQueries adversary bit) := by
  obtain ⟨cH, dH, cW, dW, h⟩ :=
    withinTimeAndQueries_ivModeToPrfDistinguisher_blockLen ComputableInPolyTime.id' hb hbody
  refine ⟨cH, dH, cW, dW, fun bit adversary n t q hw => ?_⟩
  have hblk := h bit adversary n t q hw
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hTle, hTcomp⟩ := withinOracleTime_iff.mp hblk.1
    refine withinOracleTime_iff.mpr ⟨T, hTle, hTcomp.congr fun n' aux State oracle s => ?_⟩
    simp only [ivModeToPrfDistinguisher_eq]
  · simpa only [WithinQueries, ivModeToPrfDistinguisher_eq] using hblk.2

end SimConcrete

end Cslib.Crypto
