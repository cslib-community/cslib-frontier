/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Iteration
-- Reads the private explicit-clock lemmas `tidy_of_inO` and `time_map_with_retained`, which state
-- tidy computability and so cannot be public in this layer, as `Capture.lean` reads
-- `Internal/Oracle/Time.lean`.
import all CslibFrontier.Computability.Probabilistic.Oracle.Time.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.EncLen

/-!
# A countdown loop of queries at an explicit clock

Library infrastructure (no cited result): a program prepares a state from its input and keeps a
framed word for later. It then repeats one round until a counter in the state is `0`: send a request
computed from the state on one channel, keep a prefix of the reply of a length computed from the
state, and update the state from the old state and the kept reply. Last, it computes its output from
the kept word and the final state. Every deterministic part is given by a `ComputableInO`
certificate. An invariant on the states reachable from a first state `s₀` bounds the cost of a round
by `round s₀` and the length of a state by `L s₀`, and on the final state reached from the prepared
state it bounds the cost of the output by `finish a`. One machine then runs the program within a
constant times `read a + (remaining s₀ + 1) (round s₀ + L s₀ + 1) + finish a + 1` steps, with `s₀`
the prepared state, and makes at most `remaining s₀` queries. As in `Capture.lean`, the loop's clock
depends only on the prepared state.


## Main definitions

* `Cslib.Probability.countdownStep`: one round.

## Main results

* `Cslib.Probability.exists_computesOracleInTimeAndQueriesOn_countdown`: the clock and the query
  count of the whole program.
-/

public section

namespace Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-- One round of a countdown loop: send `request s` on channel `op`, keep the first `limit s`
bits of the reply, and update the state from the old state and the kept bits. -/
@[expose] def countdownStep {σ Operation : Type} (op : Operation) (request : σ → List Bool)
    (limit : σ → ℕ) (update : σ × List Bool → σ) (s : σ) : FunctionOracleComp Operation σ := do
  let reply ← List.take (limit s) <$>
    ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool) (op, request s)
  pure (update (s, reply))

/-- The largest value of `g` on a word of at most `n` bits. -/
private noncomputable def replySup (n : ℕ) (g : List Bool → ℕ) : ℕ :=
  ((Finset.range (n + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Bool)).image List.ofFn).sup g

private theorem le_replySup {n : ℕ} (g : List Bool → ℕ) {r : List Bool} (h : r.length ≤ n) :
    g r ≤ replySup n g := by
  refine Finset.le_sup (f := g) ?_
  refine Finset.mem_biUnion.2 ⟨r.length, Finset.mem_range.2 (by omega), ?_⟩
  exact Finset.mem_image.2 ⟨r.get, Finset.mem_univ _, List.ofFn_get r⟩

/-- One round as a clean phase: prepare the request, keep a framed copy of the state, query,
and update. The update is charged at its largest cost over replies of at most `limit s` bits. -/
private theorem countdownStep_tidy {σ Operation : Type} [DecidableEq Operation]
    [Finite Operation] {state : σ ↪ List Bool} (op : Operation) {request : σ → List Bool}
    {limit : σ → ℕ} {update : σ × List Bool → σ} {Tq Sq : σ → ℕ}
    {Tu Su : σ × List Bool → ℕ}
    (hrequest : ComputableInO (fun s => (request s, limit s)) state (encProd encBits encUnary)
      Tq Sq)
    (hupdate : ComputableInO update (encProd state encBits) state Tu Su) :
    ∃ c, Internal.Oracle.ComputesTidilyInTimeOn state state
      (fun s => c * (Tq s + replySup (limit s) (fun r => Tu (s, r)) + (state s).length + 1))
      (countdownStep op request limit update) := by
  have hF := ComputableInO.delimit' (ComputableInO.of_eq (encIn := state)
    (encMid := encBits) (f := fun s : σ => state s) fun _ => rfl)
  obtain ⟨kp, Qp, hqp, P, cp, hPm⟩ := tidy_of_inO (Operation := Operation) hrequest
  obtain ⟨kf, Qf, hqf, F, cf, hFm⟩ := tidy_of_inO (Operation := Operation) hF
  obtain ⟨ke, Qe, hqe, E, ce, hEm⟩ := tidy_of_inO (Operation := Operation) hupdate
  obtain ⟨cq, hcq⟩ := hrequest.length_le_time
  let N := queryTakePTM op
  refine ⟨100 * (cp + cf + ce + cq + 1), inferInstance, _, _, inferInstance,
    E.tidyComp (appendPTM F (N.tidyComp P true)) true, fun s => ?_⟩
  let U := replySup (limit s) (fun r => Tu (s, r))
  let query : FunctionOracleComp Operation (List Bool) :=
    List.take (limit s) <$>
      ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool) (op, request s)
  have hprep : P.ComputesTidily (state s) (cp * (Tq s + 1))
      (encProd encBits encUnary <$>
        (pure (request s, limit s) : FunctionOracleComp Operation (List Bool × ℕ))) := by
    simpa only [map_pure] using hPm s
  have hcore := ComputesTidily.comp_encoded (encProd encBits encUnary) true hprep
    (tm₂ := N) (prog₂ := fun v => List.take v.2 <$>
      ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool) (op, v.1))
    (t₂ := 4 * (request s).length + 2 * limit s + 6)
    (fun v State oracle st st' hv => by
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hv
      obtain ⟨rfl, _⟩ := Prod.mk.inj hv
      simpa using (runsWords_queryTakePTM op (request s) (limit s) []).computesTidily_map)
  have hboth := (hFm s).append (tm₂ := N.tidyComp P true)
    (prog₂ := fun _ => query) (fun _ _ _ _ _ _ => by simpa [query] using hcore)
  let total := cf * ((state s).length + 1) +
    (5 * (cp * (Tq s + 1)) + (4 * (request s).length + 2 * limit s + 6) + 9)
  let outProg := (fun b => (s, b)) <$> query
  have hpair : (appendPTM F (N.tidyComp P true)).ComputesTidily (state s) total
      (encProd state encBits <$> outProg) := by
    simpa only [outProg, total, encBits_apply, Turing.MultiTapeTM.encBits_apply, id_eq,
      pure_bind, Functor.map_map, encProd_apply, Function.comp_def] using hboth
  have hlast := ComputesTidily.comp_encoded (encProd state encBits) true hpair
    (tm₂ := E) (prog₂ := fun ab => pure (state (update ab)))
    (t₂ := ce * (U + 1))
    (fun ab State oracle st st' hab => by
      rw [show outProg = (fun b => (s, b)) <$> query from rfl, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_map] at hab
      supp_cases hab
      refine (hEm _).mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1))
      exact le_replySup (fun r => Tu (s, r)) (List.length_take_le _ _))
  have hlen := hcq s
  simp only [encProd_apply, List.length_append, length_delimit, encBits_apply, encUnary_apply,
    List.length_replicate] at hlen
  refine (hlast.mono ?_).congr fun _ _ _ => ?_
  · dsimp only [total]
    nlinarith [Nat.zero_le (cp * Tq s), Nat.zero_le (cf * (state s).length), Nat.zero_le (ce * U),
      Nat.zero_le (cq * Tq s)]
  · simp only [outProg, query, countdownStep, bind_pure_comp, Functor.map_map]

/-- The counter's zero test as a clean phase: the word `[]` at `0`, `[true]` otherwise. -/
private theorem countdownZero_tidy {σ Operation : Type} [DecidableEq Operation]
    [Finite Operation] {state : σ ↪ List Bool} {remaining : σ → ℕ} {Tz Sz : σ → ℕ}
    (hzero : ComputableInO (fun s => decide (remaining s = 0)) state encBool Tz Sz) :
    ∃ c, Internal.Oracle.ComputesTidilyInTimeOn state encBits
      (fun s => c * (Tz s + (state s).length + 1))
      (fun s => (pure (if remaining s = 0 then [] else [true]) :
        FunctionOracleComp Operation (List Bool))) := by
  have h := ComputableInO.ite (encMid := encBits) hzero (ComputableInO.const ([] : List Bool))
    (ComputableInO.const [true])
  obtain ⟨k, Q, hQ, M, c, hM⟩ := tidy_of_inO (Operation := Operation) h
  refine ⟨2 * c, inferInstance, k, Q, hQ, M, fun x => ?_⟩
  refine ((hM x).mono ?_).congr fun State oracle s => ?_
  · split <;> nlinarith
  · simp [encBits, decide_eq_true_eq]

/-- **A countdown loop of queries at an explicit clock.** Let a program prepare a state from its
input and keep a framed word, each within `read a` steps, then run `countdownStep` until the
counter `remaining` of the state is `0`, and compute its output from the kept word and the final
state. Suppose that each round from a state with a positive counter decreases it by one, and that
an invariant `inv s₀ i s`, holding at `s₀` itself and preserved by every round with a reply of at
most `limit s` bits, bounds the cost of a round from `s` by `round s₀` (the certificates of the
request, the update and the zero test) and the length of `s` by `L s₀`, and on the final state
from the prepared state bounds the cost of the output by `finish a`. Then one machine runs the
program within a constant times `read a + (remaining s₀ + 1) (round s₀ + L s₀ + 1) + finish a + 1`
steps, with `s₀ = prepare a`, and makes at most `remaining s₀` queries. -/
theorem exists_computesOracleInTimeAndQueriesOn_countdown
    {α σ κ δ Operation : Type} [DecidableEq Operation] [Finite Operation]
    {input : α ↪ List Bool} {state : σ ↪ List Bool} {frame : κ ↪ List Bool}
    {output : δ ↪ List Bool} (op : Operation)
    {prepare : α → σ} {keep : α → κ} {request : σ → List Bool} {limit : σ → ℕ}
    {update : σ × List Bool → σ} {remaining : σ → ℕ} {post : κ × σ → δ}
    {read finish : α → ℕ} {round L : σ → ℕ}
    {Tq Sq Tz Sz : σ → ℕ} {Tu Su : σ × List Bool → ℕ} {Tp Sp : κ × σ → ℕ}
    (hprepare : ComputableInO prepare input state read read)
    (hkeep : ComputableInO (fun a => delimit (frame (keep a))) input encBits read read)
    (hrequest : ComputableInO (fun s => (request s, limit s)) state (encProd encBits encUnary)
      Tq Sq)
    (hupdate : ComputableInO update (encProd state encBits) state Tu Su)
    (hzero : ComputableInO (fun s => decide (remaining s = 0)) state encBool Tz Sz)
    (hpost : ComputableInO post (encProd frame state) output Tp Sp)
    (hne : ∀ s, state s ≠ [])
    (hdec : ∀ s reply, 0 < remaining s → reply.length ≤ limit s →
      remaining (update (s, reply)) + 1 = remaining s)
    (inv : σ → ℕ → σ → Prop) (hbase : ∀ s₀, inv s₀ 0 s₀)
    (hpreserve : ∀ s₀ i s reply, i < remaining s₀ → inv s₀ i s →
      reply.length ≤ limit s → inv s₀ (i + 1) (update (s, reply)))
    (hround : ∀ s₀ i s reply, i ≤ remaining s₀ → inv s₀ i s → reply.length ≤ limit s →
      Tq s + Tu (s, reply) + Tz s ≤ round s₀)
    (hbound : ∀ s₀ i s, i ≤ remaining s₀ → inv s₀ i s → (state s).length ≤ L s₀)
    (hfinish : ∀ a s, inv (prepare a) (remaining (prepare a)) s → Tp (keep a, s) ≤ finish a) :
    ∃ c, ComputesOracleInTimeAndQueriesOn input output
      (fun a => c * (read a + (remaining (prepare a) + 1) *
        (round (prepare a) + L (prepare a) + 1) + finish a + 1))
      (fun a => remaining (prepare a))
      (fun a => (fun s => post (keep a, s)) <$>
        OracleComp.iterate (remaining (prepare a)) (countdownStep op request limit update)
          (prepare a)) := by
  obtain ⟨cs, hs⟩ := countdownStep_tidy op hrequest hupdate
  obtain ⟨cz, hz⟩ := countdownZero_tidy (Operation := Operation) hzero
  let step := countdownStep op request limit update
  have hsupp : ∀ x y, y ∈ OracleComp.support (step x) →
      ∃ reply : List Bool, reply.length ≤ limit x ∧ y = update (x, reply) := by
    intro x y hy
    simp only [step, countdownStep] at hy
    supp_cases hy
    exact ⟨_, List.length_take_le _ _, rfl⟩
  let tRound (s₀ : σ) := (2 * cz + cs) * (3 * round s₀ + L s₀ + 1)
  have hR := Internal.Oracle.ComputesTidilyInTimeOn.iterate_to_zero hs hne hz
    (fun x hx y hy => by
      obtain ⟨reply, hl, rfl⟩ := hsupp x y hy
      exact hdec x reply hx hl)
    inv hbase
    (fun s₀ i x hi hx y hy => by
      obtain ⟨reply, hl, rfl⟩ := hsupp x y hy
      exact hpreserve s₀ i x reply hi hx hl)
    (tRound := tRound)
    (fun s₀ i x hi hx => by
      have h0 := hround s₀ i x [] hi hx (Nat.zero_le _)
      have hU : replySup (limit x) (fun r => Tu (x, r)) ≤ round s₀ :=
        Finset.sup_le fun r hr => by
          obtain ⟨k, hk, hr⟩ := Finset.mem_biUnion.1 hr
          obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hr
          have := hround s₀ i x (List.ofFn f) hi hx (by
            simp only [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
          omega
      have hb := hbound s₀ i x hi hx
      dsimp only [tRound]
      nlinarith [Nat.zero_le (cz * Tz x), Nat.zero_le (cs * Tq x)])
    (L := L) hbound
  have hfin : ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (st : State), ∀ z ∈ (ProbOracleComp.runWith oracle
        (OracleComp.iterate (remaining (prepare a)) step (prepare a)) st).support,
        Tp (keep a, z.1) ≤ finish a := by
    intro a State oracle st z hz
    have hz' := ProbOracleComp.mem_support_of_mem oracle hz
    refine hfinish a z.1 (OracleComp.iterate_invariant (step := step)
      (count := remaining (prepare a)) (initial := prepare a) (inv (prepare a))
      (hbase _) (fun i x hi hx y hy => ?_) z.1 hz')
    obtain ⟨reply, hl, rfl⟩ := hsupp x y hy
    exact hpreserve _ i x reply hi hx hl
  obtain ⟨c, hm⟩ := time_map_with_retained hR hprepare hkeep hpost hfin
  have hstepQ (x : σ) : (step x).IsQueryBounded 1 :=
    ProbOracleComp.isCostBounded_query_map_bind fun _ => OracleComp.IsCostBounded.pure _ 0
  refine ⟨c * (6 * cz + 3 * cs + 43), hm.mono fun a => ?_, fun a => ?_⟩
  · dsimp only [tRound]
    generalize remaining (prepare a) = r
    generalize round (prepare a) = q
    generalize L (prepare a) = l
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith [Nat.zero_le (r * q), Nat.zero_le (r * l), Nat.zero_le ((2 * cz + cs) * q),
      Nat.zero_le ((2 * cz + cs) * (r * q)), Nat.zero_le ((2 * cz + cs) * (r * l)),
      Nat.zero_le ((2 * cz + cs) * r), Nat.zero_le ((2 * cz + cs) * l)]
  · change ProbOracleComp.IsQueryBounded ((fun s => post (keep a, s)) <$> _) _
    rw [map_eq_bind_pure_comp]
    exact (OracleComp.IsCostBounded.iterate hstepQ _ _).bind_pure.mono (Nat.mul_one _).le

end Cslib.Probability
