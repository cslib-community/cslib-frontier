/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.HigherType.FunctionOracleMachine
import CslibFrontier.Computability.Complexity.NatCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Type-2 polynomial-time computability and functional composition

This module develops deterministic type-2 polynomial-time computability for functionals
`Φ : (ℕ → ℕ) → ℕ → ℕ`, following Kapron and Cook [KapronCook1996] and Kawamura and Cook
[KawamuraCook2012]. Building on second-order polynomials
(`CslibFrontier/Computability/Complexity/HigherType/SecondOrderPoly.lean`) and deterministic
function-oracle machines with output-length-dependent query costs
(`CslibFrontier/Computability/Complexity/HigherType/FunctionOracleMachine.lean`), a functional `Φ`
belongs to `Cslib.Complexity.HigherType.Type2PolyTime` when some function-oracle machine computes
`Φ(f, x)` within operational cost `P(|f|, |x|)` for a second-order polynomial `P`.

## Main definitions

* `Cslib.Complexity.HigherType.Type2PolyTime`: type-2 functionals `(ℕ → ℕ) → ℕ → ℕ` computable by
  a deterministic function-oracle machine within a second-order polynomial cost bound `P(|f|, |x|)`.
* `Cslib.Complexity.HigherType.iterOracle`: unbounded oracle iteration `f^[x.size] x`.

## Main results

* `Cslib.Complexity.HigherType.Type2PolyTime.exists_size_bound`,
  `Cslib.Complexity.HigherType.Type2PolyTime.exists_oracleLength_bound`: second-order polynomial
  output-length and induced oracle-length bounds.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.exists_first_halt`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.initialRunState_cost_le`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.simulate_embedded_until_halt`: reusable
  embedded-subroutine simulation and cost-transfer theorems for composite oracle machines.
* `Cslib.Complexity.HigherType.Type2PolyTime.of_polyTime`,
  `Cslib.Complexity.HigherType.Type2PolyTime.id`,
  `Cslib.Complexity.HigherType.Type2PolyTime.const`,
  `Cslib.Complexity.HigherType.Type2PolyTime.oracleApply`: base polynomial-time and
  oracle-application generators.
* `Cslib.Complexity.HigherType.Type2PolyTime.comp`,
  `Cslib.Complexity.HigherType.Type2PolyTime.pair`,
  `Cslib.Complexity.HigherType.Type2PolyTime.compOracle`: closure under first-order composition,
  Cantor pairing, and type-2 oracle substitution `(f, x) ↦ Φ (Ψ f) x`.
* `Cslib.Complexity.HigherType.type2PolyTime_constOracle_iff_computableInPolyTime`: exact
  equivalence with `Turing.MultiTapeTM.ComputableInPolyTime` on oracle-independent functions.
* `Cslib.Complexity.HigherType.Type2PolyTime.collapse_of_oracleLength_le`,
  `Cslib.Complexity.HigherType.Type2PolyTime.collapse_boolOracle`: uniform ordinary polynomial
  cost collapse on uniformly length-bounded and Boolean (`ℕ → Bool`) oracles.
* `Cslib.Complexity.HigherType.not_type2PolyTime_iterOracle`: unbounded oracle iteration
  `f^[x.size] x` is not computable in type-2 polynomial time.

## References

* [B. M. Kapron and S. A. Cook, *A New Characterization of Type-2 Feasibility*][KapronCook1996]
* [A. Kawamura and S. A. Cook, *Complexity Theory for Operators in Analysis*][KawamuraCook2012]
-/

public section

namespace Cslib.Complexity.HigherType

open Turing Turing.MultiTapeTM

/-! ### Type-2 polynomial time and subroutine simulation helpers -/

/-- A type-2 functional `Φ : (ℕ → ℕ) → ℕ → ℕ` is computable in **type-2 polynomial time** if some
deterministic function-oracle machine `M` computes `Φ` within a second-order polynomial operational
cost bound `P(|f|, |x|)` [KapronCook1996], [KawamuraCook2012]. -/
@[expose] def Type2PolyTime (Φ : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∃ (State : Type) (M : FunctionOracleMachine State) (P : SecondOrderPoly),
    M.ComputesInCost Φ P

theorem Type2PolyTime.congr {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ} (h : Type2PolyTime Φ)
    (heq : ∀ f x, Φ f x = Ψ f x) : Type2PolyTime Ψ := by
  obtain ⟨State, M, P, hM⟩ := h
  exact ⟨State, M, P, fun f x => by simpa only [heq f x] using hM f x⟩

/-- Every type-2 polynomial-time functional has output bit-length bounded by a second-order
polynomial in `(|f|, |x|)`. -/
theorem Type2PolyTime.exists_size_bound {Φ : (ℕ → ℕ) → ℕ → ℕ} (h : Type2PolyTime Φ) :
    ∃ P : SecondOrderPoly, ∀ f x, (Φ f x).size ≤ P.eval (oracleLength f) x.size := by
  obtain ⟨State, M, P, hM⟩ := h
  refine ⟨P, fun f x => ?_⟩
  obtain ⟨fuel, hcur, hcost⟩ := hM f x
  exact (M.output_size_le_cost f hcur).trans hcost

/-- The length function of `Φ f` is bounded pointwise by a second-order polynomial in `|f|`. -/
theorem Type2PolyTime.exists_oracleLength_bound {Φ : (ℕ → ℕ) → ℕ → ℕ} (h : Type2PolyTime Φ) :
    ∃ P : SecondOrderPoly, ∀ f n, oracleLength (Φ f) n ≤ P.eval (oracleLength f) n := by
  obtain ⟨P, hP⟩ := h.exists_size_bound
  refine ⟨P, fun f n => (oracleLength_le_iff (Φ f) n _).mpr fun x hx => ?_⟩
  exact (hP f x).trans (P.eval_mono_nat (oracleLength_mono f) hx)

/-- Extract the first halting transition of a halting run of `M`. -/
theorem FunctionOracleMachine.exists_first_halt {State : Type} (M : FunctionOracleMachine State)
    (f : ℕ → ℕ) {fuel x out : ℕ} (hcur : (M.run f fuel x).current = .inr out) :
    ∃ k s,
      (M.run f k x).current = .inl s ∧
      M.step s = .halt out ∧
      (M.run f (k + 1) x).current = .inr out ∧
      (M.run f (k + 1) x).cost ≤ (M.run f fuel x).cost ∧
      k + 1 ≤ (M.run f (k + 1) x).cost := by
  induction fuel with
  | zero =>
    simp [FunctionOracleMachine.run, FunctionOracleMachine.initialRunState] at hcur
  | succ k ih =>
    cases hk : (M.run f k x).current with
    | inr out' =>
      have hsame : M.run f (k + 1) x = M.run f k x := by
        rw [M.run_succ, M.stepRunState_halted f hk]
      rw [hsame, hk] at hcur
      obtain ⟨j, s, hj, hstep, hj1, hcost, hjle⟩ := ih (hk.trans hcur)
      exact ⟨j, s, hj, hstep, hj1, hcost.trans (by rw [hsame]), hjle⟩
    | inl s =>
      have hsucc := M.run_succ f k x
      cases hact : M.step s with
      | compute next =>
        rw [hsucc, M.stepRunState_compute f hk hact] at hcur
        cases hcur
      | query arg r =>
        rw [hsucc, M.stepRunState_query f hk hact] at hcur
        cases hcur
      | halt out' =>
        rw [hsucc, M.stepRunState_halt f hk hact] at hcur
        have hout : out' = out := Sum.inr.inj hcur
        subst hout
        have hstep_eq : (M.run f k x).steps = k :=
          M.steps_run_eq_of_not_halted f (by simp [hk])
        have hinv := (M.costInvariant_run f (k + 1) x).steps_le
        have hsteps_k1 : (M.run f (k + 1) x).steps = k + 1 := by
          rw [M.run_succ, M.stepRunState_halt f hk hact]
          dsimp only
          omega
        refine ⟨k, s, hk, hact, ?_, le_rfl, by omega⟩
        rw [M.run_succ, M.stepRunState_halt f hk hact]

private theorem exists_inl_of_run_succ_inl {State : Type} (M : FunctionOracleMachine State)
    (f : ℕ → ℕ) {k x : ℕ} {s' : State} (hs' : (M.run f (k + 1) x).current = .inl s') :
    ∃ s, (M.run f k x).current = .inl s := by
  cases hcur : (M.run f k x).current with
  | inl s => exact ⟨s, rfl⟩
  | inr _ =>
    rw [M.run_succ, M.stepRunState_halted f hcur, hcur] at hs'
    cases hs'

theorem FunctionOracleMachine.initialRunState_cost_le {State : Type}
    (M : FunctionOracleMachine State)
    (f : ℕ → ℕ) {fuel x B : ℕ} (hcost : (M.run f fuel x).cost ≤ B) :
    x.size + (M.encState (M.init x)).length + 1 ≤ B := by
  have h := (M.cost_mono_runFrom f (Nat.zero_le fuel) (M.initialRunState x)).trans hcost
  simpa only [FunctionOracleMachine.runFrom_zero, FunctionOracleMachine.initialRunState] using h

/-- Generic embedded-subroutine simulation lemma: if `BigM` embeds `M` via `embed` with affine
state-encoding overhead `(A, K)`, preserving `.compute` and `.query`/`.resume` transitions, then
`k` non-halting steps of `M` are simulated step-for-step by `BigM` with bounded cost overhead. -/
theorem FunctionOracleMachine.simulate_embedded_phase {S BigS : Type}
    (M : FunctionOracleMachine S) (BigM : FunctionOracleMachine BigS)
    (embed : S → BigS) (A K : ℕ) (hA : 1 ≤ A)
    (hcomp : ∀ s next, M.step s = .compute next → BigM.step (embed s) = .compute (embed next))
    (hquery : ∀ s arg r, M.step s = .query arg r →
      BigM.step (embed s) = .query arg (embed r) ∧
      ∀ ans, BigM.resume (embed r) ans = embed (M.resume r ans))
    (hlen : ∀ s, (BigM.encState (embed s)).length ≤ A * (M.encState s).length + K)
    (f : ℕ → ℕ) (x : ℕ) (rs₀ : RunState BigS)
    (hinit : rs₀.current = .inl (embed (M.init x))) :
    ∀ k s, (M.run f k x).current = .inl s →
      (BigM.runFrom f k rs₀).current = .inl (embed s) ∧
      (BigM.runFrom f k rs₀).cost ≤
        rs₀.cost + A * ((M.run f k x).cost - (M.initialRunState x).cost) + 3 * K * k := by
  intro k
  induction k with
  | zero =>
    intro s hs
    simp only [FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero,
      FunctionOracleMachine.initialRunState, Sum.inl.injEq] at hs
    subst hs
    exact ⟨hinit, by simp⟩
  | succ k ih =>
    intro s' hs'
    obtain ⟨s, hs⟩ := exists_inl_of_run_succ_inl M f hs'
    obtain ⟨hbig_cur, hbig_cost⟩ := ih s hs
    have hinit_le : (M.initialRunState x).cost ≤ (M.run f k x).cost :=
      M.cost_mono_runFrom f (Nat.zero_le k) (M.initialRunState x)
    have hbig_succ := BigM.runFrom_succ f k rs₀
    have hm_succ := M.run_succ f k x
    cases hact : M.step s with
    | halt out =>
      rw [hm_succ, M.stepRunState_halt f hs hact] at hs'
      cases hs'
    | compute next =>
      rw [hm_succ, M.stepRunState_compute f hs hact] at hs'
      have hnext : next = s' := Sum.inl.inj hs'
      subst hnext
      have hbact := hcomp s next hact
      rw [hbig_succ, BigM.stepRunState_compute f hbig_cur hbact]
      refine ⟨rfl, ?_⟩
      dsimp only
      have hl1 := hlen s
      have hl2 := hlen next
      rw [hm_succ, M.stepRunState_compute f hs hact]
      dsimp only
      have hsub :
          (M.run f k x).cost + (M.encState s).length + (M.encState next).length + 1 -
            (M.initialRunState x).cost =
          ((M.run f k x).cost - (M.initialRunState x).cost) +
            ((M.encState s).length + (M.encState next).length + 1) := by omega
      rw [hsub, Nat.mul_add]
      have h2 : A * (M.encState s).length + A * (M.encState next).length + 1 ≤
          A * ((M.encState s).length + (M.encState next).length + 1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      have h3 : 3 * K * (k + 1) = 3 * K * k + 3 * K := by ring
      omega
    | query arg r =>
      rw [hm_succ, M.stepRunState_query f hs hact] at hs'
      have hnext : M.resume r (f arg) = s' := Sum.inl.inj hs'
      subst hnext
      obtain ⟨hbact, hbres⟩ := hquery s arg r hact
      rw [hbig_succ, BigM.stepRunState_query f hbig_cur hbact, hbres (f arg)]
      refine ⟨rfl, ?_⟩
      dsimp only
      have hl1 := hlen s
      have hl2 := hlen r
      have hl3 := hlen (M.resume r (f arg))
      rw [hm_succ, M.stepRunState_query f hs hact]
      dsimp only
      set Δ := (M.encState s).length + arg.size + (M.encState r).length + (f arg).size +
        (M.encState (M.resume r (f arg))).length + 1
      have hsub :
          (M.run f k x).cost + (M.encState s).length + arg.size + (M.encState r).length +
              (f arg).size + (M.encState (M.resume r (f arg))).length + 1 -
            (M.initialRunState x).cost =
          ((M.run f k x).cost - (M.initialRunState x).cost) + Δ := by
        dsimp only [Δ]; omega
      rw [hsub, Nat.mul_add]
      have hA_arg : arg.size ≤ A * arg.size := Nat.le_mul_of_pos_left _ hA
      have hA_ans : (f arg).size ≤ A * (f arg).size := Nat.le_mul_of_pos_left _ hA
      have hA_Δ : A * (M.encState s).length + arg.size + A * (M.encState r).length +
          (f arg).size + A * (M.encState (M.resume r (f arg))).length + 1 ≤ A * Δ := by
        dsimp only [Δ]
        have hmul_sum :
            A * ((M.encState s).length + arg.size + (M.encState r).length + (f arg).size +
              (M.encState (M.resume r (f arg))).length + 1) =
            A * (M.encState s).length + A * arg.size + A * (M.encState r).length +
              A * (f arg).size + A * (M.encState (M.resume r (f arg))).length + A := by ring
        omega
      have h3 : 3 * K * (k + 1) = 3 * K * k + 3 * K := by ring
      omega

/-- Embedded-subroutine simulation up to the first halting configuration of `M`. -/
theorem FunctionOracleMachine.simulate_embedded_until_halt {S BigS : Type}
    (M : FunctionOracleMachine S) (BigM : FunctionOracleMachine BigS)
    (embed : S → BigS) (A K : ℕ) (hA : 1 ≤ A)
    (hcomp : ∀ s next, M.step s = .compute next → BigM.step (embed s) = .compute (embed next))
    (hquery : ∀ s arg r, M.step s = .query arg r →
      BigM.step (embed s) = .query arg (embed r) ∧
      ∀ ans, BigM.resume (embed r) ans = embed (M.resume r ans))
    (hlen : ∀ s, (BigM.encState (embed s)).length ≤ A * (M.encState s).length + K)
    {f : ℕ → ℕ} {x fuel out B : ℕ}
    (hcur : (M.run f fuel x).current = .inr out) (hcost : (M.run f fuel x).cost ≤ B)
    (rs₀ : RunState BigS) (hinit : rs₀.current = .inl (embed (M.init x))) :
    ∃ k s,
      M.step s = .halt out ∧
      (M.encState s).length ≤ B ∧
      out.size ≤ B ∧
      (BigM.runFrom f k rs₀).current = .inl (embed s) ∧
      (BigM.runFrom f k rs₀).cost ≤ rs₀.cost + (A + 3 * K) * B := by
  obtain ⟨k, s, hk, hact, hk1_cur, hk1_cost, hkle⟩ := M.exists_first_halt f hcur
  obtain ⟨hbig_cur, hbig_cost⟩ :=
    M.simulate_embedded_phase BigM embed A K hA hcomp hquery hlen f x rs₀ hinit k s hk
  have hB1 : (M.run f (k + 1) x).cost ≤ B := hk1_cost.trans hcost
  have hBk : (M.run f k x).cost ≤ B :=
    (M.cost_mono_runFrom f (Nat.le_succ k) (M.initialRunState x)).trans hB1
  have hs_le : (M.encState s).length ≤ B := (M.state_length_le_cost f hk).trans hBk
  have hout_le : out.size ≤ B := (M.output_size_le_cost f hk1_cur).trans hB1
  have hk_le : k ≤ B := by omega
  have hcost_final : (BigM.runFrom f k rs₀).cost ≤ rs₀.cost + (A + 3 * K) * B := by
    have h1 : A * ((M.run f k x).cost - (M.initialRunState x).cost) ≤ A * B :=
      Nat.mul_le_mul_left A ((Nat.sub_le _ _).trans hBk)
    have h2 : 3 * K * k ≤ 3 * K * B := Nat.mul_le_mul_left (3 * K) hk_le
    rw [Nat.add_mul]
    omega
  exact ⟨k, s, hact, hs_le, hout_le, hbig_cur, hcost_final⟩

/-! ### Composite function-oracle machine constructors -/

private def compMachine {SΦ SΨ : Type}
    (MΦ : FunctionOracleMachine SΦ) (MΨ : FunctionOracleMachine SΨ) :
    FunctionOracleMachine (SΨ ⊕ SΦ) where
  encState := encSum MΨ.encState MΦ.encState
  init x := .inl (MΨ.init x)
  step := Sum.elim
    (fun s => match MΨ.step s with
      | .halt y => .compute (.inr (MΦ.init y))
      | .compute next => .compute (.inl next)
      | .query q r => .query q (.inl r))
    (fun s => match MΦ.step s with
      | .halt out => .halt out
      | .compute next => .compute (.inr next)
      | .query q r => .query q (.inr r))
  resume rs a := rs.elim (fun r => .inl (MΨ.resume r a)) (fun r => .inr (MΦ.resume r a))
  init_poly := by polytime
  step_poly := ComputableInPolyTime.sumElim
    (computableInPolyTime_oracleAction_elim MΨ.step_poly
      (computableInPolyTime_oracleAction_compute (by polytime))
      (computableInPolyTime_oracleAction_compute (by polytime))
      (computableInPolyTime_oracleAction_query (by polytime) (by polytime)))
    (computableInPolyTime_oracleAction_elim MΦ.step_poly
      (computableInPolyTime_oracleAction_halt (by polytime))
      (computableInPolyTime_oracleAction_compute (by polytime))
      (computableInPolyTime_oracleAction_query (by polytime) (by polytime)))
  resume_poly := by
    let encBig := encSum MΨ.encState MΦ.encState
    have hbody : ComputableInPolyTime
        (fun p : ℕ × (SΨ ⊕ SΦ) =>
          p.2.elim (fun r => (.inl (MΨ.resume r p.1) : SΨ ⊕ SΦ))
            (fun r => .inr (MΦ.resume r p.1)))
        (encProd encNat encBig) encBig :=
      ComputableInPolyTime.sumElimSnd
        (left := fun a (r : SΨ) => (.inl (MΨ.resume r a) : SΨ ⊕ SΦ))
        (right := fun a (r : SΦ) => (.inr (MΦ.resume r a) : SΨ ⊕ SΦ))
        (by polytime) (by polytime)
    have hswap : ComputableInPolyTime (fun p : (SΨ ⊕ SΦ) × ℕ => (p.2, p.1))
        (encProd encBig encNat) (encProd encNat encBig) := by polytime
    exact hbody.comp hswap

private def pairMachine {SΦ SΨ : Type}
    (MΦ : FunctionOracleMachine SΦ) (MΨ : FunctionOracleMachine SΨ) :
    FunctionOracleMachine ((ℕ × SΦ) ⊕ (ℕ × SΨ)) where
  encState := encSum (encProd encNat MΦ.encState) (encProd encNat MΨ.encState)
  init x := .inl (x, MΦ.init x)
  step := Sum.elim
    (fun p => match MΦ.step p.2 with
      | .halt y₁ => .compute (.inr (y₁, MΨ.init p.1))
      | .compute next => .compute (.inl (p.1, next))
      | .query q r => .query q (.inl (p.1, r)))
    (fun p => match MΨ.step p.2 with
      | .halt y₂ => .halt (Nat.pair p.1 y₂)
      | .compute next => .compute (.inr (p.1, next))
      | .query q r => .query q (.inr (p.1, r)))
  resume rs a :=
    rs.elim (fun p => .inl (p.1, MΦ.resume p.2 a)) (fun p => .inr (p.1, MΨ.resume p.2 a))
  init_poly := by polytime
  step_poly := ComputableInPolyTime.sumElim
    (computableInPolyTime_oracleAction_elim (by polytime)
      (computableInPolyTime_oracleAction_compute (by polytime))
      (computableInPolyTime_oracleAction_compute (by polytime))
      (computableInPolyTime_oracleAction_query (by polytime) (by polytime)))
    (computableInPolyTime_oracleAction_elim (by polytime)
      (computableInPolyTime_oracleAction_halt (by polytime))
      (computableInPolyTime_oracleAction_compute (by polytime))
      (computableInPolyTime_oracleAction_query (by polytime) (by polytime)))
  resume_poly := by
    let encBig := encSum (encProd encNat MΦ.encState) (encProd encNat MΨ.encState)
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ((ℕ × SΦ) ⊕ (ℕ × SΨ)) =>
          p.2.elim (fun q => (.inl (q.1, MΦ.resume q.2 p.1) : (ℕ × SΦ) ⊕ (ℕ × SΨ)))
            (fun q => .inr (q.1, MΨ.resume q.2 p.1)))
        (encProd encNat encBig) encBig :=
      ComputableInPolyTime.sumElimSnd
        (left := fun a (q : ℕ × SΦ) => (.inl (q.1, MΦ.resume q.2 a) : (ℕ × SΦ) ⊕ (ℕ × SΨ)))
        (right := fun a (q : ℕ × SΨ) => (.inr (q.1, MΨ.resume q.2 a) : (ℕ × SΦ) ⊕ (ℕ × SΨ)))
        (by polytime) (by polytime)
    have hswap : ComputableInPolyTime (fun p : ((ℕ × SΦ) ⊕ (ℕ × SΨ)) × ℕ => (p.2, p.1))
        (encProd encBig encNat) (encProd encNat encBig) := by polytime
    exact hbody.comp hswap

private def compOracleMachine {SΦ SΨ : Type}
    (MΦ : FunctionOracleMachine SΦ) (MΨ : FunctionOracleMachine SΨ) :
    FunctionOracleMachine (SΦ ⊕ (SΦ × SΨ)) where
  encState := encSum MΦ.encState (encProd MΦ.encState MΨ.encState)
  init x := .inl (MΦ.init x)
  step := Sum.elim
    (fun s => match MΦ.step s with
      | .halt out => .halt out
      | .compute next => .compute (.inl next)
      | .query q r => .compute (.inr (r, MΨ.init q)))
    (fun p => match MΨ.step p.2 with
      | .halt ans => .compute (.inl (MΦ.resume p.1 ans))
      | .compute next => .compute (.inr (p.1, next))
      | .query q r => .query q (.inr (p.1, r)))
  resume rs a := rs.elim (fun s => .inl s) (fun p => .inr (p.1, MΨ.resume p.2 a))
  init_poly := by polytime
  step_poly := ComputableInPolyTime.sumElim
    (computableInPolyTime_oracleAction_elim MΦ.step_poly
      (computableInPolyTime_oracleAction_halt (by polytime))
      (computableInPolyTime_oracleAction_compute (by polytime))
      (computableInPolyTime_oracleAction_compute (by polytime)))
    (computableInPolyTime_oracleAction_elim (by polytime)
      (computableInPolyTime_oracleAction_compute (by polytime))
      (computableInPolyTime_oracleAction_compute (by polytime))
      (computableInPolyTime_oracleAction_query (by polytime) (by polytime)))
  resume_poly := by
    let encBig := encSum MΦ.encState (encProd MΦ.encState MΨ.encState)
    have hbody : ComputableInPolyTime
        (fun p : ℕ × (SΦ ⊕ (SΦ × SΨ)) =>
          p.2.elim (fun s => (.inl s : SΦ ⊕ (SΦ × SΨ))) (fun q => .inr (q.1, MΨ.resume q.2 p.1)))
        (encProd encNat encBig) encBig :=
      ComputableInPolyTime.sumElimSnd
        (left := fun _ (s : SΦ) => (.inl s : SΦ ⊕ (SΦ × SΨ)))
        (right := fun a (q : SΦ × SΨ) => (.inr (q.1, MΨ.resume q.2 a) : SΦ ⊕ (SΦ × SΨ)))
        (by polytime) (by polytime)
    have hswap : ComputableInPolyTime (fun p : (SΦ ⊕ (SΦ × SΨ)) × ℕ => (p.2, p.1))
        (encProd encBig encNat) (encProd encNat encBig) := by polytime
    exact hbody.comp hswap


/-! ### Base generators and closure properties of `Type2PolyTime` -/

/-- Every first-order polynomial-time computable function `g : ℕ → ℕ` defines a type-2
polynomial-time functional (making zero oracle queries, with a depth-0 cost bound). -/
theorem Type2PolyTime.of_polyTime {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encNat encNat) :
    Type2PolyTime (fun _ x => g x) := by
  let M : FunctionOracleMachine ℕ :=
    { encState := encNat
      init := id
      step := fun x => .halt (g x)
      resume := fun s _ => s
      init_poly := ComputableInPolyTime.id'
      step_poly := computableInPolyTime_oracleAction_halt hg
      resume_poly := ComputableInPolyTime.fst encNat encNat }
  obtain ⟨c, d, hlen⟩ := hg.polyBounded_length.exists_le
  let P : SecondOrderPoly :=
    .add (.add (.mul (.const 3) .var) (.mul (.const c) (.pow (.add .var (.const 1)) d))) (.const 2)
  refine ⟨ℕ, M, P, fun f x => ⟨1, ?_, ?_⟩⟩
  · rw [M.run_succ, FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero]
    rw [M.stepRunState_halt f rfl rfl]
    rfl
  · rw [M.run_succ, FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero]
    rw [M.stepRunState_halt f rfl rfl]
    dsimp only [FunctionOracleMachine.initialRunState, M, P]
    have hgx : (g x).size ≤ c * (x.size + 1) ^ d := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using hlen x
    simp only [encNat_apply, Nat.size_eq_bits_len, id_eq, SecondOrderPoly.eval_add,
      SecondOrderPoly.eval_mul, SecondOrderPoly.eval_const, SecondOrderPoly.eval_var,
      SecondOrderPoly.eval_pow]
    omega

theorem Type2PolyTime.id : Type2PolyTime (fun _ x => x) :=
  Type2PolyTime.of_polyTime ComputableInPolyTime.id'

theorem Type2PolyTime.const (c : ℕ) : Type2PolyTime (fun _ _ => c) :=
  Type2PolyTime.of_polyTime (ComputableInPolyTime.const c)

/-- Oracle application `(f, x) ↦ f x` is in `Type2PolyTime`, directly exercising the
output-length-dependent query charge `(f x).size + 1`. -/
theorem Type2PolyTime.oracleApply : Type2PolyTime (fun f x => f x) := by
  let encS : ℕ ⊕ ℕ ↪ List Bool := encSum encNat encNat
  let M : FunctionOracleMachine (ℕ ⊕ ℕ) :=
    { encState := encS
      init := Sum.inl
      step := Sum.elim (fun x => .query x (.inl 0)) (fun a => .halt a)
      resume := fun _ a => .inr a
      init_poly := ComputableInPolyTime.sumInl encNat encNat
      step_poly := ComputableInPolyTime.sumElim
        (computableInPolyTime_oracleAction_query ComputableInPolyTime.id'
          (ComputableInPolyTime.const (Sum.inl 0 : ℕ ⊕ ℕ)))
        (computableInPolyTime_oracleAction_halt ComputableInPolyTime.id')
      resume_poly := (ComputableInPolyTime.sumInr encNat encNat).comp
        (ComputableInPolyTime.snd encS encNat) }
  let P : SecondOrderPoly :=
    .add (.add (.mul (.const 4) .var) (.mul (.const 4) (.apply .var))) (.const 8)
  refine ⟨ℕ ⊕ ℕ, M, P, fun f x => ?_⟩
  have h1 : M.run f 1 x =
      { current := .inl (.inr (f x))
        steps := 1
        cost := (M.initialRunState x).cost + (M.encState (.inl x)).length + x.size +
          (M.encState (.inl 0)).length + (f x).size + (M.encState (.inr (f x))).length + 1
        queries := [x] } := by
    rw [M.run_succ, FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero,
      M.stepRunState_query f rfl rfl]
    rfl
  refine ⟨2, by rw [M.run_succ, h1, M.stepRunState_halt f rfl rfl], ?_⟩
  rw [M.run_succ, h1, M.stepRunState_halt f rfl rfl]
  dsimp only [FunctionOracleMachine.initialRunState, M, encS, P]
  simp only [length_encSum, Sum.elim_inl, Sum.elim_inr, encNat_apply, Nat.size_eq_bits_len,
    Nat.size_zero, SecondOrderPoly.eval_add, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_const,
    SecondOrderPoly.eval_var, SecondOrderPoly.eval_apply]
  have hfx : (f x).size ≤ oracleLength f x.size := size_apply_le_oracleLength f le_rfl
  omega

/-- Two-phase embedded simulation: runs `M₁` on `x₁` via `emb₁`, takes one bridging compute step
into `emb₂ (M₂.init x₂)`, runs `M₂` on `x₂` via `emb₂`, and takes one final `.halt out` step. -/
private theorem simulate_two_phase {S₁ S₂ BigS : Type}
    (M₁ : FunctionOracleMachine S₁) (M₂ : FunctionOracleMachine S₂)
    (BigM : FunctionOracleMachine BigS)
    (emb₁ : S₁ → BigS) (emb₂ : S₂ → BigS) (K₁ K₂ : ℕ)
    (hcomp₁ : ∀ s n, M₁.step s = .compute n → BigM.step (emb₁ s) = .compute (emb₁ n))
    (hquery₁ : ∀ s q r, M₁.step s = .query q r →
      BigM.step (emb₁ s) = .query q (emb₁ r) ∧ ∀ a, BigM.resume (emb₁ r) a = emb₁ (M₁.resume r a))
    (hlen₁ : ∀ s, (BigM.encState (emb₁ s)).length ≤ (M₁.encState s).length + K₁)
    (hcomp₂ : ∀ s n, M₂.step s = .compute n → BigM.step (emb₂ s) = .compute (emb₂ n))
    (hquery₂ : ∀ s q r, M₂.step s = .query q r →
      BigM.step (emb₂ s) = .query q (emb₂ r) ∧ ∀ a, BigM.resume (emb₂ r) a = emb₂ (M₂.resume r a))
    (hlen₂ : ∀ s, (BigM.encState (emb₂ s)).length ≤ (M₂.encState s).length + K₂)
    {f : ℕ → ℕ} {x x₁ x₂ fuel₁ fuel₂ y₁ y₂ out B₁ B₂ : ℕ}
    (hinit : BigM.init x = emb₁ (M₁.init x₁))
    (hcur₁ : (M₁.run f fuel₁ x₁).current = .inr y₁) (hcost₁ : (M₁.run f fuel₁ x₁).cost ≤ B₁)
    (hbridge : ∀ s, M₁.step s = .halt y₁ → BigM.step (emb₁ s) = .compute (emb₂ (M₂.init x₂)))
    (hcur₂ : (M₂.run f fuel₂ x₂).current = .inr y₂) (hcost₂ : (M₂.run f fuel₂ x₂).cost ≤ B₂)
    (hfinish : ∀ s, M₂.step s = .halt y₂ → BigM.step (emb₂ s) = .halt out) :
    ∃ fuel, (BigM.run f fuel x).current = .inr out ∧
      (BigM.run f fuel x).cost ≤
        (BigM.initialRunState x).cost + (1 + 3 * K₁) * B₁ + (1 + 3 * K₂) * B₂ +
          (B₁ + K₁) + 2 * (B₂ + K₂) + out.size + 2 := by
  obtain ⟨k₁, s₁, hact₁, hs₁, _, hcur_b₁, hcost_b₁⟩ :=
    M₁.simulate_embedded_until_halt BigM emb₁ 1 K₁ le_rfl hcomp₁ hquery₁
      (fun s => by simpa only [one_mul] using hlen₁ s)
      hcur₁ hcost₁ (BigM.initialRunState x) (by simp [FunctionOracleMachine.initialRunState, hinit])
  set rsMid := BigM.stepRunState f (BigM.runFrom f k₁ (BigM.initialRunState x))
  have hmid : rsMid = _ := BigM.stepRunState_compute f hcur_b₁ (hbridge s₁ hact₁)
  have hinit₂ : (M₂.encState (M₂.init x₂)).length ≤ B₂ := by
    have := M₂.initialRunState_cost_le f hcost₂; omega
  obtain ⟨k₂, s₂, hact₂, hs₂, _, hcur_b₂, hcost_b₂⟩ :=
    M₂.simulate_embedded_until_halt BigM emb₂ 1 K₂ le_rfl hcomp₂ hquery₂
      (fun s => by simpa only [one_mul] using hlen₂ s) hcur₂ hcost₂ rsMid (by rw [hmid])
  have hfinal : BigM.run f (k₁ + 1 + k₂ + 1) x =
      BigM.stepRunState f (BigM.runFrom f k₂ rsMid) := by
    rw [FunctionOracleMachine.run, BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add]; rfl
  have hhalt := BigM.stepRunState_halt f hcur_b₂ (hfinish s₂ hact₂)
  refine ⟨k₁ + 1 + k₂ + 1, by rw [hfinal, hhalt], ?_⟩
  rw [hfinal, hhalt]
  dsimp only
  have hmid_cost : rsMid.cost ≤
      (BigM.runFrom f k₁ (BigM.initialRunState x)).cost + (B₁ + K₁) + (B₂ + K₂) + 1 := by
    rw [hmid]; dsimp only
    have := hlen₁ s₁; have := hlen₂ (M₂.init x₂); omega
  have := hlen₂ s₂
  omega

/-- **Closure under type-1 composition**: if `Φ` and `Ψ` are in `Type2PolyTime`, then so is
`(f, x) ↦ Φ f (Ψ f x)`. -/
theorem Type2PolyTime.comp {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ}
    (hΦ : Type2PolyTime Φ) (hΨ : Type2PolyTime Ψ) :
    Type2PolyTime (fun f x => Φ f (Ψ f x)) := by
  obtain ⟨SΦ, MΦ, PΦ, hMΦ⟩ := hΦ
  obtain ⟨SΨ, MΨ, PΨ, hMΨ⟩ := hΨ
  let BigM := compMachine MΦ MΨ
  let PΦ' : SecondOrderPoly := PΦ.substVar PΨ
  let P : SecondOrderPoly :=
    .add (.add (.mul (.const 8) PΨ) (.mul (.const 8) PΦ')) (.const 8)
  refine ⟨SΨ ⊕ SΦ, BigM, P, fun f x => ?_⟩
  obtain ⟨fuelΨ, hcurΨ, hcostΨ⟩ := hMΨ f x
  set y := Ψ f x
  set BΨ := PΨ.eval (oracleLength f) x.size
  obtain ⟨fuelΦ, hcurΦ, hcostΦ⟩ := hMΦ f y
  set BΦ := PΦ'.eval (oracleLength f) x.size
  have hcostΦ' : (MΦ.run f fuelΦ y).cost ≤ BΦ := hcostΦ.trans <| by
    simpa only [BΦ, PΦ', SecondOrderPoly.eval_substVar] using
      PΦ.eval_mono_nat (oracleLength_mono f) ((MΨ.output_size_le_cost f hcurΨ).trans hcostΨ)
  obtain ⟨fuel, hcur, hcost⟩ := simulate_two_phase MΨ MΦ BigM Sum.inl Sum.inr 1 1
    (fun _ _ h => by simp only [BigM, compMachine, Sum.elim_inl, h])
    (fun _ _ _ h => ⟨by simp only [BigM, compMachine, Sum.elim_inl, h], fun _ => rfl⟩)
    (fun s => le_of_eq (length_encSum MΨ.encState MΦ.encState (.inl s)))
    (fun _ _ h => by simp only [BigM, compMachine, Sum.elim_inr, h])
    (fun _ _ _ h => ⟨by simp only [BigM, compMachine, Sum.elim_inr, h], fun _ => rfl⟩)
    (fun s => le_of_eq (length_encSum MΨ.encState MΦ.encState (.inr s)))
    rfl hcurΨ hcostΨ
    (fun _ h => by simp only [BigM, compMachine, Sum.elim_inl, h])
    hcurΦ hcostΦ'
    (fun _ h => by simp only [BigM, compMachine, Sum.elim_inr, h]; rfl)
  have hinit : (BigM.initialRunState x).cost ≤ BΨ + 1 := by
    have := MΨ.initialRunState_cost_le f hcostΨ
    change x.size + (encSum MΨ.encState MΦ.encState (.inl (MΨ.init x))).length + 1 ≤ BΨ + 1
    rw [length_encSum, Sum.elim_inl]; omega
  have hout : (Φ f y).size ≤ BΦ := (MΦ.output_size_le_cost f hcurΦ).trans hcostΦ'
  have hPeval : P.eval (oracleLength f) x.size = 8 * BΨ + 8 * BΦ + 8 := by
    simp only [P, SecondOrderPoly.eval_add, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_const,
      BΨ, BΦ]
  exact ⟨fuel, hcur, hcost.trans (by rw [hPeval]; omega)⟩

/-- Auxiliary quadratic bound for one pair-embedded inner-machine run. -/
private theorem pair_embedded_cost_le {a b M : ℕ} (ha : a + 1 ≤ M) (hb : b ≤ M) :
    (1 + 3 * (2 * a + 2)) * b ≤ 7 * (M * M) :=
  (Nat.mul_le_mul (by omega : 1 + 3 * (2 * a + 2) ≤ 7 * M) hb).trans_eq (Nat.mul_assoc 7 M M)

/-- **Closure under Cantor pairing**: if `Φ` and `Ψ` are in `Type2PolyTime`, then so is
`(f, x) ↦ Nat.pair (Φ f x) (Ψ f x)`. -/
theorem Type2PolyTime.pair {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ}
    (hΦ : Type2PolyTime Φ) (hΨ : Type2PolyTime Ψ) :
    Type2PolyTime (fun f x => Nat.pair (Φ f x) (Ψ f x)) := by
  obtain ⟨SΦ, MΦ, PΦ, hMΦ⟩ := hΦ
  obtain ⟨SΨ, MΨ, PΨ, hMΨ⟩ := hΨ
  let BigM := pairMachine MΦ MΨ
  let Psum : SecondOrderPoly := .add (.add PΦ PΨ) (.add .var (.const 2))
  let P : SecondOrderPoly := .mul (.const 20) (.mul Psum Psum)
  refine ⟨(ℕ × SΦ) ⊕ (ℕ × SΨ), BigM, P, fun f x => ?_⟩
  have henc_l : ∀ s : SΦ,
      (BigM.encState (.inl (x, s))).length = (MΦ.encState s).length + (2 * x.size + 2) :=
    fun s => by
      change (encSum (encProd encNat MΦ.encState) (encProd encNat MΨ.encState)
        (.inl (x, s))).length = _
      simp only [length_encSum, Sum.elim_inl, length_encProd, encNat_apply, Nat.size_eq_bits_len]
      omega
  have henc_r : ∀ (y : ℕ) (s : SΨ),
      (BigM.encState (.inr (y, s))).length = (MΨ.encState s).length + (2 * y.size + 2) :=
    fun y s => by
      change (encSum (encProd encNat MΦ.encState) (encProd encNat MΨ.encState)
        (.inr (y, s))).length = _
      simp only [length_encSum, Sum.elim_inr, length_encProd, encNat_apply, Nat.size_eq_bits_len]
      omega
  obtain ⟨fuelΦ, hcurΦ, hcostΦ⟩ := hMΦ f x
  obtain ⟨fuelΨ, hcurΨ, hcostΨ⟩ := hMΨ f x
  set y₁ := Φ f x
  set y₂ := Ψ f x
  set BΦ := PΦ.eval (oracleLength f) x.size
  set BΨ := PΨ.eval (oracleLength f) x.size
  set M := BΦ + BΨ + (x.size + 2)
  obtain ⟨fuel, hcur, hcost⟩ := simulate_two_phase MΦ MΨ BigM
    (fun s => .inl (x, s)) (fun s => .inr (y₁, s)) (2 * x.size + 2) (2 * y₁.size + 2)
    (fun _ _ h => by simp only [BigM, pairMachine, Sum.elim_inl, h])
    (fun _ _ _ h => ⟨by simp only [BigM, pairMachine, Sum.elim_inl, h], fun _ => rfl⟩)
    (fun s => le_of_eq (henc_l s))
    (fun _ _ h => by simp only [BigM, pairMachine, Sum.elim_inr, h])
    (fun _ _ _ h => ⟨by simp only [BigM, pairMachine, Sum.elim_inr, h], fun _ => rfl⟩)
    (fun s => le_of_eq (henc_r y₁ s))
    rfl hcurΦ hcostΦ
    (fun _ h => by simp only [BigM, pairMachine, Sum.elim_inl, h])
    hcurΨ hcostΨ
    (fun _ h => by
      simp only [BigM, pairMachine, Sum.elim_inr, h]
      rfl)
  refine ⟨fuel, hcur, hcost.trans ?_⟩
  have hinit : (BigM.initialRunState x).cost ≤ 3 * x.size + BΦ + 3 := by
    have := MΦ.initialRunState_cost_le f hcostΦ
    change x.size + (BigM.encState (.inl (x, MΦ.init x))).length + 1 ≤ _
    rw [henc_l]
    omega
  have hy₁ : y₁.size ≤ BΦ := (MΦ.output_size_le_cost f hcurΦ).trans hcostΦ
  have hy₂ : y₂.size ≤ BΨ := (MΨ.output_size_le_cost f hcurΨ).trans hcostΨ
  have hpair : (Nat.pair y₁ y₂).size ≤ 2 * (BΦ + BΨ) := by
    have := Nat.size_pair_le y₁ y₂
    omega
  have hPeval : P.eval (oracleLength f) x.size = 20 * (M * M) := by
    simp only [P, Psum, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_add,
      SecondOrderPoly.eval_const, SecondOrderPoly.eval_var, BΦ, BΨ, M]
  rw [hPeval]
  have h1 := pair_embedded_cost_le (M := M) (by omega : x.size + 1 ≤ M) (by omega : BΦ ≤ M)
  have h2 := pair_embedded_cost_le (M := M) (by omega : y₁.size + 1 ≤ M) (by omega : BΨ ≤ M)
  have hM2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  omega

/-- Simulate one `.query q r` transition of the outer machine `MΦ` inside
`compOracleMachine MΦ MΨ` by running `MΨ` on `q` against `f` and returning the answer `Ψ f q` to
`MΦ.resume r`, charging at most `16 * ((Bout + Bin + 2) ^ 2)` operational cost. -/
private theorem compOracleMachine_simulate_query_step {SΦ SΨ : Type}
    (MΦ : FunctionOracleMachine SΦ) (MΨ : FunctionOracleMachine SΨ)
    {f : ℕ → ℕ} {q ans fuelq Bout Bin : ℕ} {s r : SΦ}
    {rs : RunState (SΦ ⊕ (SΦ × SΨ))}
    (hact : MΦ.step s = .query q r) (hcur : rs.current = .inl (.inl s))
    (hs_le : (MΦ.encState s).length ≤ Bout) (hr_le : (MΦ.encState r).length ≤ Bout)
    (hres_le : (MΦ.encState (MΦ.resume r ans)).length ≤ Bout)
    (hcurq : (MΨ.run f fuelq q).current = .inr ans) (hcostq : (MΨ.run f fuelq q).cost ≤ Bin) :
    ∃ stepFuel,
      ((compOracleMachine MΦ MΨ).runFrom f stepFuel rs).current =
        .inl (.inl (MΦ.resume r ans)) ∧
      ((compOracleMachine MΦ MΨ).runFrom f stepFuel rs).cost ≤
        rs.cost + 16 * ((Bout + Bin + 2) * (Bout + Bin + 2)) := by
  let BigM := compOracleMachine MΦ MΨ
  set M := Bout + Bin + 2
  have henc_l : ∀ a : SΦ, (BigM.encState (.inl a)).length = (MΦ.encState a).length + 1 :=
    fun a => length_encSum MΦ.encState (encProd MΦ.encState MΨ.encState) (.inl a)
  have henc_r : ∀ u : SΨ,
      (BigM.encState (.inr (r, u))).length =
        2 * (MΦ.encState r).length + (MΨ.encState u).length + 2 := fun u => by
    change (encSum MΦ.encState (encProd MΦ.encState MΨ.encState) (.inr (r, u))).length = _
    simp only [length_encSum, Sum.elim_inr, length_encProd]
    omega
  have hinitq : (MΨ.encState (MΨ.init q)).length ≤ Bin := by
    have := MΨ.initialRunState_cost_le f hcostq
    omega
  set rsEnter := BigM.stepRunState f rs
  have henter : rsEnter = _ := BigM.stepRunState_compute f hcur (by
    simp only [BigM, compOracleMachine, Sum.elim_inl, hact]
    rfl)
  obtain ⟨kq, sΨ, hactq, hsΨ_le, _, hbigq_cur, hbigq_cost⟩ :=
    MΨ.simulate_embedded_until_halt BigM (fun u => .inr (r, u)) 1 (2 * Bout + 2) le_rfl
      (fun _ _ hu => by simp only [BigM, compOracleMachine, Sum.elim_inr, hu])
      (fun _ _ _ hu => ⟨by simp only [BigM, compOracleMachine, Sum.elim_inr, hu], fun _ => rfl⟩)
      (fun u => by
        rw [henc_r]
        omega) hcurq hcostq rsEnter (by rw [henter])
  have hfinal : BigM.runFrom f (1 + kq + 1) rs =
      BigM.stepRunState f (BigM.runFrom f kq rsEnter) := by
    rw [BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_succ, BigM.runFrom_zero]
    rfl
  have hret := BigM.stepRunState_compute f hbigq_cur (by
    simp only [BigM, compOracleMachine, Sum.elim_inr, hactq]
    rfl)
  refine ⟨1 + kq + 1, by rw [hfinal, hret], ?_⟩
  rw [hfinal, hret]
  dsimp only
  have henter_cost : rsEnter.cost ≤ rs.cost + 3 * Bout + Bin + 4 := by
    rw [henter]
    dsimp only
    rw [henc_l, henc_r]
    omega
  rw [henc_r sΨ, henc_l (MΦ.resume r ans)]
  have hmul := pair_embedded_cost_le (M := M) (by omega : Bout + 1 ≤ M) (by omega : Bin ≤ M)
  have hM2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  omega

/-- Simulate `t ≤ kΦ` non-halting transitions of `MΦ` on oracle `g = Ψ f` inside
`compOracleMachine MΦ MΨ` running on oracle `f`. -/
private theorem compOracleMachine_simulate_phase {SΦ SΨ : Type}
    (MΦ : FunctionOracleMachine SΦ) (MΨ : FunctionOracleMachine SΨ)
    {Ψ : (ℕ → ℕ) → ℕ → ℕ} {f : ℕ → ℕ} {x kΦ Bout Bin : ℕ}
    (hkΦ_B : (MΦ.run (Ψ f) (kΦ + 1) x).cost ≤ Bout)
    (hqueryΨ : ∀ q, q.size ≤ Bout →
      ∃ fuelq, (MΨ.run f fuelq q).current = .inr (Ψ f q) ∧ (MΨ.run f fuelq q).cost ≤ Bin) :
    ∀ t ≤ kΦ, ∀ s, (MΦ.run (Ψ f) t x).current = .inl s →
      ∃ stepFuel,
        ((compOracleMachine MΦ MΨ).runFrom f stepFuel
          ((compOracleMachine MΦ MΨ).initialRunState x)).current = .inl (.inl s) ∧
        ((compOracleMachine MΦ MΨ).runFrom f stepFuel
          ((compOracleMachine MΦ MΨ).initialRunState x)).cost ≤
          ((compOracleMachine MΦ MΨ).initialRunState x).cost +
            t * (16 * ((Bout + Bin + 2) * (Bout + Bin + 2))) := by
  set BigM := compOracleMachine MΦ MΨ
  set M := Bout + Bin + 2
  intro t
  induction t with
  | zero =>
    intro _ s hs
    simp only [FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero,
      FunctionOracleMachine.initialRunState, Sum.inl.injEq] at hs
    exact hs ▸ ⟨0, rfl, by simp⟩
  | succ t ih =>
    intro ht s' hs'
    obtain ⟨s, hs⟩ := exists_inl_of_run_succ_inl MΦ (Ψ f) hs'
    obtain ⟨ft, hbig_cur, hbig_cost⟩ := ih (Nat.le_of_succ_le ht) s hs
    have hcost_t1 : (MΦ.run (Ψ f) (t + 1) x).cost ≤ Bout :=
      (MΦ.cost_mono_runFrom (Ψ f) (Nat.le_succ_of_le ht) (MΦ.initialRunState x)).trans hkΦ_B
    have hcost_t : (MΦ.run (Ψ f) t x).cost ≤ Bout :=
      (MΦ.cost_mono_runFrom (Ψ f) (Nat.le_succ t) (MΦ.initialRunState x)).trans hcost_t1
    have hs_le : (MΦ.encState s).length ≤ Bout := (MΦ.state_length_le_cost (Ψ f) hs).trans hcost_t
    have hs'_le : (MΦ.encState s').length ≤ Bout :=
      (MΦ.state_length_le_cost (Ψ f) hs').trans hcost_t1
    have hsucc_mul : (t + 1) * (16 * (M * M)) = t * (16 * (M * M)) + 16 * (M * M) := by ring
    cases hact : MΦ.step s with
    | halt _ =>
      rw [MΦ.run_succ, MΦ.stepRunState_halt (Ψ f) hs hact] at hs'; cases hs'
    | compute next =>
      rw [MΦ.run_succ, MΦ.stepRunState_compute (Ψ f) hs hact] at hs'
      obtain rfl : next = s' := Sum.inl.inj hs'
      have hstep := BigM.stepRunState_compute f hbig_cur
        (by simp only [BigM, compOracleMachine, Sum.elim_inl, hact]; rfl)
      refine ⟨ft + 1, by rw [BigM.runFrom_succ, hstep], ?_⟩
      rw [BigM.runFrom_succ, hstep, hsucc_mul]
      dsimp only
      change (BigM.runFrom f ft (BigM.initialRunState x)).cost +
        (encSum MΦ.encState (encProd MΦ.encState MΨ.encState) (.inl s)).length +
        (encSum MΦ.encState (encProd MΦ.encState MΨ.encState) (.inl next)).length + 1 ≤ _
      simp only [length_encSum, Sum.elim_inl]
      have : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
      omega
    | query q r =>
      rw [MΦ.run_succ, MΦ.stepRunState_query (Ψ f) hs hact] at hs'
      obtain rfl : MΦ.resume r (Ψ f q) = s' := Sum.inl.inj hs'
      have hqr : q.size + (MΦ.encState r).length ≤ Bout := by
        rw [MΦ.run_succ, MΦ.stepRunState_query (Ψ f) hs hact] at hcost_t1
        dsimp only at hcost_t1; omega
      obtain ⟨fuelq, hcurq, hcostq⟩ := hqueryΨ q (by omega)
      obtain ⟨df, hdf_cur, hdf_cost⟩ := compOracleMachine_simulate_query_step MΦ MΨ
        hact hbig_cur hs_le (by omega) hs'_le hcurq hcostq
      refine ⟨ft + df, ?_, ?_⟩
      · rwa [BigM.runFrom_add]
      · rw [BigM.runFrom_add, hsucc_mul]
        exact hdf_cost.trans (by change _ + 16 * (M * M) ≤ _; omega)

/-- **Closure under type-2 (functional) substitution**: if `Φ` and `Ψ` are in `Type2PolyTime`,
then so is the higher-order composition `(f, x) ↦ Φ (Ψ f) x` [KapronCook1996]. -/
theorem Type2PolyTime.compOracle {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ}
    (hΦ : Type2PolyTime Φ) (hΨ : Type2PolyTime Ψ) :
    Type2PolyTime (fun f x => Φ (Ψ f) x) := by
  obtain ⟨SΦ, MΦ, PΦ, hMΦ⟩ := hΦ
  obtain ⟨SΨ, MΨ, PΨ, hMΨ⟩ := hΨ
  set BigM := compOracleMachine MΦ MΨ
  let Pout : SecondOrderPoly := PΦ.substOracle PΨ
  let Pin : SecondOrderPoly := PΨ.substVar Pout
  let Ptot : SecondOrderPoly := .add (.add Pout Pin) (.const 2)
  let P : SecondOrderPoly := .mul (.const 20) (.mul Ptot (.mul Ptot Ptot))
  refine ⟨SΦ ⊕ (SΦ × SΨ), BigM, P, fun f x => ?_⟩
  have henc_l : ∀ s : SΦ, (BigM.encState (.inl s)).length = (MΦ.encState s).length + 1 := fun s =>
    length_encSum MΦ.encState (encProd MΦ.encState MΨ.encState) (.inl s)
  let g : ℕ → ℕ := Ψ f
  have hg_len : ∀ m, oracleLength g m ≤ PΨ.eval (oracleLength f) m := fun m =>
    (oracleLength_le_iff g m _).mpr fun q hq => by
      obtain ⟨_, hcurq, hcostq⟩ := hMΨ f q
      exact ((MΨ.output_size_le_cost f hcurq).trans hcostq).trans
        (PΨ.eval_mono_nat (oracleLength_mono f) hq)
  set Bout := Pout.eval (oracleLength f) x.size
  set Bin := Pin.eval (oracleLength f) x.size
  set M := Bout + Bin + 2
  obtain ⟨fuelΦ, hcurΦ, hcostΦ⟩ := hMΦ g x
  have hcostΦ' : (MΦ.run g fuelΦ x).cost ≤ Bout := hcostΦ.trans <| by
    simpa only [Bout, Pout, SecondOrderPoly.eval_substOracle] using
      PΦ.eval_mono_oracle (PΨ.eval_mono_nat (oracleLength_mono f)) hg_len x.size
  obtain ⟨kΦ, sΦ_halt, hkΦ_cur, hactΦ_halt, _, hkΦ_cost, hkΦ_le⟩ :=
    MΦ.exists_first_halt g hcurΦ
  have hkΦ_B : (MΦ.run g (kΦ + 1) x).cost ≤ Bout := hkΦ_cost.trans hcostΦ'
  obtain ⟨fk, hfk_cur, hfk_cost⟩ :=
    compOracleMachine_simulate_phase (Bin := Bin) MΦ MΨ hkΦ_B
      (fun q hq => by
        obtain ⟨fuelq, hcurq, hcostq⟩ := hMΨ f q
        refine ⟨fuelq, hcurq, hcostq.trans ?_⟩
        simpa only [Bin, Pin, SecondOrderPoly.eval_substVar] using
          PΨ.eval_mono_nat (oracleLength_mono f) hq)
      kΦ le_rfl sΦ_halt hkΦ_cur
  change ((compOracleMachine MΦ MΨ).runFrom f fk ((compOracleMachine MΦ MΨ).initialRunState x)).cost
    ≤ (BigM.initialRunState x).cost + kΦ * (16 * (M * M)) at hfk_cost
  have hinit_big : (BigM.initialRunState x).cost ≤ Bout + 1 := by
    have := MΦ.initialRunState_cost_le g hcostΦ'
    change x.size + (BigM.encState (.inl (MΦ.init x))).length + 1 ≤ Bout + 1
    rw [henc_l]; omega
  have hsΦ_le : (MΦ.encState sΦ_halt).length ≤ Bout :=
    (MΦ.state_length_le_cost g hkΦ_cur).trans
      ((MΦ.cost_mono_runFrom g (Nat.le_succ kΦ) (MΦ.initialRunState x)).trans hkΦ_B)
  have hout_le : (Φ g x).size ≤ Bout := (MΦ.output_size_le_cost g hcurΦ).trans hcostΦ'
  have hhalt := BigM.stepRunState_halt f hfk_cur
    (by simp only [BigM, compOracleMachine, Sum.elim_inl, hactΦ_halt]; rfl)
  refine ⟨fk + 1, by rw [FunctionOracleMachine.run, BigM.runFrom_succ, hhalt], ?_⟩
  rw [FunctionOracleMachine.run, BigM.runFrom_succ, hhalt]
  dsimp only
  rw [henc_l]
  have hPeval : P.eval (oracleLength f) x.size = 20 * (M * (M * M)) := by
    simp only [P, Ptot, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_add,
      SecondOrderPoly.eval_const, Bout, Bin, M]
  rw [hPeval]
  have hmul_k : kΦ * (16 * (M * M)) ≤ 16 * (M * (M * M)) :=
    (Nat.mul_le_mul_right _ (by omega : kΦ ≤ M)).trans_eq (by ring)
  have hM2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  have hM3 : 2 * (M * M) ≤ M * (M * M) := Nat.mul_le_mul_right (M * M) (by omega)
  omega


/-! ### First-order equivalence, bounded-oracle collapse, and separation -/

/-- **First-order equivalence (`Type2PolyTime ↔ ComputableInPolyTime`)**: a first-order function
`g : ℕ → ℕ` (seen as an oracle-independent type-2 functional) is in `Type2PolyTime` if and only if
it is computable in polynomial time on a multi-tape Turing machine. -/
theorem type2PolyTime_constOracle_iff_computableInPolyTime {g : ℕ → ℕ} :
    Type2PolyTime (fun _ x => g x) ↔ ComputableInPolyTime g encNat encNat := by
  refine ⟨fun h => ?_, Type2PolyTime.of_polyTime⟩
  obtain ⟨State, M, P, hM⟩ := h
  obtain ⟨c, d, hP⟩ := P.exists_poly_bound_const
  let f₀ : ℕ → ℕ := fun _ => 0
  let count : ℕ → ℕ := fun x => c * (x.size + 1) ^ d
  let encCfg : State ⊕ ℕ ↪ List Bool := encSum M.encState encNat
  let step0 : State ⊕ ℕ → State ⊕ ℕ :=
    Sum.elim
      (fun s => match M.step s with
        | .halt out => .inr out
        | .compute next => .inl next
        | .query _ r => .inl (M.resume r 0))
      Sum.inr
  have hstep_run : ∀ k x, step0^[k] (.inl (M.init x)) = (M.run f₀ k x).current := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, M.run_succ]
      cases hcur : (M.run f₀ k x).current with
      | inr out =>
        rw [M.stepRunState_halted f₀ hcur]
        simp only [step0, Sum.elim_inr, hcur]
      | inl s =>
        cases hact : M.step s with
        | halt out =>
          rw [M.stepRunState_halt f₀ hcur hact]
          simp only [step0, Sum.elim_inl, hact]
        | compute next =>
          rw [M.stepRunState_compute f₀ hcur hact]
          simp only [step0, Sum.elim_inl, hact]
        | query arg r =>
          rw [M.stepRunState_query f₀ hcur hact]
          simp only [step0, Sum.elim_inl, hact, f₀]
  have hcount_poly : ComputableInPolyTime count encNat encUnary := by
    have hs1 : ComputableInPolyTime (fun x : ℕ => x.size + 1) encNat encUnary :=
      ComputableInPolyTime.unary_add.comp
        (ComputableInPolyTime.binary_size.prod (ComputableInPolyTime.const 1))
    have hpow : ComputableInPolyTime (fun x : ℕ => (x.size + 1) ^ d) encNat encUnary :=
      (ComputableInPolyTime.unary_pow d).comp hs1
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const c).prod hpow)
  have hinit0 : ComputableInPolyTime (fun x => (.inl (M.init x) : State ⊕ ℕ)) encNat encCfg :=
    (ComputableInPolyTime.sumInl M.encState encNat).comp M.init_poly
  have hstep0_poly : ComputableInPolyTime step0 encCfg encCfg :=
    ComputableInPolyTime.sumElim
      (computableInPolyTime_oracleAction_elim M.step_poly
        ((ComputableInPolyTime.sumInr M.encState encNat).comp
          (ComputableInPolyTime.snd M.encState encNat))
        ((ComputableInPolyTime.sumInl M.encState encNat).comp
          (ComputableInPolyTime.snd M.encState M.encState))
        ((ComputableInPolyTime.sumInl M.encState encNat).comp
          (M.resume_poly.comp
            (((ComputableInPolyTime.snd encNat M.encState).comp
                (ComputableInPolyTime.snd M.encState (encProd encNat M.encState))).prod
              (ComputableInPolyTime.const 0)))))
      (ComputableInPolyTime.sumInr M.encState encNat)
  have hB0 : ∀ x, P.eval (oracleLength f₀) x.size ≤ count x := by
    intro x
    have hf0 : ∀ m, oracleLength f₀ m = 0 := oracleLength_const_zero
    have heq : P.eval (oracleLength f₀) x.size = P.eval (fun _ => 0) x.size := by
      congr 1; funext m; exact hf0 m
    rw [heq]
    simpa only [Nat.zero_max, count] using hP 0 x.size
  have hiter : ComputableInPolyTime (fun x => step0^[count x] (.inl (M.init x))) encNat encCfg := by
    refine ComputableInPolyTime.iterate hcount_poly hinit0 hstep0_poly
      (bound := fun x => count x + 1) ?_ ?_
    · refine PolyBounded.of_forall_le (c + 1) d fun x => ?_
      simp only [encNat_apply, Nat.size_eq_bits_len, count]
      have hpos : 1 ≤ (x.size + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro x i hi
      rw [hstep_run i x, length_encSum]
      have hinv := (M.costInvariant_run f₀ i x).current_le
      have hrun_at := (M.computesInCost_iff_run_at_bound (fun _ x => g x) P).mp hM f₀ x
      have hcost_cnt : (M.run f₀ (count x) x).cost ≤ count x := by
        rw [M.run_eq_of_halted f₀ hrun_at.1 (hB0 x)]
        exact hrun_at.2.trans (hB0 x)
      have hmono := (M.cost_mono_runFrom f₀ hi (M.initialRunState x)).trans hcost_cnt
      cases h : (M.run f₀ i x).current <;>
        simp only [h, Sum.elim_inl, Sum.elim_inr, encNat_apply, Nat.size_eq_bits_len] at hinv ⊢ <;>
        exact Nat.succ_le_succ (hinv.trans hmono)
  have hproj : ComputableInPolyTime (Sum.elim (fun _ : State => (0 : ℕ)) id) encCfg encNat :=
    ComputableInPolyTime.sumElim (ComputableInPolyTime.const 0) ComputableInPolyTime.id'
  refine (hproj.comp hiter).of_enc_eq fun x => congrArg encNat ?_
  have hrun_at := (M.computesInCost_iff_run_at_bound (fun _ x => g x) P).mp hM f₀ x
  have hcur_cnt : (M.run f₀ (count x) x).current = .inr (g x) := by
    rw [M.run_eq_of_halted f₀ hrun_at.1 (hB0 x)]
    exact hrun_at.1
  simp only [Function.comp_def, hstep_run, hcur_cnt, Sum.elim_inr, id_eq]

/-- **Collapse on uniformly length-bounded oracles**: for every `Φ` in `Type2PolyTime` and length
bound `K : ℕ`, there exist a machine `M` and an ordinary univariate polynomial `q : Polynomial ℕ`
bounding halting fuel, operational cost, output length, and query count uniformly over all inputs
`x` and all oracles `f` with `∀ m, oracleLength f m ≤ K` [KapronCook1996]. -/
theorem Type2PolyTime.collapse_of_oracleLength_le {Φ : (ℕ → ℕ) → ℕ → ℕ} (h : Type2PolyTime Φ)
    (K : ℕ) :
    ∃ (State : Type) (M : FunctionOracleMachine State) (q : Polynomial ℕ),
      ∀ (f : ℕ → ℕ) (_ : ∀ m, oracleLength f m ≤ K) (x : ℕ),
        let B := q.eval x.size
        (M.run f B x).current = .inr (Φ f x) ∧
        (M.run f B x).cost ≤ B ∧
        (Φ f x).size ≤ B ∧
        (M.run f B x).queries.length ≤ B := by
  obtain ⟨State, M, P, hM⟩ := h
  refine ⟨State, M, P.collapseConst K, fun f hf x => ?_⟩
  obtain ⟨hcur, hcost₀⟩ := (M.computesInCost_iff_run_at_bound Φ P).mp hM f x
  have hB_le : P.eval (oracleLength f) x.size ≤ (P.collapseConst K).eval x.size :=
    P.eval_le_collapseConst hf x.size
  dsimp only
  rw [M.run_eq_of_halted f hcur hB_le]
  have hcost := hcost₀.trans hB_le
  have hinv := M.costInvariant_run f (P.eval (oracleLength f) x.size) x
  refine ⟨hcur, hcost, (M.output_size_le_cost f hcur).trans hcost, ?_⟩
  have := hinv.queries_length_le
  have := hinv.steps_le
  omega

/-- **Collapse on Boolean (Cantor-space) oracles**: every `Φ` in `Type2PolyTime` admits a single
machine `M` and ordinary polynomial `q : Polynomial ℕ` bounding halting fuel, cost, output length,
and query count uniformly across all predicate oracles `ω : ℕ → Bool` encoded via `Bool.toNat`. -/
theorem Type2PolyTime.collapse_boolOracle {Φ : (ℕ → ℕ) → ℕ → ℕ} (h : Type2PolyTime Φ) :
    ∃ (State : Type) (M : FunctionOracleMachine State) (q : Polynomial ℕ),
      ∀ (ω : ℕ → Bool) (x : ℕ),
        let f := fun n => (ω n).toNat
        let B := q.eval x.size
        (M.run f B x).current = .inr (Φ f x) ∧
        (M.run f B x).cost ≤ B ∧
        (Φ f x).size ≤ B ∧
        (M.run f B x).queries.length ≤ B := by
  obtain ⟨State, M, q, hq⟩ := h.collapse_of_oracleLength_le 1
  refine ⟨State, M, q, fun ω x => hq (fun n => (ω n).toNat) (fun m => ?_) x⟩
  exact (oracleLength_le_iff _ m 1).mpr fun y _ => by cases ω y <;> decide

/-- Unbounded oracle iteration `iterOracle f x = f^[x.size] x`, applying `f` input-length many
times. -/
@[expose] def iterOracle (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  f^[x.size] x

private theorem size_two_pow_sub_one (m : ℕ) : (2 ^ m - 1).size = m := by
  cases m with
  | zero => simp
  | succ k =>
    have hlt : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
    have hge : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    exact le_antisymm (Nat.size_le.mpr hlt) (Nat.lt_size.mpr hge)

/-- **Strict separation**: unbounded oracle iteration `iterOracle(f, x) = f^[x.size] x` is not
computable in type-2 polynomial time (in contrast to `k`-fold iteration `f^[k] x` for any fixed
`k : ℕ`). -/
theorem not_type2PolyTime_iterOracle : ¬ Type2PolyTime iterOracle := by
  intro h
  obtain ⟨P, hP⟩ := h.exists_size_bound
  let expOracle : ℕ → ℕ := fun y => 2 ^ (2 ^ y.size) - 1
  have hexp_sz : ∀ y : ℕ, (expOracle y).size = 2 ^ y.size := fun y =>
    size_two_pow_sub_one (2 ^ y.size)
  have hexp_len : ∀ m : ℕ, oracleLength expOracle m = 2 ^ m := by
    intro m
    apply le_antisymm
    · refine (oracleLength_le_iff expOracle m (2 ^ m)).mpr fun y hy => ?_
      rw [hexp_sz]
      exact Nat.pow_le_pow_right two_pos hy
    · have hx : (2 ^ m - 1).size ≤ m := by rw [size_two_pow_sub_one]
      have hle := size_apply_le_oracleLength expOracle hx
      rwa [hexp_sz, size_two_pow_sub_one] at hle
  have hiter_sz : ∀ k x : ℕ,
      (expOracle^[k] x).size = SecondOrderPoly.superExp k x.size := by
    intro k x
    induction k with
    | zero => rw [Function.iterate_zero, id_eq, SecondOrderPoly.superExp_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', hexp_sz, ih, SecondOrderPoly.superExp_succ]
  obtain ⟨c, d, _, hbound⟩ := P.eval_two_pow_le_superExp
  obtain ⟨n, hn_ge, hle_pow⟩ :=
    ((Filter.eventually_ge_atTop (P.depth + 1)).and
      (Nat.eventually_mul_add_one_pow_le_pow (c + 1) d Nat.one_lt_two)).exists
  have hn_lt : c * (n + 1) ^ d < 2 ^ n :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self c) (Nat.pow_pos n.succ_pos))
      hle_pow
  let x : ℕ := 2 ^ n - 1
  have hx_sz : x.size = n := size_two_pow_sub_one n
  have hle := hP expOracle x
  rw [iterOracle, hiter_sz, hx_sz] at hle
  have heq_len : oracleLength expOracle = fun m => 2 ^ m := funext hexp_len
  rw [heq_len] at hle
  have hlt : P.eval (fun m => 2 ^ m) n < SecondOrderPoly.superExp n n :=
    calc P.eval (fun m => 2 ^ m) n
        ≤ SecondOrderPoly.superExp P.depth (c * (n + 1) ^ d) := hbound n
      _ < SecondOrderPoly.superExp P.depth (2 ^ n) := SecondOrderPoly.superExp_strictMono _ hn_lt
      _ = SecondOrderPoly.superExp (P.depth + 1) n := SecondOrderPoly.superExp_two_pow _ n
      _ ≤ SecondOrderPoly.superExp n n := SecondOrderPoly.superExp_mono_depth hn_ge n
  exact not_lt_of_ge hle hlt


end Cslib.Complexity.HigherType
