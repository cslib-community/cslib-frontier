/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
public import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Port budgets from call budgets

A query count of a program against a machine is stated with `portCost cost`: the calls of a port
`q` cost `cost q`, device operations and private samples cost nothing. The budgets of the security
notions (`QAdversary.PolyBounded`, `QEnvironmentOn.PolyBounded`) count every call, device
operations, port calls and private samples alike (`OracleComp.IsQueryBounded`). When every port
call costs at most `1`, a call budget is a port budget (`IsCostBounded.of_le`). With the call
budget of a hosted, linked machine (`QMachine.isQueryBounded_host_link`), a port budget of the
environment's program linked against the adversary lifted past the party port follows from the two
polynomial budgets alone:

    t + 1 + m * (t + 2),   with t = pA κ and m = pZ κ.

## Main definitions

* `countPoly pA pZ`: the polynomial `(pA + 1) + pZ * (pA + 2)`.

## Main results

* `isCostBounded_portCost_of_isQueryBounded`: a call budget is a port budget when every port call
  costs at most `1`.
* `isCostBounded_portCost_of_isQueryBounded_mul`: the same, scaled, when every port call costs at
  most `k`.
* `QMachine.isCostBounded_portCost_host_link`,
  `QMachine.isCostBounded_portCost_liftRight_host_link`: the port budget of a program linked
  against a hosted machine, and against a hosted lifted machine.
* `isCostBounded_portCost_exec`: the port budget `(countPoly pA pZ).eval κ` of an environment with
  budget `pZ` linked against an adversary with budget `pA`, lifted past the party port, as in
  `qExecMachine`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

/-! ### Call budgets and port budgets -/

section Port

variable {ιE : Type} {LE : ιE → Type} {E : ιE → Type}

/-- **A call budget is a port budget** when every port call costs at most `1`: device operations
and private samples cost nothing under `portCost`, and a port call costs at most one call. -/
theorem isCostBounded_portCost_of_isQueryBounded {WZ α : Type} {cost : ιE → ℕ}
    (hcost : ∀ q, cost q ≤ 1) {Y : ProbOracleComp (QPorts WZ LE E) α} {n : ℕ}
    (hY : OracleComp.IsQueryBounded Y n) :
    OracleComp.IsCostBounded (portCost cost) Y n :=
  hY.of_le fun x => by
    rcases x with k | op | ⟨q, e⟩
    · exact Nat.zero_le 1
    · exact Nat.zero_le 1
    · exact hcost q

/-- **A call budget is a scaled port budget**: when every port call costs at most `k`, a program
with at most `n` calls makes port calls of cost at most `n * k`. -/
theorem isCostBounded_portCost_of_isQueryBounded_mul {WZ α : Type} {cost : ιE → ℕ} {k : ℕ}
    (hcost : ∀ q, cost q ≤ k) {Y : ProbOracleComp (QPorts WZ LE E) α} {n : ℕ}
    (hY : OracleComp.IsQueryBounded Y n) :
    OracleComp.IsCostBounded (portCost cost) Y (n * k) :=
  hY.isCostBounded_mul_of_forall_le fun x => by
    rcases x with j | op | ⟨q, e⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact hcost q

end Port

namespace QMachine

variable {O : Type} {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

/-- **The port budget of a linked program**: a program with at most `m` calls, linked against a
hosted machine with budget `t`, makes port calls of cost at most `t + m * (t + 1)` when every port
call costs at most `1`. -/
theorem isCostBounded_portCost_host_link {M : QMachine O LI I LE E} {t m : ℕ} (hM : M.IsBounded t)
    {WC β : Type} {Y : ProbOracleComp (QPorts WC LE E) β} (hY : OracleComp.IsQueryBounded Y m)
    {cost : ιI → ℕ} (hcost : ∀ q, cost q ≤ 1) :
    OracleComp.IsCostBounded (portCost cost) ((M.host WC).link Y) (t + m * (t + 1)) :=
  isCostBounded_portCost_of_isQueryBounded hcost (QMachine.isQueryBounded_host_link hM hY)

/-- **The port budget of a program linked against a lifted machine**: as
`isCostBounded_portCost_host_link`, for the machine lifted past a port (`QMachine.liftRight`),
whose budget is one more. -/
theorem isCostBounded_portCost_liftRight_host_link {ιL : Type} (LL : ιL → Type) (L : ιL → Type)
    {M : QMachine O LI I LE E} {t m : ℕ} (hM : M.IsBounded t) {WC β : Type}
    {Y : ProbOracleComp (QPorts WC (Sum.elim LL LE) (L ⊕ₒ E)) β}
    (hY : OracleComp.IsQueryBounded Y m) {cost : ιL ⊕ ιI → ℕ} (hcost : ∀ q, cost q ≤ 1) :
    OracleComp.IsCostBounded (portCost cost) (((M.liftRight LL L).host WC).link Y)
      (t + 1 + m * (t + 2)) :=
  isCostBounded_portCost_host_link (QMachine.isBounded_liftRight LL L hM) hY hcost

end QMachine

/-! ### Polynomial budgets -/

/-- The port budget of an environment with call budget `pZ` linked against an adversary with call
budget `pA`, lifted past the party port: `(pA + 1) + pZ * (pA + 2)`. -/
noncomputable def countPoly (pA pZ : Polynomial ℕ) : Polynomial ℕ :=
  (pA + 1) + pZ * (pA + 2)

/-- `countPoly` evaluated: `(pA κ + 1) + pZ κ * (pA κ + 2)`. -/
theorem countPoly_eval (pA pZ : Polynomial ℕ) (κ : ℕ) :
    (countPoly pA pZ).eval κ = pA.eval κ + 1 + pZ.eval κ * (pA.eval κ + 2) := by
  simp only [countPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat]

section Exec

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {LP : ℕ → Fin n × In → Type}
  {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-- **Port budgets of the execution from the polynomial budgets**: for an adversary with call
budget `pA` and an environment with call budget `pZ`, the environment's program linked against the
adversary lifted past the party port, as in `qExecMachine`, makes port calls of cost at most
`(countPoly pA pZ).eval κ`, for every port cost of at most `1` on the routed interface. -/
theorem isCostBounded_portCost_exec {A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LAdv}
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) {Z : QEnvironment n In Out AdvQ AdvR LP LAdv}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) {cost : (Fin n × In) ⊕ RoutedNetQ n In NetQ → ℕ}
    (hcost : ∀ q, cost q ≤ 1) (κ : ℕ) (C : Finset (Fin n)) (z : List Bool) :
    OracleComp.IsCostBounded (portCost cost)
      ((((A κ C).liftRight (LP κ) (partySpec n In Out)).host (Z.Reg κ)).link (Z κ z))
      ((countPoly pA pZ).eval κ) := by
  rw [countPoly_eval]
  exact QMachine.isCostBounded_portCost_liftRight_host_link (LP κ) (partySpec n In Out) (hA κ C)
    (hZ κ z) hcost

end Exec

end Cslib.Crypto.Protocols.UC.Quantum
