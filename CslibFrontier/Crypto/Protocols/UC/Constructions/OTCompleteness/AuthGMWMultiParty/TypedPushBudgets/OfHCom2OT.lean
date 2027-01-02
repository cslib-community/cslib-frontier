/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete

/-!
# Shared `hetOuterCost` Query Budgets for `AuthGMWWordOfHCom2` and `AuthGMWWordOfHCom2OT`

Original library infrastructure (no cited external theorem) factoring the weighted `hetOuterCost`
budgets of the commitment-hybrid simulator stacks
`compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap)` and `authGMWWordSimOfHCom2OT n cap`
shared by downstream `UC.TypedPush` lifts (`TypedPushBudgets.OfBitOT` and
`TypedPushPolyTimeSFEMultiParty.Budgets`).

Every statement holds for all `n : ℕ`, `cap`, `κ`, static `Cset : Finset (Fin n)`, arbitrary
ideal-network costs, and simulator states in the pull-based UC model (not ITM UC [Canetti2020]);
private coins are uncharged. Given any `hetOuterCost B` bound on `authGMWSimWord`, the
`authGMWWordSimOfHCom2` and `hetMultiHybridSim` tail layers keep subroutine traffic inside `.sub`
at cost `0` and forward outer queries unchanged.

## Main results

* `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWSimWordOfHCom2`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWWordSimOfHCom2OT`: weighted `hetOuterCost`
  preservation and subroutine-query collapse through the `OfHCom2` and `OfHCom2OT` simulator
  stacks.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

private theorem isCostBounded_authGMWWordSimOfHCom2 {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (B : ℕ) (q : AuthGMWOfHCom2RealQ n)
    (s : (authGMWWordSimOfHCom2 n cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (hetOuterCost B))
      (((authGMWWordSimOfHCom2 n cap κ Cset).handle q).run s) (hetOuterCost B q) := by
  rcases q with p | nq | ⟨j, sq⟩
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (.inl p))
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (.inr (.outer nq)))
  · exact Fin.cases (motive := fun j => ∀ sq', OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (hetOuterCost B))
        (((authGMWWordSimOfHCom2 n cap κ Cset).handle (.inr (.sub j sq'))).run s) 0)
      (fun _ => (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
          (fun _ => rfl) _).interpret fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr q₀ => isCostBounded_hetSub_map
            (SubQ := fun i => RoutedNetQ n (AuthGMWSubIn n i) (AuthGMWSubBackQ n i)) B 0 q₀ _)
      (fun e qₑ => isCostBounded_hetSub_map
        (SubQ := fun i => RoutedNetQ n (AuthGMWSubIn n i) (AuthGMWSubBackQ n i)) B e.succ qₑ _)
      j sq

/-- `compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap)` inherits any `hetOuterCost B`
bound on `authGMWSimWord` under an arbitrary ideal-network cost `cost`. -/
theorem isCostBounded_authGMWSimWordOfHCom2 {n B : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) {cost : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ}
    (hAG : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (((authGMWSimWord n cap κ Cset).handle q).run s) (hetOuterCost B q))
    (q : AuthGMWOfHCom2RealQ n)
    (s : (compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap) κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (((compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap) κ Cset).handle q).run s)
      (hetOuterCost B q) :=
  isCostBounded_comp_run (M := authGMWSimWord n cap κ Cset) hAG
    (isCostBounded_authGMWWordSimOfHCom2 cap κ Cset B q s.1) s.2

/-- `authGMWWordSimOfHCom2OT` inherits any `hetOuterCost B` bound on `authGMWSimWord` under an
arbitrary ideal-network cost `cost`. -/
theorem isCostBounded_authGMWWordSimOfHCom2OT {n B : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) {cost : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ}
    (hAG : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (((authGMWSimWord n cap κ Cset).handle q).run s) (hetOuterCost B q))
    (q : AuthGMWOfHCom2OTRealQ n) (s : (authGMWWordSimOfHCom2OT n cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (((authGMWWordSimOfHCom2OT n cap κ Cset).handle q).run s) (hetOuterCost B q) :=
  isCostBounded_comp_run (M := authGMWSimWord n cap κ Cset) hAG
    (isCostBounded_comp_run (M := authGMWWordSimOfHCom2 n cap κ Cset)
      (isCostBounded_authGMWWordSimOfHCom2 cap κ Cset B)
      (isCostBounded_hetMulti_outer _ κ Cset B q s.1.1) s.1.2) s.2

end Cslib.Crypto.Protocols.UC

end
