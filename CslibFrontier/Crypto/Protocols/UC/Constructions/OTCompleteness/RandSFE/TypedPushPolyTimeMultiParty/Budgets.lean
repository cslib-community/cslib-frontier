/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfMultiParty
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushOfBitOT.Budgets
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# External-Query Budgets for the Multi-Party Randomized SFE Simulators

Computes the per-activation external-query budgets of `randSFESimOfBC`, `randSFESimOfHCom2`, and
`randSFESimOfHCom2OT`, which determine the ideal-side `UC.TypedPush` fuel in
`RandSFE.TypedPushPolyTimeMultiParty`, and the outer-query reductions used by `.Thresholds`.

## Model and scope

Original library infrastructure supporting `#1212` and `#5285` for the fixed-`n`, single-session,
static-corruption, pull-based simulators of `RandSFE.OfMultiParty` (arbitrary widths and circuit
families, no hardness assumptions). Private coins are uncharged, and total sampling-call
`Machine.IsBounded` bounds are not stated.

* **Transfer from bit OT.** The four simulators run `authGMWSimWord` behind different subroutine
  simulators that forward every outer `AuthGMWNetQ` query and answer all other queries without an
  external query. Hence every external-query budget `b` holds for `randSFESimOfHCom2`,
  `randSFESimOfHCom2OT`, and (when `n ≠ 1`) `randSFESimOfBC` if and only if it holds for
  `randSFESimOfBitOT` (at `b = 0`, both sides hold iff `Cset = Finset.univ`), so upper and lower
  bounds transfer from `TypedPushOfBitOT.Budgets`.
* **Explicit broadcast.** `authGMWBCRelay` adds only outer queries on which `authGMWSimWord` stays
  silent, so it leaves the budget unchanged for `n ≠ 1`. At `n = 1`, `Cset = ∅`, `relayOne` polls
  the ideal functionality twice before forwarding `startOpen`, raising the budget from `2` to `3`.
* **Exactness.** Budgets are least over arbitrary simulator pre-states (reachability from `init` is
  not claimed) at every nonempty proper `Cset` with `0 < wOut κ`, and at `n = 1`, `Cset = ∅`. No
  lower bound is claimed at `Cset = ∅` for `n ≥ 2`, nor at partial corruption when `wOut κ = 0`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFESimOfBCExtBound`: external-query budget of `randSFESimOfBC`.
* `Cslib.Crypto.Protocols.UC.randSFEOuterQ`: outer-query embedding shared by the hybrid protocols.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfHCom2_iff`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfHCom2OT_iff`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfBC_iff`: budget equivalence with
  `randSFESimOfBitOT`.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfBC`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfHCom2`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfHCom2OT`: per-activation budgets.
* `Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfBC`,
  `Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfHCom2`,
  `Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfHCom2OT`,
  `Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfBC_empty_one`,
  `Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfHCom2_empty_one`,
  `Cslib.Crypto.Protocols.UC.isLeast_extQueryBound_randSFESimOfHCom2OT_empty_one`: exact budgets.
* `Cslib.Crypto.Protocols.UC.randSFEOfHCom2_honest_handle_outer`,
  `Cslib.Crypto.Protocols.UC.randSFEOfHCom2OT_honest_handle_outer`: outer-query reductions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState
open AuthGMWSim (IdealNetSpec)

/-- Per-activation external-query budget of `randSFESimOfBC` at corruption set `Cset`: `3` when
`n = 1` and `Cset = ∅`, and `randSFESimOfBitOTExtBound Cset` otherwise (`0` at `Finset.univ`, `2` at
`∅` for `n ≥ 2`, and `2 * Cset.card + 4` under partial corruption). -/
@[expose] def randSFESimOfBCExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if n = 1 ∧ Cset = ∅ then 3 else randSFESimOfBitOTExtBound Cset

/-- Embed an outer scheduling query (`AuthGMWNetQ n`, or `AuthGMWBCNetQ n` for explicit broadcast)
into the routed real network of a multi-party randomized SFE protocol. -/
@[expose] def randSFEOuterQ {n m : ℕ} {OQ : Type} {SubQ : Fin m → Type} (q : OQ) :
    RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (SFEInput (List Bool))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ m OQ SubQ))) :=
  .inr (.inr (.inr (.inr (.inr (.outer q)))))

/-! ### Runs of `authGMWSimWord` programs against the ideal functionality -/

private abbrev LiftSFE {n : ℕ} {I O Q R α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ n I Q) (RoutedNetR O R)) α) :=
  liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) p

private theorem runFrom_liftSFE_bind {n : ℕ} {ι I O Q R α β : Type} {E : ι → Type}
    (M : Machine E (netSpec (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n I Q))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR O R))))
    (p : ProbOracleComp (netSpec (RoutedNetQ n I Q) (RoutedNetR O R)) α)
    (f : α → ProbOracleComp (netSpec (RoutedNetQ n I Q) (RoutedNetR O R)) β) (s : M.State) :
    M.runFrom (LiftSFE (p >>= f)) s =
      M.runFrom (LiftSFE p) s >>= fun x => M.runFrom (LiftSFE (f x.1)) x.2 :=
  (congrArg (M.runFrom · s) (OracleComp.interpret_bind _ p f)).trans (Machine.runFrom_bind M _ _ s)

section Core

variable {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (κ : ℕ) (Cset : Finset (Fin n))

private abbrev gmwSim :=
  maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)

private abbrev gcap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
  (xorRandCircuit n wIn wRand wOut C)

private abbrev coreRun {α : Type} (p : ProbOracleComp (IdealNetSpec n) α) (sD : DenseAuthState n) :=
  (randSFEHonestSim n wIn wRand κ Cset).runFrom
    (LiftSFE ((gmwSim wIn wRand wOut C κ Cset).runFrom (LiftSFE p) sD)) PUnit.unit

private theorem coreRun_bind {α β : Type} (p : ProbOracleComp (IdealNetSpec n) α)
    (f : α → ProbOracleComp (IdealNetSpec n) β) (sD : DenseAuthState n) :
    coreRun wIn wRand wOut C κ Cset (p >>= f) sD =
      coreRun wIn wRand wOut C κ Cset p sD >>= fun x =>
        coreRun wIn wRand wOut C κ Cset (f x.1.1) x.1.2 :=
  (congrArg (fun q => (randSFEHonestSim n wIn wRand κ Cset).runFrom (LiftSFE q) PUnit.unit)
    (runFrom_liftSFE_bind (gmwSim wIn wRand wOut C κ Cset) p f sD)).trans
    (runFrom_liftSFE_bind (randSFEHonestSim n wIn wRand κ Cset) _ _ PUnit.unit)

private theorem coreRun_map {α β : Type} (f : α → β) (p : ProbOracleComp (IdealNetSpec n) α)
    (sD : DenseAuthState n) : coreRun wIn wRand wOut C κ Cset (f <$> p) sD =
      (fun x => ((f x.1.1, x.1.2), PUnit.unit)) <$> coreRun wIn wRand wOut C κ Cset p sD := by
  rw [map_eq_bind_pure_comp, coreRun_bind]
  exact (map_eq_bind_pure_comp _ _ _).symm

private def Within {α : Type} (p : ProbOracleComp (IdealNetSpec n) α) (b : ℕ) : Prop :=
  ∀ sD, ProbOracleComp.IsQueryBounded (coreRun wIn wRand wOut C κ Cset p sD) b

variable {wIn wRand wOut C κ Cset}

private theorem isExt_gmwSim : (gmwSim wIn wRand wOut C κ Cset).IsExtQueryBounded (n + 2) :=
  fun q s => OracleComp.IsCostBounded.of_le (isQueryBounded_maliciousGMWCircuitFamilySimHandle n
    (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C) κ Cset q s)
    fun c => by rcases c with _ | _ <;> simp

private theorem isExt_honestSim (n : ℕ) (wIn wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFEHonestSim n wIn wRand κ Cset).IsExtQueryBounded 1 := fun q s =>
  (OracleComp.isCostBounded_run_lift_map s).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (randSFESimQuery (wIn κ) (wRand κ) q))

private theorem Within.zero {α : Type} {p : ProbOracleComp (IdealNetSpec n) α}
    (hp : ProbOracleComp.IsQueryBounded p 0) (b : ℕ) : Within wIn wRand wOut C κ Cset p b :=
  fun sD => (Machine.isExtQueryBounded_runFrom (isExt_honestSim n wIn wRand κ Cset)
    (isExtQueryBounded_liftSubNet (Machine.isExtQueryBounded_runFrom isExt_gmwSim
      (isExtQueryBounded_liftSubNet hp) sD)) _).mono (Nat.zero_le _)

private theorem Within.mono {α : Type} {p : ProbOracleComp (IdealNetSpec n) α} {a b : ℕ}
    (hp : Within wIn wRand wOut C κ Cset p a) (h : a ≤ b) : Within wIn wRand wOut C κ Cset p b :=
  fun sD => (hp sD).mono h

private theorem Within.bind {α β : Type} {p : ProbOracleComp (IdealNetSpec n) α}
    {f : α → ProbOracleComp (IdealNetSpec n) β} {a b : ℕ}
    (hp : Within wIn wRand wOut C κ Cset p a) (hf : ∀ x, Within wIn wRand wOut C κ Cset (f x) b) :
    Within wIn wRand wOut C κ Cset (p >>= f) (a + b) := fun sD => by
  rw [coreRun_bind]
  exact (hp sD).bind fun x => hf x.1.1 x.1.2

private theorem within_map_iff {α β : Type} (f : α → β) {p : ProbOracleComp (IdealNetSpec n) α}
    {b : ℕ} : Within wIn wRand wOut C κ Cset (f <$> p) b ↔ Within wIn wRand wOut C κ Cset p b :=
  forall_congr' fun sD => by
    rw [coreRun_map]
    exact OracleComp.isCostBounded_map_iff _ _ _

private theorem within_run {ιE α : Type} {E : ιE → Type} {M : Machine (IdealNetSpec n) E}
    {c : ιE → ℕ} (hM : ∀ q s, Within wIn wRand wOut C κ Cset ((M.handle q).run s) (c q))
    {p : ProbOracleComp E α} {b : ℕ} (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) p b)
    (s : M.State) : Within wIn wRand wOut C κ Cset (M.runFrom p s) b := by
  induction p using OracleComp.induction generalizing b s with
  | pure a => exact .zero (.pure _ 0) b
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    refine Within.mono ?_ (Nat.add_sub_of_le hq).le
    refine Eq.mpr (congrArg (Within wIn wRand wOut C κ Cset · _)
      (Machine.runFrom_bind M (OracleComp.query q) k s)) (Within.bind ?_ fun x => ih _ (hk _) _)
    rcases q with m | q
    · exact .zero ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) fun _ => 1) (Sum.inl m))) _
    · exact (Machine.runFrom_query M q s).symm ▸ hM q s

end Core

/-! ### Outer-query forwarding -/

private abbrev OuterQ (n m : ℕ) (I OQ : Type) (SQ : Fin m → Type) :=
  RoutedNetQ n I (HetMultiNetQ m OQ SQ)
private abbrev OuterR (O OR SR : Type) := RoutedNetR O (OR ⊕ SR)

private def fwdCost {n m : ℕ} {I OQ : Type} {SQ : Fin m → Type} : OuterQ n m I OQ SQ → ℕ
  | .inr (.outer _) => 1
  | _ => 0

private structure Forwards {n m : ℕ} {I O OQ OR SR₁ SR₂ : Type} {SQ₁ SQ₂ : Fin m → Type}
    (M : Machine (netSpec (OuterQ n m I OQ SQ₂) (OuterR O OR SR₂))
      (netSpec (OuterQ n m I OQ SQ₁) (OuterR O OR SR₁))) : Prop where
  outer : ∀ q s, (M.handle (.inr (.outer q))).run s =
    (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inr (.outer q))
  sub : ∀ q, fwdCost q = 0 → ∀ s,
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fwdCost) ((M.handle q).run s) 0

private structure OuterSim {n m : ℕ} {SR : Type} {SQ : Fin m → Type} (κ c : ℕ)
    (Cset : Finset (Fin n)) (M : Machine (IdealNetSpec n)
      (netSpec (OuterQ n m (AuthGMWInput n) (AuthGMWNetQ n) SQ)
        (OuterR AuthGMWOutput AuthGMWNetR SR))) where
  get : M.State → AuthGMWSimWordState n
  put : M.State → AuthGMWSimWordState n → M.State
  surj : ∀ a, ∃ s, get s = a
  outer : ∀ q s, (M.handle (.inr (.outer q))).run s =
    (fun r => (.inr (.inl r.1), put s r.2)) <$> simNetWord κ c Cset q (get s)
  sub : ∀ q, fwdCost q = 0 → ∀ s, ProbOracleComp.IsQueryBounded ((M.handle q).run s) 0

private theorem isCostBounded_run_zero {ι ιE α : Type} {I : ι → Type} {E : ιE → Type}
    {M : Machine I E} {c : ιE → ℕ} {c' : ι → ℕ}
    (hM : ∀ q, c q = 0 → ∀ s,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c') ((M.handle q).run s) 0)
    {p : ProbOracleComp E α} (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) p 0)
    (s : M.State) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c') (M.runFrom p s) 0 := by
  induction p using OracleComp.induction generalizing s with
  | pure a => exact .pure _ 0
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    refine Eq.mpr (congrArg (OracleComp.IsCostBounded _ · 0)
      (Machine.runFrom_bind M (OracleComp.query q) k s))
      (OracleComp.IsCostBounded.bind_zero_left ?_ fun x =>
        ih x.1 ((hk x.1).mono (Nat.sub_le _ _)) x.2)
    rcases q with m | q
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) c') (Sum.inl m))
    · exact (Machine.runFrom_query M q s).symm ▸ hM q (Nat.le_zero.mp hq) s

section Forwarding

variable {n m : ℕ} {I O OQ OR : Type}

private theorem isCostBounded_query_zero {R : Type} {SQ : Fin m → Type} {q : OuterQ n m I OQ SQ}
    (hq : fwdCost q = 0) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fwdCost)
      (ProbOracleComp.query (spec := netSpec (OuterQ n m I OQ SQ) R) q) 0 :=
  hq ▸ ProbOracleComp.isCostBounded_query fwdCost q

private theorem Forwards.comp {SR₁ SR₂ SR₃ : Type} {SQ₁ SQ₂ SQ₃ : Fin m → Type}
    {A : Machine (netSpec (OuterQ n m I OQ SQ₂) (OuterR O OR SR₂))
      (netSpec (OuterQ n m I OQ SQ₁) (OuterR O OR SR₁))}
    {B : Machine (netSpec (OuterQ n m I OQ SQ₃) (OuterR O OR SR₃))
      (netSpec (OuterQ n m I OQ SQ₂) (OuterR O OR SR₂))}
    (hA : Forwards A) (hB : Forwards B) : Forwards (A.comp B) where
  outer q s := by
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> B.runFrom p s.2) (hA.outer q s.1)).trans ?_
    simp only [Machine.runFrom_map, Machine.runFrom_query, hB.outer, Functor.map_map]
    refine congrArg (· <$> _) (funext fun r => ?_)
    rcases r with _ | (_ | _) <;> rfl
  sub q hq s := (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isCostBounded_run_zero hB.sub (hA.sub q hq s.1) s.2)

private def OuterSim.comp {SR₁ SR₂ : Type} {SQ₁ SQ₂ : Fin m → Type} {κ c : ℕ}
    {Cset : Finset (Fin n)}
    {S : Machine (IdealNetSpec n) (netSpec (OuterQ n m (AuthGMWInput n) (AuthGMWNetQ n) SQ₂)
      (OuterR AuthGMWOutput AuthGMWNetR SR₂))}
    {A : Machine (netSpec (OuterQ n m (AuthGMWInput n) (AuthGMWNetQ n) SQ₂)
        (OuterR AuthGMWOutput AuthGMWNetR SR₂))
      (netSpec (OuterQ n m (AuthGMWInput n) (AuthGMWNetQ n) SQ₁)
        (OuterR AuthGMWOutput AuthGMWNetR SR₁))}
    (hS : OuterSim κ c Cset S) (hA : Forwards A) : OuterSim κ c Cset (A.comp S) where
  get s := hS.get s.2
  put s a := (s.1, hS.put s.2 a)
  surj a := by
    obtain ⟨sA, _⟩ := A.init.eval.support_nonempty
    obtain ⟨sS, h⟩ := hS.surj a
    exact ⟨(sA, sS), h⟩
  outer q s := by
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> S.runFrom p s.2) (hA.outer q s.1)).trans ?_
    simp only [Machine.runFrom_map, Machine.runFrom_query, hS.outer, Functor.map_map]
    rfl
  sub q hq s := (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isCostBounded_run_zero hS.sub (hA.sub q hq s.1) s.2)

private theorem forwards_hetMulti {SI SO NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) → Adversary n (RoutedNetQ n (SI j) (NQ₁ j)) (RoutedNetR (SO j) (NR₁ j))
      (RoutedNetQ n (SI j) (NQ₂ j)) (RoutedNetR (SO j) (NR₂ j))) (κ : ℕ) (Cset : Finset (Fin n)) :
    Forwards (hetMultiHybridSim (In := I) (Out := O) (NetQ := OQ) (NetR := OR) S κ Cset) := by
  rw [hetMultiHybridSim_apply]
  refine ⟨fun q s => StateT.run_lift_map outerReply _ s, ?_⟩
  rintro (p | nq | ⟨j, sq⟩) hq s
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr (isCostBounded_query_zero rfl)
  · cases hq
  · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
      (fun _ => rfl) _).interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr q' => (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_query_zero rfl)

end Forwarding

private def outerSim_authGMWSimWord {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    OuterSim κ (cap κ) Cset (authGMWSimWord n cap κ Cset) where
  get := id
  put _ a := a
  surj a := ⟨a, rfl⟩
  outer _ _ := rfl
  sub q hq s := by
    rcases q with _ | nq | ⟨j, sq⟩
    · exact .pure _ 0
    · cases hq
    · exact Fin.cases (fun _ => .pure _ 0)
        (fun _ _ => ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0) j sq

private theorem forwards_simOfHCom2 {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    Forwards (authGMWWordSimOfHCom2 n cap κ Cset) where
  outer _ _ := rfl
  sub q hq s := by
    rcases q with p | nq | ⟨j, sq⟩
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_query_zero rfl)
    · cases hq
    · refine Fin.cases (fun q₀ => ?_) (fun e qe => ?_) j sq
      · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
          (fun _ => rfl) _).interpret fun
          | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
          | .inr q' => (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_query_zero rfl)
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_query_zero rfl)

private def outerSimOfHCom2 {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    OuterSim κ (cap κ) Cset (compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap) κ Cset) :=
  (outerSim_authGMWSimWord cap κ Cset).comp (forwards_simOfHCom2 cap κ Cset)

private def outerSimOfHCom2OT {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    OuterSim κ (cap κ) Cset (authGMWWordSimOfHCom2OT n cap κ Cset) :=
  (outerSim_authGMWSimWord cap κ Cset).comp
    ((forwards_hetMulti _ κ Cset).comp (forwards_simOfHCom2 cap κ Cset))

private def outerSimOfBitOT {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    OuterSim κ (cap κ) Cset (authGMWWordSimOfBitOT n cap κ Cset) :=
  (outerSimOfHCom2OT cap κ Cset).comp (forwards_hetMulti _ κ Cset)

/-! ### Reduction of the full simulators to `simNetWord` -/

section Reduction

variable {n : ℕ}

private theorem layer_handle {ι I O Q R Q₂ R₂ : Type} {E : ι → Type}
    (M : Machine E (netSpec (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n I Q))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR O R))))
    (S : Machine (netSpec (RoutedNetQ n I Q) (RoutedNetR O R))
      (netSpec (RoutedNetQ n I Q₂) (RoutedNetR O R₂)))
    (q : RoutedNetQ n I Q₂) (sS : S.State) (sM : M.State) :
    (((hybridSimMachine S).comp M).handle (.inr (.inr q))).run (sS, sM) =
      (fun x => (.inr (.inr x.1.1), (x.1.2, x.2))) <$>
        M.runFrom (LiftSFE ((S.handle q).run sS)) sM := by
  change Equiv.prodAssoc _ _ _ <$> M.runFrom (liftSubNet
    (((fun r => Sum.inr (Sum.inr r)) <$> S.handle q).run sS)) sM = _
  rw [StateT.run_map]
  refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·) ((congrArg (M.runFrom · sM)
    (OracleComp.interpret_map _ _ _)).trans (Machine.runFrom_map _ _ _ _))).trans ?_
  exact Functor.map_map _ _ _

variable (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (κ : ℕ) (Cset : Finset (Fin n))

private abbrev midSim {Q R : Type} (S : Machine (IdealNetSpec n)
    (netSpec (RoutedNetQ n (AuthGMWInput n) Q) (RoutedNetR AuthGMWOutput R))) :=
  (hybridSimMachine (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
    (NetR := Unit) S).comp (gmwSim wIn wRand wOut C κ Cset)

private abbrev honSim {Q R : Type} (S : Machine (IdealNetSpec n)
    (netSpec (RoutedNetQ n (AuthGMWInput n) Q) (RoutedNetR AuthGMWOutput R))) :=
  (hybridSimMachine (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
    (NetR := Unit) (midSim wIn wRand wOut C κ Cset S)).comp (randSFEHonestSim n wIn wRand κ Cset)

variable {wIn wRand wOut C κ Cset} {Q R : Type} {S : Machine (IdealNetSpec n)
    (netSpec (RoutedNetQ n (AuthGMWInput n) Q) (RoutedNetR AuthGMWOutput R))}

private theorem honSim_handle (q : RoutedNetQ n (AuthGMWInput n) Q) (sS : S.State)
    (sD : DenseAuthState n) :
    ((honSim wIn wRand wOut C κ Cset S).handle (.inr (.inr (.inr (.inr q))))).run
        ((sS, sD), PUnit.unit) =
      (fun x => (.inr (.inr (.inr (.inr x.1.1.1))), ((x.1.1.2, x.1.2), x.2))) <$>
        coreRun wIn wRand wOut C κ Cset ((S.handle q).run sS) sD := by
  refine (layer_handle (randSFEHonestSim n wIn wRand κ Cset) (midSim wIn wRand wOut C κ Cset S)
    (.inr (.inr q)) (sS, sD) PUnit.unit).trans ?_
  refine (congrArg (fun p => _ <$> (randSFEHonestSim n wIn wRand κ Cset).runFrom (LiftSFE p) _)
    ((layer_handle (gmwSim wIn wRand wOut C κ Cset) S q sS sD).trans
      (map_eq_bind_pure_comp _ _ _))).trans ?_
  refine (congrArg (_ <$> ·) (runFrom_liftSFE_bind (randSFEHonestSim n wIn wRand κ Cset) _ _
    PUnit.unit)).trans ?_
  exact (map_bind _ _ _).trans (map_eq_bind_pure_comp _ _ _).symm

private theorem honSim_isExt {b : ℕ} (hb : 1 ≤ b)
    (hS : ∀ q s, Within wIn wRand wOut C κ Cset ((S.handle q).run s) b) :
    (honSim wIn wRand wOut C κ Cset S).IsExtQueryBounded b := by
  have hH := isExt_honestSim n wIn wRand κ Cset
  have hm (q) (s : (midSim wIn wRand wOut C κ Cset S).State)
      (h : ProbOracleComp.IsQueryBounded
        (((midSim wIn wRand wOut C κ Cset S).handle q).run s) 0) :=
    layer_handle (randSFEHonestSim n wIn wRand κ Cset) _ q s PUnit.unit ▸
      (OracleComp.isCostBounded_map_iff _ _ _).mpr ((Machine.isExtQueryBounded_runFrom hH
        (isExtQueryBounded_liftSubNet h) PUnit.unit).mono (Nat.zero_le b))
  rintro (p | ⟨⟩ | (p | ⟨⟩ | q)) ⟨⟨sS, sD⟩, ⟨⟩⟩
  case inl | inr.inl =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((Machine.isExtQueryBounded_runFrom hH
      ((OracleComp.isCostBounded_run_lift_map _).mpr
        (ProbOracleComp.isCostBounded_query (fun _ => 1) _)) PUnit.unit).mono hb)
  case inr.inr.inl => exact hm (.inl p) (sS, sD) (.pure _ 0)
  case inr.inr.inr.inl => exact hm (.inr (.inl ())) (sS, sD) (.pure _ 0)
  case inr.inr.inr.inr =>
    exact honSim_handle q sS sD ▸ (OracleComp.isCostBounded_map_iff _ _ _).mpr (hS q sS sD)

private theorem not_honSim_isExt_zero
    (h : (honSim wIn wRand wOut C κ Cset S).IsExtQueryBounded 0) : False := by
  let M := midSim wIn wRand wOut C κ Cset S
  obtain ⟨sM, _⟩ := M.init.eval.support_nonempty
  have heq : ((hybridSimMachine (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit) M).handle (.inr (.inl ()))).run sM =
      (fun r => (outerReply r, sM)) <$> queryNet (.inr (.inl ())) :=
    StateT.run_lift_map outerReply _ sM
  have h1 : ProbOracleComp.IsQueryBounded ((randSFEHonestSim n wIn wRand κ Cset).runFrom
      ((fun r => (outerReply r, sM)) <$> queryNet (.inr (.inl ()))) PUnit.unit) 0 :=
    heq ▸ (OracleComp.isCostBounded_map_iff _ _ _).mp (h (.inr (.inl ())) (sM, PUnit.unit))
  have h2 : ProbOracleComp.IsQueryBounded (queryNet (NetQ := RoutedNetQ n (SFEInput (List Bool))
      (SFEBackdoor n)) (NetR := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n))
      (.inr .query)) 0 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mp (randSFEHonestSim_handle_run n wIn wRand κ Cset
      (.inr (.inl ())) PUnit.unit ▸ Machine.runFrom_query _ _ _ ▸
        (OracleComp.isCostBounded_map_iff _ _ _).mp (Machine.runFrom_map _ _ _ _ ▸ h1))
  exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h2).1 (Nat.not_succ_le_zero 0)

private theorem within_of_honSim {b : ℕ}
    (h : (honSim wIn wRand wOut C κ Cset S).IsExtQueryBounded b) (q) (s) :
    Within wIn wRand wOut C κ Cset ((S.handle q).run s) b := fun sD =>
  (OracleComp.isCostBounded_map_iff _ _ _).mp
    (honSim_handle (wIn := wIn) (wRand := wRand) (C := C) q s sD ▸ h _ ((s, sD), PUnit.unit))

private theorem isExt_iff_simNetWord {m c b : ℕ} {SQ : Fin m → Type} {SR : Type}
    {S : Machine (IdealNetSpec n) (netSpec (OuterQ n m (AuthGMWInput n) (AuthGMWNetQ n) SQ)
      (OuterR AuthGMWOutput AuthGMWNetR SR))} (hS : OuterSim κ c Cset S) (hb : 1 ≤ b) :
    (honSim wIn wRand wOut C κ Cset S).IsExtQueryBounded b ↔
      ∀ nq s, Within wIn wRand wOut C κ Cset (simNetWord κ c Cset nq s) b := by
  refine ⟨fun h nq a => ?_, fun h => honSim_isExt hb fun q s => ?_⟩
  · obtain ⟨s, rfl⟩ := hS.surj a
    exact (within_map_iff _).mp (hS.outer nq s ▸ within_of_honSim h (.inr (.outer nq)) s)
  · rcases q with p | nq | ⟨j, sq⟩
    · exact .zero (hS.sub (.inl p) rfl s) b
    · exact hS.outer nq s ▸ (within_map_iff _).mpr (h nq (hS.get s))
    · exact .zero (hS.sub (.inr (.sub j sq)) rfl s) b

end Reduction

private theorem fullSim_isExt_univ {n : ℕ} {In Out NQ NR Q' R' : Type}
    (π : Protocol n In Out NQ NR) (S : Adversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR) Q' R')
    (κ b : ℕ) {Cset : Finset (Fin n)} (hC : Cset = Finset.univ) :
    (fullCorruptionSim π S κ Cset).IsExtQueryBounded b := by
  rw [show fullCorruptionSim π S κ Cset = localSim π κ Cset from ite_eq_left hC]
  exact fun _ _ => (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le b)

private theorem fullSim_isExt_iff {n : ℕ} {In Out NQ NR Q' R' : Type} {π : Protocol n In Out NQ NR}
    {S : Adversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR) Q' R'} {κ b : ℕ}
    {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    (fullCorruptionSim π S κ Cset).IsExtQueryBounded b ↔ (S κ Cset).IsExtQueryBounded b := by
  rw [show fullCorruptionSim π S κ Cset = S κ Cset from ite_eq_right hC]

private theorem isExt_bitOT_iff {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)} {κ b : ℕ}
    {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) (hb : 1 ≤ b) :
    (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded b ↔
      ∀ nq s, Within wIn wRand wOut C κ Cset (simNetWord κ (gcap wIn wRand wOut C κ) Cset nq s) b :=
  (fullSim_isExt_iff hC).trans (isExt_iff_simNetWord (outerSimOfBitOT _ κ Cset) hb)

/-! ### Cost of the explicit-broadcast relay -/

section Broadcast

variable {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
  {κ : ℕ} {Cset : Finset (Fin n)}

private theorem runFrom_liftSFE_query {ι I O Q R : Type} {E : ι → Type}
    (M : Machine E (netSpec (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n I Q))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR O R)))) (q : RoutedNetQ n I Q)
    (s : M.State) : M.runFrom (LiftSFE (queryNet (NetR := RoutedNetR O R) q)) s =
      (fun y => (subReply y.1, y.2)) <$> (M.handle (.inr (.inr q))).run s :=
  (congrArg (M.runFrom · s) (OracleComp.interpret_query _ (Sum.inr q))).trans
    ((Machine.runFrom_map M _ _ s).trans (congrArg (_ <$> ·) (Machine.runFrom_query M _ s)))

private def IsPoll : AuthGMWBackQ n → Prop
  | .queryWire _ _ | .queryOpen _ _ => True
  | _ => False

private theorem coreRun_poll (hU : Cset ≠ Finset.univ) {bq : AuthGMWBackQ n} (hq : IsPoll bq)
    (sD : DenseAuthState n) : ∃ (a : _ → RoutedNetR AuthGMWOutput (AuthGMWBackR n))
      (sD' : _ → DenseAuthState n), ∀ {α : Type} (k : _ → ProbOracleComp (IdealNetSpec n) α),
        coreRun wIn wRand wOut C κ Cset (queryNet (.inr bq) >>= k) sD =
          queryNet (.inr .query) >>= fun r =>
            coreRun wIn wRand wOut C κ Cset (k (a r)) (sD' r) := by
  let f (sub : Fin n → Bool) : AuthGMWBackR n × DenseAuthState n :=
    let D := xorRandCircuit n wIn wRand wOut C
    let wI := wIn κ + wRand κ
    let M := gmwCodeCap n wI (D κ).code
    ((sD.normalizeCap M).syncHonest M wI (gmwCodeWireSpec n wI (D κ).code)
      (gmwCodePartyOpenWires n wI (D κ).code) Cset sub).stepBackdoor M bq
  let subOf : GMWCircuitFamilyIdealR n → Fin n → Bool := fun
    | .inr (.status st) => st.submitted
    | _ => fun _ => false
  let g (r : GMWCircuitFamilyIdealR n) :=
    f (subOf (subReply (randSFESimReply (n := n) (.inr (.inr (.inr .query))) r)))
  have hG : (gmwSim wIn wRand wOut C κ Cset).runFrom (LiftSFE (queryNet (.inr bq))) sD =
      queryNet (.inr .query) >>= fun r => pure (.inr (f (subOf r)).1, (f (subOf r)).2) := by
    refine (runFrom_liftSFE_query (gmwSim wIn wRand wOut C κ Cset) (.inr bq) sD).trans ?_
    dsimp only [gmwSim, maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle,
      StateT.run, gmwFamilyPollSubmitted]
    rw [ite_eq_right hU]
    cases bq with
    | queryWire _ _ | queryOpen _ _ =>
      simp only [bind_assoc, map_bind]
      refine congrArg _ (funext fun r => ?_)
      rcases r with _ | (_ | _) <;> rfl
    | _ => exact hq.elim
  refine ⟨fun r => .inr (g r).1, fun r => (g r).2, fun k => ?_⟩
  have hH : coreRun wIn wRand wOut C κ Cset (queryNet (.inr bq)) sD =
      queryNet (.inr .query) >>= fun r => pure ((.inr (g r).1, (g r).2), PUnit.unit) :=
    (congrArg (fun p => (randSFEHonestSim n wIn wRand κ Cset).runFrom (LiftSFE p) PUnit.unit)
      hG).trans ((runFrom_liftSFE_bind _ _ _ _).trans
        ((congrArg (· >>= _) (runFrom_liftSFE_query (randSFEHonestSim n wIn wRand κ Cset)
          (.inr .query) PUnit.unit)).trans (bind_map_left _ _ _)))
  rw [coreRun_bind, hH]
  exact (bind_assoc _ _ _).trans (congrArg _ (funext fun r => pure_bind _ _))

private theorem within_poll (hU : Cset ≠ Finset.univ) {bq : AuthGMWBackQ n} (hq : IsPoll bq) :
    Within wIn wRand wOut C κ Cset (queryNet (.inr bq)) 1 := fun sD => by
  obtain ⟨a, s, h⟩ := coreRun_poll (wIn := wIn) (wRand := wRand) (wOut := wOut) (C := C) (κ := κ)
    hU hq sD
  have h1 := h pure
  rw [bind_pure] at h1
  rw [h1]
  exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

private theorem within_qIdealBack (hU : Cset ≠ Finset.univ) {bq : AuthGMWBackQ n}
    (hq : IsPoll bq) : Within wIn wRand wOut C κ Cset (AuthGMWSim.qIdealBack bq) 1 :=
  (within_poll hU hq).bind (b := 0) fun r => .zero (by rcases r with _ | _ <;> exact .pure _ 0) 0

private theorem within_query (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) :
    Within wIn wRand wOut C κ Cset (queryNet q) (n + 2) := fun sD =>
  (Machine.isExtQueryBounded_runFrom (isExt_honestSim n wIn wRand κ Cset)
    (isExtQueryBounded_liftSubNet (Machine.isExtQueryBounded_runFrom isExt_gmwSim
      (isExtQueryBounded_liftSubNet (ProbOracleComp.IsQueryBounded.query q)) sD)) _).mono (by omega)

private def relayCost (b : ℕ) (Cset : Finset (Fin n)) : AuthGMWRealQ n → ℕ
  | .inr (.outer nq) => match nq with
    | .startOpen i _ _ => if i ∈ Cset then 0 else 1
    | .syncChallenge _ _ | .syncRespond _ _ => 0
    | _ => b
  | _ => 0

private theorem relayCost_le {b : ℕ} (hb : 1 ≤ b) (q : AuthGMWRealQ n) :
    relayCost b Cset q ≤ b := by
  rcases q with _ | nq | _
  · exact Nat.zero_le _
  · dsimp only [relayCost]
    split
    · split_ifs <;> omega
    all_goals omega
  · exact Nat.zero_le _

private theorem within_authGMWSimWord (hU : Cset ≠ Finset.univ) {cap : ℕ → ℕ} {b : ℕ}
    (hb : ∀ nq s, Within wIn wRand wOut C κ Cset (simNetWord κ (cap κ) Cset nq s) b)
    (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) :
    Within wIn wRand wOut C κ Cset (((authGMWSimWord n cap κ Cset).handle q).run s)
      (relayCost b Cset q) := by
  rcases q with p | nq | ⟨j, sq⟩
  · exact .zero ((outerSim_authGMWSimWord cap κ Cset).sub (.inl p) rfl s) _
  · refine (within_map_iff _).mpr ?_
    cases nq
    case startOpen i w r =>
      refine (within_map_iff _).mpr ?_
      by_cases hi : i ∈ Cset <;> simp only [relayCost, simStartOpenWord, hi, ↓reduceIte]
      · exact .zero (by split <;> exact .pure _ 0) _
      · split
        · exact (within_qIdealBack (bq := .queryOpen w r) hU trivial).bind (b := 0) fun _ =>
            .zero (by split <;> exact .pure _ 0) 0
        · exact .zero (.pure _ 0) _
    case syncChallenge | syncRespond =>
      refine .zero ?_ _
      dsimp only [simNetWord, simSyncChallengeWord, simSyncRespondWord]
      repeat' first
        | exact .pure _ _
        | refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        | split
    all_goals exact hb _ s
  · exact .zero ((outerSim_authGMWSimWord cap κ Cset).sub (.inr (.sub j sq)) rfl s) _

open AuthGMWBCRelay in
private theorem cost_relay {b : ℕ} (hb : 1 ≤ b) (cap : ℕ → ℕ) (q : AuthGMWBCRealQ n)
    (s : AuthGMWBCRelayState n) : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (relayCost b Cset))
      (((authGMWBCRelay n cap κ Cset).handle q).run s) b := by
  have hcall (rq : AuthGMWCompNetQ n) : (relayCall rq).IsCostBounded
      (Sum.elim (fun _ => 0) (relayCost b Cset)) (relayCost b Cset (.inr rq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (relayCost b Cset) (.inr rq))
  have hle (rq : AuthGMWCompNetQ n) := (hcall rq).mono (relayCost_le hb _)
  rcases q with _ | (nq | ⟨_, _⟩) | ⟨j, sq⟩
  · exact .pure _ _
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relayOuter]
    cases nq.bcKey with
    | none =>
      dsimp only [relayPrivate]
      cases hpr : privateRead? nq with
      | none => exact (hle (.outer nq)).bind_pure
      | some pr =>
        rcases pr with sk | ⟨_, w, r⟩ <;> dsimp only <;> split_ifs <;> try exact .pure _ _
        · split <;> try exact .pure _ _
          exact ((hcall _).bind fun _ => (hle _).bind_pure).mono (Nat.zero_add b).le
        · have hsp : (relaySyncPeers Cset fun j => .startOpen j w r).IsCostBounded
              (Sum.elim (fun _ => 0) (relayCost b Cset)) 0 := by
            refine (OracleComp.IsCostBounded.foldlM (k := 0) (fun _ j => ?_) () _).mono
              (Nat.mul_zero _).le
            split_ifs with hj
            · exact (hcall (.outer (.startOpen j w r))).bind_pure.mono (by simp [relayCost, hj])
            · exact .pure _ 0
          exact hsp.bind_zero_left fun _ => (hle _).bind_pure
    | some key =>
      dsimp only
      split_ifs with hg <;> try exact .pure _ _
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [relayEstablish]
      split <;> try exact .pure _ _
      split_ifs <;> try exact .pure _ _
      rcases key with _ | _ | ⟨i, _, r⟩ <;> dsimp only
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hle _)
      · exact ((hcall _).bind fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (hle _)).mono (Nat.zero_add b).le
      · split <;> try exact .pure _ _
        exact ((hle _).bind fun _ => (hcall (.sub _ _)).bind_pure).mono (Nat.add_zero b).le
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  · refine Fin.cases (fun _ => .pure _ _) (fun j' sq' => ?_) j sq
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hle (.sub j' sq'))

private theorem within_relay (hU : Cset ≠ Finset.univ) {cap : ℕ → ℕ} {b : ℕ} (hb1 : 1 ≤ b)
    (hb : ∀ nq s, Within wIn wRand wOut C κ Cset (simNetWord κ (cap κ) Cset nq s) b) (q) (s) :
    Within wIn wRand wOut C κ Cset
      (((compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).handle q).run s) b :=
  (within_map_iff _).mpr (within_run (within_authGMWSimWord hU hb) (cost_relay hb1 cap q s.1) s.2)

open AuthGMWBCRelay in
private theorem runFrom_relayCall (cap : ℕ → ℕ) (nq : AuthGMWNetQ n) (s : AuthGMWSimWordState n) :
    (authGMWSimWord n cap κ Cset).runFrom (relayCall (.outer nq)) s =
      (fun x => (.inl x.1, x.2)) <$> simNetWord κ (cap κ) Cset nq s :=
  (Machine.runFrom_map (authGMWSimWord n cap κ Cset) _ _ s).trans
    ((congrArg (_ <$> ·) (Machine.runFrom_query (authGMWSimWord n cap κ Cset) _ s)).trans
      (Functor.map_map _ _ _))

open AuthGMWBCRelay in
private theorem runFrom_syncPeers (cap : ℕ → ℕ) {w : ℕ} {r : Fin n} {s : AuthGMWSimWordState n}
    (hs : AuthGMWWordState.allOpenStarted s.st.pub w r = true) :
    (authGMWSimWord n cap κ Cset).runFrom (relaySyncPeers Cset fun j => .startOpen j w r) s =
      pure ((), s) := by
  have hc (j : Fin n) : s.st.pub.openReady.contains (j, w, r) = true :=
    List.all_eq_true.mp hs j (List.mem_finRange j)
  dsimp only [relaySyncPeers]
  induction List.finRange n with
  | nil => rfl
  | cons j l ih =>
    refine (Machine.runFrom_bind (authGMWSimWord n cap κ Cset) _ _ s).trans ?_
    have hstep : (authGMWSimWord n cap κ Cset).runFrom (if j ∈ Cset then
        relayCall (.outer (.startOpen j w r)) >>= fun _ => pure () else pure ()) s =
        pure ((), s) := by
      split_ifs with hj
      · refine (Machine.runFrom_bind (authGMWSimWord n cap κ Cset) _ _ s).trans ?_
        refine (congrArg (· >>= _) (runFrom_relayCall cap _ s)).trans ?_
        simp only [simNetWord, simStartOpenWord, hj, hc j, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, map_pure]
        rfl
      · rfl
    exact (congrArg (· >>= _) hstep).trans ((pure_bind _ _).trans ih)

open AuthGMWBCRelay in
private theorem within_of_relay (hU : Cset ≠ Finset.univ) {cap : ℕ → ℕ} {b B : ℕ} (hb : 1 ≤ b)
    (hB : ∀ nq s, Within wIn wRand wOut C κ Cset (simNetWord κ (cap κ) Cset nq s) B)
    (h : ∀ q s, Within wIn wRand wOut C κ Cset
      (((compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).handle q).run s) b)
    (nq : AuthGMWNetQ n) (s : AuthGMWSimWordState n) :
    Within wIn wRand wOut C κ Cset (simNetWord κ (cap κ) Cset nq s) b := by
  have h1 (sR : AuthGMWBCRelayState n) : Within wIn wRand wOut C κ Cset
      ((authGMWSimWord n cap κ Cset).runFrom (relayOuter κ (cap κ) Cset (.step nq) sR) s) b :=
    (within_map_iff _).mp (Machine.runFrom_map (authGMWSimWord n cap κ Cset) _ _ s ▸
      (within_map_iff _).mp (h (.inr (.outer (.step nq))) (sR, s)))
  have hcall (sR : AuthGMWBCRelayState n) (hw : Within wIn wRand wOut C κ Cset
      ((authGMWSimWord n cap κ Cset).runFrom (relayCall (.outer nq) >>= fun _ => pure sR) s) b) :
      Within wIn wRand wOut C κ Cset (simNetWord κ (cap κ) Cset nq s) b := by
    rw [bind_pure_comp] at hw
    exact (within_map_iff _).mp (runFrom_relayCall cap nq s ▸
      (within_map_iff _).mp (Machine.runFrom_map (authGMWSimWord n cap κ Cset) _ _ s ▸ hw))
  let sR (v : AuthGMWWordState.PubState n) : AuthGMWBCRelayState n :=
    { bc := .init 0 0 Cset, view := fun _ => v }
  have hkey (hq : relayCost B Cset (.inr (.outer nq)) ≤ 1) :
      Within wIn wRand wOut C κ Cset (simNetWord κ (cap κ) Cset nq s) b :=
    ((within_map_iff _).mp (within_authGMWSimWord hU hB (.inr (.outer nq)) s)).mono (hq.trans hb)
  cases nq
  case startOpen i w r =>
    refine hkey ?_
    dsimp only [relayCost]
    split_ifs <;> omega
  case syncChallenge | syncRespond => exact hkey (Nat.zero_le _)
  case syncVerify => exact .zero (.pure _ 0) b
  case sendOpen i w r =>
    by_cases hs : i ∉ Cset ∧ AuthGMWWordState.allOpenStarted s.st.pub w r = true
    · have h2 := h1 (sR s.st.pub)
      dsimp only [relayOuter, AuthGMWNetQ.bcKey, relayPrivate, privateRead?, sR] at h2
      rw [ite_eq_left hs] at h2
      exact hcall _ (Eq.mp (congrArg (Within wIn wRand wOut C κ Cset · b)
        ((Machine.runFrom_bind (authGMWSimWord n cap κ Cset) _ _ s).trans
          ((congrArg (· >>= _) (runFrom_syncPeers cap hs.2)).trans (pure_bind _ _)))) h2)
    · refine .zero ?_ b
      dsimp only [simNetWord, simSendOpenWord]
      rcases not_and_or.mp hs with hi | hr
      · rw [ite_eq_left (not_not.mp hi)]
        split <;> exact .pure _ 0
      · simp only [Bool.eq_false_iff.mpr hr, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          ite_self]
        exact .pure _ 0
  all_goals exact hcall _ (h1 (sR {}))

private theorem peel_poll (hU : Cset ≠ Finset.univ) {bq : AuthGMWBackQ n} (hq : IsPoll bq)
    {α : Type} {k : _ → ProbOracleComp (IdealNetSpec n) α} {sD : DenseAuthState n} {b : ℕ}
    (h : ProbOracleComp.IsQueryBounded
      (coreRun wIn wRand wOut C κ Cset (queryNet (.inr bq) >>= k) sD) b) :
    1 ≤ b ∧ ∃ a sD', ProbOracleComp.IsQueryBounded
      (coreRun wIn wRand wOut C κ Cset (k a) sD') (b - 1) := by
  obtain ⟨a, s, hk⟩ := coreRun_poll (wIn := wIn) (wRand := wRand) (wOut := wOut) (C := C) (κ := κ)
    hU hq sD
  obtain ⟨h1, h2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hk k ▸ h)
  exact ⟨h1, _, _, h2 (.inl none)⟩

end Broadcast

section SingleParty

open AuthGMWBCRelay

variable {wIn wRand wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)} {κ : ℕ}

private def peekCost : PeekQ → ℕ
  | .inl (.inr (.queryWire _ _)) | .inl (.inr (.queryOpen _ _)) => 1
  | .inl _ => 3
  | .inr rq => relayCost 2 ∅ rq

private theorem cost_relayOne (cap : ℕ → ℕ) (q : AuthGMWBCRealQ 1) (s : Relay1State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) peekCost)
      (((relayOne cap κ ∅).handle q).run s) 3 := by
  have hcall (q : PeekQ) {α : Type} (f : PeekR → α) :
      (f <$> queryNet q).IsCostBounded (Sum.elim (fun _ => 0) peekCost) (peekCost q) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query peekCost q)
  have hle (rq : AuthGMWRealQ 1) : peekCost (.inr rq) ≤ 3 :=
    (relayCost_le (by decide) rq).trans (by decide)
  rcases q with _ | (nq | ⟨_, _⟩) | ⟨j, sq⟩
  · exact .pure _ _
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relay1Outer]
    cases nq.bcKey with
    | none =>
      dsimp only
      split
      · exact .pure _ _
      · exact (hcall _ _).bind_pure.mono (hle _)
    | some key =>
      dsimp only
      split_ifs <;> try exact .pure _ _
      rcases key with _ | _ | ⟨_, w, _⟩ <;> try exact .pure _ _
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [relay1OpenReady]
      split <;> try exact .pure _ _
      exact (hcall _ _).bind fun _ => (hcall _ _).bind fun _ => (hcall _ _).bind_pure
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  · refine Fin.cases (fun _ => .pure _ _) (fun _ _ => ?_) j sq
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hcall _ _).mono (hle _))

private theorem within_relayOne {cap : ℕ → ℕ}
    (hb : ∀ nq s, Within wIn wRand wOut C κ ∅ (simNetWord κ (cap κ) ∅ nq s) 2) (q) (s) :
    Within wIn wRand wOut C κ ∅
      (((compSim (peekSim (authGMWSimWord 1 cap)) (relayOne cap) κ ∅).handle q).run s) 3 := by
  have hU : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  refine (within_map_iff _).mpr (within_run (fun pq st => ?_) (cost_relayOne cap q s.1) s.2)
  rcases pq with iq | rq
  · refine (within_map_iff _).mpr ?_
    rcases iq with p | bq
    · exact within_query _
    · cases bq <;> first | exact within_poll hU trivial | exact within_query _
  · exact (within_map_iff _).mpr (within_authGMWSimWord hU hb rq st)

private theorem runFrom_backCall (cap : ℕ → ℕ) (bq : AuthGMWBackQ 1) {α : Type}
    (f : AuthGMWBackR 1 → ProbOracleComp Relay1Spec α) (s : AuthGMWSimWordState 1) :
    (peekSim (authGMWSimWord 1 cap) κ ∅).runFrom (relay1BackCall bq >>= f) s =
      queryNet (.inr bq) >>= fun a => (peekSim (authGMWSimWord 1 cap) κ ∅).runFrom
        (f (match a with | .inr r => r | _ => .ack)) s := by
  let M := peekSim (authGMWSimWord 1 cap) κ ∅
  refine (Machine.runFrom_bind M _ _ s).trans ((congrArg (· >>= _) ((Machine.runFrom_map M _ _
    s).trans (congrArg (_ <$> ·) (Machine.runFrom_query M _ s)))).trans ?_)
  refine ((congrArg (· >>= _) (Functor.map_map _ _ _)).trans (bind_map_left _ _ _)).trans ?_
  exact bind_congr fun a => by rcases a with _ | _ <;> rfl

private theorem not_within_relayOne {cap : ℕ → ℕ} (hc : 0 < cap κ)
    (h : ∀ q s, Within wIn wRand wOut C κ ∅
      (((compSim (peekSim (authGMWSimWord 1 cap)) (relayOne cap) κ ∅).handle q).run s) 2) :
    False := by
  have hU : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  let sA : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ (cap κ) ∅ with
    st := { party := fun _ => { wire := { ready := [0], zeroCommitted := true } } } }
  let sR : Relay1State := { base := { bc := .init 0 0 ∅ } }
  let M := peekSim (authGMWSimWord 1 cap) κ ∅
  have hr : relay1Outer κ (cap κ) ∅ (.step (.startOpen 0 0 0)) sR =
      _ <$> relay1OpenReady 0 sR :=
    ite_eq_left ⟨Finset.notMem_empty _, decide_eq_true hc⟩
  have h1 : Within wIn wRand wOut C κ ∅ (M.runFrom (relay1OpenReady 0 sR) sA) 2 :=
    (within_map_iff _).mp (Machine.runFrom_map M _ _ sA ▸ hr ▸ (within_map_iff _).mp
      (Machine.runFrom_map M _ _ sA ▸ (within_map_iff _).mp
        (h (.inr (.outer (.step (.startOpen 0 0 0)))) (sR, sA))))
  obtain ⟨k, hk⟩ : ∃ k, simStartOpenWord κ (cap κ) ∅ 0 0 0 sA =
      queryNet (.inr (.queryOpen 0 0)) >>= k := by
    dsimp only [simStartOpenWord, AuthGMWSim.qIdealBack]
    rw [ite_eq_right (Finset.notMem_empty _), ite_eq_left (by simp [sA, hc])]
    exact ⟨_, bind_assoc _ _ _⟩
  obtain ⟨g, hg⟩ : ∃ g : _ → _ → Option Bool, M.runFrom (relay1OpenReady 0 sR) sA =
      queryNet (.inr (.queryWire 0 (.gate (.const false)))) >>= fun a =>
        queryNet (.inr (.queryOpen 0 0)) >>= fun a' => M.runFrom
          (relay1SimCall (.outer (.startOpen 0 0 0)) >>= fun _ => pure (g a a')) sA :=
    ⟨_, (runFrom_backCall cap _ _ sA).trans (bind_congr fun _ => runFrom_backCall cap _ _ sA)⟩
  have hM : (M.handle (.inr (.inr (.outer (.startOpen 0 0 0))))).run sA =
      queryNet (.inr (.queryOpen 0 0)) >>= fun r =>
        (fun s' => (.inr (.inr (.inl .ack)), s')) <$> k r :=
    ((congrArg (_ <$> ·) (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)).trans
      ((congrArg (_ <$> ·) hk).trans (map_bind _ _ _))
  have hs (x : Option Bool) : M.runFrom (relay1SimCall (.outer (.startOpen 0 0 0)) >>=
      fun _ => pure x) sA = queryNet (.inr (.queryOpen 0 0)) >>= fun r =>
        (fun s' => (x, s')) <$> k r := by
    refine (Machine.runFrom_bind M _ _ sA).trans ((congrArg (· >>= _) ((Machine.runFrom_map M _ _
      sA).trans ((congrArg (_ <$> ·) ((Machine.runFrom_query M _ sA).trans hM)).trans
        (map_bind _ _ _)))).trans ((bind_assoc _ _ _).trans (bind_congr fun r => ?_)))
    exact (congrArg (· >>= _) (Functor.map_map _ _ _)).trans
      ((bind_map_left _ _ _).trans (map_eq_bind_pure_comp _ _ _).symm)
  obtain ⟨-, a, sD, h2⟩ := peel_poll
    (bq := .queryWire 0 (.gate (.const false))) hU trivial (hg ▸ h1 (.empty 0 false))
  obtain ⟨-, a', sD', h3⟩ := peel_poll (bq := .queryOpen 0 0) hU trivial h2
  exact absurd (peel_poll (bq := .queryOpen 0 0) hU trivial (hs (g a a') ▸ h3)).1 (by decide)

end SingleParty

/-! ### Budgets of the three simulators -/

private theorem one_le_bitOTExtBound {n : ℕ} {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    1 ≤ randSFESimOfBitOTExtBound Cset := by
  simp only [randSFESimOfBitOTExtBound, hC, ↓reduceIte]
  split_ifs <;> omega

section Generic

variable {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)} {κ : ℕ}
  {Cset : Finset (Fin n)} {ι ιE : Type} {I : ι → Type} {E : ιE → Type} {X : Machine I E}

private theorem isExt_ofBC_iff_relay {b : ℕ} (hn : n ≠ 1) (hC : Cset ≠ Finset.univ) :
    (randSFESimOfBC n wIn wRand wOut C κ Cset).IsExtQueryBounded b ↔ (honSim wIn wRand wOut C κ Cset
      (compSim (authGMWSimWord n (gcap wIn wRand wOut C))
        (authGMWBCRelay n (gcap wIn wRand wOut C)) κ Cset)).IsExtQueryBounded b := by
  refine (fullSim_isExt_iff hC).trans ?_
  match n with
  | 0 | _ + 2 => rfl
  | 1 => exact absurd rfl hn

private theorem isExt_iff_bitOT {Q R : Type} {S : Machine (IdealNetSpec n)
      (netSpec (RoutedNetQ n (AuthGMWInput n) Q) (RoutedNetR AuthGMWOutput R))} {b : ℕ}
    (hU : Cset = Finset.univ → X.IsExtQueryBounded b) (hX : Cset ≠ Finset.univ →
      (X.IsExtQueryBounded b ↔ (honSim wIn wRand wOut C κ Cset S).IsExtQueryBounded b))
    (hpos : Cset ≠ Finset.univ → 1 ≤ b → ((honSim wIn wRand wOut C κ Cset S).IsExtQueryBounded b ↔
      ∀ nq s, Within wIn wRand wOut C κ Cset
        (simNetWord κ (gcap wIn wRand wOut C κ) Cset nq s) b)) :
    X.IsExtQueryBounded b ↔
      (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded b := by
  by_cases hC : Cset = Finset.univ
  · exact iff_of_true (hU hC) (fullSim_isExt_univ _ _ κ b hC)
  · rcases b with _ | b
    · exact iff_of_false (fun h => not_honSim_isExt_zero ((hX hC).mp h))
        (fun h => not_honSim_isExt_zero ((fullSim_isExt_iff hC).mp h))
    · exact ((hX hC).trans (hpos hC (Nat.succ_pos b))).trans
        (isExt_bitOT_iff hC (Nat.succ_pos b)).symm

private theorem isLeast_succ {b : ℕ} (hb : X.IsExtQueryBounded (b + 1))
    (hn : ¬ X.IsExtQueryBounded b) : IsLeast {b | X.IsExtQueryBounded b} (b + 1) :=
  ⟨hb, fun _ h => Nat.lt_of_not_le fun hle => hn (Machine.IsExtQueryBounded.mono h hle)⟩

private theorem isLeast_of_iff (hwOut : 0 < wOut κ) (hne0 : Cset.Nonempty)
    (hneU : Cset ≠ Finset.univ) (h : ∀ {b}, X.IsExtQueryBounded b ↔
      (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded b) :
    IsLeast {b | X.IsExtQueryBounded b} (2 * Cset.card + 4) :=
  isLeast_succ (by
    simpa only [randSFESimOfBitOTExtBound, hneU, hne0.ne_empty, ↓reduceIte] using
      h.mpr (isExtQueryBounded_randSFESimOfBitOT n wIn wRand wOut C κ Cset)) fun h' =>
    not_isExtQueryBounded_randSFESimOfBitOT_pred wIn wRand wOut C hwOut hne0 hneU (h.mp h')

end Generic

section Budgets

variable (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) (κ : ℕ)
  (Cset : Finset (Fin n))

/-- For every `b`, the external-query budget `b` holds for `randSFESimOfHCom2` exactly when it holds
for `randSFESimOfBitOT` (every `n`, `κ`, and corruption set). -/
theorem isExtQueryBounded_randSFESimOfHCom2_iff {b : ℕ} :
    (randSFESimOfHCom2 n wIn wRand wOut C κ Cset).IsExtQueryBounded b ↔
      (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded b :=
  isExt_iff_bitOT (fullSim_isExt_univ _ _ κ b) fullSim_isExt_iff fun _ =>
    isExt_iff_simNetWord (outerSimOfHCom2 _ κ Cset)

/-- For every `b`, the external-query budget `b` holds for `randSFESimOfHCom2OT` exactly when it
holds for `randSFESimOfBitOT` (every `n`, `κ`, and corruption set). -/
theorem isExtQueryBounded_randSFESimOfHCom2OT_iff {b : ℕ} :
    (randSFESimOfHCom2OT n wIn wRand wOut C κ Cset).IsExtQueryBounded b ↔
      (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded b :=
  isExt_iff_bitOT (fullSim_isExt_univ _ _ κ b) fullSim_isExt_iff fun _ =>
    isExt_iff_simNetWord (outerSimOfHCom2OT _ κ Cset)

/-- For `n ≠ 1` and every `b`, the external-query budget `b` holds for `randSFESimOfBC` exactly when
it holds for `randSFESimOfBitOT`: relaying through `fMultiBCWord` costs no external query. -/
theorem isExtQueryBounded_randSFESimOfBC_iff (hn : n ≠ 1) {b : ℕ} :
    (randSFESimOfBC n wIn wRand wOut C κ Cset).IsExtQueryBounded b ↔
      (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded b :=
  isExt_iff_bitOT (fullSim_isExt_univ _ _ κ b) (isExt_ofBC_iff_relay hn) fun hC hb =>
    ⟨fun h => within_of_relay (cap := gcap wIn wRand wOut C) hC hb
      ((isExt_bitOT_iff hC (one_le_bitOTExtBound hC)).mp
        (isExtQueryBounded_randSFESimOfBitOT n wIn wRand wOut C κ Cset)) (within_of_honSim h),
      fun h => honSim_isExt hb (within_relay (cap := gcap wIn wRand wOut C) hC hb h)⟩

/-- Each activation of `randSFESimOfHCom2` makes at most `randSFESimOfBitOTExtBound Cset` external
queries. -/
theorem isExtQueryBounded_randSFESimOfHCom2 : (randSFESimOfHCom2 n wIn wRand wOut C κ
    Cset).IsExtQueryBounded (randSFESimOfBitOTExtBound Cset) :=
  (isExtQueryBounded_randSFESimOfHCom2_iff n wIn wRand wOut C κ Cset).mpr
    (isExtQueryBounded_randSFESimOfBitOT n wIn wRand wOut C κ Cset)

/-- Each activation of `randSFESimOfHCom2OT` makes at most `randSFESimOfBitOTExtBound Cset` external
queries. -/
theorem isExtQueryBounded_randSFESimOfHCom2OT : (randSFESimOfHCom2OT n wIn wRand wOut C κ
    Cset).IsExtQueryBounded (randSFESimOfBitOTExtBound Cset) :=
  (isExtQueryBounded_randSFESimOfHCom2OT_iff n wIn wRand wOut C κ Cset).mpr
    (isExtQueryBounded_randSFESimOfBitOT n wIn wRand wOut C κ Cset)

/-- Each activation of `randSFESimOfBC` makes at most `randSFESimOfBCExtBound Cset` external queries
(every `n`, including `0` and `1`). -/
theorem isExtQueryBounded_randSFESimOfBC :
    (randSFESimOfBC n wIn wRand wOut C κ Cset).IsExtQueryBounded (randSFESimOfBCExtBound Cset) := by
  by_cases hC : Cset = Finset.univ
  · exact fullSim_isExt_univ _ _ κ _ hC
  by_cases hn : n = 1
  · subst hn
    obtain rfl : Cset = ∅ := by
      revert hC Cset
      decide
    exact (fullSim_isExt_iff hC).mpr (honSim_isExt (by decide) (within_relayOne
      ((isExt_bitOT_iff hC (by decide)).mp
        (isExtQueryBounded_randSFESimOfBitOT 1 wIn wRand wOut C κ ∅))))
  · have hb := one_le_bitOTExtBound hC
    simp only [randSFESimOfBCExtBound, hn, false_and, ↓reduceIte]
    exact (isExt_ofBC_iff_relay hn hC).mpr (honSim_isExt hb (within_relay hC hb
      ((isExt_bitOT_iff hC hb).mp (isExtQueryBounded_randSFESimOfBitOT n wIn wRand wOut C κ Cset))))

variable {κ Cset} (hwOut : 0 < wOut κ) (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
include hwOut hne0 hneU

/-- `2 * Cset.card + 4` is the least external-query budget of `randSFESimOfHCom2` over arbitrary
pre-states, for every nonempty proper `Cset` with `0 < wOut κ`. -/
theorem isLeast_extQueryBound_randSFESimOfHCom2 :
    IsLeast {b | (randSFESimOfHCom2 n wIn wRand wOut C κ Cset).IsExtQueryBounded b}
      (2 * Cset.card + 4) :=
  isLeast_of_iff hwOut hne0 hneU (isExtQueryBounded_randSFESimOfHCom2_iff n wIn wRand wOut C κ Cset)

/-- `2 * Cset.card + 4` is the least external-query budget of `randSFESimOfHCom2OT` over arbitrary
pre-states, for every nonempty proper `Cset` with `0 < wOut κ`. -/
theorem isLeast_extQueryBound_randSFESimOfHCom2OT :
    IsLeast {b | (randSFESimOfHCom2OT n wIn wRand wOut C κ Cset).IsExtQueryBounded b}
      (2 * Cset.card + 4) :=
  isLeast_of_iff hwOut hne0 hneU
    (isExtQueryBounded_randSFESimOfHCom2OT_iff n wIn wRand wOut C κ Cset)

/-- `2 * Cset.card + 4` is the least external-query budget of `randSFESimOfBC` over arbitrary
pre-states, for every nonempty proper `Cset` with `0 < wOut κ`. -/
theorem isLeast_extQueryBound_randSFESimOfBC :
    IsLeast {b | (randSFESimOfBC n wIn wRand wOut C κ Cset).IsExtQueryBounded b}
      (2 * Cset.card + 4) :=
  isLeast_of_iff hwOut hne0 hneU <| isExtQueryBounded_randSFESimOfBC_iff n wIn wRand wOut C κ Cset
    (by
      rintro rfl
      revert hne0 hneU Cset
      decide)

end Budgets

section SinglePartySharpness

variable (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)) (κ : ℕ)

/-- Least budget `2` of `randSFESimOfHCom2` at `n = 1`, `Cset = ∅` over arbitrary pre-states. -/
theorem isLeast_extQueryBound_randSFESimOfHCom2_empty_one :
    IsLeast {b | (randSFESimOfHCom2 1 wIn wRand wOut C κ ∅).IsExtQueryBounded b} 2 :=
  isLeast_succ (isExtQueryBounded_randSFESimOfHCom2 1 wIn wRand wOut C κ ∅) fun h =>
    not_isExtQueryBounded_randSFESimOfBitOT_empty_one wIn wRand wOut C κ
      ((isExtQueryBounded_randSFESimOfHCom2_iff 1 wIn wRand wOut C κ ∅).mp h)

/-- Least budget `2` of `randSFESimOfHCom2OT` at `n = 1`, `Cset = ∅` over arbitrary pre-states. -/
theorem isLeast_extQueryBound_randSFESimOfHCom2OT_empty_one :
    IsLeast {b | (randSFESimOfHCom2OT 1 wIn wRand wOut C κ ∅).IsExtQueryBounded b} 2 :=
  isLeast_succ (isExtQueryBounded_randSFESimOfHCom2OT 1 wIn wRand wOut C κ ∅) fun h =>
    not_isExtQueryBounded_randSFESimOfBitOT_empty_one wIn wRand wOut C κ
      ((isExtQueryBounded_randSFESimOfHCom2OT_iff 1 wIn wRand wOut C κ ∅).mp h)

/-- Least budget `3` of `randSFESimOfBC` at `n = 1`, `Cset = ∅` over arbitrary pre-states: on
`startOpen`, `relayOne` polls the ideal functionality twice before `authGMWSimWord` queries it. -/
theorem isLeast_extQueryBound_randSFESimOfBC_empty_one :
    IsLeast {b | (randSFESimOfBC 1 wIn wRand wOut C κ ∅).IsExtQueryBounded b} 3 := by
  refine isLeast_succ (isExtQueryBounded_randSFESimOfBC 1 wIn wRand wOut C κ ∅) fun h => ?_
  refine not_within_relayOne (cap := gcap wIn wRand wOut C) ?_
    (within_of_honSim ((fullSim_isExt_iff (by decide)).mp h))
  simp only [gcap, gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase]
  omega

end SinglePartySharpness

/-! ### Outer-query reductions of the honest-branch simulators -/

section OuterReduction

variable {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
  (κ : ℕ) (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n)

private theorem honSim_handle_outer {m : ℕ} {SQ : Fin m → Type} {SR : Type}
    {S : Machine (IdealNetSpec n) (netSpec (OuterQ n m (AuthGMWInput n) (AuthGMWNetQ n) SQ)
      (OuterR AuthGMWOutput AuthGMWNetR SR))} (hS : OuterSim κ (gcap wIn wRand wOut C κ) Cset S)
    (sS : S.State) (sD : DenseAuthState n) :
    ((honSim wIn wRand wOut C κ Cset S).handle (randSFEOuterQ nq)).run ((sS, sD), PUnit.unit) =
      (fun x => (.inr (.inr (.inr (.inr (.inr (.inl x.1.1.1))))),
        ((hS.put sS x.1.1.2, x.1.2), x.2))) <$> coreRun wIn wRand wOut C κ Cset
          (simNetWord κ (gcap wIn wRand wOut C κ) Cset nq (hS.get sS)) sD := by
  refine (honSim_handle (wIn := wIn) (wRand := wRand) (wOut := wOut) (C := C) (κ := κ)
    (Cset := Cset) (S := S) (.inr (.outer nq)) sS sD).trans ?_
  rw [hS.outer nq sS, coreRun_map]
  exact Functor.map_map _ _ _

/-- On `randSFEOuterQ nq`, the honest-branch simulator of `randSFESimOfHCom2` leaves its commitment
simulator state unchanged and runs `simNetWord` through `maliciousGMWCircuitFamilySim` and
`randSFEHonestSim`. -/
theorem randSFEOfHCom2_honest_handle_outer
    (sMH : (authGMWWordSimOfHCom2 n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)) κ Cset).State)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n) :
    ((compSim (randSFEHonestSim n wIn wRand) (hybridSim (maliciousGMWCircuitFamilySimOfHCom2 n
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).handle
        (randSFEOuterQ nq)).run (((sMH, sAG), sD), PUnit.unit) =
      (fun (((r, sAG'), sD'), sH) =>
        (.inr (.inr (.inr (.inr (.inr (.inl r))))), (((sMH, sAG'), sD'), sH))) <$>
        (randSFEHonestSim n wIn wRand κ Cset).runFrom
          (liftSubNet ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C) κ Cset).runFrom
              (liftSubNet (simNetWord κ (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
                (xorRandCircuit n wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit :=
  honSim_handle_outer wIn wRand wOut C κ Cset nq (outerSimOfHCom2 _ κ Cset) (sMH, sAG) sD

/-- On `randSFEOuterQ nq`, the honest-branch simulator of `randSFESimOfHCom2OT` leaves both
subroutine simulator states unchanged and runs `simNetWord` through
`maliciousGMWCircuitFamilySim` and `randSFEHonestSim`. -/
theorem randSFEOfHCom2OT_honest_handle_outer
    (sTail : (authGMWWordTailSimOfHCom2OT n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)) κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)) κ Cset).State)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n) :
    ((compSim (randSFEHonestSim n wIn wRand) (hybridSim (maliciousGMWCircuitFamilySimOfHCom2OT n
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).handle
        (randSFEOuterQ nq)).run ((((sTail, sMH), sAG), sD), PUnit.unit) =
      (fun (((r, sAG'), sD'), sH) =>
        (.inr (.inr (.inr (.inr (.inr (.inl r))))), ((((sTail, sMH), sAG'), sD'), sH))) <$>
        (randSFEHonestSim n wIn wRand κ Cset).runFrom
          (liftSubNet ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C) κ Cset).runFrom
              (liftSubNet (simNetWord κ (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
                (xorRandCircuit n wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit :=
  honSim_handle_outer wIn wRand wOut C κ Cset nq (outerSimOfHCom2OT _ κ Cset) ((sTail, sMH), sAG) sD

end OuterReduction

end Cslib.Crypto.Protocols.UC
