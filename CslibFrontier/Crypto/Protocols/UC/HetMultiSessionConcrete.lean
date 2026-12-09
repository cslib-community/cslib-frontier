/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.IID
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security and Sharpness Bounds for Heterogeneous Multi-Session UC

This module is **original library infrastructure** complementing
`CslibFrontier.Crypto.Protocols.UC.HetMultiSession` (with distinct heterogeneous focus from
uniform `Game.IndistinguishableWithin` composition):

1. **Pointwise natural and per-session polynomial call-budget bounds**: pointwise-at-`(κ, C)`
   `Machine.IsBounded` / `OracleComp.IsQueryBounded` budgets for `hetSessionRouter`,
   `pkgComposeHetFamily`, `composeHetFamily`, `pkgAbsorbHetMultiHybrid`, and
   `absorbHetMultiHybrid` in explicit expressions of `bρ`, `bσ j`, and `bZ`, and per-session
   `Fin m → Polynomial ℕ` family lifts of the `pkgMultiHybridSim`, `hetMultiHybridSim`, and
   `hetSessionHopEnv` polynomial budgets.
2. **Heterogeneous multi-session UC composition and dummy-simulator transitivity** for
   `UC.EmulatesDummyWithin` and `UC.EmulatesWithin` supporting distinct per-session error surfaces
   `ε : Fin m → …` summing to `∑ j : Fin m, ε j …` and sequential simulator composition
   `EmulatesDummyWithin.trans`.
3. **Heterogeneous multi-session sharpness witnesses** (`hetSharpIdeal`, `hetSharpReal`,
   `hetSharpOuter`, `hetSharpSelectOuter`, `hetSharpEnv`): explicit concrete families with distinct
   per-session party/backdoor interfaces (`Fin (j + 1)`, `Fin (j + 2)`) and distinct per-session
   realization errors `(w j : ℝ≥0) / D` achieving exact multi-session advantage
   `1 - ∏ j, (1 - (w j : ℝ≥0) / D)` in the independent-session OR regime (with Bonferroni bounds and
   single-session exactness `∑ j, (w j : ℝ≥0) / D`) and literal `∑ j, (w j : ℝ≥0) / (m * D)` in the
   uniform session-selector regime, valid against every simulator and refuting tighter concrete
   bounds over arbitrary resource predicates `Within` via `Game.IndistinguishableWithin.not_of_lt`.

## Model and scope

* **Statistical, call-bounded, fixed-`m`, static-corruption port model (#6043, #11047).** All
  results inherit `HetMultiSession`'s static-corruption, pull-only, fixed-`n`-party,
  fixed-`m`-session execution semantics with unbounded local computation and message lengths; PPT
  ITMs and dynamic session spawning remain open (#5293, #6043, #11047).
* **Call counting.** Both `OracleComp.IsQueryBounded` (`ucWithinCalls`) and `Machine.IsBounded`
  charge `1` per external oracle query and `1` per private random sample.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hetComposeBound`: explicit composed protocol call budget
  `(bρ + 1) * (bsub + 1) + bsub`.
* `Cslib.Crypto.Protocols.UC.hetSharpIdeal`, `Cslib.Crypto.Protocols.UC.hetSharpReal`,
  `Cslib.Crypto.Protocols.UC.hetSharpOuter`, `Cslib.Crypto.Protocols.UC.hetSharpSelectOuter`,
  `Cslib.Crypto.Protocols.UC.hetSharpEnv`: heterogeneous sharpness witness components.

## Main results

* `Cslib.Crypto.Protocols.UC.hetSessionRouter_isBounded`,
  `Cslib.Crypto.Protocols.UC.pkgComposeHetFamily_isBounded`,
  `Cslib.Crypto.Protocols.UC.composeHetFamily_isBounded`,
  `Cslib.Crypto.Protocols.UC.pkgAbsorbHetMultiHybrid_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.absorbHetMultiHybrid_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.pkgMultiHybridSim_polyBounded_family`,
  `Cslib.Crypto.Protocols.UC.hetMultiHybridSim_polyBounded_family`,
  `Cslib.Crypto.Protocols.UC.hetSessionHopEnv_polyBounded_family`: concrete call-budget bounds.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.pkgComposeHetFamily_het`,
  `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeHetFamily_het`,
  `Cslib.Crypto.Protocols.UC.EmulatesWithin.composeHetFamily_het`,
  `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.trans`: heterogeneous multi-session composition
  and transitivity bounds.
* `Cslib.Crypto.Protocols.UC.hetSharp_emulatesDummyWithin`,
  `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_hetSharp_eq`,
  `Cslib.Crypto.Protocols.UC.bonferroni_le_advantage_hetSharp`,
  `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_hetSharp_single_eq`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_hetSharp_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_hetSharp_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_emulatesWithin_hetSharp_of_lt`,
  `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_hetSharpSelect_eq`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_hetSharpSelect_of_lt`,
  `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_hetSharpSelect_of_lt`: heterogeneous
  multi-session sharpness bounds and concrete refutations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Sections 6.1 and 6.3 (Theorem 22, Corollaries 23–24, pp. 28:58–28:67); IACR ePrint 2000/067
  (rev. February 11, 2020), pp. 61–62, 70.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.advantage_parFinDep_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Explicit concrete call-budget helpers and bounds -/

/-- Explicit concrete composed call budget `(bρ + 1) * (bsub + 1) + bsub` for
`pkgComposeHetFamily` / `composeHetFamily` when the wrapped outer hybrid has budget `bρ` and the
parallel subroutine router has budget `bsub`. -/
@[expose] def hetComposeBound (bρ bsub : ℕ) : ℕ :=
  (bρ + 1) * (bsub + 1) + bsub

private theorem isCostBounded_pi_sum {ι : Type} {spec : ι → Type} {cost : ι → ℕ} {m : ℕ}
    {β : Fin m → Type} {programs : (i : Fin m) → OracleComp spec (β i)} {c : Fin m → ℕ}
    (h : ∀ i, OracleComp.IsCostBounded cost (programs i) (c i)) :
    OracleComp.IsCostBounded cost (OracleComp.pi programs) (∑ i : Fin m, c i) := by
  induction m with
  | zero => exact .pure _ _
  | succ m ih =>
    rw [OracleComp.pi_succ, Fin.sum_univ_succ]
    exact (h 0).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ih fun i => h i.succ)

private theorem isBounded_pkgMultiHybridWrap_at {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    (inj : (j : Fin m) → NR j → OuterR)
    {M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {t : ℕ} (h : M.IsBounded t) :
    (pkgMultiHybridWrap (NQ := NQ) (NR := NR) inj M).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  have hl {α : Type} {prog : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α}
      (hp : OracleComp.IsQueryBounded prog t) :
      OracleComp.IsQueryBounded (liftHetMultiParty (NQ := NQ) (NR := NR) prog) t :=
    hp.interpret fun | .inl _ => .query _ | .inr _ => .query _
  rcases q with p | outer | ⟨j, q⟩
  · exact (hl (h.2 (.inl p) s)).mono (Nat.le_succ t)
  · let s' : M.State := s
    change OracleComp.IsQueryBounded
      (liftHetMultiParty ((Sum.inl <$> M.handle (.inr outer)).run s')) (t + 1)
    rw [StateT.run_map, liftHetMultiParty_map]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hl (h.2 (.inr outer) s'))).mono
      (Nat.le_succ t)
  · change OracleComp.IsQueryBounded ((StateT.lift ((fun r => Sum.inr (inj j r)) <$>
      ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR)
        ⟨j, Sum.inr q⟩)).run s) (t + 1)
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (Nat.le_add_left 1 t)

/-- Concrete pointwise-at-`κ` call budget for `hetSessionRouter`: independent heterogeneous
sessions with per-session budgets `bσ j` have total initialization/activation budget
`∑ j : Fin m, bσ j` (strictly tighter than `m * Finset.univ.sup bσ` for non-uniform `bσ`). -/
theorem hetSessionRouter_isBounded {m n κ : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    {C : Finset (Fin n)} {σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
    {bσ : Fin m → ℕ} (hσ : ∀ j, (σ j κ C).IsBounded (bσ j)) :
    (hetSessionRouter C fun j => σ j κ C).IsBounded (∑ j : Fin m, bσ j) := by
  refine ⟨isCostBounded_pi_sum fun j => (hσ j).1, fun ⟨j, q⟩ s => ?_⟩
  have hrc := isBounded_routeCorrupt C (hσ j)
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hrc.2 q (s j))).mono
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

/-- Concrete pointwise-at-`(κ, C)` call budget for `pkgComposeHetFamily` over explicit natural
budgets `bρ` and `bσ : Fin m → ℕ`. -/
theorem pkgComposeHetFamily_isBounded {m n κ : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type} (P : MultiReplyPkg m SubOut NR OuterR)
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
    {C : Finset (Fin n)} {bρ : ℕ} {bσ : Fin m → ℕ}
    (hρ : (ρ κ C).IsBounded bρ) (hσ : ∀ j, (σ j κ C).IsBounded (bσ j)) :
    (pkgComposeHetFamily P ρ σ κ C).IsBounded (hetComposeBound bρ (∑ j : Fin m, bσ j)) :=
  (isBounded_pkgMultiHybridWrap_at P.inj hρ).comp (hetSessionRouter_isBounded hσ)

/-- Concrete pointwise-at-`(κ, C)` call budget for `composeHetFamily` over explicit natural
budgets `bρ` and `bσ : Fin m → ℕ`. -/
theorem composeHetFamily_isBounded {m n κ : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
    {C : Finset (Fin n)} {bρ : ℕ} {bσ : Fin m → ℕ}
    (hρ : (ρ κ C).IsBounded bρ) (hσ : ∀ j, (σ j κ C).IsBounded (bσ j)) :
    (composeHetFamily ρ σ κ C).IsBounded (hetComposeBound bρ (∑ j : Fin m, bσ j)) :=
  pkgComposeHetFamily_isBounded (hetReplyPkg m SubOut NR) hρ hσ


/-- Concrete pointwise-at-`(κ, z)` query budget for `pkgAbsorbHetMultiHybrid`. -/
theorem pkgAbsorbHetMultiHybrid_isQueryBounded {m n κ bρ bZ : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type} (P : MultiReplyPkg m SubOut NR OuterR)
    (C : Finset (Fin n)) {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ OuterR))} {z : List Bool}
    (hρ : (ρ κ C).IsBounded bρ) (hZ : OracleComp.IsQueryBounded (Z κ z) bZ) :
    OracleComp.IsQueryBounded (pkgAbsorbHetMultiHybrid P C ρ Z κ z) (ucAbsorbBound bZ bρ) :=
  (Machine.isQueryBounded_link
    (isBounded_routeCorrupt C (isBounded_pkgMultiHybridWrap_at P.inj hρ)) hZ).mono
    (le_of_eq (by dsimp only [ucAbsorbBound]))

/-- Concrete pointwise-at-`(κ, z)` query budget for `absorbHetMultiHybrid`. -/
theorem absorbHetMultiHybrid_isQueryBounded {m n κ bρ bZ : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i))))}
    {z : List Bool} (hρ : (ρ κ C).IsBounded bρ) (hZ : OracleComp.IsQueryBounded (Z κ z) bZ) :
    OracleComp.IsQueryBounded (absorbHetMultiHybrid C ρ Z κ z) (ucAbsorbBound bZ bρ) :=
  pkgAbsorbHetMultiHybrid_isQueryBounded (hetReplyPkg m SubOut NR) C hρ hZ

private theorem eval_le_sum_poly {m : ℕ} (p : Fin m → Polynomial ℕ) (j : Fin m) (κ : ℕ) :
    (p j).eval κ ≤ (∑ i : Fin m, p i).eval κ :=
  (Finset.single_le_sum (f := fun i => (p i).eval κ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans_eq (map_sum (Polynomial.evalRingHom κ) p Finset.univ).symm

/-- Per-session polynomial call-budget version of `pkgMultiHybridSim_polyBounded`: if each
simulator `S j` has polynomial budget `pS j`, then `pkgMultiHybridSim P₁ P₂ S` has budget
`Polynomial.C m * (∑ j, pS j) + 1`. -/
theorem pkgMultiHybridSim_polyBounded_family {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {pS : Fin m → Polynomial ℕ} (hS : ∀ j, (S j).PolyBounded (pS j)) :
    (pkgMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      P₁ P₂ S).PolyBounded (Polynomial.C m * (∑ j : Fin m, pS j) + 1) :=
  pkgMultiHybridSim_polyBounded P₁ P₂ fun j κ C => (hS j κ C).mono (eval_le_sum_poly pS j κ)

/-- Per-session polynomial call-budget version of `hetMultiHybridSim_polyBounded`: if each
simulator `S j` has polynomial budget `pS j`, then `hetMultiHybridSim S` has budget
`Polynomial.C m * (∑ j, pS j) + 1`. -/
theorem hetMultiHybridSim_polyBounded_family {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {pS : Fin m → Polynomial ℕ} (hS : ∀ j, (S j).PolyBounded (pS j)) :
    (hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).PolyBounded
      (Polynomial.C m * (∑ j : Fin m, pS j) + 1) :=
  hetMultiHybridSim_polyBounded fun j κ C => (hS j κ C).mono (eval_le_sum_poly pS j κ)

/-- Per-session polynomial call-budget version of `hetSessionHopEnv_polyBounded`: lifts
per-session polynomial schedules `pπ`, `pφ`, `pD : Fin m → Polynomial ℕ` via their sums. -/
theorem hetSessionHopEnv_polyBounded_family {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))}
    {pρ pZ : Polynomial ℕ} {pπ pφ pD : Fin m → Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hφ : ∀ j, (φ j).PolyBounded (pφ j)) (hS : ∀ j, (S j).PolyBounded (pD j))
    (hZ : Z.PolyBounded pZ) (j₀ : Fin m) :
    (hetSessionHopEnv C ρ π φ S Z j₀).PolyBounded
      (sessionHopPoly m pZ pρ (∑ j : Fin m, pπ j) (∑ j : Fin m, pφ j) (∑ j : Fin m, pD j)) :=
  hetSessionHopEnv_polyBounded C hρ
    (fun j κ C' => (hπ j κ C').mono (eval_le_sum_poly pπ j κ))
    (fun j κ C' => (hφ j κ C').mono (eval_le_sum_poly pφ j κ))
    (fun j κ C' => (hS j κ C').mono (eval_le_sum_poly pD j κ))
    hZ j₀

/-! ### Concrete heterogeneous multi-session composition and transitivity -/

/-- Heterogeneous `EmulatesDummyWithin` composition over `pkgComposeHetFamily` with per-session
subroutine budgets `pπ j`, `pφ j`, per-session dummy simulator budgets `pD j`, and per-session
error surfaces `ε j` summing to `∑ j : Fin m, ε j …`. -/
theorem EmulatesDummyWithin.pkgComposeHetFamily_het {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {OuterR₁ OuterR₂ : Type}
    (P₁ : MultiReplyPkg m SubOut NR₁ OuterR₁) (P₂ : MultiReplyPkg m SubOut NR₂ OuterR₂)
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {pρ : Polynomial ℕ} {pπ pφ pD : Fin m → Polynomial ℕ}
    {ε : Fin m → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hφ : ∀ j, (φ j).PolyBounded (pφ j))
    (h : ∀ j, EmulatesDummyWithin (π j) (φ j) (pD j) (ε j)) :
    EmulatesDummyWithin (UC.pkgComposeHetFamily P₁ ρ π) (UC.pkgComposeHetFamily P₂ ρ φ)
      (Polynomial.C m * (∑ j : Fin m, pD j) + 1)
      (fun pZ κ => ∑ j : Fin m,
        ε j (sessionHopPoly m pZ pρ (∑ i : Fin m, pπ i) (∑ i : Fin m, pφ i)
          (∑ i : Fin m, pD i)) κ) := by
  refine EmulatesDummyWithin.pkgComposeHetFamily P₁ P₂ hρ
    (fun j κ C => (hπ j κ C).mono (eval_le_sum_poly pπ j κ))
    (fun j κ C => (hφ j κ C).mono (eval_le_sum_poly pφ j κ))
    fun j => ?_
  obtain ⟨S_D, hSD, hadv⟩ := h j
  exact ⟨S_D, fun κ C => (hSD κ C).mono (eval_le_sum_poly pD j κ), hadv⟩

/-- Heterogeneous `EmulatesDummyWithin` composition over `composeHetFamily` with per-session
budgets `pπ j`, `pφ j`, `pD j` and per-session error surfaces `ε j` summing to
`∑ j : Fin m, ε j …`. Original library infrastructure adapting Theorem 22 and Section 6.3 of
[Canetti2020] (pp. 28:58, 28:67) to the statistical, call-bounded, fixed-`m` port model (#6043,
#11047). -/
theorem EmulatesDummyWithin.composeHetFamily_het {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {pρ : Polynomial ℕ} {pπ pφ pD : Fin m → Polynomial ℕ}
    {ε : Fin m → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hφ : ∀ j, (φ j).PolyBounded (pφ j))
    (h : ∀ j, EmulatesDummyWithin (π j) (φ j) (pD j) (ε j)) :
    EmulatesDummyWithin (UC.composeHetFamily ρ π) (UC.composeHetFamily ρ φ)
      (Polynomial.C m * (∑ j : Fin m, pD j) + 1)
      (fun pZ κ => ∑ j : Fin m,
        ε j (sessionHopPoly m pZ pρ (∑ i : Fin m, pπ i) (∑ i : Fin m, pφ i)
          (∑ i : Fin m, pD i)) κ) :=
  EmulatesDummyWithin.pkgComposeHetFamily_het
    (hetReplyPkg m SubOut NR₁) (hetReplyPkg m SubOut NR₂) hρ hπ hφ h

/-- Concrete `EmulatesWithin` heterogeneous multi-session hybrid replacement with per-session
budgets `pπ j`, `pφ j`, per-session simulator overhead polynomials `g j`, and per-session error
budgets `ε j` summing to `∑ j : Fin m, ε j …`. -/
theorem EmulatesWithin.composeHetFamily_het {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {pρ : Polynomial ℕ} {pπ pφ g : Fin m → Polynomial ℕ}
    {ε : Fin m → Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hφ : ∀ j, (φ j).PolyBounded (pφ j))
    (h : ∀ j, EmulatesWithin (π j) (φ j) (g j) (ε j)) :
    let pD_sum : Polynomial ℕ := ∑ j : Fin m, (g j).comp (Polynomial.X + 1)
    EmulatesWithin (UC.composeHetFamily ρ π) (UC.composeHetFamily ρ φ)
      (compSimPoly (Polynomial.C m * pD_sum + 1))
      (fun pA pZ κ => ∑ j : Fin m,
        ε j 1 (sessionHopPoly m (absorbPoly pZ pA) pρ (∑ i : Fin m, pπ i)
          (∑ i : Fin m, pφ i) pD_sum) κ) :=
  (EmulatesDummyWithin.composeHetFamily_het hρ hπ hφ fun j =>
    (h j).emulatesDummyWithin_comp).emulatesWithin

/-- Transitivity of `EmulatesDummyWithin`: composing simulators via `compSim S₂ S₁` yields
simulator budget `pD₁ * (pD₂ + 1) + pD₂` and error `ε₂ (absorbPoly pZ pD₁) κ + ε₁ pZ κ`. -/
theorem EmulatesDummyWithin.trans {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ : Type}
    {π₁ : Protocol n In Out NetQ₁ NetR₁}
    {π₂ : Protocol n In Out NetQ₂ NetR₂}
    {π₃ : Protocol n In Out NetQ₃ NetR₃}
    {pD₁ pD₂ : Polynomial ℕ} {ε₁ ε₂ : Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : EmulatesDummyWithin π₁ π₂ pD₁ ε₁) (h₂₃ : EmulatesDummyWithin π₂ π₃ pD₂ ε₂) :
    EmulatesDummyWithin π₁ π₃ (pD₁ * (pD₂ + 1) + pD₂)
      (fun pZ κ => ε₂ (absorbPoly pZ pD₁) κ + ε₁ pZ κ) := by
  obtain ⟨S₁, hS₁, hadv₁₂⟩ := h₁₂
  obtain ⟨S₂, hS₂, hadv₂₃⟩ := h₂₃
  refine ⟨compSim S₂ S₁, compSim_polyBounded hS₂ hS₁, fun C Z pZ hZ κ z => ?_⟩
  refine (advantage_triangle π₁ π₂ π₃ (dummyAdversary n _ _) S₁ (compSim S₂ S₁) C Z κ z).trans ?_
  rw [add_comm, advantage_compSim]
  exact add_le_add (hadv₂₃ C _ _ (absorbAdversary_polyBounded C hS₁ hZ) κ z)
    (hadv₁₂ C Z pZ hZ κ z)

/-! ### Heterogeneous multi-session sharpness witnesses -/

/-- Bernoulli failure sampler returning `true` with probability `w / D` (`w ≤ D`, `0 < D`). -/
@[expose] noncomputable def bernoulliFail (w D : ℕ) (_hD : 0 < D) : ProbComp Bool := do
  let r ← ProbComp.unifFin (D - 1)
  pure (decide (r.val < w))

/-- Heterogeneous ideal subroutine family for sharpness: session `j : Fin m` has party input
`Fin (j + 1)`, party output `Fin (j + 2)`, backdoor query `Fin (j + 1)`, and always answers `some 0`
on party queries. -/
@[expose] def hetSharpIdeal (n : ℕ) {m : ℕ} (j : Fin m) :
    IdealFunctionality n (Fin (j + 1)) (Fin (j + 2)) (Fin (j + 1)) Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ _ := pure (some 0, ())
  onBackdoor _ _ := pure ((), ())

/-- Heterogeneous real subroutine family for sharpness: session `j` samples `bad ← bernoulliFail
(w j) D hD` at initialization and answers `some 1` iff `bad = true` (`some 0` otherwise). -/
@[expose] noncomputable def hetSharpReal (n : ℕ) {m : ℕ} (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (j : Fin m) :
    Protocol n (Fin (j + 1)) (Fin (j + 2)) (Fin (j + 1)) Unit :=
  fun _ _ =>
    { State := Bool
      init := bernoulliFail (w j) D hD
      handle
        | .inl (_, _) => fun b => pure (some (if b then 1 else 0), b)
        | .inr _ => fun b => pure ((), b) }

/-- Queries sessions `0` through `k - 1` sequentially on honest party `i` and returns `true` iff
any session replies `some 1`. -/
@[expose] def queryAnySharp {m n : ℕ} (i : Fin n) :
    (k : ℕ) → k ≤ m →
      ProbOracleComp (hetMultiPartySpec m n (fun j => Fin (j + 1)) (fun j => Fin (j + 2))) Bool
  | 0, _ => pure false
  | k + 1, hk => do
      let r ← ProbOracleComp.query
        (spec := hetMultiPartySpec m n (fun j => Fin (j + 1)) (fun j => Fin (j + 2)))
        ⟨⟨k, hk⟩, i, 0⟩
      let rest ← queryAnySharp i k (Nat.le_of_lt hk)
      return r.elim false (fun x => decide (x.val = 1)) || rest

/-- Heterogeneous multi-session hybrid protocol querying all `m` sessions on input `(i, ())` and
returning `true` iff at least one session returns `some 1`. -/
@[expose] def hetSharpOuter (m n : ℕ) :
    HetMultiHybridProtocol m n Unit Bool Unit Unit
      (fun j => Fin (j + 1)) (fun j => Fin (j + 2)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (i, ()) => fun s => do
            let b ← queryAnySharp i m (le_refl m)
            return (some b, s)
        | .inr () => fun s => pure ((), s) }

/-- Heterogeneous uniform-selector hybrid protocol (`0 < m`): samples a uniform session
`j : Fin m` on input `(i, ())` and forwards that single session's failure indicator. -/
@[expose] noncomputable def hetSharpSelectOuter (m n : ℕ) (hm : 0 < m) :
    HetMultiHybridProtocol m n Unit Bool Unit Unit
      (fun j => Fin (j + 1)) (fun j => Fin (j + 2)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (i, ()) => fun s => do
            let j ← ProbOracleComp.sample (ProbComp.unifFin (m - 1))
            let j' : Fin m := ⟨j.val, by omega⟩
            let r ← ProbOracleComp.query
              (spec := hetMultiPartySpec m n (fun j => Fin (j + 1)) (fun j => Fin (j + 2)))
              ⟨j', i, 0⟩
            return (some (r.elim false (fun x => decide (x.val = 1))), s)
        | .inr () => fun s => pure ((), s) }

/-- Explicit `1`-query environment invoking honest party `i₀` and returning its Boolean output. -/
@[expose] def hetSharpEnv {n : ℕ} (i₀ : Fin n) {AdvQ AdvR : Type} :
    Environment n Unit Bool AdvQ AdvR :=
  fun _ _ => do
    let r ← queryParty i₀ ()
    return r.getD false

/-- `hetSharpIdeal n j` makes `0` calls per initialization and activation (hence bounded by `0`
and `1`). -/
theorem hetSharpIdeal_isBounded {n m : ℕ} (j : Fin m) (κ : ℕ) (C : Finset (Fin n)) :
    ((hetSharpIdeal n j).toProtocol κ C).IsBounded 0 := by
  refine ⟨.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact Machine.isQueryBounded_sample (.pure _ 0)

private theorem isQueryBounded_bernoulliFail (w D : ℕ) (hD : 0 < D) :
    (bernoulliFail w D hD).IsQueryBounded 1 := by
  dsimp only [bernoulliFail]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by simp)

/-- `hetSharpReal n w D hD j` makes at most `1` call per initialization/activation. -/
theorem hetSharpReal_isBounded {n m : ℕ} (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (j : Fin m)
    (κ : ℕ) (C : Finset (Fin n)) :
    (hetSharpReal n w D hD j κ C).IsBounded 1 := by
  refine ⟨isQueryBounded_bernoulliFail (w j) D hD, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _

private theorem isQueryBounded_queryAnySharp {m n : ℕ} (i : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ m), OracleComp.IsQueryBounded (queryAnySharp i k hk) k
  | 0, _ => .pure _ 0
  | k + 1, hk =>
      ((OracleComp.IsCostBounded.query _).bind fun _ =>
        (isQueryBounded_queryAnySharp i k (Nat.le_of_lt hk)).bind fun _ => .pure _ 0).mono
        (by simp; omega)

/-- `hetSharpOuter m n` has call budget `m` per initialization/activation. -/
theorem hetSharpOuter_isBounded (m n κ : ℕ) (C : Finset (Fin n)) :
    (hetSharpOuter m n κ C).IsBounded m := by
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, _⟩ | _
  · dsimp only [hetSharpOuter, StateT.run]
    refine ((isQueryBounded_queryAnySharp i m (le_refl m)).bind fun _ => .pure _ 0).mono ?_
    simp
  · exact .pure _ _

/-- `hetSharpSelectOuter m n hm` has call budget `2` per initialization/activation. -/
theorem hetSharpSelectOuter_isBounded (m n : ℕ) (hm : 0 < m) (κ : ℕ) (C : Finset (Fin n)) :
    (hetSharpSelectOuter m n hm κ C).IsBounded 2 := by
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, _⟩ | _
  · exact ((Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query _)).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by simp)
  · exact .pure _ _

/-- `hetSharpEnv i₀` satisfies `ucWithinCalls κ 1` (and `PolyBounded 1`). -/
theorem hetSharpEnv_withinCalls {n : ℕ} (i₀ : Fin n) {AdvQ AdvR : Type}
    (C : Finset (Fin n)) (z : List Bool) (κ : ℕ) :
    ucWithinCalls κ 1 ⟨C, hetSharpEnv i₀ (AdvQ := AdvQ) (AdvR := AdvR), z⟩ := by
  change OracleComp.IsQueryBounded
    (do let r ← queryParty i₀ (); pure (r.getD false) :
      ProbOracleComp (execSpec n Unit Bool AdvQ AdvR) Bool) 1
  exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by simp)

/-- `hetSharpEnv i₀` satisfies `Environment.PolyBounded 1`. -/
theorem hetSharpEnv_polyBounded {n : ℕ} (i₀ : Fin n) {AdvQ AdvR : Type} :
    (hetSharpEnv i₀ (AdvQ := AdvQ) (AdvR := AdvR)).PolyBounded 1 :=
  fun κ z => by
    simpa only [ucWithinCalls, Polynomial.eval_one] using hetSharpEnv_withinCalls i₀ ∅ z κ

private theorem eval_bernoulliFail_true (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    (bernoulliFail w D hD).eval true = (w : ℝ≥0∞) / D := by
  have hcard : D - 1 + 1 = D := Nat.sub_add_cancel hD
  have hfilt : (Finset.univ.filter (fun r : Fin (D - 1 + 1) => r.val < w)).card = w := by
    let f : Fin (D - 1 + 1) → ℕ := Fin.val
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    have himg : (Finset.univ.filter (fun r : Fin (D - 1 + 1) => r.val < w)).image f =
        Finset.range w := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        f]
      exact ⟨fun ⟨r, hr, hrv⟩ => hrv ▸ hr,
        fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    rw [himg, Finset.card_range]
  simp only [bernoulliFail, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, hcard, PMF.pure_apply,
    mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (a := true), decide_eq_true_eq]
  rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt, div_eq_mul_inv]

private theorem succProbability_bernoulliFail (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    Game.succProbability (bernoulliFail w D hD).eval = (w : ℝ≥0) / D := by
  rw [Game.succProbability, eval_bernoulliFail_true w D hD hw, ENNReal.toNNReal_div]
  simp

private theorem failProbability_bernoulliFail (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    Game.failProbability (bernoulliFail w D hD).eval = 1 - (w : ℝ≥0) / D := by
  rw [Game.failProbability_eq, succProbability_bernoulliFail w D hD hw]

private theorem runFrom_corruptRouter_hetSharpReal_false {n m : ℕ}
    (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (j : Fin m) (κ : ℕ) (C : Finset (Fin n))
    {α : Type} (prog : ProbOracleComp (protocolSpec n (Fin (j + 1)) (Fin (j + 2))
      (RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))) (RoutedNetR (Fin (j + 2)) Unit)) α)
    (sId : (corruptRouter C ((hetSharpIdeal n j).toProtocol κ C)).State) :
    (corruptRouter C (hetSharpReal n w D hD j κ C)).runFrom prog false =
      Prod.map _root_.id (fun _ => false) <$>
        (corruptRouter C ((hetSharpIdeal n j).toProtocol κ C)).runFrom prog sId := by
  refine Machine.runFrom_map_state
    (corruptRouter C (hetSharpReal n w D hD j κ C))
    (corruptRouter C ((hetSharpIdeal n j).toProtocol κ C))
    (fun _ => false) (fun q _ => ?_) prog sId
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | _⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure]
      erw [map_pure]
      rfl
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi, hetSharpReal, hetSharpIdeal,
        IdealFunctionality.toProtocol]
      erw [map_pure]
      rfl
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem C _ hi, hetSharpReal, hetSharpIdeal,
        IdealFunctionality.toProtocol]
      erw [StateT.run_map]
      erw [StateT.run_map]
      dsimp only [StateT.run]
      erw [ProbOracleComp.sample_pure, Functor.map_map, map_pure]
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure]
      erw [map_pure]
      rfl
  · simp only [corruptRouter_handle_inr_inr, hetSharpReal, hetSharpIdeal,
      IdealFunctionality.toProtocol]
    erw [StateT.run_map]
    erw [StateT.run_map]
    dsimp only [StateT.run]
    erw [ProbOracleComp.sample_pure, Functor.map_map, map_pure]

private theorem eval_close_corruptRouter_hetSharpReal_false {n m : ℕ}
    (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (j : Fin m) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (protocolSpec n (Fin (j + 1)) (Fin (j + 2))
      (RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))) (RoutedNetR (Fin (j + 2)) Unit)) Bool)
    (sId : (corruptRouter C ((hetSharpIdeal n j).toProtocol κ C)).State) :
    (Machine.closeProgram
      (Prod.fst <$> (corruptRouter C (hetSharpReal n w D hD j κ C)).runFrom prog false)).eval =
      (Machine.closeProgram (Prod.fst <$>
        (corruptRouter C ((hetSharpIdeal n j).toProtocol κ C)).runFrom prog sId)).eval := by
  rw [runFrom_corruptRouter_hetSharpReal_false w D hD j κ C prog sId]
  erw [Functor.map_map]
  rfl

private theorem eval_exec_hetSharpReal_split {n m : ℕ}
    (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (j : Fin m) (C : Finset (Fin n))
    (Z : Environment n (Fin (j + 1)) (Fin (j + 2))
      (RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))) (RoutedNetR (Fin (j + 2)) Unit))
    (κ : ℕ) (z : List Bool) :
    (exec (hetSharpReal n w D hD j) (dummyAdversary n _ _) C Z κ z).eval =
      (bernoulliFail (w j) D hD).eval.bind fun b =>
        if b then (Machine.closeProgram (Prod.fst <$>
            (corruptRouter C (hetSharpReal n w D hD j κ C)).runFrom (Z κ z) true)).eval
        else (exec (hetSharpIdeal n j).toProtocol (dummyAdversary n _ _) C Z κ z).eval := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  have hinit : (corruptRouter C (hetSharpReal n w D hD j κ C)).init = bernoulliFail (w j) D hD :=
    rfl
  rw [hinit]
  simp only [Machine.closeProgram_bind, ProbComp.eval_bind]
  refine congrArg (bernoulliFail (w j) D hD).eval.bind (funext fun b => ?_)
  cases b with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [exec_dummyAdversary, Machine.run, Machine.link, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind]
    refine (Eq.trans ?_
      (PMF.bind_const ((corruptRouter C ((hetSharpIdeal n j).toProtocol κ C)).init.eval) _)).symm
    refine congrArg ((corruptRouter C ((hetSharpIdeal n j).toProtocol κ C)).init.eval.bind ·)
      (funext fun sId => ?_)
    exact (eval_close_corruptRouter_hetSharpReal_false w D hD j κ C (Z κ z) sId).symm

private theorem advantage_hetSharp_single_le {n m : ℕ}
    (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (hw : ∀ j, w j ≤ D) (j : Fin m)
    (C : Finset (Fin n))
    (Z : Environment n (Fin (j + 1)) (Fin (j + 2))
      (RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))) (RoutedNetR (Fin (j + 2)) Unit))
    (κ : ℕ) (z : List Bool) :
    advantage (hetSharpReal n w D hD j) (hetSharpIdeal n j).toProtocol (dummyAdversary n _ _)
      (dummyAdversary n _ _) C Z κ z ≤ (w j : ℝ≥0) / D := by
  rw [advantage, eval_exec_hetSharpReal_split w D hD j C Z κ z]
  let gTrue : Game := (Machine.closeProgram (Prod.fst <$>
    (corruptRouter C (hetSharpReal n w D hD j κ C)).runFrom (Z κ z) true)).eval
  let gId : Game := (exec (hetSharpIdeal n j).toProtocol (dummyAdversary n _ _) C Z κ z).eval
  let p : ℝ≥0 := Game.succProbability (bernoulliFail (w j) D hD).eval
  have hp : p = (w j : ℝ≥0) / D := succProbability_bernoulliFail (w j) D hD (hw j)
  have hp_le1 : p ≤ 1 := Game.succProbability_le_one _
  have h1p : Game.failProbability (bernoulliFail (w j) D hD).eval = 1 - p :=
    Game.failProbability_eq _
  have hmix : Game.succProbability ((bernoulliFail (w j) D hD).eval.bind
      fun b => if b then gTrue else gId) =
      (1 - p) * gId.succProbability + p * gTrue.succProbability := by
    have hsum :
        (bernoulliFail (w j) D hD).eval false + (bernoulliFail (w j) D hD).eval true = 1 := by
      rw [← tsum_bool, PMF.tsum_coe]
    rw [← Game.coe_succProbability_ennreal (bernoulliFail (w j) D hD).eval] at hsum
    have hfalse : (bernoulliFail (w j) D hD).eval false = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_sub, ENNReal.coe_one]
      exact ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hsum
    have henn : ((bernoulliFail (w j) D hD).eval.bind fun b => if b then gTrue else gId) true =
        (((1 - p) * gId.succProbability + p * gTrue.succProbability : ℝ≥0) : ℝ≥0∞) := by
      simp only [PMF.bind_apply, tsum_bool, ↓reduceIte, Bool.false_eq_true, ENNReal.coe_add,
        ENNReal.coe_mul]
      rw [← Game.coe_succProbability_ennreal gTrue, ← Game.coe_succProbability_ennreal gId,
        ← Game.coe_succProbability_ennreal (bernoulliFail (w j) D hD).eval, hfalse]
    rw [Game.succProbability, henn, ENNReal.toNNReal_coe]
  rw [← NNReal.coe_le_coe, Game.coe_advantage, hmix]
  have hdiff : (((1 - p) * gId.succProbability + p * gTrue.succProbability : ℝ≥0) : ℝ) -
      gId.succProbability = (p : ℝ) * ((gTrue.succProbability : ℝ) - gId.succProbability) := by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hp_le1, NNReal.coe_one]
    ring
  change |(((1 - p) * gId.succProbability + p * gTrue.succProbability : ℝ≥0) : ℝ) -
      gId.succProbability| ≤ ((w j : ℝ≥0) / D : ℝ≥0)
  rw [hdiff, abs_mul, abs_of_nonneg p.coe_nonneg]
  have hadv_le : |(gTrue.succProbability : ℝ) - gId.succProbability| ≤ 1 := by
    rw [← Game.coe_advantage]
    exact_mod_cast Game.advantage_le_one gTrue gId
  calc (p : ℝ) * |(gTrue.succProbability : ℝ) - gId.succProbability|
      ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left hadv_le p.coe_nonneg
    _ = ((w j : ℝ≥0) / D : ℝ≥0) := by rw [mul_one, hp]

/-- Single-session `EmulatesDummyWithin` certificate for `hetSharpReal`: session `j` realizes
`hetSharpIdeal` against the dummy adversary with concrete simulator budget `1` and exact error
`(w j : ℝ≥0) / D`. -/
theorem hetSharp_emulatesDummyWithin {n m : ℕ} (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hw : ∀ j, w j ≤ D) (j : Fin m) :
    EmulatesDummyWithin (hetSharpReal n w D hD j) (hetSharpIdeal n j).toProtocol 1
      (fun _ _ => (w j : ℝ≥0) / D) :=
  ⟨dummyAdversary n _ _, dummyAdversary_polyBounded n _ _, fun C Z _ _ κ z =>
    advantage_hetSharp_single_le w D hD hw j C Z κ z⟩

private theorem eval_exec_hetSharpEnv {n : ℕ} {NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n Unit Bool NetQ NetR) (S : ExecAdversary n Unit Bool NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (i₀ : Fin n) (κ : ℕ) (z : List Bool) :
    (exec π S C (hetSharpEnv i₀) κ z).eval =
      (exec π (dummyAdversary n _ _) C (hetSharpEnv i₀) κ z).eval := by
  have hlink :
      (liftAdversary (S κ C)).link (hetSharpEnv i₀ κ z) =
        ProbOracleComp.sample (S κ C).init >>= fun _ => hetSharpEnv i₀ κ z := by
    dsimp only [Machine.link, hetSharpEnv, queryParty]
    refine congrArg (ProbOracleComp.sample (S κ C).init >>= ·) (funext fun s => ?_)
    rw [Machine.runFrom_bind, Machine.runFrom_query]
    have hlift : ((liftAdversary (S κ C)).handle (Sum.inl (i₀, ()))).run s =
        (fun r => (r, s)) <$> ProbOracleComp.query (Sum.inl (i₀, ())) := rfl
    rw [hlift, bind_map_left]
    simp only [Machine.runFrom_pure, map_bind]
    rfl
  rw [exec, execMachine, Machine.run_comp, hlink, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.closeProgram_bind, Machine.closeProgram_sample, bind_map_left, map_bind,
    ProbComp.eval_bind, PMF.bind_const]

private def anyFail {m : ℕ} (s : Fin m → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => if h : k < m then s ⟨k, h⟩ || anyFail s k else anyFail s k

private lemma anyFail_eq_false_iff {m : ℕ} (s : Fin m → Bool) :
    ∀ (k : ℕ), k ≤ m → (anyFail s k = false ↔ ∀ j : Fin m, j.val < k → s j = false)
  | 0, _ => by simp [anyFail]
  | k + 1, hk => by
    have ih := anyFail_eq_false_iff s k (Nat.le_of_lt hk)
    dsimp only [anyFail]
    simp only [Nat.lt_of_succ_le hk, ↓reduceDIte, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨hsk, hprev⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · exact hprev j hj'
      · exact (congrArg s (Fin.ext hj')).trans hsk
    · intro hall
      exact ⟨hall ⟨k, hk⟩ (Nat.lt_succ_self k),
        fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩

private theorem eval_absorb_hetSharpOuter {m n : ℕ} (C : Finset (Fin n)) {i₀ : Fin n}
    (hi₀ : i₀ ∉ C) (NQ NR : Fin m → Type) (κ : ℕ) (z : List Bool) :
    absorbHetMultiHybrid (NQ := NQ) (NR := NR) C (hetSharpOuter m n) (hetSharpEnv i₀) κ z =
      liftHetMultiParty (queryAnySharp i₀ m (le_refl m)) := by
  have hwrap :
      ((routeCorrupt C (pkgMultiHybridWrap
        (NQ := fun j => RoutedNetQ n (Fin (j + 1)) (NQ j))
        (NR := fun j => RoutedNetR (Fin (j + 2)) (NR j))
        (hetReplyPkg m (fun j => Fin (j + 2)) NR).inj
        (hetSharpOuter m n κ C))).handle (.inl (i₀, ()))).run () =
        (fun b => (some b, ())) <$> liftHetMultiParty
          (NQ := fun j => RoutedNetQ n (Fin (j + 1)) (NQ j))
          (NR := fun j => RoutedNetR (Fin (j + 2)) (NR j))
          (queryAnySharp i₀ m (le_refl m)) := by
    simp only [routeCorrupt, hi₀, ↓reduceIte]
    dsimp only [pkgMultiHybridWrap, hetSharpOuter, StateT.run]
    rw [liftHetMultiParty_bind]
    have hpure : ∀ a : Bool,
        liftHetMultiParty
          (NQ := fun j => RoutedNetQ n (Fin (j + 1)) (NQ j))
          (NR := fun j => RoutedNetR (Fin (j + 2)) (NR j))
          (pure (some a, ()) :
            ProbOracleComp (hetMultiPartySpec m n (fun j => Fin (j + 1))
              (fun j => Fin (j + 2))) _) =
          pure (some a, ()) := fun a => by
      dsimp only [liftHetMultiParty]; erw [OracleComp.interpret_pure]
    simp_rw [hpure]
    exact bind_pure_comp (fun b => (some b, ())) _
  dsimp only [absorbHetMultiHybrid, pkgAbsorbHetMultiHybrid, Machine.link, hetSharpEnv, queryParty]
  have hinit :
      (routeCorrupt C (pkgMultiHybridWrap
        (NQ := fun j => RoutedNetQ n (Fin (j + 1)) (NQ j))
        (NR := fun j => RoutedNetR (Fin (j + 2)) (NR j))
        (hetReplyPkg m (fun j => Fin (j + 2)) NR).inj
        (hetSharpOuter m n κ C))).init = pure () := rfl
  erw [hinit, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    hwrap, bind_map_left, map_bind]
  have hcont : (fun b : Bool =>
      Prod.fst <$> (routeCorrupt C (pkgMultiHybridWrap
        (NQ := fun j => RoutedNetQ n (Fin (j + 1)) (NQ j))
        (NR := fun j => RoutedNetR (Fin (j + 2)) (NR j))
        (hetReplyPkg m (fun j => Fin (j + 2)) NR).inj
        (hetSharpOuter m n κ C))).runFrom (pure ((some b).getD false)) ()) = pure := by
    funext b
    erw [Machine.runFrom_pure, map_pure]
    rfl
  erw [hcont, bind_pure]

private theorem runFrom_hetSessionRouter_queryAnySharp_ideal {m n : ℕ} (C : Finset (Fin n))
    {i₀ : Fin n} (hi₀ : i₀ ∉ C) (κ : ℕ) (s : (hetSessionRouter C
      (fun j : Fin m => (hetSharpIdeal n j).toProtocol κ C)).State) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (hetSessionRouter C (fun j : Fin m => (hetSharpIdeal n j).toProtocol κ C)).runFrom
        (liftHetMultiParty (queryAnySharp i₀ k hk)) s = pure (false, s)
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [queryAnySharp]
    rw [liftHetMultiParty_bind]
    erw [liftHetMultiParty_query_inr, Machine.runFrom_bind, Machine.runFrom_query]
    have hstep :
        ((hetSessionRouter C (fun j : Fin m => (hetSharpIdeal n j).toProtocol κ C)).handle
          ⟨⟨k, hk⟩, Sum.inl (i₀, 0)⟩).run s = pure (some 0, s) := by
      dsimp only [hetSessionRouter]
      erw [SSP.parFinDep_handle, corruptRouter_handle_inl_of_notMem C _ hi₀]
      dsimp only [hetSharpIdeal, IdealFunctionality.toProtocol, StateT.run]
      erw [ProbOracleComp.sample_pure, map_pure, Function.update_eq_self]
    erw [hstep, pure_bind]
    dsimp only
    erw [liftHetMultiParty_bind, Machine.runFrom_bind,
      runFrom_hetSessionRouter_queryAnySharp_ideal C hi₀ κ s k (Nat.le_of_lt hk), pure_bind]
    have hne : ((some (0 : Fin (k + 2))).elim false (fun x => decide (x.val = 1))) = false := by
      simp
    rw [hne]
    simp only [Bool.false_or]
    dsimp only [liftHetMultiParty]
    erw [OracleComp.interpret_pure, Machine.runFrom_pure]

private theorem runFrom_hetSessionRouter_queryAnySharp_real {m n : ℕ} (C : Finset (Fin n))
    {i₀ : Fin n} (hi₀ : i₀ ∉ C) (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (κ : ℕ)
    (s : (hetSessionRouter C (fun j : Fin m => hetSharpReal n w D hD j κ C)).State) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (hetSessionRouter C (fun j : Fin m => hetSharpReal n w D hD j κ C)).runFrom
        (liftHetMultiParty (queryAnySharp i₀ k hk)) s =
        pure (anyFail s k, s)
  | 0, _ => by
      dsimp only [queryAnySharp, liftHetMultiParty, anyFail]
      erw [OracleComp.interpret_pure, Machine.runFrom_pure]
  | k + 1, hk => by
    dsimp only [queryAnySharp]
    rw [liftHetMultiParty_bind]
    erw [liftHetMultiParty_query_inr, Machine.runFrom_bind, Machine.runFrom_query]
    let sb : Fin m → Bool := s
    have hstep :
        ((hetSessionRouter C (fun j : Fin m => hetSharpReal n w D hD j κ C)).handle
          ⟨⟨k, hk⟩, Sum.inl (i₀, 0)⟩).run s =
          pure (some (cond (sb ⟨k, hk⟩) 1 0), s) := by
      dsimp only [hetSessionRouter]
      erw [SSP.parFinDep_handle, corruptRouter_handle_inl_of_notMem C _ hi₀]
      dsimp only [hetSharpReal, StateT.run]
      erw [map_pure, Function.update_eq_self]
      cases hb : s ⟨k, hk⟩
      · simp [sb, hb]
      · simp [sb, hb]
    erw [hstep, pure_bind]
    dsimp only
    erw [liftHetMultiParty_bind, Machine.runFrom_bind,
      runFrom_hetSessionRouter_queryAnySharp_real C hi₀ w D hD κ s k (Nat.le_of_lt hk), pure_bind]
    dsimp only [anyFail]
    simp only [Nat.lt_of_succ_le hk, ↓reduceDIte]
    cases hb : sb ⟨k, hk⟩
    · have h0 : ((some (0 : Fin (k + 2))).elim false (fun x => decide (x.val = 1))) = false := by
        simp
      dsimp only [cond]
      rw [h0]
      simp only [Bool.false_or]
      dsimp only [liftHetMultiParty]
      erw [OracleComp.interpret_pure, Machine.runFrom_pure]
      have hsb : s ⟨k, hk⟩ = false := hb
      rw [hsb]
      rfl
    · have h1 : ((some (1 : Fin (k + 2))).elim false (fun x => decide (x.val = 1))) = true := by
        simp [Nat.mod_eq_of_lt]
      dsimp only [cond]
      rw [h1]
      simp only [Bool.true_or]
      dsimp only [liftHetMultiParty]
      erw [OracleComp.interpret_pure, Machine.runFrom_pure]
      have hsb : s ⟨k, hk⟩ = true := hb
      rw [hsb]
      rfl

private theorem eval_hetSharpOuter_ideal {m n : ℕ} (C : Finset (Fin n)) {i₀ : Fin n}
    (hi₀ : i₀ ∉ C) {AdvQ AdvR : Type}
    (S : ExecAdversary n Unit Bool
      (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1)))
      (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol)
      S C (hetSharpEnv i₀) κ z).eval = PMF.pure false := by
  rw [eval_exec_hetSharpEnv, exec_composeHetFamily_dummy,
    eval_absorb_hetSharpOuter C hi₀ (fun j => Fin (j + 1)) (fun _ => Unit) κ z,
    Machine.run, Machine.link]
  have hrun : ∀ s : (hetSessionRouter C
      (fun j : Fin m => (hetSharpIdeal n j).toProtocol κ C)).State,
      (hetSessionRouter C (fun j : Fin m => (hetSharpIdeal n j).toProtocol κ C)).runFrom
        (liftHetMultiParty (queryAnySharp i₀ m (le_refl m))) s = pure (false, s) := fun s =>
    runFrom_hetSessionRouter_queryAnySharp_ideal C hi₀ κ s m (le_refl m)
  simp only [hrun, map_pure, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

private theorem eval_hetSharpOuter_real {m n : ℕ} (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD))
      (dummyAdversary n _ _) C (hetSharpEnv i₀) κ z).eval =
      (PMF.piFin fun j : Fin m => (bernoulliFail (w j) D hD).eval).map
        (fun s => anyFail s m) := by
  rw [exec_composeHetFamily_dummy,
    eval_absorb_hetSharpOuter C hi₀ (fun j => Fin (j + 1)) (fun _ => Unit) κ z,
    Machine.run, Machine.link]
  have hrun : ∀ s : (hetSessionRouter C (fun j : Fin m => hetSharpReal n w D hD j κ C)).State,
      (hetSessionRouter C (fun j : Fin m => hetSharpReal n w D hD j κ C)).runFrom
        (liftHetMultiParty (queryAnySharp i₀ m (le_refl m))) s =
        pure (anyFail s m, s) := fun s =>
    runFrom_hetSessionRouter_queryAnySharp_real C hi₀ w D hD κ s m (le_refl m)
  have hinit :
      (hetSessionRouter C fun j : Fin m => hetSharpReal n w D hD j κ C).init =
        OracleComp.pi (fun j : Fin m => bernoulliFail (w j) D hD) := rfl
  simp only [hrun, map_pure, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  erw [hinit, ProbComp.eval_pi_eq_piFin]
  rfl

private lemma Game.succProbability_eq_one_sub_failProbability (g : Game) :
    g.succProbability = 1 - g.failProbability :=
  eq_tsub_of_add_eq g.succProbability_add_failProbability

/-- **Exact heterogeneous multi-session sharpness (independent-session OR regime):** for any
`m`-session heterogeneous failure weights `w j ≤ D` (`0 < D`), honest party `i₀ ∉ C`, and **every**
simulator `S`, the `1`-query distinguisher `hetSharpEnv i₀` achieves exact composed advantage
`1 - ∏ j : Fin m, (1 - (w j : ℝ≥0) / D)` against `composeHetFamily (hetSharpOuter m n)`. -/
theorem advantage_composeHetFamily_hetSharp_eq {m n : ℕ} (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hw : ∀ j, w j ≤ D) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (S : ExecAdversary n Unit Bool
      (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1)))
      (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))
      (RoutedNetQ n Unit (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))))
      (RoutedNetR Bool (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))))
    (κ : ℕ) (z : List Bool) :
    advantage (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD))
      (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol)
      (dummyAdversary n _ _) S C (hetSharpEnv i₀) κ z =
      1 - ∏ j : Fin m, (1 - (w j : ℝ≥0) / D) := by
  rw [advantage, eval_hetSharpOuter_ideal C hi₀ S κ z, Game.advantage_pure_false,
    Game.succProbability_eq_one_sub_failProbability]
  · rw [eval_hetSharpOuter_real w D hD C hi₀ κ z]
    have hfail_map :
        ((PMF.piFin fun j : Fin m => (bernoulliFail (w j) D hD).eval).map
          (fun s => anyFail s m)) false =
          (PMF.piFin fun j : Fin m => (bernoulliFail (w j) D hD).eval) (fun _ => false) := by
      rw [PMF.map_apply, tsum_eq_single (fun _ : Fin m => false)]
      · have h0 : anyFail (fun _ : Fin m => false) m = false :=
          (anyFail_eq_false_iff (fun _ : Fin m => false) m (le_refl m)).mpr fun _ _ => rfl
        simp [h0]
      · intro s hs
        split_ifs with hdec
        · exfalso
          apply hs
          funext j
          exact (anyFail_eq_false_iff s m (le_refl m)).mp hdec.symm j j.isLt
        · rfl
    have hfail :
        Game.failProbability ((PMF.piFin fun j : Fin m => (bernoulliFail (w j) D hD).eval).map
          (fun s => anyFail s m)) =
          ∏ j : Fin m, (1 - (w j : ℝ≥0) / D) := by
      rw [Game.failProbability, hfail_map, PMF.piFin_apply, ENNReal.toNNReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simpa only [Game.failProbability] using failProbability_bernoulliFail (w j) D hD (hw j)
    rw [hfail]

private lemma prod_one_sub_ge_one_sub_sum {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    1 - ∑ j : Fin m, p j ≤ ∏ j : Fin m, (1 - p j) ∧
      ∏ j : Fin m, (1 - p j) ≤ 1 - ∑ j : Fin m, p j +
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p i * p j := by
  induction m with
  | zero => simp
  | succ m ih =>
    let p' : Fin m → ℝ := fun j => p j.succ
    obtain ⟨ihL, ihR⟩ := ih p' (fun j => hp0 j.succ) (fun j => hp1 j.succ)
    have hp0_nonneg : 0 ≤ p 0 := hp0 0
    have hp0_le1 : 0 ≤ 1 - p 0 := sub_nonneg.mpr (hp1 0)
    have hprod : ∏ j : Fin (m + 1), (1 - p j) = (1 - p 0) * ∏ j : Fin m, (1 - p' j) :=
      Fin.prod_univ_succ _
    have hsum : ∑ j : Fin (m + 1), p j = p 0 + ∑ j : Fin m, p' j := Fin.sum_univ_succ _
    have hpair :
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, p i * p j =
          (∑ j : Fin m, p 0 * p' j) + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j := by
      rw [Fin.sum_univ_succ]
      congr 1
      · symm
        refine Finset.sum_bij (fun (j : Fin m) _ => j.succ)
          (fun j _ => Finset.mem_Ioi.mpr (Fin.succ_pos j))
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun b hb => ?_) (fun _ _ => rfl)
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_Ioi.mp hb).ne'
        exact ⟨k, Finset.mem_univ _, rfl⟩
      · refine Finset.sum_congr rfl fun (i : Fin m) _ => ?_
        symm
        refine Finset.sum_bij (fun (j : Fin m) _ => j.succ)
          (fun j hj => Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)))
          (fun _ _ _ _ h => Fin.succ_injective _ h) (fun b hb => ?_) (fun _ _ => rfl)
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr
          (lt_of_le_of_lt (Fin.zero_le i.succ) (Finset.mem_Ioi.mp hb)).ne'
        exact ⟨k, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mp (Finset.mem_Ioi.mp hb)), rfl⟩
    constructor
    · rw [hprod, hsum]
      calc 1 - (p 0 + ∑ j : Fin m, p' j)
          ≤ (1 - p 0) * (1 - ∑ j : Fin m, p' j) := by
              nlinarith [Finset.sum_nonneg fun (j : Fin m) (_ : j ∈ Finset.univ) => hp0 j.succ]
        _ ≤ (1 - p 0) * ∏ j : Fin m, (1 - p' j) :=
              mul_le_mul_of_nonneg_left ihL hp0_le1
    · rw [hprod, hsum, hpair]
      calc (1 - p 0) * ∏ j : Fin m, (1 - p' j)
          ≤ (1 - p 0) * (1 - ∑ j : Fin m, p' j + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j) :=
              mul_le_mul_of_nonneg_left ihR hp0_le1
        _ ≤ 1 - (p 0 + ∑ j : Fin m, p' j) +
              ((∑ j : Fin m, p 0 * p' j) + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j) := by
              have hnn : 0 ≤ ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, p' i * p' j :=
                Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
                  mul_nonneg (hp0 i.succ) (hp0 j.succ)
              have hmul : ∑ j : Fin m, p 0 * p' j = p 0 * ∑ j : Fin m, p' j :=
                (Finset.mul_sum ..).symm
              nlinarith

/-- **Bonferroni additive union-bound sharpness:** the exact multi-session advantage of
`hetSharpOuter` lies between `(∑ j, ε j) - ∑_{i < j} ε i * ε j` and `∑ j, ε j`, where
`ε j = (w j : ℝ) / D`. -/
theorem bonferroni_le_advantage_hetSharp {m n : ℕ} (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hw : ∀ j, w j ≤ D) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (S : ExecAdversary n Unit Bool
      (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1)))
      (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))
      (RoutedNetQ n Unit (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))))
      (RoutedNetR Bool (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))))
    (κ : ℕ) (z : List Bool) :
    let ε : Fin m → ℝ := fun j => (w j : ℝ) / D
    (∑ j : Fin m, ε j) - ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, ε i * ε j ≤
      (advantage (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD))
        (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol)
        (dummyAdversary n _ _) S C (hetSharpEnv i₀) κ z : ℝ) ∧
      (advantage (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD))
        (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol)
        (dummyAdversary n _ _) S C (hetSharpEnv i₀) κ z : ℝ) ≤ ∑ j : Fin m, ε j := by
  intro ε
  rw [advantage_composeHetFamily_hetSharp_eq w D hD hw C hi₀ S κ z]
  have hp1 : ∀ j, ε j ≤ 1 := fun j =>
    (div_le_one (by exact_mod_cast hD)).mpr (by exact_mod_cast hw j)
  have hp0 : ∀ j, 0 ≤ ε j := fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprod_le1 : ∏ j : Fin m, (1 - (w j : ℝ≥0) / D) ≤ 1 :=
    Finset.prod_le_one fun _ _ => tsub_le_self
  have hcoe : ((1 - ∏ j : Fin m, (1 - (w j : ℝ≥0) / D) : ℝ≥0) : ℝ) =
      1 - ∏ j : Fin m, (1 - ε j) := by
    rw [NNReal.coe_sub hprod_le1, NNReal.coe_one, NNReal.coe_prod]
    refine congrArg (1 - ·) (Finset.prod_congr rfl fun j _ => ?_)
    have hj : (w j : ℝ≥0) / D ≤ 1 := by exact_mod_cast hp1 j
    simp [ε, NNReal.coe_sub hj]
  obtain ⟨hL, hR⟩ := prod_one_sub_ge_one_sub_sum ε hp0 hp1
  rw [hcoe]
  exact ⟨by linarith, by linarith⟩

/-- Zero-overlap boundary: when at most one session has positive failure weight `w j₀ > 0`, the
independent-session advantage equals the additive union bound `∑ j : Fin m, (w j : ℝ≥0) / D`
exactly. -/
theorem advantage_composeHetFamily_hetSharp_single_eq {m n : ℕ} (w : Fin m → ℕ) (D : ℕ)
    (hD : 0 < D) (hw : ∀ j, w j ≤ D) (j₀ : Fin m) (hzero : ∀ j, j ≠ j₀ → w j = 0)
    (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (S : ExecAdversary n Unit Bool
      (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1)))
      (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))
      (RoutedNetQ n Unit (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))))
      (RoutedNetR Bool (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))))
    (κ : ℕ) (z : List Bool) :
    advantage (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD))
      (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol)
      (dummyAdversary n _ _) S C (hetSharpEnv i₀) κ z =
      ∑ j : Fin m, (w j : ℝ≥0) / D := by
  rw [advantage_composeHetFamily_hetSharp_eq w D hD hw C hi₀ S κ z]
  have hprod : ∏ j : Fin m, (1 - (w j : ℝ≥0) / D) = 1 - (w j₀ : ℝ≥0) / D := by
    rw [Finset.prod_eq_single j₀ (fun j _ hj => by simp [hzero j hj]) (by simp)]
  have hsum : ∑ j : Fin m, (w j : ℝ≥0) / D = (w j₀ : ℝ≥0) / D := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hzero j hj]) (by simp)]
  have hw0 : (w j₀ : ℝ≥0) / D ≤ 1 :=
    (div_le_one (by exact_mod_cast hD)).mpr (by exact_mod_cast hw j₀)
  rw [hprod, hsum, tsub_tsub_cancel_of_le hw0]

/-- Concrete refutation over arbitrary resource predicates `Within`: for any `S`, any admissible
witness `Within κ r ⟨C, hetSharpEnv i₀, z⟩` refutes `Game.IndistinguishableWithin` whenever
`ε κ r < 1 - ∏ j, (1 - w j / D)`. -/
theorem not_indistinguishableWithin_hetSharp_of_lt {m n : ℕ} {Resource : Type*}
    {Within : ℕ → Resource → UCTest n Unit Bool
      (RoutedNetQ n Unit (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))))
      (RoutedNetR Bool (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))) → Prop}
    (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (hw : ∀ j, w j ≤ D) (C : Finset (Fin n))
    {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (S : ExecAdversary n Unit Bool
      (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1)))
      (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))
      (RoutedNetQ n Unit (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))))
      (RoutedNetR Bool (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))))
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) {z : List Bool}
    (hWithin : Within κ r ⟨C, hetSharpEnv i₀, z⟩)
    (hε : ε κ r < 1 - ∏ j : Fin m, (1 - (w j : ℝ≥0) / D)) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD)))
      (ucGame (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol) S)
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨C, hetSharpEnv i₀, z⟩ hWithin ?_
  have hadv : Game.advantage
      (ucDummyGame (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD))
        ⟨C, hetSharpEnv i₀, z⟩ κ)
      (ucGame (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol) S
        ⟨C, hetSharpEnv i₀, z⟩ κ) =
      advantage (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD))
        (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol)
        (dummyAdversary n _ _) S C (hetSharpEnv i₀) κ z := rfl
  rw [hadv, advantage_composeHetFamily_hetSharp_eq w D hD hw C hi₀ S κ z]
  exact hε

/-- Concrete `EmulatesDummyWithin` refutation: no dummy simulator `S` can realize error bound
strictly below `1 - ∏ j, (1 - (w j : ℝ≥0) / D)` at `pZ = 1` against `composeHetFamily (hetSharpOuter
m n)`. -/
theorem not_emulatesDummyWithin_hetSharp_of_lt {m n : ℕ} (w : Fin m → ℕ) (D : ℕ)
    (hD : 0 < D) (hw : ∀ j, w j ≤ D) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hε : ε 1 κ < 1 - ∏ j : Fin m, (1 - (w j : ℝ≥0) / D)) :
    ¬ EmulatesDummyWithin (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD))
      (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol) pD ε := by
  rintro ⟨S, _, hadv⟩
  have hle := hadv C (hetSharpEnv i₀) 1 (hetSharpEnv_polyBounded i₀) κ []
  rw [advantage_composeHetFamily_hetSharp_eq w D hD hw C hi₀ S κ []] at hle
  exact not_le_of_gt hε hle

/-- Concrete `EmulatesWithin` refutation: no simulator can realize error bound strictly below
`1 - ∏ j, (1 - (w j : ℝ≥0) / D)` at `pA = 1`, `pZ = 1`. -/
theorem not_emulatesWithin_hetSharp_of_lt {m n : ℕ} (w : Fin m → ℕ) (D : ℕ)
    (hD : 0 < D) (hw : ∀ j, w j ≤ D) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hε : ε 1 1 κ < 1 - ∏ j : Fin m, (1 - (w j : ℝ≥0) / D)) :
    ¬ EmulatesWithin (composeHetFamily (hetSharpOuter m n) (hetSharpReal n w D hD))
      (composeHetFamily (hetSharpOuter m n) fun j => (hetSharpIdeal n j).toProtocol) g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h _ _ (dummyAdversary n _ _) 1 (dummyAdversary_polyBounded n _ _)
  have hle := hadv C (hetSharpEnv i₀) 1 (hetSharpEnv_polyBounded i₀) κ []
  rw [advantage_composeHetFamily_hetSharp_eq w D hD hw C hi₀ S κ []] at hle
  exact not_le_of_gt hε hle

private theorem eval_absorb_hetSharpSelectOuter {m n : ℕ} (hm : 0 < m) (C : Finset (Fin n))
    {i₀ : Fin n} (hi₀ : i₀ ∉ C) (NQ NR : Fin m → Type) (κ : ℕ) (z : List Bool) :
    absorbHetMultiHybrid (NQ := NQ) (NR := NR) C (hetSharpSelectOuter m n hm)
        (hetSharpEnv i₀) κ z =
      ProbOracleComp.sample (ProbComp.unifFin (m - 1)) >>= fun j =>
        (fun r => r.elim false (fun x => decide (x.val = 1))) <$>
          ProbOracleComp.query
            (spec := hetSessionSpec n (fun j => Fin (j + 1)) (fun j => Fin (j + 2))
              (fun j => RoutedNetQ n (Fin (j + 1)) (NQ j))
              (fun j => RoutedNetR (Fin (j + 2)) (NR j)))
            ⟨⟨j.val, by omega⟩, Sum.inl (i₀, 0)⟩ := by
  let NQ' : Fin m → Type := fun j => RoutedNetQ n (Fin (j + 1)) (NQ j)
  let NR' : Fin m → Type := fun j => RoutedNetR (Fin (j + 2)) (NR j)
  let dec : (j : Fin (m - 1 + 1)) → Option (Fin (j.val + 2)) → Bool := fun _ r =>
    r.elim false (fun x => decide (x.val = 1))
  have hwrap :
      ((routeCorrupt C (pkgMultiHybridWrap (NQ := NQ') (NR := NR')
        (hetReplyPkg m (fun j => Fin (j + 2)) NR).inj
        (hetSharpSelectOuter m n hm κ C))).handle (.inl (i₀, ()))).run () =
        liftHetMultiParty (NQ := NQ') (NR := NR') (do
          let j ← ProbOracleComp.sample (ProbComp.unifFin (m - 1))
          let r ← ProbOracleComp.query
            (spec := hetMultiPartySpec m n (fun j => Fin (j + 1)) (fun j => Fin (j + 2)))
            ⟨⟨j.val, by omega⟩, i₀, 0⟩
          pure (some (dec j r), ())) := by
    simp only [routeCorrupt, hi₀, ↓reduceIte]; rfl
  dsimp only [absorbHetMultiHybrid, pkgAbsorbHetMultiHybrid, Machine.link, hetSharpEnv, queryParty]
  have hl :
      liftHetMultiParty (NQ := NQ') (NR := NR') (do
        let j ← ProbOracleComp.sample (ProbComp.unifFin (m - 1))
        let r ← ProbOracleComp.query
          (spec := hetMultiPartySpec m n (fun j => Fin (j + 1)) (fun j => Fin (j + 2)))
          ⟨⟨j.val, by omega⟩, i₀, 0⟩
        pure (some (dec j r), ())) =
        ProbOracleComp.sample (ProbComp.unifFin (m - 1)) >>= fun j =>
          (fun r => (some (dec j r), ())) <$>
            ProbOracleComp.query (spec := hetSessionSpec n (fun j => Fin (j + 1))
              (fun j => Fin (j + 2)) NQ' NR') ⟨⟨j.val, by omega⟩, Sum.inl (i₀, 0)⟩ := by
    rw [liftHetMultiParty_bind]
    have hsmp : @liftHetMultiParty m n (fun j => Fin (j + 1)) (fun j => Fin (j + 2)) NQ' NR'
        (Fin (m - 1 + 1)) (ProbOracleComp.sample (ProbComp.unifFin (m - 1))) =
        ProbOracleComp.sample (ProbComp.unifFin (m - 1)) := by
      rw [liftHetMultiParty]; erw [ProbOracleComp.interpret_sample,
        ← OracleComp.substitute_eq_interpret]; rfl
    rw [hsmp]
    refine congrArg (ProbOracleComp.sample (ProbComp.unifFin (m - 1)) >>= ·) (funext fun j => ?_)
    erw [bind_pure_comp, liftHetMultiParty_map, liftHetMultiParty_query_inr]; rfl
  have hinit : (routeCorrupt C (pkgMultiHybridWrap (NQ := NQ') (NR := NR')
      (hetReplyPkg m (fun j => Fin (j + 2)) NR).inj
      (hetSharpSelectOuter m n hm κ C))).init = pure () := rfl
  erw [hinit, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    hwrap, hl, bind_assoc, map_bind]
  refine congrArg (ProbOracleComp.sample (ProbComp.unifFin (m - 1)) >>= ·) (funext fun j => ?_)
  erw [map_bind, bind_map_left]

private theorem eval_hetSharpSelectOuter_ideal {m n : ℕ} (hm : 0 < m) (C : Finset (Fin n))
    {i₀ : Fin n} (hi₀ : i₀ ∉ C) {AdvQ AdvR : Type}
    (S : ExecAdversary n Unit Bool
      (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1)))
      (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (hetSharpSelectOuter m n hm) fun j => (hetSharpIdeal n j).toProtocol)
      S C (hetSharpEnv i₀) κ z).eval = PMF.pure false := by
  rw [eval_exec_hetSharpEnv, exec_composeHetFamily_dummy,
    eval_absorb_hetSharpSelectOuter hm C hi₀, Machine.run, Machine.link]
  simp only [hetSessionRouter, Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.closeProgram_bind, Machine.closeProgram_sample, bind_map_left, map_bind,
    ProbComp.eval_bind]
  drop_uniform with s
  drop_uniform with j
  have hstep :
      ((SSP.parFinDep fun j' : Fin m =>
          corruptRouter C ((hetSharpIdeal n j').toProtocol κ C)).handle
          ⟨⟨j.val, by omega⟩, Sum.inl (i₀, 0)⟩).run s = pure (some 0, s) := by
    rw [SSP.parFinDep_handle]
    simp only [corruptRouter_handle_inl_of_notMem C _ hi₀, hetSharpIdeal,
      IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]
    erw [map_pure]
    have hupd : Function.update s ⟨j.val, by omega⟩ () = s := by
      funext j'
      by_cases hjj : j' = ⟨j.val, by omega⟩
      · subst hjj; exact Subsingleton.elim (() : Unit) (s ⟨j.val, by omega⟩)
      · exact Function.update_of_ne hjj _ _
    exact congrArg (fun u => pure (some (0 : Fin (j.val + 2)), u)) hupd
  rw [Machine.runFrom_map, Machine.runFrom_query, hstep]
  simp [map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]

private theorem eval_hetSharpSelectOuter_real_true {m n : ℕ} (hm : 0 < m)
    (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (hw : ∀ j, w j ≤ D) (C : Finset (Fin n))
    {i₀ : Fin n} (hi₀ : i₀ ∉ C) (κ : ℕ) (z : List Bool) :
    ((exec (composeHetFamily (hetSharpSelectOuter m n hm) (hetSharpReal n w D hD))
      (dummyAdversary n _ _) C (hetSharpEnv i₀) κ z).eval true).toNNReal =
      ∑ j : Fin m, (w j : ℝ≥0) / (m * D) := by
  rw [exec_composeHetFamily_dummy, eval_absorb_hetSharpSelectOuter hm C hi₀, Machine.run]
  let R := hetSessionRouter C (fun j' : Fin m => hetSharpReal n w D hD j' κ C)
  let qj := fun j : Fin (m - 1 + 1) =>
    (fun r => r.elim false (fun x => decide (x.val = 1))) <$> ProbOracleComp.query
      (spec := hetSessionSpec n (fun j => Fin (j + 1)) (fun j => Fin (j + 2))
        (fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1)))
        (fun j => RoutedNetR (Fin (j + 2)) Unit))
      ⟨(⟨j.val, by omega⟩ : Fin m), Sum.inl (i₀, 0)⟩
  have hstep : ∀ j s, R.runFrom (qj j) s = pure ((s : Fin m → Bool) ⟨j.val, by omega⟩, s) := by
    intro j s
    dsimp only [qj, R]
    rw [Machine.runFrom_map, Machine.runFrom_query]
    erw [SSP.parFinDep_handle, corruptRouter_handle_inl_of_notMem C _ hi₀]
    dsimp only [hetSharpReal, StateT.run]
    erw [Functor.map_map, map_pure, Function.update_eq_self]
    cases hs : (s : Fin m → Bool) ⟨j.val, by omega⟩ <;>
      erw [Prod.map_apply] <;> dsimp only [Option.elim, id_eq] <;> simp [Nat.mod_eq_of_lt] <;> rfl
  have hinner : ∀ s, (Machine.closeProgram (Prod.fst <$>
      R.runFrom (ProbOracleComp.sample (ProbComp.unifFin (m - 1)) >>= qj) s)).eval =
      ((ProbComp.unifFin (m - 1)).eval).bind fun j => PMF.pure (s ⟨j.val, by omega⟩) := by
    intro s
    simp only [Machine.runFrom_bind, Machine.runFrom_sample, hstep]
    erw [map_bind, bind_map_left]
    simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
    refine congrArg ((ProbComp.unifFin (m - 1)).eval.bind ·) (funext fun j => ?_)
    erw [map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]
  have hev : (Machine.closeProgram (R.link
      (ProbOracleComp.sample (ProbComp.unifFin (m - 1)) >>= qj))).eval =
      ((ProbComp.unifFin (m - 1)).eval).bind fun j =>
        (bernoulliFail (w ⟨j.val, by omega⟩) D hD).eval := by
    dsimp only [Machine.link]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
    simp_rw [hinner]
    erw [show R.init = OracleComp.pi (fun j' : Fin m => bernoulliFail (w j') D hD) from rfl,
      ProbComp.eval_pi_eq_piFin, PMF.bind_comm]
    refine congrArg ((ProbComp.unifFin (m - 1)).eval.bind ·) (funext fun j => ?_)
    exact PMF.piFin_map_eval (fun j' : Fin m => (bernoulliFail (w j') D hD).eval) ⟨j.val, by omega⟩
  rw [hev, PMF.bind_apply, tsum_fintype, ProbComp.eval_unifFin]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hm,
    eval_bernoulliFail_true (w _) D hD (hw _)]
  have hsum : (∑ j : Fin (m - 1 + 1), (m : ℝ≥0∞)⁻¹ * ((w ⟨j.val, by omega⟩ : ℝ≥0∞) / D)) =
      (((∑ j : Fin m, (w j : ℝ≥0) / (m * D) : ℝ≥0) : ℝ≥0∞)) := by
    have hcoe : (((∑ j : Fin m, (w j : ℝ≥0) / (m * D) : ℝ≥0) : ℝ≥0∞)) =
        ∑ j : Fin m, (((w j : ℝ≥0) / (m * D) : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    rw [hcoe]
    refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := m)) h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun j _ => ?_
    rw [ENNReal.coe_div (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hD.ne'))]
    simp only [ENNReal.coe_mul, ENNReal.coe_natCast, div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hm.ne')) (Or.inl (ENNReal.natCast_ne_top m)),
      mul_left_comm]
  rw [hsum, ENNReal.toNNReal_coe]

/-- **Exact additive heterogeneous sharpness (`= ∑ j, ε j`):** under uniform session selection
`hetSharpSelectOuter` (`0 < m`, `0 < D`, `w j ≤ D`, `i₀ ∉ C`), for **every** simulator `S`, the
`1`-query distinguisher `hetSharpEnv i₀` achieves advantage literally equal to
`∑ j : Fin m, (w j : ℝ≥0) / (m * D)`. -/
theorem advantage_composeHetFamily_hetSharpSelect_eq {m n : ℕ} (hm : 0 < m) (w : Fin m → ℕ)
    (D : ℕ) (hD : 0 < D) (hw : ∀ j, w j ≤ D) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (S : ExecAdversary n Unit Bool
      (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1)))
      (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))
      (RoutedNetQ n Unit (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))))
      (RoutedNetR Bool (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))))
    (κ : ℕ) (z : List Bool) :
    advantage (composeHetFamily (hetSharpSelectOuter m n hm) (hetSharpReal n w D hD))
      (composeHetFamily (hetSharpSelectOuter m n hm) fun j => (hetSharpIdeal n j).toProtocol)
      (dummyAdversary n _ _) S C (hetSharpEnv i₀) κ z =
      ∑ j : Fin m, (w j : ℝ≥0) / (m * D) := by
  rw [advantage, eval_hetSharpSelectOuter_ideal hm C hi₀ S κ z, Game.advantage_pure_false,
    Game.succProbability]
  exact eval_hetSharpSelectOuter_real_true hm w D hD hw C hi₀ κ z

/-- Concrete refutation over arbitrary resource predicates `Within` for `hetSharpSelectOuter`
whenever `Within κ r ⟨C, hetSharpEnv i₀, z⟩` holds and `ε κ r < ∑ j, (w j : ℝ≥0) / (m * D)`. -/
theorem not_indistinguishableWithin_hetSharpSelect_of_lt {m n : ℕ} {Resource : Type*}
    {Within : ℕ → Resource → UCTest n Unit Bool
      (RoutedNetQ n Unit (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))))
      (RoutedNetR Bool (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))) → Prop}
    (hm : 0 < m) (w : Fin m → ℕ) (D : ℕ) (hD : 0 < D) (hw : ∀ j, w j ≤ D) (C : Finset (Fin n))
    {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    (S : ExecAdversary n Unit Bool
      (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1)))
      (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))
      (RoutedNetQ n Unit (HetMultiNetQ m Unit fun j => RoutedNetQ n (Fin (j + 1)) (Fin (j + 1))))
      (RoutedNetR Bool (Unit ⊕ ((j : Fin m) × RoutedNetR (Fin (j + 2)) Unit))))
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) {z : List Bool}
    (hWithin : Within κ r ⟨C, hetSharpEnv i₀, z⟩)
    (hε : ε κ r < ∑ j : Fin m, (w j : ℝ≥0) / (m * D)) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (composeHetFamily (hetSharpSelectOuter m n hm) (hetSharpReal n w D hD)))
      (ucGame (composeHetFamily (hetSharpSelectOuter m n hm)
        fun j => (hetSharpIdeal n j).toProtocol) S)
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨C, hetSharpEnv i₀, z⟩ hWithin ?_
  have hadv : Game.advantage
      (ucDummyGame (composeHetFamily (hetSharpSelectOuter m n hm) (hetSharpReal n w D hD))
        ⟨C, hetSharpEnv i₀, z⟩ κ)
      (ucGame (composeHetFamily (hetSharpSelectOuter m n hm)
        fun j => (hetSharpIdeal n j).toProtocol) S ⟨C, hetSharpEnv i₀, z⟩ κ) =
      advantage (composeHetFamily (hetSharpSelectOuter m n hm) (hetSharpReal n w D hD))
        (composeHetFamily (hetSharpSelectOuter m n hm) fun j => (hetSharpIdeal n j).toProtocol)
        (dummyAdversary n _ _) S C (hetSharpEnv i₀) κ z := rfl
  rw [hadv, advantage_composeHetFamily_hetSharpSelect_eq hm w D hD hw C hi₀ S κ z]
  exact hε

/-- Concrete `EmulatesDummyWithin` refutation for `hetSharpSelectOuter` whenever
`ε 1 κ < ∑ j : Fin m, (w j : ℝ≥0) / (m * D)`. -/
theorem not_emulatesDummyWithin_hetSharpSelect_of_lt {m n : ℕ} (hm : 0 < m) (w : Fin m → ℕ)
    (D : ℕ) (hD : 0 < D) (hw : ∀ j, w j ≤ D) (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C)
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hε : ε 1 κ < ∑ j : Fin m, (w j : ℝ≥0) / (m * D)) :
    ¬ EmulatesDummyWithin (composeHetFamily (hetSharpSelectOuter m n hm) (hetSharpReal n w D hD))
      (composeHetFamily (hetSharpSelectOuter m n hm) fun j => (hetSharpIdeal n j).toProtocol) pD
      ε := by
  rintro ⟨S, _, hadv⟩
  have hle := hadv C (hetSharpEnv i₀) 1 (hetSharpEnv_polyBounded i₀) κ []
  rw [advantage_composeHetFamily_hetSharpSelect_eq hm w D hD hw C hi₀ S κ []] at hle
  exact not_le_of_gt hε hle

end Cslib.Crypto.Protocols.UC
