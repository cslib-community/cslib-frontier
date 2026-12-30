/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Push-semantics (`UC.TypedPush`) realization of Diffie–Hellman key exchange

Lifts single-session sampled-setup Diffie–Hellman key exchange (`dhReal` vs. `fkeGroup`) into
`TypedPush.ucTypedPushSystem`. Original formalization for fixed two-party static
corruption and embedded pull wrappers (`ucAdvComp`, `ucEnvComp`), not arbitrary native push
components; no equivalence with Canetti's ITM UC model [Canetti2020] is claimed.

* **Scheduler fuel (no `orderBits`):** Private coins run inside one activation, so `dhSim F` makes
  at most `3` external queries per activation (`1` status read plus `≤ 2` backdoor flushes) even on
  unbounded-order `schnorrDecodableGroups`, giving ideal fuel `ucPullBridgeFuel bZ (3 * tA)`.
* **Sampling budgets:** `dhReal_isBounded` bounds `F.order d` only on `(gen κ).eval.support`; the
  ideal-side budget inherits `dhSim_isBounded`'s uniform `orderBits` bound across all `d : F.Desc`.
* **Asymptotic DDH scope:** Under `PrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` and uniform
  strict-PPT auxiliary samplers (not non-uniform advice), `dh_typedPush_dummy_close_of_ddh` handles
  `dummyAdversary`, `dh_typedPush_execCut_dummy_close_of_ddh` derives polytime `bZ` and
  `dhExecCutTarget` from `dhExecCutSource`, and `dh_typedPush_close_of_ddh` inherits `dhSource`'s
  `DhAdversaryAdmissible` and `AdversaryCap` restrictions.
* **Fuel sharpness:** `repeatAdvEnv` shows `ucPullBridgeFuel k 1 = 4 * k + 1` is exact;
  `dhCorruptReleaseEnv` (`C = {0}`) gives advantage `1` for
  `ucPullBridgeFuel (m + 1) 1 ≤ fuel ≤ 4 + 8 * m` (refuting `tS = 2` at `m = 2`, `fuel = 19`).

## Main definitions and results

* `repeatAdvEnv`, `dhCorruptReleaseEnv`, `isExtQueryBounded_dhSim`.
* `dhReal_isBounded`, `isQueryBounded_run_dhReal_typedPush`,
  `isQueryBounded_run_fkeGroup_dhSim_typedPush`.
* `dh_typedPush_none_eq_zero`, `closeTo_run_dh_typedPush`, `eval_run_dh_typedPush_eq_of_nonempty`.
* `dh_typedPush_close_of_ddh`, `dh_typedPush_dummy_close_of_ddh`,
  `dh_typedPush_execCut_dummy_close_of_ddh`.
* `isQueryBounded_repeatAdvEnv`, `eval_run_dummy_repeatAdvEnv_timeout`,
  `eval_run_dummy_repeatAdvEnv_decide`, `eval_run_fkeGroup_dhSim_corruptRelease_timeout`,
  `advantage_dh_typedPush_corruptRelease_eq_one`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023], §10.5.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §§3.1.2, 4 (context only).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 11.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open TypedPush (ucTypedPushSystem ucPullBridgeFuel)
open scoped ENNReal NNReal

/-! ### 1. External-query bounds (private coin draws uncharged) -/

section ExternalQueries

private theorem extBounded_of_total {ι α : Type} {spec : ι → Type} {p : ProbOracleComp spec α}
    {t : ℕ} (h : OracleComp.IsQueryBounded p t) : ProbOracleComp.IsQueryBounded p t :=
  h.of_le fun q => by cases q <;> simp

/-- Every activation of `dhSim F κ C` makes at most `3` external queries (`1` status query and `≤ 2`
backdoor flushes), with no `orderBits` bound since `dhResolveExps` uses only private coins. -/
theorem isExtQueryBounded_dhSim (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2)) :
    (dhSim F κ C).IsExtQueryBounded 3 := fun q s => by
  rcases q with _ | (⟨⟩ | a)
  · exact OracleComp.IsCostBounded.pure _ 3
  · exact ((ProbOracleComp.IsQueryBounded.query _).bind fun r => by
      cases r <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · refine ((ProbOracleComp.IsQueryBounded.query _).bind fun r => ?_).mono
      (show 1 + (0 + 2) ≤ 3 by omega)
    cases r with
    | inl _ => exact OracleComp.IsCostBounded.pure _ _
    | inr st =>
      refine (ProbOracleComp.IsQueryBounded.sample (dhResolveExps F κ st.desc s.exps)).bind
        fun e => ?_
      refine ((extBounded_of_total (isQueryBounded_queryNetAll _)).mono ?_).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0
      simpa only [List.length_map] using dhFlushBackdoor_length_le F C st.desc e _

end ExternalQueries

/-! ### 2. Total-call bounds and reachable-run sampling budgets -/

section SamplingBudgets

variable (F : DecodablePrimeOrderGroupFamily) {gen : ℕ → ProbComp F.Desc} {κ qGen orderBits : ℕ}

/-- Total-call budget for `dhReal F gen κ C`: `qGen + 2 * (κ + orderBits)` calls at initialization
(bounding `F.order d` only on `(gen κ).eval.support`) and `0` calls per activation. -/
theorem dhReal_isBounded (hgen : (gen κ).IsQueryBounded qGen)
    (hord : ∀ d ∈ (gen κ).eval.support, (Encoding.encNat (F.order d)).length ≤ orderBits)
    (C : Finset (Fin 2)) :
    (dhReal F gen κ C).IsBounded (qGen + 2 * (κ + orderBits)) := by
  refine ⟨?_, fun q ⟨sD, sA⟩ => ?_⟩
  · change OracleComp.IsQueryBounded (pure ({ secParam := κ } : DuplexState) >>= fun sA =>
      (dhProtocol F gen κ C).init >>= fun sD => pure (sD, sA)) _
    rw [pure_bind]
    have hinit : (dhProtocol F gen κ C).init.IsQueryBounded (qGen + 2 * (κ + orderBits)) :=
      hgen.bind_on_support fun d hd => by
        have h0 := (F.sampleExp_isQueryBounded κ d).mono
          (Nat.add_le_add_left (hord d ((ProbComp.support_eval _).symm ▸ hd)) κ)
        exact (h0.bind fun _ => h0.bind fun _ => .pure _ 0).mono (by omega)
    exact (hinit.bind fun _ => .pure _ 0).mono (Nat.add_zero _).le
  · have hdup := isBounded_routeCorrupt C
      (⟨.pure _ 0, fun q' _ => by rcases q' with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩ :
        ((fauthDuplex fun _ _ => true).toProtocol κ C).IsBounded 0)
    refine ((OracleComp.isCostBounded_map_iff _ _ 0).mpr
      (OracleComp.IsCostBounded.run_interpret (cost := Sum.elim (fun _ => 1) (fun _ => 0))
        (fun q' s' => ?_) ?_ sA)).mono (Nat.zero_le _)
    · rcases q' with k | q'
      · change OracleComp.IsQueryBounded
          ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s') 1
        rw [StateT.run_lift, bind_pure_comp]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (Machine.isQueryBounded_sample (ProbComp.isQueryBounded_unifFin k))
      · exact hdup.2 q' s'
    · rcases q with ⟨i, x⟩ | (⟨⟩ | _)
      · dsimp only [hybridWrap, dhProtocol, StateT.run]
        by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
        · exact .pure _ 0
        · cases x with
          | params => exact .pure _ 0
          | key =>
            cases sD.started i <;>
              simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            · exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ =>
                (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => .pure _ 0
            · exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => .pure _ 0
      · exact .pure _ 0
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (Sum.inr _))

private theorem fkeGroup_isBounded (hgen : (gen κ).IsQueryBounded qGen) (C : Finset (Fin 2)) :
    ((fkeGroup F gen).toProtocol κ C).IsBounded (qGen + 1) := by
  refine ⟨hgen.bind fun d => ?_, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ _⟩
  by_cases hC : C = ∅ <;> simp only [hC, ↓reduceIte, uniformKey, bind_pure_comp, Functor.map_map]
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbComp.isQueryBounded_uniform (ZMod (F.order d)))
  · exact .pure _ 1

variable {AdvQ AdvR : Type}
  {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
  {C : Finset (Fin 2)} {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR}
  {tA tZ : ℕ} {z : List Bool}

/-- Reachable-run sampling budget for the embedded real-world DHKE push system at any `fuel : ℕ`
(including partial fuel below `ucPullBridgeFuel`). -/
theorem isQueryBounded_run_dhReal_typedPush (hgen : (gen κ).IsQueryBounded qGen)
    (hord : ∀ d ∈ (gen κ).eval.support, (Encoding.encNat (F.order d)).length ≤ orderBits)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (dhReal F gen) A C Z κ) z fuel).IsQueryBounded
      (tA + (qGen + 2 * (κ + orderBits)) + fuel * max tZ (max tA (qGen + 2 * (κ + orderBits)))) :=
  TypedPush.isQueryBounded_run_ucTypedPushSystem (dhReal_isBounded F hgen hord C) hA hZ fuel

/-- Reachable-run sampling budget for the embedded ideal-world `fkeGroup` push system with
`compSim (dhSim F) A` at any `fuel : ℕ`, under a uniform `orderBits` bound across `F.Desc`. -/
theorem isQueryBounded_run_fkeGroup_dhSim_typedPush (hgen : (gen κ).IsQueryBounded qGen)
    (hord : ∀ d : F.Desc, (Encoding.encNat (F.order d)).length ≤ orderBits)
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let tS := ucCompSimBound (2 * (κ + orderBits) + 3) tA
    (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ)
      z fuel).IsQueryBounded (tS + (qGen + 1) + fuel * max tZ (max tS (qGen + 1))) :=
  TypedPush.isQueryBounded_run_ucTypedPushSystem
    (fkeGroup_isBounded F hgen C) (hA.comp (dhSim_isBounded F hord κ C)) hZ fuel

end SamplingBudgets

/-! ### 3. Zero-timeout completion, concrete DDH/TV bounds, and corrupted exact simulation -/

section ConcreteSecurity

variable (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
  (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
  (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
  (κ : ℕ) (aux : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}

/-- Zero-timeout completion for real (`dhReal`, `A`) and ideal (`fkeGroup`, `compSim (dhSim F) A`)
embedded push runs at fuels `≥ ucPullBridgeFuel bZ tA` and `≥ ucPullBridgeFuel bZ (3 * tA)`. -/
theorem dh_typedPush_none_eq_zero (C : Finset (Fin 2))
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (3 * tA) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (dhReal F gen) A C Z κ) aux fuel₁).eval none = 0 ∧
      (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ)
        aux fuel₂).eval none = 0 :=
  ⟨TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ aux hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ (compSim (dhSim F) A) C Z κ aux hZ
      ((hA.comp (isExtQueryBounded_dhSim F κ C)).mono (Nat.mul_comm _ _).le) hfuel₂⟩

/-- **Concrete all-honest total-variation (`CloseTo`) DDH bound in `ucTypedPushSystem`.** At
`C = ∅` and sufficient fuels, the `Option Bool` output laws are within
`Adv^DDH(dhDistinguisher F A Z aux) + 4 / 2 ^ κ` (no `orderBits`; embedded pull wrappers only). -/
theorem closeTo_run_dh_typedPush
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ) (hA : (A κ ∅).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (3 * tA) ≤ fuel₂) :
    let D := dhDistinguisher F A Z aux
    CloseTo (TypedPush.run (ucTypedPushSystem (dhReal F gen) A ∅ Z κ) aux fuel₁).eval
      (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) ∅ Z κ)
        aux fuel₂).eval
      (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval) D κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval) D κ) +
        4 / 2 ^ κ : ℝ≥0) := by
  rw [TypedPush.eval_run_ucTypedPushSystem (dhReal F gen) A ∅ Z κ aux hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) ∅ Z κ
      aux hZ ((hA.comp (isExtQueryBounded_dhSim F κ ∅)).mono (Nat.mul_comm _ _).le) hfuel₂]
  exact (Game.closeTo_iff_advantage_le.mpr (advantage_dh_le F gen A Z κ aux)).map some

/-- **Exact push-semantics simulation under static corruption.** For every nonempty `C` and
sufficient fuels, the real and ideal `TypedPush.run` output laws coincide (no DDH/`orderBits`). -/
theorem eval_run_dh_typedPush_eq_of_nonempty {C : Finset (Fin 2)} (hC : C.Nonempty)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ aux) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (3 * tA) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (dhReal F gen) A C Z κ) aux fuel₁).eval =
      (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ)
        aux fuel₂).eval := by
  rw [TypedPush.eval_run_ucTypedPushSystem (dhReal F gen) A C Z κ aux hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ
      aux hZ ((hA.comp (isExtQueryBounded_dhSim F κ C)).mono (Nat.mul_comm _ _).le) hfuel₂,
    eval_exec_dh_eq_of_nonempty F gen A hC Z κ aux]

end ConcreteSecurity

/-! ### 4. Asymptotic push-semantics `Computational.Close` from DDH -/

section Asymptotic

variable (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
  (gen : ℕ → ProbComp F.Desc)

/-- **Asymptotic embedded `TypedPush` DHKE realization over `dhSource`-admissible adversaries.**
Under `PrimeOrderGroupFamily.DDH (fun n => (gen n).eval)`, `compSim (dhSim F) A` is strict PPT and
gives `Computational.Close` in `ucTypedPushSystem` for every `dhSource`-admitted `(C, Z)` and fuel
meeting `ucPullBridgeFuel (bZ κ z) (3 * tA κ)`. Inherits `DhAdversaryAdmissible` and `AdversaryCap`;
embedded pull wrappers and uniform strict-PPT samplers only, not ITM UC [Canetti2020]. -/
theorem dh_typedPush_close_of_ddh {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval))
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (hA : (dhSource F descDecoder control).Eligible control A) :
    (compSim (dhSim F) A).IsPPT (dhIdealNetPort F descDecoder) control ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR),
        (dhSource F descDecoder control).Tests (keGroupPartyPort F descDecoder) control A C Z →
        ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (3 * tA κ) ≤ fuel κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem (dhReal F gen) A C Z κ) z (fuel κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ)
              z (fuel κ z)) := by
  have hw := dhWitness_of_ddh F descDecoder gen control hddh A hA
  refine ⟨hw.eligible.1, fun C Z hZ _ _ _ hZb hAb hfuel => ?_⟩
  exact TypedPush.typedPush_of_close (hw.close C Z hZ) hZb hAb
    (fun κ => ((hAb κ).comp (isExtQueryBounded_dhSim F κ C)).mono (Nat.mul_comm _ _).le)
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
    hfuel

/-- **Asymptotic embedded `TypedPush` DHKE realization against `dummyAdversary`.** Under DDH,
`dhSim F` is strict PPT and gives `Computational.Close` against `dummyAdversary` in
`ucTypedPushSystem` for every `C`, strict-PPT `Z` with explicit external-query bound `bZ`, and fuel
meeting `ucPullBridgeFuel (bZ κ z) 3` (no `DhAdversaryAdmissible`, `AdversaryCap`, or `orderBits`;
embedded pull wrappers only, not ITM UC [Canetti2020]). -/
theorem dh_typedPush_dummy_close_of_ddh
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    (dhSim F).IsPPT (dhIdealNetPort F descDecoder) (dhRealNetPort F descDecoder) ∧
      ∀ (C : Finset (Fin 2))
        (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)),
        Z.IsPPT (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder) →
        ∀ {bZ fuel : ℕ → List Bool → ℕ}, (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) 3 ≤ fuel κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (dhReal F gen) (dummyAdversary 2 DhRealQ (DhRealR F)) C Z κ)
              z (fuel κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) C Z κ) z (fuel κ z)) := by
  have hw := dhDummyWitness_of_ddh F descDecoder gen hddh
  refine ⟨hw.eligible.1, fun C Z hZ _ _ hZb hfuel => ?_⟩
  exact TypedPush.typedPush_of_close (hw.close C Z (dhSource_tests_dummy F descDecoder C hZ)) hZb
    (fun _ => Machine.isExtQueryBounded_id _) (fun κ => isExtQueryBounded_dhSim F κ C)
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1).trans (hfuel κ z))
    hfuel

/-- **Execution-capped embedded `TypedPush` DHKE realization against `dummyAdversary`.** Under
`hgen` and DDH, every `dhExecCutSource` tester `(C, Z)` satisfies `dhExecCutTarget` and admits a
polynomial-time computable `bZ` (from `HasPolyRequestCost`) such that any fuel meeting
`ucPullBridgeFuel (bZ (κ, z)) 3` yields `Computational.Close` (embedded pull wrappers only). -/
theorem dh_typedPush_execCut_dummy_close_of_ddh (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) (C : Finset (Fin 2))
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))
    (hZ : (dhExecCutSource F descDecoder (dhRealNetPort F descDecoder)).Tests
      (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dummyAdversary 2 DhRealQ (DhRealR F)) C Z) :
    (dhExecCutTarget F descDecoder gen (dhRealNetPort F descDecoder)).Tests
        (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder) (dhSim F) C Z ∧
      ∃ bZ : ℕ × List Bool → ℕ, ComputableInPolyTime bZ (encProd encUnary encBits) encUnary ∧
        ∀ fuel : ℕ → List Bool → ℕ, (∀ κ z, ucPullBridgeFuel (bZ (κ, z)) 3 ≤ fuel κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (dhReal F gen) (dummyAdversary 2 DhRealQ (DhRealR F)) C Z κ)
              z (fuel κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) C Z κ) z (fuel κ z)) := by
  have hw := dh_execCut_dummy_witness_of_ddh F descDecoder gen hgen hddh
  obtain ⟨B, hB, hcost⟩ := hZ.2
  exact ⟨hw.carry C Z hZ, B, hB, fun _ hfuel =>
    (dh_typedPush_dummy_close_of_ddh F descDecoder gen hddh).2 C Z hZ.1
      (fun κ z => (hcost κ z).of_le fun q => by cases q <;> simp [WordInterface.requestCost]) hfuel⟩

end Asymptotic

/-! ### 5. Fuel-sharpness separations -/

section Sharpness

open TypedPush (UCEnvCont UCAdvState ucEnvSig ucNodeSig ucAdvSig ucEnvComp ucAdvComp)

section StepHelpers

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
  {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR} {κ f : ℕ}

private abbrev mkUcState (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (sP : (π κ C).State) : TypedPush.SystemState (ucTypedPushSystem π A C Z κ) :=
  ⟨sE, fun i => TypedPush.PushRole.casesOn i sA sP⟩

private theorem mkUcState_updAdv (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA sA' : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    (mkUcState (Z := Z) sE sA sP).updateNode .adv sA' = mkUcState sE sA' sP :=
  congrArg (TypedPush.SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private theorem mkUcState_updProto (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP sP' : (π κ C).State) :
    (mkUcState (Z := Z) sE sA sP).updateNode .proto sP' = mkUcState sE sA sP' :=
  congrArg (TypedPush.SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private abbrev Sched (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : Type :=
  TypedPush.SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR)

private abbrev Ready (ts : Sched n In Out NetQ NetR AdvQ AdvR) : Prop :=
  ts.output = none ∧ ts.halted = ∅

private abbrev RunNone (S : TypedPush.TypedSystem (ucEnvSig n In Out AdvQ AdvR)
    (ucNodeSig n In Out NetQ NetR AdvQ AdvR)) (f : ℕ)
    (ts : Sched n In Out NetQ NetR AdvQ AdvR) (st : TypedPush.SystemState S) : Prop :=
  ((TypedPush.runFrom S f ts st).eval).map (fun x => x.1.output) = PMF.pure none

variable {ts : TypedPush.SchedulerState (ucEnvSig n In Out AdvQ AdvR)
    (ucNodeSig n In Out NetQ NetR AdvQ AdvR)}
  {sE : Option (UCEnvCont n In Out AdvQ AdvR)}
  {sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State} {sP : (π κ C).State}

private theorem runNone_env_adv {d : TypedPush.EnvDelivery (ucEnvSig n In Out AdvQ AdvR)}
    {q : AdvQ} {cont : AdvR → ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool}
    (hr : Ready ts) (ht : ts.token = .env d)
    (henv : (ucEnvComp Z κ).handle d sE = pure (.emit .advQuery q, some ⟨.inr q, cont⟩))
    (hnext : ∀ ts', Ready ts' → ts'.token = .node .adv ⟨.advQuery, q⟩ →
      RunNone (ucTypedPushSystem π A C Z κ) f ts' (mkUcState (some ⟨.inr q, cont⟩) sA sP)) :
    RunNone (ucTypedPushSystem π A C Z κ) (f + 1) ts (mkUcState sE sA sP) := by
  dsimp only [RunNone]
  rw [TypedPush.runFrom_succ_env_of_pure _ f (st := mkUcState sE sA sP) hr.1 ht henv]
  exact hnext _ hr rfl

private theorem runNone_proto_net {rq : RoutedNetQ n In NetQ}
    (hr : Ready ts) (ht : ts.token = .node .proto ⟨.netQuery, rq⟩)
    (hnext : ∀ y ∈ (Machine.closeProgram
        (((corruptRouter C (π κ C)).handle (.inr rq)).run sP)).eval.support,
      ∀ ts', Ready ts' → ts'.token = .node .adv ⟨.netReply, y.1⟩ →
        RunNone (ucTypedPushSystem π A C Z κ) f ts' (mkUcState sE sA y.2)) :
    RunNone (ucTypedPushSystem π A C Z κ) (f + 1) ts (mkUcState sE sA sP) := by
  dsimp only [RunNone]
  rw [TypedPush.runFrom_succ_node _ f hr.1 ht (by simp [hr.2])]
  have hmap : ∀ {α β γ : Type} (p : ProbComp α) (g : α → β) (k : β → ProbComp γ)
      (u : γ → Option Bool), (∀ y ∈ p.eval.support, (k (g y)).eval.map u = PMF.pure none) →
      ((p >>= fun y => pure (g y)) >>= k).eval.map u = PMF.pure none := fun _ _ _ _ h => by
    rw [bind_assoc, ProbComp.eval_bind, PMF.map_bind]
    exact PMF.bind_eq_pure_of_forall_mem_support fun y hy => by simpa only [pure_bind] using h y hy
  refine hmap (Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inr rq)).run sP))
    (fun y => (TypedPush.PushOutcome.emit
      (sig := ucNodeSig n In Out NetQ NetR AdvQ AdvR .proto) .netReply y.1, y.2))
    _ _ fun y hy => ?_
  rw [mkUcState_updProto (Z := Z) sE sA sP y.2]
  exact hnext y hy _ hr rfl

private theorem runNone_adv_net {inp : TypedPush.PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR)}
    {rq : RoutedNetQ n In NetQ} {cont : RoutedNetR Out NetR →
      ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) (AdvR × (A κ C).State)}
    (hr : Ready ts) (ht : ts.token = .node .adv inp)
    (hadv : (ucAdvComp A κ C).handle inp sA = pure (.emit .netQuery rq, .waiting cont))
    (hnext : ∀ y ∈ (Machine.closeProgram
        (((corruptRouter C (π κ C)).handle (.inr rq)).run sP)).eval.support,
      ∀ ts', Ready ts' → ts'.token = .node .adv ⟨.netReply, y.1⟩ →
        RunNone (ucTypedPushSystem π A C Z κ) f ts' (mkUcState sE (.waiting cont) y.2)) :
    RunNone (ucTypedPushSystem π A C Z κ) (f + 2) ts (mkUcState sE sA sP) := by
  dsimp only [RunNone]
  rw [show f + 2 = (f + 1) + 1 from rfl, TypedPush.runFrom_succ_node_of_pure _ (f + 1)
    (st := mkUcState sE sA sP) hr.1 ht (by simp [hr.2]) hadv, mkUcState_updAdv]
  exact runNone_proto_net hr rfl hnext

private theorem runNone_adv_done {inp : TypedPush.PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR)}
    {sA' : (A κ C).State} {r : AdvR} (hr : Ready ts) (ht : ts.token = .node .adv inp)
    (hadv : (ucAdvComp A κ C).handle inp sA = pure (.emit .advReply r, .idle sA'))
    (hnext : ∀ ts', Ready ts' → ts'.token = .env (.deliver ⟨.advReply, r⟩) →
      RunNone (ucTypedPushSystem π A C Z κ) f ts' (mkUcState sE (.idle sA') sP)) :
    RunNone (ucTypedPushSystem π A C Z κ) (f + 1) ts (mkUcState sE sA sP) := by
  dsimp only [RunNone]
  rw [TypedPush.runFrom_succ_node_of_pure _ f (st := mkUcState sE sA sP) hr.1 ht (by simp [hr.2])
    hadv, mkUcState_updAdv]
  exact hnext _ hr rfl

end StepHelpers

private theorem eval_run_eq_pure_none_of_le {Node : Type} [DecidableEq Node] [FinEnum Node]
    {envSig : TypedPush.PortSig} {nodeSig : Node → TypedPush.PortSig}
    (S : TypedPush.TypedSystem envSig nodeSig) (z : List Bool) {fuel fuel₀ : ℕ}
    (hle : fuel ≤ fuel₀) (h0 : (TypedPush.run S z fuel₀).eval = PMF.pure none) :
    (TypedPush.run S z fuel).eval = PMF.pure none := by
  have h1 : (TypedPush.run S z fuel).eval none = 1 := le_antisymm (PMF.coe_le_one _ _)
    ((by simp [h0] : (1 : ℝ≥0∞) = _).le.trans (TypedPush.eval_run_none_antitone S z hle))
  have hsupp := (PMF.apply_eq_one_iff _ none).mp h1
  refine PMF.ext fun | none => by simpa using h1 | some b => ?_
  simp [(PMF.apply_eq_zero_iff (TypedPush.run S z fuel).eval (some b)).mpr (by simp [hsupp])]

private theorem advance_sample_bind {ι α β : Type} {spec : ι → Type}
    (p : ProbComp α) (cont : α → ProbOracleComp spec β) :
    advance (ProbOracleComp.sample p >>= cont) = (p >>= fun a => advance (cont a)) := by
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind k f ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind, bind_assoc]
    change advance (ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
        ProbOracleComp.sample (f a) >>= cont) =
      ProbComp.unifFin k >>= fun a => f a >>= fun b => advance (cont b)
    rw [ProbOracleComp.sample_unifFin]
    exact bind_congr fun a => ih a

/-- Environment that issues `k` sequential adversary queries `q` (ignoring replies) and then outputs
`true`. Used to witness exactness of `ucPullBridgeFuel k 1 = 4 * k + 1` against `dummyAdversary`. -/
@[expose] def repeatAdvEnv {n : ℕ} {In Out AdvQ AdvR : Type} (q : AdvQ) :
    ℕ → Environment n In Out AdvQ AdvR
  | 0 => fun _ _ => pure true
  | k + 1 => fun κ z => queryAdv q >>= fun _ => repeatAdvEnv q k κ z

/-- `repeatAdvEnv q k` makes at most `k` total calls (hence at most `k` external queries). -/
theorem isQueryBounded_repeatAdvEnv {n : ℕ} {In Out AdvQ AdvR : Type} (q : AdvQ) (k κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (repeatAdvEnv (n := n) (In := In) (Out := Out) (AdvR := AdvR)
      q k κ z) k := by
  induction k with
  | zero => exact .pure true 0
  | succ k ih =>
    exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => ih).mono
      (Nat.add_comm 1 k).le

private theorem closeEval_runFrom_repeatAdvEnv {n : ℕ} {In Out AdvQ AdvR : Type}
    (M : Machine OracleSpec.empty (execSpec n In Out AdvQ AdvR))
    (q : AdvQ) (k κ : ℕ) (z : List Bool) (s : M.State) :
    (Machine.closeEval (M.runFrom (repeatAdvEnv q k κ z) s)).map Prod.fst = PMF.pure true := by
  induction k generalizing s with
  | zero =>
    dsimp only [repeatAdvEnv]
    uc_norm
  | succ k ih =>
    dsimp only [repeatAdvEnv, queryAdv]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
    exact PMF.bind_eq_pure_of_forall_mem_support fun y _ => ih y.2

private theorem runNone_dummy_repeat {n : ℕ} {In Out NetQ NetR : Type}
    (π : Protocol n In Out NetQ NetR) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
    (q : RoutedNetQ n In NetQ) (κ : ℕ) (z : List Bool) :
    ∀ (k : ℕ) (ts : Sched n In Out NetQ NetR (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (d : TypedPush.EnvDelivery (ucEnvSig n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)))
      (sE : Option (UCEnvCont n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)))
      (sP : (π κ C).State), Ready ts → ts.token = .env d →
      (ucEnvComp Z κ).handle d sE = TypedPush.ucEnvAction <$> advance (repeatAdvEnv q k κ z) →
      RunNone (ucTypedPushSystem π (dummyAdversary n _ _) C Z κ) (4 * k) ts
        (mkUcState sE (.idle PUnit.unit) sP)
  | 0, _, _, _, _, hr, _, _ => by simp [RunNone, TypedPush.runFrom_zero, hr.1]
  | k + 1, _, _, _, _, hr, ht, henv => by
    rw [show 4 * (k + 1) = ((4 * k + 1) + 2) + 1 by omega]
    exact runNone_env_adv hr ht henv fun _ hr1 ht1 =>
      runNone_adv_net hr1 ht1 rfl fun y _ _ hr2 ht2 =>
        runNone_adv_done hr2 ht2 rfl fun _ hr3 ht3 =>
          runNone_dummy_repeat π C Z q κ z k _ (.deliver ⟨.advReply, y.1⟩) _ y.2 hr3 ht3 rfl

/-- **Exact lower-side fuel sharpness for `ucPullBridgeFuel k 1`:** for all `π`, `C`, `q`, and `k`,
running `repeatAdvEnv q k` against `dummyAdversary` times out with probability `1` whenever
`fuel ≤ 4 * k` (`= ucPullBridgeFuel k 1 - 1`). -/
theorem eval_run_dummy_repeatAdvEnv_timeout {n : ℕ} {In Out NetQ NetR : Type}
    (π : Protocol n In Out NetQ NetR) (C : Finset (Fin n))
    (q : RoutedNetQ n In NetQ) (k κ : ℕ) (z : List Bool) {fuel : ℕ} (hfuel : fuel ≤ 4 * k) :
    (TypedPush.run (ucTypedPushSystem π (dummyAdversary n _ _) C (repeatAdvEnv q k) κ)
      z fuel).eval = PMF.pure none := by
  refine eval_run_eq_pure_none_of_le _ z hfuel ?_
  rw [TypedPush.eval_run, TypedPush.eval_init_ucTypedPushSystem, PMF.bind_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨⟩ _ => ?_
  rw [PMF.bind_map]
  exact PMF.bind_eq_pure_of_forall_mem_support fun sP _ =>
    runNone_dummy_repeat π C (repeatAdvEnv q k) q κ z k _ (.start z) none sP ⟨rfl, rfl⟩ rfl rfl

/-- **Exact upper-side completion for `repeatAdvEnv`:** for every protocol `π`, corruption set `C`,
routed query `q`, and `k : ℕ`, running `repeatAdvEnv q k` against `dummyAdversary` decides
`some true` with probability `1` once `ucPullBridgeFuel k 1 ≤ fuel` (`4 * k + 1 ≤ fuel`). -/
theorem eval_run_dummy_repeatAdvEnv_decide {n : ℕ} {In Out NetQ NetR : Type}
    (π : Protocol n In Out NetQ NetR) (C : Finset (Fin n))
    (q : RoutedNetQ n In NetQ) (k κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel k 1 ≤ fuel) :
    (TypedPush.run (ucTypedPushSystem π (dummyAdversary n _ _) C (repeatAdvEnv q k) κ)
      z fuel).eval = PMF.pure (some true) := by
  rw [TypedPush.eval_run_ucTypedPushSystem π (dummyAdversary n _ _) C (repeatAdvEnv q k) κ z
    (extBounded_of_total (isQueryBounded_repeatAdvEnv q k κ z))
    (Machine.isExtQueryBounded_id _) hfuel, exec,
    Machine.eval_run_eq_bind_closeEval,
    PMF.bind_eq_pure_of_forall_mem_support (fun s _ => closeEval_runFrom_repeatAdvEnv _ q k κ z s),
    PMF.pure_map]

/-- `(m + 1)`-query corrupted-sender environment: sends `w` on slot `0` of `fauthDuplex`, releases
slot `0` `m` times, and outputs `true`. At `C = {0}` with valid `w`, each release forces all `3`
external queries of `dhSim` (`8` scheduler steps per release after the `4`-step initial send). -/
@[expose] def dhCorruptReleaseEnv (F : DecodablePrimeOrderGroupFamily) (w : List Bool) (m : ℕ) :
    Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) := fun κ z =>
  queryAdv (.inr (.inr (.inl (0, .send w)))) >>= fun _ =>
    repeatAdvEnv (.inr (.inr (.inr (.release 0)))) m κ z

private theorem fkeGroup_backdoor_support (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (b : KeBackdoor) (sP : KeGroupState F)
    {y : KeGroupNetR F × KeGroupState F}
    (hy : y ∈ (Machine.closeProgram (((corruptRouter {0} ((fkeGroup F gen).toProtocol κ {0})).handle
      (.inr (.inr b))).run sP)).eval.support) :
    y = (.inr (KeGroupState.backdoor F b sP).1, (KeGroupState.backdoor F b sP).2) := by
  rw [corruptRouter_handle_inr_inr] at hy
  exact (PMF.mem_support_pure_iff _ _).mp hy

private abbrev DhSched (F : DecodablePrimeOrderGroupFamily) : Type :=
  Sched 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F) DhRealQ (DhRealR F)

private theorem runNone_dhSim_duplex {F : DecodablePrimeOrderGroupFamily}
    {gen : ℕ → ProbComp F.Desc} {κ f : ℕ} {ts : DhSched F}
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)}
    {d : TypedPush.EnvDelivery (ucEnvSig 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))}
    {sE : Option (UCEnvCont 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))}
    {ox : Option DhExps} {auth auth' : DuplexState} {sP : KeGroupState F}
    {rep : RoutedNetR (List Bool) (Option (List Bool))} {a : RoutedNetQ 2 AuthInput DuplexBackdoor}
    {cont : DhRealR F →
      ProbOracleComp (execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)) Bool}
    {qs : DhExps → List KeBackdoor} (hr : Ready ts) (ht : ts.token = .env d)
    (henv : (ucEnvComp Z κ).handle d sE =
      pure (.emit .advQuery (.inr (.inr a)), some ⟨.inr (.inr (.inr a)), cont⟩))
    (hreq1 : sP.ke.req1 = false)
    (hstep : DuplexState.routed (fun _ _ => true) {0} a { auth with secParam := κ } = (rep, auth'))
    (hflush : ∀ e, dhFlushBackdoor F {0} sP.desc e auth' = qs e)
    (hnext : ∀ (e : DhExps) (ts' : DhSched F) x, Ready ts' →
      x ∈ (TypedPush.ucAdvAction (AdvQ := DhRealQ) <$> advance
        (dhCallBackdoors F (qs e) >>= fun _ =>
          pure ((Sum.inr (Sum.inr rep) : DhRealR F),
            ({ exps := some e, auth := auth' } : DhSimState)))).eval.support →
      RunNone (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ) f
        (ts'.stepNode (TypedPush.ucWiring _ _ _ _ _ _ _) .adv x.1)
        (mkUcState (some ⟨.inr (.inr (.inr a)), cont⟩) x.2 sP)) :
    RunNone (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ) (f + 4) ts
      (mkUcState sE (.idle { exps := ox, auth := auth }) sP) := by
  rw [show f + 4 = ((f + 1) + 2) + 1 by omega]
  refine runNone_env_adv hr ht henv fun _ hr1 ht1 =>
    runNone_adv_net hr1 ht1 rfl fun y hy ts2 hr2 ht2 => ?_
  obtain rfl := fkeGroup_backdoor_support F gen κ .status sP hy
  dsimp only [RunNone]
  rw [TypedPush.runFrom_succ_node _ f hr2.1 ht2 (by simp [hr2.2]), ProbComp.eval_bind, PMF.map_bind]
  let k : DhExps → ProbOracleComp (netSpec KeGroupNetQ (KeGroupNetR F))
      (DhRealR F × DhSimState) := fun e =>
    let r := DuplexState.routed (fun _ _ => true) {0} a
      (dhSyncAuth F {0} ⟨sP.desc, sP.ke.req0, sP.ke.req1⟩ e { auth with secParam := κ })
    dhCallBackdoors F (dhFlushBackdoor F {0} sP.desc e r.2) >>= fun _ =>
      pure (.inr (.inr r.1), { exps := some e, auth := r.2 })
  have heq : (TypedPush.ucAdvAction (AdvQ := DhRealQ) <$>
      advance (ProbOracleComp.sample (dhResolveExps F κ sP.desc ox) >>= k)).eval =
      (dhResolveExps F κ sP.desc ox).eval.bind fun e =>
        (TypedPush.ucAdvAction (AdvQ := DhRealQ) <$> advance (dhCallBackdoors F (qs e) >>= fun _ =>
          pure ((Sum.inr (Sum.inr rep) : DhRealR F),
            ({ exps := some e, auth := auth' } : DhSimState)))).eval := by
    rw [advance_sample_bind, map_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun e => ?_)
    have hsync : dhSyncAuth F {0} ⟨sP.desc, sP.ke.req0, sP.ke.req1⟩ e
        { auth with secParam := κ } = { auth with secParam := κ } := by simp [dhSyncAuth, hreq1]
    simp only [k, hsync, hstep, hflush e]
  refine PMF.bind_eq_pure_of_forall_mem_support fun x hx => ?_
  obtain ⟨e, -, hx'⟩ := (PMF.mem_support_bind_iff _ _ x).mp
    (Eq.mp (congrArg (fun m => x ∈ m.support) heq) hx)
  exact (congrArg (fun st =>
      ((TypedPush.runFrom (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ) f
        (ts2.stepNode (TypedPush.ucWiring _ _ _ _ _ _ _) .adv x.1) st).eval).map
          (fun r => r.1.output))
    (mkUcState_updAdv _ _ x.2 sP)).trans (hnext e ts2 x hr2 hx')

private theorem runNone_dhSim_release_loop (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))
    (w : List Bool) (κ : ℕ) (z : List Bool) :
    ∀ (m : ℕ) (ts : DhSched F) (prevQ : DhRealQ) (prevR : DhRealR F) (e : DhExps) (rel0 : Bool)
      (sP : KeGroupState F), Ready ts → ts.token = .env (.deliver ⟨.advReply, prevR⟩) →
      F.isElem (sP.desc, w) = true → sP.ke.req1 = false →
      RunNone (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0} Z κ) (8 * m) ts
        (mkUcState (some ⟨.inr prevQ, fun _ =>
            repeatAdvEnv (.inr (.inr (.inr (.release 0)))) m κ z⟩)
          (.idle { exps := some e,
                   auth := { secParam := κ, slot0 := { msg := some w, released := rel0 } } }) sP)
  | 0, _, _, _, _, _, _, hr, _, _, _ => by simp [RunNone, TypedPush.runFrom_zero, hr.1]
  | m + 1, _, _, _, _, _, sP, hr, ht, hw, hreq1 => by
    rw [show 8 * (m + 1) = (((8 * m + 1) + 2) + 1) + 4 by omega]
    refine runNone_dhSim_duplex (rep := .inr none)
      (auth' := { secParam := κ, slot0 := { msg := some w, released := true } })
      (qs := fun e' => [.setKey (F.smul (sP.desc, e'.exp1, w)), .deliver 1])
      hr ht rfl hreq1 rfl
      (fun e' => by simp [dhFlushBackdoor, deriveKey, hw]) fun e' _ x hr1 hx => ?_
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
    refine runNone_proto_net hr1 rfl fun y1 hy1 _ hr2 ht2 => ?_
    obtain rfl := fkeGroup_backdoor_support F gen κ _ sP hy1
    refine runNone_adv_net hr2 ht2 rfl fun y2 hy2 _ hr3 ht3 => ?_
    obtain rfl := fkeGroup_backdoor_support F gen κ _ _ hy2
    exact runNone_adv_done hr3 ht3 rfl fun _ hr4 ht4 =>
      runNone_dhSim_release_loop F gen Z w κ z m _ _ _ e' true _ hr4 ht4 hw (by simp [hreq1])

/-- **Ideal-world timeout on `dhCorruptReleaseEnv`:** at `C = {0}`, whenever `w` is a valid encoded
group element for every supported `d ∈ (gen κ).eval.support`, `fkeGroup F gen` with `dhSim F` times
out with probability `1` for every `fuel ≤ 4 + 8 * m`. -/
theorem eval_run_fkeGroup_dhSim_corruptRelease_timeout (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (w : List Bool) (m κ : ℕ) (z : List Bool)
    (hw : ∀ d ∈ (gen κ).eval.support, F.isElem (d, w) = true)
    {fuel : ℕ} (hfuel : fuel ≤ 4 + 8 * m) :
    (TypedPush.run (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0}
      (dhCorruptReleaseEnv F w m) κ) z fuel).eval = PMF.pure none := by
  refine eval_run_eq_pure_none_of_le _ z hfuel ?_
  rw [TypedPush.eval_run, TypedPush.eval_init_ucTypedPushSystem, PMF.bind_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sA hsA => ?_
  obtain rfl : sA = { auth := { secParam := κ } } := (PMF.mem_support_pure_iff _ _).mp hsA
  rw [PMF.bind_map]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sP hsP => ?_
  have hinit : ((fkeGroup F gen).init κ {0}).eval = (gen κ).eval.bind fun d =>
      PMF.pure { desc := d, ke := { secParam := κ, external := true, key := none } } := by
    simp only [fkeGroup, (Finset.singleton_nonempty (0 : Fin 2)).ne_empty, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure]
  have hsP' : (sP : KeGroupState F) ∈ ((gen κ).eval.bind fun d =>
      PMF.pure { desc := d, ke := { secParam := κ, external := true, key := none } }).support :=
    Eq.mp (congrArg (fun p : PMF (KeGroupState F) => (sP : KeGroupState F) ∈ p.support) hinit) hsP
  supp_cases hsP' with ⟨d, hd, hsd⟩
  obtain rfl : sP = ({ desc := d, ke := { secParam := κ, external := true, key := none } } :
      KeGroupState F) := (PMF.mem_support_pure_iff _ _).mp hsd
  dsimp only [Function.comp_apply]
  rw [show 4 + 8 * m = 8 * m + 4 by omega]
  refine runNone_dhSim_duplex (rep := .inl none)
    (auth' := { secParam := κ, slot0 := { msg := some w, released := false } })
    (qs := fun _ => []) ⟨rfl, rfl⟩ rfl rfl rfl
    (by simp [DuplexState.routed, routedPure, DuplexState.input, AuthSlot.submit])
    (fun _ => by simp [dhFlushBackdoor]) fun e _ x hr1 hx => ?_
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
  exact runNone_dhSim_release_loop F gen (dhCorruptReleaseEnv F w m) w κ z m _ _ _ e false _
    hr1 rfl (hw d hd) rfl

/-- **Equal-fuel timeout separation for DHKE (`C = {0}`):** despite pull-model advantage `0`, for
every `m` and `ucPullBridgeFuel (m + 1) 1 ≤ fuel ≤ 4 + 8 * m` (nonempty for `m ≥ 1`),
`dhCorruptReleaseEnv` separates `dhReal` (`dummyAdversary`) from `fkeGroup` (`dhSim F`) with
advantage `1`. At `m = 2`, `fuel = 19 = ucPullBridgeFuel 3 2` shows `isExtQueryBounded_dhSim`'s
`3`-query bound cannot be tightened to `2`. -/
theorem advantage_dh_typedPush_corruptRelease_eq_one (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (w : List Bool) (m κ : ℕ) (z : List Bool)
    (hw : ∀ d ∈ (gen κ).eval.support, F.isElem (d, w) = true) {fuel : ℕ}
    (hlo : ucPullBridgeFuel (m + 1) 1 ≤ fuel) (hhi : fuel ≤ 4 + 8 * m) :
    Game.advantage (TypedPush.exec (ucTypedPushSystem (dhReal F gen)
        (dummyAdversary 2 DhRealQ (DhRealR F)) {0} (dhCorruptReleaseEnv F w m) κ) z fuel).eval
      (TypedPush.exec (ucTypedPushSystem (fkeGroup F gen).toProtocol
        (dhSim F) {0} (dhCorruptReleaseEnv F w m) κ) z fuel).eval = 1 := by
  have hZ : OracleComp.IsQueryBounded (dhCorruptReleaseEnv F w m κ z) (m + 1) :=
    ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      isQueryBounded_repeatAdvEnv _ m κ z).mono (by omega)
  have hreal : (TypedPush.exec (ucTypedPushSystem (dhReal F gen)
      (dummyAdversary 2 DhRealQ (DhRealR F)) {0} (dhCorruptReleaseEnv F w m) κ) z fuel).eval =
      PMF.pure true := by
    rw [TypedPush.eval_exec_ucTypedPushSystem _ (dummyAdversary 2 DhRealQ (DhRealR F)) {0} _ κ z
      (extBounded_of_total hZ) (Machine.isExtQueryBounded_id _) hlo,
      exec, Machine.eval_run_eq_bind_closeEval]
    refine PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
    dsimp only [dhCorruptReleaseEnv, queryAdv]
    rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
    exact PMF.bind_eq_pure_of_forall_mem_support fun y _ =>
      closeEval_runFrom_repeatAdvEnv _ _ m κ z y.2
  have hideal : (TypedPush.exec (ucTypedPushSystem (fkeGroup F gen).toProtocol
      (dhSim F) {0} (dhCorruptReleaseEnv F w m) κ) z fuel).eval = PMF.pure false := by
    rw [TypedPush.eval_exec,
      eval_run_fkeGroup_dhSim_corruptRelease_timeout F gen w m κ z hw hhi, PMF.pure_map]
    rfl
  rw [hreal, hideal, ← NNReal.coe_inj, Game.coe_advantage]
  simp [Game.succProbability]

end Sharpness

/-! ### 6. Closed non-vacuity and sharpness witnesses -/

section Witnesses

/-- Schnorr group of order `11` in `(ZMod 23)ˣ` (sanity witness; constant setup fails DDH). -/
private noncomputable def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

/-- Singleton `Unit`-indexed restriction of `schnorrDecodableGroups` to `d23` (witnesses uniform
`orderBits = 4` and `Decoder.unit`; DDH is false on this fixed group). -/
private noncomputable def d23Family : DecodablePrimeOrderGroupFamily :=
  let S := schnorrDecodableGroups
  have c {α} {e : α ↪ List Bool} : ComputableInPolyTime (fun _ => d23) e S.encDesc := .const d23
  { Desc := Unit, encDesc := encUnit, order := fun _ => 11, prime_order := fun _ => by decide
    Carrier := fun _ => S.Carrier d23, addCommGroup := fun _ => S.addCommGroup d23
    module := fun _ => S.module d23, generator := fun _ => S.generator d23
    card_carrier := fun _ => S.card_carrier d23, generator_ne_zero := fun _ => S.generator_ne_zero _
    encode := fun _ => S.encode d23, encode_injective := fun _ => S.encode_injective d23
    add := fun p => S.add (d23, p.2), add_encode := fun _ => S.add_encode d23
    smul := fun p => S.smul (d23, p.2), smul_encode := fun _ => S.smul_encode d23
    computableInPolyTime_order := .const 11, computableInPolyTime_generator := .const _
    computableInPolyTime_add := S.computableInPolyTime_add.comp (c.prod (by fun_prop))
    computableInPolyTime_smul := S.computableInPolyTime_smul.comp (c.prod (by fun_prop))
    decode := fun _ => S.decode d23, decode_encode := fun _ => S.decode_encode d23
    encode_eq_of_decode_eq_some := S.encode_eq_of_decode_eq_some
    computableInPolyTime_isElem := S.computableInPolyTime_isElem.comp (c.prod (by fun_prop)) }

/-- Closed witness on `d23Family` (`orderBits = 4`, `Decoder.unit`): `dhSource` dummy eligibility,
sampling budgets, zero-timeout completion, and corrupted equality at `κ = 2`, `C = {0}`. -/
private example :
    let gen : ℕ → ProbComp d23Family.Desc := fun _ => pure ()
    let A := dummyAdversary 2 DhRealQ (DhRealR d23Family)
    let Z : Environment 2 KeGroupInput (d23Family.Desc ⊕ List Bool) DhRealQ (DhRealR d23Family) :=
      repeatAdvEnv (.inr (.inl ())) 1
    let rR := TypedPush.run (ucTypedPushSystem (dhReal d23Family gen) A {0} Z 2) [] 5
    let rI := TypedPush.run (ucTypedPushSystem (fkeGroup d23Family gen).toProtocol
      (compSim (dhSim d23Family) A) {0} Z 2) [] 9
    (dhSource d23Family Decoder.unit (dhRealNetPort d23Family Decoder.unit)).Eligible
        (dhRealNetPort d23Family Decoder.unit) A ∧
      rR.IsQueryBounded 73 ∧ rI.IsQueryBounded 311 ∧
      (rR.eval none = 0 ∧ rI.eval none = 0) ∧ rR.eval = rI.eval := by
  intro gen A Z
  dsimp only
  have hord : ∀ d : d23Family.Desc, (Encoding.encNat (d23Family.order d)).length ≤ 4 :=
    fun _ => show (Encoding.encNat 11).length ≤ 4 by decide
  have hA : (A 2 {0}).IsBounded 1 := by
    simpa only [Polynomial.eval_one] using
      dummyAdversary_polyBounded 2 DhRealQ (DhRealR d23Family) 2 {0}
  have hZ : OracleComp.IsQueryBounded (Z 2 []) 1 := isQueryBounded_repeatAdvEnv _ 1 2 []
  have hgen : (gen 2).IsQueryBounded 0 := .pure () 0
  have hAe : (A 2 {0}).IsExtQueryBounded 1 := hA.isExtQueryBounded
  exact ⟨dhSource_eligible_dummy d23Family Decoder.unit,
    (isQueryBounded_run_dhReal_typedPush d23Family hgen (fun d _ => hord d) hA hZ 5).mono
      (by decide),
    (isQueryBounded_run_fkeGroup_dhSim_typedPush d23Family hgen hord hA hZ 9).mono (by decide),
    dh_typedPush_none_eq_zero d23Family gen A Z 2 [] {0} (extBounded_of_total hZ) hAe
      (by decide) (by decide),
    eval_run_dh_typedPush_eq_of_nonempty d23Family gen A Z 2 [] (Finset.singleton_nonempty 0)
      (extBounded_of_total hZ) hAe (by decide) (by decide)⟩

/-- Closed witness on `schnorrDecodableGroups` at `d23`: exact `ucPullBridgeFuel 2 1 = 9` threshold
and equal-fuel corrupted-party separation at `fuel = 9` (`m = 1`) and `19` (`m = 2`). -/
private example :
    let F := schnorrDecodableGroups
    let gen : ℕ → ProbComp F.Desc := fun _ => pure d23
    let w := F.encode d23 (F.generator d23)
    let A := dummyAdversary 2 DhRealQ (DhRealR F)
    (TypedPush.run (ucTypedPushSystem (dhReal F gen) A ∅
      (repeatAdvEnv (.inr (.inl ())) 2) 0) [] 8).eval = PMF.pure none ∧
    (TypedPush.run (ucTypedPushSystem (dhReal F gen) A ∅
      (repeatAdvEnv (.inr (.inl ())) 2) 0) [] 9).eval = PMF.pure (some true) ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem (dhReal F gen) A {0}
        (dhCorruptReleaseEnv F w 1) 0) [] 9).eval
      (TypedPush.exec (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0}
        (dhCorruptReleaseEnv F w 1) 0) [] 9).eval = 1 ∧
    Game.advantage (TypedPush.exec (ucTypedPushSystem (dhReal F gen) A {0}
        (dhCorruptReleaseEnv F w 2) 0) [] (ucPullBridgeFuel 3 2)).eval
      (TypedPush.exec (ucTypedPushSystem (fkeGroup F gen).toProtocol (dhSim F) {0}
        (dhCorruptReleaseEnv F w 2) 0) [] (ucPullBridgeFuel 3 2)).eval = 1 := by
  have hw : ∀ d ∈ (pure d23 : ProbComp schnorrDecodableGroups.Desc).eval.support,
      schnorrDecodableGroups.isElem (d, schnorrDecodableGroups.encode d23
        (schnorrDecodableGroups.generator d23)) = true := fun d hd => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
    subst hd
    exact schnorrDecodableGroups.isElem_encode d23 _
  exact ⟨eval_run_dummy_repeatAdvEnv_timeout _ ∅ _ 2 0 [] (by decide),
    eval_run_dummy_repeatAdvEnv_decide _ ∅ _ 2 0 [] (by decide),
    advantage_dh_typedPush_corruptRelease_eq_one _ _ _ 1 0 [] hw (by decide) (by decide),
    advantage_dh_typedPush_corruptRelease_eq_one _ _ _ 2 0 [] hw (by decide) (by decide)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC
