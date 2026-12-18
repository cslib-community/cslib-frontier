/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Localize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete

/-!
# Tests for Global-Setup Localization and Empty-Setup UC Equivalences

Checked `module`-client witnesses exercising
`CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Localize`:
- Layer 1 empty-setup equivalences (`Ambient.gEmulatesDummyWithin_empty_iff`,
  `Ambient.gRealizesWithin_empty_iff`, `Ambient.gEmulates_empty_iff`,
  `Ambient.gEmulatesDummy_empty_iff`, `Ambient.gRealizes_empty_iff`) on `localCoinProto` and
  `indepCoinFunc`.
- Concrete `GlobalSetup.PolyBounded` witnesses for `coinSetup` and `gRO outLen`, and exact
  identification of `localizeSetup coinSetup coinReaderProto` with `localCoinProto` and
  `localizeSetup (gRO outLen) gROReaderProto` with `localROProto outLen`.
- Positive instantiations of `GRealizesWithin.localize`, `GRealizes.localize`, and
  `GEmulatesDummyWithin.localize_toGlobalProtocol` on non-empty setups (`coinSetup`, `gRO`).
- Strict-hierarchy witnesses showing that global-setup UC realization strictly implies localized
  plain-UC realization (for both `coinSetup`/`coinReaderProto` asymptotically and
  `gRO`/`gROReaderProto` concretely).
-/

public section

namespace CslibFrontierTests.Crypto.UCGlobalLocalize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Setup call-budget witnesses and concrete localizations -/

theorem coinSetup_polyBounded : coinSetup.PolyBounded 1 := fun _ => by
  rw [Polynomial.eval_one]
  refine ⟨?_, fun _ _ => OracleComp.IsCostBounded.pure _ 1⟩
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

theorem localizeSetup_coinReaderProto_eq :
    localizeSetup coinSetup coinReaderProto = localCoinProto := by
  funext κ C
  refine congrArg (Machine.comp · (coinSetup κ)) ?_
  refine congrArg (Machine.mk Unit (pure ())) (funext fun q => funext fun s => ?_)
  rcases q with ⟨_, _⟩ | _ <;> rfl

private theorem gRO_polyBounded (outLen : ℕ → ℕ) : (gRO outLen).PolyBounded 1 := fun κ => by
  rw [Polynomial.eval_one]
  exact gRO_isBounded outLen κ

private theorem localizeSetup_gROReaderProto_eq (outLen : ℕ → ℕ) :
    localizeSetup (gRO outLen) gROReaderProto = localROProto outLen := by
  funext κ C
  refine congrArg (Machine.comp · (gRO outLen κ)) ?_
  refine congrArg (Machine.mk Unit (pure ())) (funext fun q => funext fun s => ?_)
  rcases q with ⟨_, _⟩ | _ <;> rfl

/-! ### Layer 1: empty-setup concrete and asymptotic equivalences -/

/-- Under the empty global setup, `localCoinProto` realizes `indepCoinFunc` in every concrete,
dummy-adversary, and asymptotic global-setup notion via the Layer 1 equivalences. -/
theorem emptySetup_localCoinProto_witness :
    GRealizesWithin Ambient.emptySetup localCoinProto indepCoinFunc Polynomial.X (fun _ _ _ => 0) ∧
      GRealizes Ambient.emptySetup localCoinProto indepCoinFunc ∧
      GEmulates Ambient.emptySetup localCoinProto indepCoinFunc.toProtocol ∧
      GEmulatesDummy Ambient.emptySetup localCoinProto indepCoinFunc.toProtocol ∧
      GEmulatesDummyWithin Ambient.emptySetup localCoinProto indepCoinFunc.toProtocol
        (Polynomial.X.comp (Polynomial.X + 1)) (fun _ _ => 0) := by
  have hrealW : RealizesWithin localCoinProto indepCoinFunc Polynomial.X (fun _ _ _ => 0) :=
    localCoinProto_realizesWithin_indepCoinFunc
  have hreal : Realizes localCoinProto indepCoinFunc := localCoinProto_realizes_indepCoinFunc
  have hdummyW : EmulatesDummyWithin localCoinProto indepCoinFunc.toProtocol
      (Polynomial.X.comp (Polynomial.X + 1)) (fun _ _ => 0) :=
    hrealW.emulatesDummyWithin_comp
  refine ⟨(Ambient.gRealizesWithin_empty_iff _ _ _ _).mpr hrealW,
    (Ambient.gRealizes_empty_iff _ _).mpr hreal,
    (Ambient.gEmulates_empty_iff _ _).mpr hreal,
    (Ambient.gEmulatesDummy_empty_iff _ _).mpr ((emulates_iff_emulatesDummy _ _).mp hreal),
    (Ambient.gEmulatesDummyWithin_empty_iff _ _ _ _).mpr hdummyW⟩

/-! ### Layer 2: positive localization and execution bridges -/

/-- Positive non-empty setup instantiation: `indepCoinFunc.toGlobalProtocol` trivially realizes
`indepCoinFunc` over `coinSetup`, so localizing yields concrete realization with explicit overhead
`X * (1 + 1) + 1` and zero error, plus asymptotic realization and dummy-adversary localization. -/
theorem localize_indepCoinFunc_witness :
    RealizesWithin (localizeSetup coinSetup indepCoinFunc.toGlobalProtocol) indepCoinFunc
        (Polynomial.X * (1 + 1) + 1) (fun _ _ _ => 0) ∧
      Realizes (localizeSetup coinSetup indepCoinFunc.toGlobalProtocol) indepCoinFunc ∧
      EmulatesDummyWithin (localizeSetup coinSetup indepCoinFunc.toGlobalProtocol)
        indepCoinFunc.toProtocol (1 * (1 + 1) + 1) (fun _ _ => 0) := by
  have hgW : GRealizesWithin coinSetup indepCoinFunc.toGlobalProtocol indepCoinFunc
      Polynomial.X (fun _ _ _ => 0) :=
    GEmulatesWithin.refl coinSetup indepCoinFunc.toGlobalProtocol
  have hg : GRealizes coinSetup indepCoinFunc.toGlobalProtocol indepCoinFunc :=
    GEmulates.refl coinSetup indepCoinFunc.toGlobalProtocol
  have hgD : GEmulatesDummyWithin coinSetup indepCoinFunc.toGlobalProtocol
      indepCoinFunc.toProtocol.toGlobalProtocol 1 (fun _ _ => 0) := by
    rw [toGlobalProtocol_ideal]
    exact ⟨gDummyAdversary 1 _ _ _, gDummyAdversary_polyBounded 1 _ _ _,
      fun _ _ _ _ _ _ => by simp⟩
  exact ⟨hgW.localize coinSetup_polyBounded, hg.localize coinSetup_polyBounded,
    hgD.localize_toGlobalProtocol coinSetup_polyBounded⟩

/-- Concrete execution check combining `globalExec_extend` and `eval_globalExec_ideal_extendEnv`:
against any plain adversary `A` and environment `Z`, extending `(A, Z)` into the `coinSetup` world
recovers the plain-UC execution law on both real (`coinReaderProto` / `localCoinProto`) and ideal
(`indepCoinFunc`) sides. -/
theorem globalExec_localize_coin_bridge {AdvQ AdvR : Type}
    (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR) (C : Finset (Fin 1))
    (Z : Environment 1 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    GlobalExec coinSetup coinReaderProto (extendAdv _ A) C (extendEnv _ Z) κ z =
        exec localCoinProto A C Z κ z ∧
      (GlobalExec coinSetup indepCoinFunc.toGlobalProtocol (extendAdv _ A) C
          (extendEnv _ Z) κ z).eval =
        (exec indepCoinFunc.toProtocol (localizeAdv coinSetup (extendAdv _ A)) C Z κ z).eval := by
  refine ⟨?_, eval_globalExec_ideal_extendEnv coinSetup indepCoinFunc (extendAdv _ A) C Z κ z⟩
  rw [← localizeSetup_coinReaderProto_eq]
  exact globalExec_extend coinSetup coinReaderProto A C Z κ z

/-! ### Strict-hierarchy witnesses: global-setup UC ⊊ local-setup plain UC -/

/-- Strict hierarchy (asymptotic, `coinSetup`): every `coinSetup`-global realization localizes to a
plain-UC realization, whereas `coinReaderProto` realizes `indepCoinFunc` after localization
(`localCoinProto`) yet strictly fails to realize `indepCoinFunc` against shared `coinSetup`. -/
theorem strict_hierarchy_coinSetup :
    (∀ {m : ℕ} {X Y U V BQ BR : Type}
      {π : GlobalProtocol m X Y U V (netSpec Unit Bool)}
      {F : IdealFunctionality m X Y BQ BR},
      GRealizes coinSetup π F → Realizes (localizeSetup coinSetup π) F) ∧
      Realizes (localizeSetup coinSetup coinReaderProto) indepCoinFunc ∧
      ¬ GRealizes coinSetup coinReaderProto indepCoinFunc := by
  refine ⟨fun h => h.localize coinSetup_polyBounded, ?_, not_gRealizes_coinSetup⟩
  rw [localizeSetup_coinReaderProto_eq]
  exact localCoinProto_realizes_indepCoinFunc

/-- Strict hierarchy (concrete, `gRO`): every `gRO outLen`-global realization localizes to a
plain-UC realization with overhead `g * (1 + 1) + 1`, whereas `gROReaderProto` realizes
`indepROFunc outLen` with zero error after localization (`localROProto outLen`) yet fails
`GRealizesWithin` with zero error whenever `1 ≤ outLen κ`. -/
private example (outLen : ℕ → ℕ) (κ : ℕ) (hlen : 1 ≤ outLen κ) (g : Polynomial ℕ) :
    (∀ {m : ℕ} {X Y U V BQ BR : Type}
      {π : GlobalProtocol m X Y U V (netSpec (List Bool) (List Bool))}
      {F : IdealFunctionality m X Y BQ BR}
      {g₀ : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0},
      GRealizesWithin (gRO outLen) π F g₀ ε →
        RealizesWithin (localizeSetup (gRO outLen) π) F (g₀ * (1 + 1) + 1) ε) ∧
      RealizesWithin (localizeSetup (gRO outLen) gROReaderProto) (indepROFunc outLen)
        Polynomial.X (fun _ _ _ => 0) ∧
      ¬ GRealizesWithin (gRO outLen) gROReaderProto (indepROFunc outLen) g (fun _ _ _ => 0) := by
  have hpos : (0 : ℝ≥0) < 1 - (2⁻¹ : ℝ≥0) ^ outLen κ := by
    have hpow : (2⁻¹ : ℝ≥0) ^ outLen κ < 1 :=
      pow_lt_one₀ (by positivity) (by norm_num) (by omega)
    exact tsub_pos_of_lt hpow
  refine ⟨fun h => h.localize (gRO_polyBounded outLen), ?_,
    not_gRealizesWithin_gROReader_indepRO outLen g (fun _ _ _ => 0) κ hpos⟩
  rw [localizeSetup_gROReaderProto_eq]
  exact localROProto_realizesWithin_indepROFunc outLen

end CslibFrontierTests.Crypto.UCGlobalLocalize
