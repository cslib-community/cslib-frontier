/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Pullback

/-!
# Tests for quotient-tuple pullback of ordered `FO(LFP)` and `FO(PFP)` formulas
-/

open FirstOrder Language

namespace Cslib.Logic.FO.Unordered.Pullback.Tests

/-- Smoke test verifying `blockOf` extracts the requested tuple block. -/
example : blockOf (r := 2) (k := 2) (fun i => i.val) 0 0 = 0 := rfl

/-- Concrete pullback witness on `Fin 2`: verifies `RankSpec`, `realize_eqvF`, `realize_bitF`,
`realize_onLFPSentence`, and `realize_onPFPSentence` on a nontrivial ordered sentence
(`∃ x y, x ≠ y`). -/
example :
    let ltLang : Language.{0, 0} :=
      { Functions := fun _ => Empty
        Relations := fun | 2 => Unit | _ => Empty }
    letI : ltLang.Structure (Fin 2) :=
      { funMap := fun f => Empty.elim f
        RelMap := fun {n} R v =>
          match n, R with
          | 2, () => v 0 < v 1 }
    letI : Language.empty.Structure (Fin 2) := ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩
    let ltF : LFP.Formula ltLang [] (Fin 1 ⊕ Fin 1) :=
      ⟨.ofFO (Relations.formula₂ (L := ltLang) () (.var (.inl 0)) (.var (.inr 0))), rfl⟩
    let relF : ∀ {r}, Language.empty.Relations r → LFP.Formula ltLang [] (Fin r × Fin 1) :=
      fun R => Empty.elim R
    let φLFP : LFP.Formula (Ordered.language Language.empty) [] Empty :=
      ⟨.ex (.ex (.neg (.ofFO ((Term.var (some none)).equal (.var none))))), rfl⟩
    (eqvF ltF).Realize ScopedEnv.empty (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 0)) ∧
      ¬ (eqvF ltF).Realize ScopedEnv.empty (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ∧
      (bitF ltF).Realize ScopedEnv.empty (Sum.elim (fun _ => (1 : Fin 2)) (fun _ => 0)) ∧
      (onLFPSentence ltF relF φLFP).Realize (M := Fin 2) ScopedEnv.empty Empty.elim ∧
      (onPFPSentence ltF relF φLFP.val).Realize (M := Fin 2)
        PFP.interpretation ScopedEnv.empty Empty.elim := by
  intro ltLang
  let _ : ltLang.Structure (Fin 2) :=
    { funMap := fun f => Empty.elim f
      RelMap := fun {n} R v =>
        match n, R with
        | 2, () => v 0 < v 1 }
  let _ : Language.empty.Structure (Fin 2) := ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩
  let _ : Fact (2 ≤ 2) := ⟨le_rfl⟩
  intro ltF relF φLFP
  have hr : RankSpec ltF (fun u : Fin 1 → Fin 2 => u 0) :=
    { surj := fun y => ⟨fun _ => y, rfl⟩
      realize_lt := fun u w => by
        change Structure.RelMap (L := ltLang) (n := 2) () ![u 0, w 0] ↔ u 0 < w 0
        rfl }
  have hrel : ∀ {r} (R : Language.empty.Relations r) (v : Fin r × Fin 1 → Fin 2),
      (relF R).Realize ScopedEnv.empty v ↔
        Structure.RelMap R (fun i => v (i, 0)) := fun R => Empty.elim R
  refine ⟨(realize_eqvF hr _ _).mpr rfl,
    fun h => absurd ((realize_eqvF hr _ _).mp h) (by decide),
    (realize_bitF hr _ _).mpr (by decide),
    (realize_onLFPSentence ltF relF (by decide : 2 ≤ 2) hr hrel φLFP).mpr
      ⟨0, 1, by simp [Operator.Formula.Realize]⟩,
    (realize_onPFPSentence ltF relF (by decide : 2 ≤ 2) hr hrel φLFP.val).mpr
      ⟨0, 1, by simp [Operator.Formula.Realize]⟩⟩

end Cslib.Logic.FO.Unordered.Pullback.Tests
