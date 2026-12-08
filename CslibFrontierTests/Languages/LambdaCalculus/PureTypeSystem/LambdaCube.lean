module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.LambdaCube

open Cslib.LambdaCalculus.PureTypeSystem

-- System F: polymorphism enabled, dependency and type operators disabled.
example : Typing (Cube.specification ⟨true, false, false⟩) []
    Cube.polymorphicIdentity Cube.polymorphicIdentityType :=
  Cube.polymorphicIdentity_typing _ rfl

-- The simply typed corner does not admit the impredicative formation rule.
example : ¬ (Cube.specification ⟨false, false, false⟩).rule .box .star .star := by
  simp [Cube.specification]
