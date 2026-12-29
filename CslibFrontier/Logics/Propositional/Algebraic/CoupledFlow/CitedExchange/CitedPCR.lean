/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.CitedSemantic

/-!
# Cited Res(⊕) exchange: `CitedPCR`
-/

public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
open Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
open Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined ResLin
variable {I J : Type} {w b d t s m : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I (b + 1)} {Γ : Set (Term I (b + 1))} {Q : Set (Message I (b + 1))}
  {D R : Domain I (b + 1)} {U : Finset I}
open Cslib.Communication.Lifting
variable [Fintype I]

open MvPolynomial
variable {K : Type} [Field K]

open Classical in
theorem field_step (st : Stable H F) (hd : 4 * t ≤ d) (hr : 3 ≤ t)
    (prior : Localized H Γ Q F ρ P t) (f : Frame F ρ P D t m)
    {G ls : List (MvPolynomial (Literal (Bit I (b + 1))) K)}
    (input : ∀ p ∈ G, Polynomial H Γ Q D p) (pr : PC.IsProof G ls) (one : 1 ∈ ls)
    (short : ∀ T ∈ footprint ls, Short ρ t T) : False :=
  field_step_of (ok := (· ∈ Pool H Γ Q)) (sat := id) st hd hr prior f input pr one short

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
