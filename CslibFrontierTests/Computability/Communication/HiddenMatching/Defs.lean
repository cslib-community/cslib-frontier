/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Communication.HiddenMatching.Defs
import CslibFrontier.Probability.PMF

/-!
# Tests for Hidden Matching Definitions and Basic Operations

Concrete witnesses exercising `PerfectMatching`, `PartialMatching`, conversions between them,
`hmRel` (valid and invalid outputs), `bhmYes`/`bhmNo`/`bhmRel` (YES, NO, and off-promise
instances), and the `Protocol.toOneWay` / `PublicCoin.toOneWay` compilation bridge.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace CslibFrontierTests.Computability.Communication.HiddenMatching.Defs

open Cslib Cslib.Communication

@[expose] def pm2 : PerfectMatching 2 where
  partner i := ⟨i.val ^^^ 1, by fin_cases i <;> decide⟩
  involutive i := by fin_cases i <;> decide
  no_fixed i := by fin_cases i <;> decide

@[expose] def part21 : PartialMatching 2 1 where
  embed :=
    { toFun := fun p => if p.2 then ⟨2, by omega⟩ else ⟨0, by omega⟩
      inj' := by
        rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
        fin_cases r₁
        fin_cases r₂
        cases b₁ <;> cases b₂ <;> simp at h ⊢ }
  ordered r := by
    fin_cases r
    decide

@[expose] def part22 : PartialMatching 2 2 where
  embed :=
    { toFun := fun p => ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩
      inj' := by
        rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
        fin_cases r₁ <;> fin_cases r₂ <;> cases b₁ <;> cases b₂ <;> simp at h ⊢ }
  ordered r := by
    fin_cases r <;> decide

/-- `PartialMatching.toPerfectMatching` and `PerfectMatching.toPartialMatching` preserve partner
relations and edge vertex cardinalities. -/
theorem witness_matching_conversions :
    part22.toPerfectMatching.partner (part22.left 0) = part22.right 0 ∧
    part22.toPerfectMatching.partner (part22.right 1) = part22.left 1 ∧
    pm2.partner (pm2.toPartialMatching.left 0) = pm2.toPartialMatching.right 0 ∧
    (part21.edgeVertices {0}).card = 2 :=
  ⟨part22.toPerfectMatching_partner_left 0,
   part22.toPerfectMatching_partner_right 1,
   pm2.toPartialMatching_partner_left 0,
   by simpa using part21.card_edgeVertices {0}⟩

/-- `hmRel` accepts a true matching edge with correct XOR parity and rejects both wrong parity
and non-matching vertex pairs. -/
theorem witness_hmRel :
    let x : BitString 4 := ![true, false, false, false]
    hmRel 2 x pm2 ⟨0, 1, true⟩ ∧
    ¬ hmRel 2 x pm2 ⟨0, 1, false⟩ ∧
    ¬ hmRel 2 x pm2 ⟨0, 2, true⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide⟩
  · intro h
    have hp := h.2
    revert hp
    decide
  · intro h
    have he := h.1
    revert he
    decide

/-- `bhmYes`, `bhmNo`, and `bhmRel` distinguish YES, NO, and off-promise instances on `BHM_{2, 2}`
and witness `disjoint_bhmYes_bhmNo`. -/
theorem witness_bhmRel :
    let x : BitString 4 := ![true, false, false, false]
    let yYes : BHMInputB 2 2 := ⟨part22, ![true, false]⟩
    let yNo : BHMInputB 2 2 := ⟨part22, ![false, true]⟩
    let yOff : BHMInputB 2 2 := ⟨part22, ![true, true]⟩
    (x, yYes) ∈ bhmYes 2 2 ∧
    (x, yNo) ∈ bhmNo 2 2 ∧
    bhmRel 2 2 x yYes false ∧
    ¬ bhmRel 2 2 x yYes true ∧
    bhmRel 2 2 x yNo true ∧
    ¬ bhmRel 2 2 x yNo false ∧
    bhmRel 2 2 x yOff false ∧
    bhmRel 2 2 x yOff true := by
  intro x yYes yNo yOff
  have hpar : part22.parityVec x = ![true, false] := by
    funext r
    fin_cases r <;> decide
  have hYes : (x, yYes) ∈ bhmYes 2 2 := hpar
  have hNo : (x, yNo) ∈ bhmNo 2 2 := by
    change part22.parityVec x = fun r => !yNo.target r
    rw [hpar]
    funext r
    fin_cases r <;> decide
  have hOffNotYes : (x, yOff) ∉ bhmYes 2 2 := by
    intro h
    have h1 := congrFun (hpar.symm.trans h) 1
    revert h1
    decide
  have hOffNotNo : (x, yOff) ∉ bhmNo 2 2 := by
    intro h
    have h0 := congrFun (hpar.symm.trans h) 0
    revert h0
    decide
  have hdisj := disjoint_bhmYes_bhmNo (n := 2) (m := 2) (by omega)
  refine ⟨hYes, hNo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => rfl, fun h => (Set.disjoint_left.mp hdisj hYes h).elim⟩
  · intro h
    exact Bool.noConfusion (h.1 hYes)
  · exact ⟨fun h => (Set.disjoint_right.mp hdisj hNo h).elim, fun _ => rfl⟩
  · intro h
    exact Bool.noConfusion (h.2 hNo)
  · exact ⟨fun h => (hOffNotYes h).elim, fun h => (hOffNotNo h).elim⟩
  · exact ⟨fun h => (hOffNotYes h).elim, fun h => (hOffNotNo h).elim⟩

/-- A one-way `Protocol` where Alice sends 1 bit and Bob then decides locally compiles via
`Protocol.toOneWay` and `PublicCoin.toOneWay` with exact bit cost `1` and preserved semantics. -/
theorem witness_oneWay_bridge :
    let p : Protocol Bool Bool Bool :=
      .alice id (.bob id (.output false) (.output true)) (.bob id (.output true) (.output false))
    let hp : p.IsOneWay := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    let μ : PublicCoin Bool Bool Bool := PMF.pure p
    (p.toOneWay hp).bits = 1 ∧
    (p.toOneWay hp).bits ≤ p.depth ∧
    (∀ x y, (p.toOneWay hp).run x y = (x ^^ y)) ∧
    μ.toOneWay.cost ≤ μ.depth := by
  intro p hp μ
  have hμ : μ.IsOneWay := by
    intro q hq
    simp only [μ, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact hp
  refine ⟨?_, p.bits_toOneWay_le hp, ?_, PublicCoin.toOneWay_cost_le hμ⟩
  · rw [Protocol.bits_toOneWay]
    rfl
  · intro x y
    rw [Protocol.run_toOneWay]
    cases x <;> cases y <;> rfl

end CslibFrontierTests.Computability.Communication.HiddenMatching.Defs
