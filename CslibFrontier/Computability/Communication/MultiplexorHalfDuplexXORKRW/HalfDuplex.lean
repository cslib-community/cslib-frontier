/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Communication.KRWCommon
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith

/-!
# Silent Half-Duplex Communication Games and `KRWConjecture` Additive Slack Witness

Formalizes the silent half-duplex communication model [HooverImpagliazzoMihajlinSmal2018] and an
unconditional `c ≥ 1` additive slack witness for `KRWConjecture` [KarchmerRazWigderson1995]:

* Dual synchronous strategy trees `HDStrategy` with actions `recv | send Bool` and faithful
  silent half-duplex observations `sil | sent | got Bool` (no collision detection: simultaneous
  transmission yields `(.sent, .sent)`), defining `hdSilentComplexity`.
* Exact factor-3 simulation sandwich:
  `hdSilentComplexity R A B ≤ Protocol.ecomplexity R A B ≤ 3 * hdSilentComplexity R A B`,
  yielding `WeakHDSilentKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1` on `krwLang`.
* Exact `2 * r`-round recursive ternary silent half-duplex protocol for `KW_{parity (3 ^ r)}`
  (detecting round-1 collisions via round-2 silence `.sil`), proving
  `hdSilentComplexity (KW_{parity (3^r)}) ≤ 2 * r` (strictly below classical
  `formulaDepth (parity 3) ≥ 4` at `r = 1`).
* Unconditional additive slack witness:
  `formulaDepth (parity 3) + formulaDepth (parity 5) ≥ formulaDepth (parity 3 ⋄ parity 5) + 1`,
  showing any additive constant `c` witnessing `KRWConjecture` satisfies `1 ≤ c`.

## Main definitions

* `Cslib.Communication.HDAction`, `Cslib.Communication.HDObs`, `Cslib.Communication.hdStep`,
  `Cslib.Communication.HDStrategy`, `Cslib.Communication.hdRun`, `Cslib.Communication.HDSolves`,
  `Cslib.Communication.hdSilentComplexity`, `Cslib.Communication.WeakHDSilentKRWConjecture`:
  silent half-duplex communication model and weak KRW hypothesis
  [HooverImpagliazzoMihajlinSmal2018].

## Main results

* `Cslib.Communication.hdSilentComplexity_le_ecomplexity`,
  `Cslib.Communication.ecomplexity_le_three_mul_hdSilentComplexity`,
  `Cslib.Communication.exists_mem_P_notMem_NC_one_of_weakHDSilentKRW`,
  `Cslib.Communication.hdSilentComplexity_kwParity_three_pow_le`,
  `Cslib.Communication.hdSilentComplexity_kwParity_three_lt_formulaDepth`: half-duplex factor-3
  sandwich, conditional separation, and exact `2 * r`-round ternary parity protocol
  [HooverImpagliazzoMihajlinSmal2018].
* `Cslib.Communication.parity_three_five_formulaDepth_slack`,
  `Cslib.Communication.one_le_of_krwConjecture_witness`: unconditional `c ≥ 1` lower bound on
  `KRWConjecture`'s additive slack.

## References

* [K. Hoover, R. Impagliazzo, I. Mihajlin, and A. V. Smal, *Half-Duplex Communication
  Complexity*][HooverImpagliazzoMihajlinSmal2018]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM
open scoped Cslib.Circuits

section HalfDuplex

/-- One-round action in a half-duplex communication protocol
[HooverImpagliazzoMihajlinSmal2018]: listen (`recv`) or transmit a bit (`send b`). -/
inductive HDAction : Type
  | recv
  | send (b : Bool)
  deriving DecidableEq

/-- One-round observation in the silent half-duplex channel [HooverImpagliazzoMihajlinSmal2018]:
`sil` (both listened), `sent` (transmitted — a walkie-talkie sender receives no collision
feedback, so simultaneous transmission also yields `sent`), or `got b` (listener receiving `b`). -/
inductive HDObs : Type
  | sil
  | sent
  | got (b : Bool)
  deriving DecidableEq

/-- Silent half-duplex channel transition returning `(aliceObs, bobObs)` with no collision
detection (`(.send _, .send _) ↦ (.sent, .sent)`) [HooverImpagliazzoMihajlinSmal2018]. -/
@[expose] def hdStep : HDAction → HDAction → HDObs × HDObs
  | .recv, .recv => (.sil, .sil)
  | .recv, .send b => (.got b, .sent)
  | .send a, .recv => (.sent, .got a)
  | .send _, .send _ => (.sent, .sent)

/-- Synchronous `r`-round half-duplex strategy tree for one player holding input `W` and producing
output `Z`. -/
inductive HDStrategy (W Z : Type*) : ℕ → Type _
  | leaf (out : W → Z) : HDStrategy W Z 0
  | node {r : ℕ} (act : W → HDAction) (next : HDObs → HDStrategy W Z r) : HDStrategy W Z (r + 1)

/-- Synchronous execution of a pair of `r`-round silent half-duplex strategies on `(x, y)`,
returning both players' outputs `(zA, zB)`. -/
@[expose] def hdRun {X Y Z : Type*} :
    ∀ {r : ℕ}, HDStrategy X Z r → HDStrategy Y Z r → X → Y → Z × Z
  | 0, .leaf outA, .leaf outB, x, y => (outA x, outB y)
  | _ + 1, .node actA nextA, .node actB nextB, x, y =>
      let obs := hdStep (actA x) (actB y)
      hdRun (nextA obs.1) (nextB obs.2) x y

/-- A pair of silent half-duplex strategies solves relation `R` on `A × B` when both players agree
on a valid answer for every `(x, y) ∈ A × B`. -/
def HDSolves {X Y Z : Type*} {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r)
    (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, (hdRun sA sB x y).1 = (hdRun sA sB x y).2 ∧ R x y (hdRun sA sB x y).1

@[simp] theorem hdSolves_iff {X Y Z : Type*} {r : ℕ}
    {sA : HDStrategy X Z r} {sB : HDStrategy Y Z r}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} :
    HDSolves sA sB R A B ↔
      ∀ x ∈ A, ∀ y ∈ B, (hdRun sA sB x y).1 = (hdRun sA sB x y).2 ∧ R x y (hdRun sA sB x y).1 :=
  Iff.rfl

/-- Minimum number of rounds of a synchronous silent half-duplex protocol solving `R` on `A × B`,
or `⊤` if none exists [HooverImpagliazzoMihajlinSmal2018]. -/
noncomputable def hdSilentComplexity {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r), HDSolves sA sB R A B},
    (r.val : ℕ∞)

/-- An `r`-round silent half-duplex strategy pair solving `R` on `A × B` upper-bounds
`hdSilentComplexity R A B` by `r`. -/
theorem hdSilentComplexity_le {X Y Z : Type*} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y}
    {r : ℕ} {sA : HDStrategy X Z r} {sB : HDStrategy Y Z r} (h : HDSolves sA sB R A B) :
    hdSilentComplexity R A B ≤ r :=
  iInf_le (fun t : {r : ℕ // ∃ (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r),
    HDSolves sA sB R A B} => (t.val : ℕ∞)) ⟨r, sA, sB, h⟩

/-- Lower-bound characterization of `hdSilentComplexity`: `k ≤ hdSilentComplexity R A B` iff every
solving strategy pair uses at least `k` rounds. -/
theorem le_hdSilentComplexity_iff {X Y Z : Type*} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y}
    {k : ℕ∞} :
    k ≤ hdSilentComplexity R A B ↔
      ∀ (r : ℕ) (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r),
        HDSolves sA sB R A B → k ≤ r := by
  simp only [hdSilentComplexity, le_iInf_iff, Subtype.forall, forall_exists_index]

private theorem hdStep_swap (a b : HDAction) :
    hdStep b a = ((hdStep a b).2, (hdStep a b).1) := by
  cases a <;> cases b <;> rfl

private theorem hdRun_swap {X Y Z : Type*} :
    ∀ {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r) (x : X) (y : Y),
      hdRun sB sA y x = ((hdRun sA sB x y).2, (hdRun sA sB x y).1)
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node actA nextA, .node actB nextB, x, y => by
      simp only [hdRun, hdStep_swap (actA x) (actB y)]
      exact hdRun_swap (nextA (hdStep (actA x) (actB y)).1)
        (nextB (hdStep (actA x) (actB y)).2) x y

/-- Pad a classical strategy pair by having Alice send `false` and Bob listen. -/
private def padClassicalAlice {X Z : Type*} (outA : X → Z) : (r : ℕ) → HDStrategy X Z r
  | 0 => .leaf outA
  | r + 1 => .node (fun _ => .send false) (fun _ => padClassicalAlice outA r)

private def padClassicalBob {Y Z : Type*} (outB : Y → Z) : (r : ℕ) → HDStrategy Y Z r
  | 0 => .leaf outB
  | r + 1 => .node (fun _ => .recv) (fun _ => padClassicalBob outB r)

private theorem hdRun_padClassical {X Y Z : Type*} (outA : X → Z) (outB : Y → Z) (x : X) (y : Y) :
    ∀ r : ℕ, hdRun (padClassicalAlice outA r) (padClassicalBob outB r) x y = (outA x, outB y)
  | 0 => rfl
  | r + 1 => hdRun_padClassical outA outB x y r

/-- Pointwise input-dependent conditional combinator on `HDStrategy`: player chooses between two
same-depth strategies based on a local predicate `c : W → Bool`. -/
private def hdCond {W Z : Type*} (c : W → Bool) :
    ∀ {r : ℕ}, HDStrategy W Z r → HDStrategy W Z r → HDStrategy W Z r
  | 0, .leaf o₀, .leaf o₁ => .leaf fun w => cond (c w) (o₁ w) (o₀ w)
  | _ + 1, .node a₀ n₀, .node a₁ n₁ =>
      .node (fun w => cond (c w) (a₁ w) (a₀ w)) fun obs => hdCond c (n₀ obs) (n₁ obs)

private theorem hdRun_hdCond_left {X Y Z : Type*} (c : X → Bool) :
    ∀ {r : ℕ} (sA₀ sA₁ : HDStrategy X Z r) (sB : HDStrategy Y Z r) (x : X) (y : Y),
      hdRun (hdCond c sA₀ sA₁) sB x y = cond (c x) (hdRun sA₁ sB x y) (hdRun sA₀ sB x y)
  | 0, .leaf _, .leaf _, .leaf _, x, _ => by
      cases hc : c x <;> simp [hdCond, hdRun, hc]
  | _ + 1, .node a₀ n₀, .node a₁ n₁, .node aB nB, x, y => by
      cases hc : c x
      · simp only [hdCond, hdRun, hc, Bool.cond_false]
        simpa only [hc, Bool.cond_false] using
          hdRun_hdCond_left c (n₀ (hdStep (a₀ x) (aB y)).1)
            (n₁ (hdStep (a₀ x) (aB y)).1) (nB (hdStep (a₀ x) (aB y)).2) x y
      · simp only [hdCond, hdRun, hc, Bool.cond_true]
        simpa only [hc, Bool.cond_true] using
          hdRun_hdCond_left c (n₀ (hdStep (a₁ x) (aB y)).1)
            (n₁ (hdStep (a₁ x) (aB y)).1) (nB (hdStep (a₁ x) (aB y)).2) x y

private theorem hdRun_hdCond_right {X Y Z : Type*} (c : Y → Bool)
    {r : ℕ} (sA : HDStrategy X Z r) (sB₀ sB₁ : HDStrategy Y Z r) (x : X) (y : Y) :
    hdRun sA (hdCond c sB₀ sB₁) x y = cond (c y) (hdRun sA sB₁ x y) (hdRun sA sB₀ x y) := by
  have h1 := hdRun_swap (hdCond c sB₀ sB₁) sA y x
  have hL := hdRun_hdCond_left c sB₀ sB₁ sA y x
  have h0 := hdRun_swap sB₀ sA y x
  have h2 := hdRun_swap sB₁ sA y x
  cases hc : c y <;> simp_all

/-- Faithful conversion of any classical `Protocol` of depth `≤ r` into a synchronous `r`-round
half-duplex strategy pair. -/
private def hdPairOfProtocol {X Y Z : Type*} :
    ∀ (r : ℕ) (p : Protocol X Y Z), p.depth ≤ r → HDStrategy X Z r × HDStrategy Y Z r
  | r, .output z, _ => (padClassicalAlice (fun _ => z) r, padClassicalBob (fun _ => z) r)
  | 0, .alice _ _ _, h => absurd h (by simp)
  | 0, .bob _ _ _, h => absurd h (by simp)
  | r + 1, .alice send p₀ p₁, h =>
      have h0 : p₀.depth ≤ r := by
        simp only [Protocol.depth_alice] at h
        omega
      have h1 : p₁.depth ≤ r := by
        simp only [Protocol.depth_alice] at h
        omega
      let s0 := hdPairOfProtocol r p₀ h0
      let s1 := hdPairOfProtocol r p₁ h1
      (.node (fun x => .send (send x)) (fun _ => hdCond send s0.1 s1.1),
       .node (fun _ => .recv) (fun obs => match obs with | .got true => s1.2 | _ => s0.2))
  | r + 1, .bob send p₀ p₁, h =>
      have h0 : p₀.depth ≤ r := by
        simp only [Protocol.depth_bob] at h
        omega
      have h1 : p₁.depth ≤ r := by
        simp only [Protocol.depth_bob] at h
        omega
      let s0 := hdPairOfProtocol r p₀ h0
      let s1 := hdPairOfProtocol r p₁ h1
      (.node (fun _ => .recv) (fun obs => match obs with | .got true => s1.1 | _ => s0.1),
       .node (fun y => .send (send y)) (fun _ => hdCond send s0.2 s1.2))

private theorem hdRun_send_recv_cond {X Y Z : Type*} {r : ℕ} (send : X → Bool)
    (sA₀ sA₁ : HDStrategy X Z r) (sB₀ sB₁ : HDStrategy Y Z r) (x : X) (y : Y) {z₀ z₁ : Z}
    (ih0 : hdRun sA₀ sB₀ x y = (z₀, z₀))
    (ih1 : hdRun sA₁ sB₁ x y = (z₁, z₁)) :
    let sA : HDStrategy X Z (r + 1) :=
      .node (fun x => .send (send x)) (fun _ => hdCond send sA₀ sA₁)
    let sB : HDStrategy Y Z (r + 1) :=
      .node (fun _ => .recv) (fun obs => match obs with | .got true => sB₁ | _ => sB₀)
    hdRun sA sB x y = (cond (send x) z₁ z₀, cond (send x) z₁ z₀) := by
  cases hs : send x
  · simp only [hdRun, hs, Bool.cond_false, hdStep]
    have hc := hdRun_hdCond_left send sA₀ sA₁ sB₀ x y
    simp only [hs, Bool.cond_false] at hc
    exact hc.trans ih0
  · simp only [hdRun, hs, Bool.cond_true, hdStep]
    have hc := hdRun_hdCond_left send sA₀ sA₁ sB₁ x y
    simp only [hs, Bool.cond_true] at hc
    exact hc.trans ih1

private theorem hdRun_hdPairOfProtocol {X Y Z : Type*} :
    ∀ (r : ℕ) (p : Protocol X Y Z) (h : p.depth ≤ r) (x : X) (y : Y),
      hdRun (hdPairOfProtocol r p h).1 (hdPairOfProtocol r p h).2 x y = (p.run x y, p.run x y)
  | 0, .output z, _, x, y => hdRun_padClassical (fun _ => z) (fun _ => z) x y 0
  | r + 1, .output z, _, x, y => hdRun_padClassical (fun _ => z) (fun _ => z) x y (r + 1)
  | 0, .alice _ _ _, h, _, _ => absurd h (by simp)
  | 0, .bob _ _ _, h, _, _ => absurd h (by simp)
  | r + 1, .alice send p₀ p₁, h, x, y => by
      have h0 : p₀.depth ≤ r := by
        simp only [Protocol.depth_alice] at h
        omega
      have h1 : p₁.depth ≤ r := by
        simp only [Protocol.depth_alice] at h
        omega
      simpa only [hdPairOfProtocol, Protocol.run_alice, Bool.apply_cond] using
        hdRun_send_recv_cond send (hdPairOfProtocol r p₀ h0).1 (hdPairOfProtocol r p₁ h1).1
          (hdPairOfProtocol r p₀ h0).2 (hdPairOfProtocol r p₁ h1).2 x y
          (hdRun_hdPairOfProtocol r p₀ h0 x y) (hdRun_hdPairOfProtocol r p₁ h1 x y)
  | r + 1, .bob send p₀ p₁, h, x, y => by
      have h0 : p₀.depth ≤ r := by
        simp only [Protocol.depth_bob] at h
        omega
      have h1 : p₁.depth ≤ r := by
        simp only [Protocol.depth_bob] at h
        omega
      have ih0 := hdRun_hdPairOfProtocol r p₀ h0 x y
      have ih1 := hdRun_hdPairOfProtocol r p₁ h1 x y
      have hsw0 := hdRun_swap (hdPairOfProtocol r p₀ h0).1 (hdPairOfProtocol r p₀ h0).2 x y
      have hsw1 := hdRun_swap (hdPairOfProtocol r p₁ h1).1 (hdPairOfProtocol r p₁ h1).2 x y
      have hbr := hdRun_send_recv_cond send (hdPairOfProtocol r p₀ h0).2
        (hdPairOfProtocol r p₁ h1).2 (hdPairOfProtocol r p₀ h0).1 (hdPairOfProtocol r p₁ h1).1 y x
        (hsw0.trans (by rw [ih0])) (hsw1.trans (by rw [ih1]))
      have hsw := hdRun_swap (hdPairOfProtocol (r + 1) (.bob send p₀ p₁) h).1
        (hdPairOfProtocol (r + 1) (.bob send p₀ p₁) h).2 x y
      have hpair : (hdRun (hdPairOfProtocol (r + 1) (.bob send p₀ p₁) h).1
          (hdPairOfProtocol (r + 1) (.bob send p₀ p₁) h).2 x y).2 =
          cond (send y) (p₁.run x y) (p₀.run x y) ∧
          (hdRun (hdPairOfProtocol (r + 1) (.bob send p₀ p₁) h).1
          (hdPairOfProtocol (r + 1) (.bob send p₀ p₁) h).2 x y).1 =
          cond (send y) (p₁.run x y) (p₀.run x y) := by
        simpa only [hdPairOfProtocol, Prod.mk.injEq] using hsw.symm.trans hbr
      rw [Protocol.run_bob]
      cases hsy : send y
      · simp only [hsy, Bool.cond_false] at hpair ⊢
        exact Prod.ext (y := (_, _)) hpair.2 hpair.1
      · simp only [hsy, Bool.cond_true] at hpair ⊢
        exact Prod.ext (y := (_, _)) hpair.2 hpair.1

/-- **Silent half-duplex complexity is at most classical communication complexity**
[HooverImpagliazzoMihajlinSmal2018]. -/
theorem hdSilentComplexity_le_ecomplexity {X Y Z : Type*} (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) :
    hdSilentComplexity R A B ≤ Protocol.ecomplexity R A B := by
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  let s := hdPairOfProtocol p.depth p le_rfl
  refine hdSilentComplexity_le (sA := s.1) (sB := s.2) fun x hx y hy => ?_
  rw [hdRun_hdPairOfProtocol p.depth p le_rfl x y]
  exact ⟨rfl, hp x hx y hy⟩

private def hdIsSend : HDAction → Bool
  | .recv => false
  | .send _ => true

private def hdSentBit : HDAction → Bool
  | .recv => false
  | .send b => b

/-- Clean domain-tracked 3-bit-per-round classical simulation avoiding any `Nonempty X` hypothesis:
at every leaf, whenever `A' ∩ {x}` and `B' ∩ {y}` are both nonempty, agreement `outA x = outB y`
forces `outA` to be constant on `A'`, so a single `Protocol.output` solves the leaf rectangle. -/
private noncomputable def protocolOfHDOn {X Y Z : Type*} [Nonempty Z] :
    ∀ {r : ℕ}, HDStrategy X Z r → HDStrategy Y Z r → Set X → Set Y → Protocol X Y Z
  | 0, .leaf outA, .leaf _, A', _ =>
      open Classical in
      if hA : A'.Nonempty then Protocol.output (outA hA.choose)
      else Protocol.output (Classical.arbitrary Z)
  | _ + 1, .node actA nextA, .node actB nextB, A', B' =>
      Protocol.alice (fun x => hdIsSend (actA x))
        (Protocol.bob (fun y => hdIsSend (actB y))
          (protocolOfHDOn (nextA .sil) (nextB .sil)
            (A' ∩ {x | actA x = .recv}) (B' ∩ {y | actB y = .recv}))
          (Protocol.bob (fun y => hdSentBit (actB y))
            (protocolOfHDOn (nextA (.got false)) (nextB .sent)
              (A' ∩ {x | actA x = .recv}) (B' ∩ {y | actB y = .send false}))
            (protocolOfHDOn (nextA (.got true)) (nextB .sent)
              (A' ∩ {x | actA x = .recv}) (B' ∩ {y | actB y = .send true}))))
        (Protocol.bob (fun y => hdIsSend (actB y))
          (Protocol.alice (fun x => hdSentBit (actA x))
            (protocolOfHDOn (nextA .sent) (nextB (.got false))
              (A' ∩ {x | actA x = .send false}) (B' ∩ {y | actB y = .recv}))
            (protocolOfHDOn (nextA .sent) (nextB (.got true))
              (A' ∩ {x | actA x = .send true}) (B' ∩ {y | actB y = .recv})))
          (protocolOfHDOn (nextA .sent) (nextB .sent)
            (A' ∩ {x | ∃ a, actA x = .send a}) (B' ∩ {y | ∃ b, actB y = .send b})))

private theorem depth_protocolOfHDOn_le {X Y Z : Type*} [Nonempty Z] :
    ∀ {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r) (A' : Set X) (B' : Set Y),
      (protocolOfHDOn sA sB A' B').depth ≤ 3 * r
  | 0, .leaf _, .leaf _, _, _ => by
      dsimp only [protocolOfHDOn]
      split_ifs <;> simp
  | r + 1, .node _ nextA, .node _ nextB, _, _ => by
      simp only [protocolOfHDOn, Protocol.depth_alice, Protocol.depth_bob]
      have h := fun tA tB A₁ B₁ => depth_protocolOfHDOn_le (nextA tA) (nextB tB) A₁ B₁
      have hbound : ∀ {a b c d e f : ℕ}, a ≤ 3 * r → b ≤ 3 * r → c ≤ 3 * r → d ≤ 3 * r →
          e ≤ 3 * r → f ≤ 3 * r →
          max (max a (max b c + 1) + 1) (max (max d e + 1) f + 1) + 1 ≤ 3 * (r + 1) := by
        omega
      exact hbound (h _ _ _ _) (h _ _ _ _) (h _ _ _ _) (h _ _ _ _) (h _ _ _ _) (h _ _ _ _)

private theorem run_protocolOfHDOn {X Y Z : Type*} [Nonempty Z] :
    ∀ {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r) (A' : Set X) (B' : Set Y),
      (∀ x ∈ A', ∀ y ∈ B', (hdRun sA sB x y).1 = (hdRun sA sB x y).2) →
      ∀ x ∈ A', ∀ y ∈ B', (protocolOfHDOn sA sB A' B').run x y = (hdRun sA sB x y).1
  | 0, .leaf outA, .leaf _, A', _, hagree, x, hx, y, hy => by
      dsimp only [protocolOfHDOn, hdRun]
      have hne : A'.Nonempty := ⟨x, hx⟩
      rw [dite_eq_left hne, Protocol.run_output]
      exact (hagree hne.choose hne.choose_spec y hy).trans (hagree x hx y hy).symm
  | r + 1, .node actA nextA, .node actB nextB, A', B', hagree, x, hx, y, hy => by
      have step {tA tB} {A₁ : Set X} {B₁ : Set Y}
          (hA₁ : A₁ ⊆ A') (hB₁ : B₁ ⊆ B')
          (hst : ∀ x' ∈ A₁, ∀ y' ∈ B₁, hdStep (actA x') (actB y') = (tA, tB))
          (hx₁ : x ∈ A₁) (hy₁ : y ∈ B₁) :
          (protocolOfHDOn (nextA tA) (nextB tB) A₁ B₁).run x y =
            (hdRun (nextA tA) (nextB tB) x y).1 :=
        run_protocolOfHDOn (nextA tA) (nextB tB) A₁ B₁
          (fun x' hx' y' hy' => by
            simpa only [hdRun, hst x' hx' y' hy'] using hagree x' (hA₁ hx') y' (hB₁ hy'))
          x hx₁ y hy₁
      have stepEq {tA tB aA aB}
          (hst : hdStep aA aB = (tA, tB)) (hx₁ : actA x = aA) (hy₁ : actB y = aB) :
          (protocolOfHDOn (nextA tA) (nextB tB)
            (A' ∩ {x | actA x = aA}) (B' ∩ {y | actB y = aB})).run x y =
            (hdRun (nextA tA) (nextB tB) x y).1 :=
        step Set.inter_subset_left Set.inter_subset_left
          (fun _ hx' _ hy' => by
            rw [Set.mem_ofPred_eq.mp hx'.2, Set.mem_ofPred_eq.mp hy'.2, hst])
          ⟨hx, hx₁⟩ ⟨hy, hy₁⟩
      cases hax : actA x with
      | recv =>
        cases hby : actB y with
        | recv =>
          simp only [protocolOfHDOn, hdRun, Protocol.run_alice, Protocol.run_bob, hdIsSend,
            hax, hby, Bool.cond_false, hdStep]
          exact stepEq rfl hax hby
        | send b =>
          cases b <;> (
            simp only [protocolOfHDOn, hdRun, Protocol.run_alice, Protocol.run_bob, hdIsSend,
              hdSentBit, hax, hby, Bool.cond_false, Bool.cond_true, hdStep]
            exact stepEq rfl hax hby)
      | send a =>
        cases hby : actB y with
        | recv =>
          cases a <;> (
            simp only [protocolOfHDOn, hdRun, Protocol.run_alice, Protocol.run_bob, hdIsSend,
              hdSentBit, hax, hby, Bool.cond_false, Bool.cond_true, hdStep]
            exact stepEq rfl hax hby)
        | send b =>
          simp only [protocolOfHDOn, hdRun, Protocol.run_alice, Protocol.run_bob, hdIsSend,
            hax, hby, Bool.cond_true, hdStep]
          exact step Set.inter_subset_left Set.inter_subset_left
            (fun _ hx' _ hy' => by
              obtain ⟨_, h1⟩ := hx'.2
              obtain ⟨_, h2⟩ := hy'.2
              rw [h1, h2]
              rfl)
            ⟨hx, a, hax⟩ ⟨hy, b, hby⟩

/-- **Exact 3-bit-per-round classical simulation of silent half-duplex protocols**
[HooverImpagliazzoMihajlinSmal2018]: `Protocol.ecomplexity R A B ≤ 3 * hdSilentComplexity R A B`. -/
theorem ecomplexity_le_three_mul_hdSilentComplexity {X Y Z : Type*} [Nonempty Z]
    (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) :
    Protocol.ecomplexity R A B ≤ 3 * hdSilentComplexity R A B := by
  by_cases htop : hdSilentComplexity R A B = ⊤
  · rw [htop, ENat.mul_top (by decide : (3 : ℕ∞) ≠ 0)]
    exact le_top
  · set r := (hdSilentComplexity R A B).toNat
    have hr_eq : (r : ℕ∞) = hdSilentComplexity R A B := ENat.natCast_toNat htop
    have hnot : ¬ ((r + 1 : ℕ) : ℕ∞) ≤ hdSilentComplexity R A B := by
      rw [← hr_eq, Nat.cast_le]
      omega
    rw [le_hdSilentComplexity_iff] at hnot
    push Not at hnot
    obtain ⟨r', sA, sB, hsol, hlt⟩ := hnot
    have hr'_le : r' ≤ r := by
      have : r' < r + 1 := Nat.cast_lt.mp hlt
      omega
    let p := protocolOfHDOn sA sB A B
    have hp : p.Solves R A B := fun x hx y hy => by
      rw [run_protocolOfHDOn sA sB A B (fun x' hx' y' hy' => (hsol x' hx' y' hy').1) x hx y hy]
      exact (hsol x hx y hy).2
    rw [← hr_eq]
    calc Protocol.ecomplexity R A B ≤ p.depth := Protocol.ecomplexity_le_depth hp
      _ ≤ (3 * r' : ℕ) := Nat.cast_le.mpr (depth_protocolOfHDOn_le sA sB A B)
      _ ≤ (3 * r : ℕ) := Nat.cast_le.mpr (Nat.mul_le_mul_left 3 hr'_le)
      _ = 3 * (r : ℕ∞) := by
          push_cast
          rfl

/-- **Weak silent half-duplex KRW composition conjecture** [HooverImpagliazzoMihajlinSmal2018]:
there exist `ε > 0` and `c : ℝ` such that for all surjective `f : BooleanFunction m` (`1 ≤ m`) and
`g : BooleanFunction k` (`1 ≤ k`),
`hd(KW_f) + ε * hd(KW_g) ≤ hd(KW_{f ⋄ g}) + c`. -/
@[expose] def WeakHDSilentKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
    1 ≤ m → 1 ≤ k → Function.Surjective f → Function.Surjective g →
    ((hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat : ℝ) +
        ε * ((hdSilentComplexity DiffersAt {x | g x = true} {y | g y = false}).toNat : ℝ) ≤
      ((hdSilentComplexity DiffersAt {x | (f ⋄ g) x = true}
          {y | (f ⋄ g) y = false}).toNat : ℝ) + c

private theorem hdSilentComplexity_kw_ne_top {m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction m) :
    hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false} ≠ ⊤ := by
  have : NeZero m := ⟨by omega⟩
  have h1 := hdSilentComplexity_le_ecomplexity DiffersAt {x | f x = true} {y | f y = false}
  rw [← formulaDepth_eq_ecomplexity f] at h1
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1

private theorem formulaDepth_le_three_mul_hdSilent {m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction m) :
    formulaDepth f ≤
      3 * (hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat := by
  have : NeZero m := ⟨by omega⟩
  have h := ecomplexity_le_three_mul_hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}
  rw [← formulaDepth_eq_ecomplexity f,
    ← ENat.natCast_toNat (hdSilentComplexity_kw_ne_top hm f)] at h
  exact_mod_cast h

private theorem hdSilent_le_formulaDepth {m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction m) :
    (hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat ≤ formulaDepth f := by
  have : NeZero m := ⟨by omega⟩
  have h := hdSilentComplexity_le_ecomplexity DiffersAt {x | f x = true} {y | f y = false}
  rw [← formulaDepth_eq_ecomplexity f,
    ← ENat.natCast_toNat (hdSilentComplexity_kw_ne_top hm f)] at h
  exact Nat.cast_le.mp h

private theorem hdSilentComplexity_iterBlockCompose_ge {m : ℕ} (hm_pos : 1 ≤ m)
    {f : BooleanFunction m} (hfsurj : Function.Surjective f) {ε c : ℝ}
    (hstep : ∀ {m' k : ℕ} (f' : BooleanFunction m') (g : BooleanFunction k),
      1 ≤ m' → 1 ≤ k → Function.Surjective f' → Function.Surjective g →
      ((hdSilentComplexity DiffersAt {x | f' x = true} {y | f' y = false}).toNat : ℝ) +
          ε * ((hdSilentComplexity DiffersAt {x | g x = true} {y | g y = false}).toNat : ℝ) ≤
        ((hdSilentComplexity DiffersAt {x | (f' ⋄ g) x = true}
            {y | (f' ⋄ g) y = false}).toNat : ℝ) + c) :
    ∀ j : ℕ, (j : ℝ) *
      (ε * ((hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat : ℝ) - c) ≤
      ((hdSilentComplexity DiffersAt {x | iterBlockCompose f (j + 1) x = true}
        {y | iterBlockCompose f (j + 1) y = false}).toNat : ℝ)
  | 0 => by
      simp only [Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
  | j + 1 => by
      have ih := hdSilentComplexity_iterBlockCompose_ge hm_pos hfsurj hstep j
      have h1 := hstep (iterBlockCompose f (j + 1)) f (Nat.one_le_pow (j + 1) _ hm_pos) hm_pos
        (surjective_iterBlockCompose hfsurj (j + 1)) hfsurj
      change _ + _ ≤ ((hdSilentComplexity DiffersAt
        {x | iterBlockCompose f (j + 1 + 1) x = true}
        {y | iterBlockCompose f (j + 1 + 1) y = false}).toNat : ℝ) + c at h1
      cast_linarith

/-- **Conditional separation `P ⊄ NC¹` from `WeakHDSilentKRWConjecture`**
[HooverImpagliazzoMihajlinSmal2018]: `krwLang ∈ P encBits` lies outside `NC 1`. -/
theorem exists_mem_P_notMem_NC_one_of_weakHDSilentKRW (h : WeakHDSilentKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 := by
  refine ⟨krwLang, krwLang_mem_P, ?_⟩
  obtain ⟨ε, hε, c, hstep⟩ := h
  obtain ⟨M₀, hM₀⟩ := exists_hard_function_formulaDepth
  refine notMem_NC_one_of_depth_amplification krwLang (α := ε / 6) (β := 2) (c := c) (by positivity)
    fun M => ?_
  set t := max (max 5 M₀) (M + 3)
  have ht5 : 5 ≤ t := (le_max_left 5 M₀).trans (le_max_left _ _)
  have htM₀ : M₀ ≤ 2 ^ t :=
    ((le_max_right 5 M₀).trans (le_max_left _ _)).trans (Nat.le_of_lt t.lt_two_pow_self)
  set n := 2 ^ (2 ^ t + 1)
  have ⟨hn2, hm_eq, hk_ge, hlogn⟩ :
      2 ≤ n ∧ krwBlockSize n = 2 ^ t ∧ t - 1 ≤ krwDepthParam n ∧ Nat.log 2 n = 2 ^ t + 1 :=
    krw_params_two_pow ht5
  obtain ⟨f, hfsurj, hfd⟩ := exists_hard_surjective_two_pow hM₀ ht5 htM₀
  have hhd_f : (2 ^ t : ℝ) / 6 ≤
      ((hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat : ℝ) := by
    have h3 := formulaDepth_le_three_mul_hdSilent (Nat.one_le_two_pow (n := t)) f
    cast_linarith
  have hk_pos : 1 ≤ krwDepthParam n := le_trans (by omega) hk_ge
  have h2t_gt : M < 2 ^ t := lt_of_lt_of_le (by omega) (Nat.le_of_lt t.lt_two_pow_self)
  have hk_gt : M < krwDepthParam n - 1 :=
    lt_of_lt_of_le (by omega : M < t - 1 - 1) (Nat.sub_le_sub_right hk_ge 1)
  refine ⟨n, krwDepthParam n - 1, (2 ^ t : ℝ), by exact_mod_cast h2t_gt,
    by exact_mod_cast hk_gt, ?_, ?_⟩
  · rw [hlogn]
    have h2le : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
    cast_linarith
  · have hiter := hdSilentComplexity_iterBlockCompose_ge (Nat.one_le_two_pow (n := t))
      hfsurj hstep (krwDepthParam n - 1)
    rw [Nat.sub_add_cancel hk_pos] at hiter
    have hhd_le_fd : ((hdSilentComplexity DiffersAt
        {x | iterBlockCompose f (krwDepthParam n) x = true}
        {y | iterBlockCompose f (krwDepthParam n) y = false}).toNat : ℝ) ≤
        (formulaDepth (iterBlockCompose f (krwDepthParam n)) : ℝ) := by
      exact_mod_cast hdSilent_le_formulaDepth (Nat.one_le_pow _ _ Nat.one_le_two_pow)
        (iterBlockCompose f (krwDepthParam n))
    have hslice_le : ∀ (m' : ℕ) (_ : krwBlockSize n = m') (g : BooleanFunction m'),
        formulaDepth (iterBlockCompose g (krwDepthParam n)) ≤ formulaDepth (krwSlice n) := by
      rintro _ rfl g
      exact formulaDepth_iterBlockCompose_le_krwSlice hn2 g
    have hrest : (formulaDepth (iterBlockCompose f (krwDepthParam n)) : ℝ) ≤
        (formulaDepth (krwLang.slice n) : ℝ) := by
      simpa only [krwLang, Language.slice_ofSlices] using
        (Nat.cast_le (α := ℝ)).mpr (hslice_le _ hm_eq f)
    have hstep_le : (ε / 6) * (2 ^ t : ℝ) - c ≤
        ε * ((hdSilentComplexity DiffersAt {x | f x = true} {y | f y = false}).toNat : ℝ) - c := by
      have := mul_le_mul_of_nonneg_left hhd_f hε.le
      linarith
    exact (mul_le_mul_of_nonneg_left hstep_le (Nat.cast_nonneg _)).trans
      ((hiter.trans hhd_le_fd).trans hrest)

/-! #### Exact `2 * r`-round silent half-duplex protocol for `KW_{parity (3 ^ r)}` (HIMS 2018) -/

private def thirdIndex {r : ℕ} (b : Fin 3) (j : Fin (3 ^ r)) : Fin (3 ^ (r + 1)) :=
  ⟨b.val * 3 ^ r + j.val, by
    have hpow : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ']
    have hb := b.isLt
    have hj := j.isLt
    nlinarith⟩

private def thirdSlice {r : ℕ} (x : BitString (3 ^ (r + 1))) (b : Fin 3) : BitString (3 ^ r) :=
  fun j => x (thirdIndex b j)

private theorem parity_three_pow_succ {r : ℕ} (x : BitString (3 ^ (r + 1))) :
    parity (3 ^ (r + 1)) x =
      ((parity (3 ^ r) (thirdSlice x 0) ^^ parity (3 ^ r) (thirdSlice x 1)) ^^
        parity (3 ^ r) (thirdSlice x 2)) := by
  have heq : parity (3 ^ (r + 1)) x =
      parity 3 (fun b : Fin 3 => parity (3 ^ r) (thirdSlice x b)) := by
    simp only [parity, parityOn_eq_sum]
    let e : Fin 3 × Fin (3 ^ r) ≃ Fin (3 ^ (r + 1)) :=
      finProdFinEquiv.trans (finCongr (by rw [pow_succ']))
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv e _ _ fun ⟨b, j⟩ => ?_
    dsimp only [thirdSlice, thirdIndex]
    congr 1
    apply Fin.ext
    simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  rw [heq]
  simp only [parity, parityOn_eq_sum, Fin.sum_univ_three, Bool.add_eq_xor]

private def hdMap {W Z Z' : Type*} (f : Z → Z') :
    ∀ {r : ℕ}, HDStrategy W Z r → HDStrategy W Z' r
  | 0, .leaf out => .leaf (f ∘ out)
  | _ + 1, .node act next => .node act fun obs => hdMap f (next obs)

private def hdComap {W W' Z : Type*} (g : W' → W) :
    ∀ {r : ℕ}, HDStrategy W Z r → HDStrategy W' Z r
  | 0, .leaf out => .leaf (out ∘ g)
  | _ + 1, .node act next => .node (act ∘ g) fun obs => hdComap g (next obs)

private theorem hdRun_hdMap_hdComap {X X' Y Y' Z Z' : Type*}
    (f : Z → Z') (gA : X' → X) (gB : Y' → Y) :
    ∀ {r : ℕ} (sA : HDStrategy X Z r) (sB : HDStrategy Y Z r) (x : X') (y : Y'),
      hdRun (hdMap f (hdComap gA sA)) (hdMap f (hdComap gB sB)) x y =
        (f (hdRun sA sB (gA x) (gB y)).1, f (hdRun sA sB (gA x) (gB y)).2)
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node _ nextA, .node _ nextB, x, y =>
      hdRun_hdMap_hdComap f gA gB (nextA _) (nextB _) x y

/-- Shared round-2 continuation for `parityThreePowHD`: on `.sil`, listen and route to `sub 0`;
on `.got other1`, send `p1 w ^^ other1` and branch between `sub 2` / `sub 1`; on `.sent`, listen
so a round-1 collision `(.sent, .sent)` yields `.sil` and routes both players to `sub 0`. -/
private def round2Strat {r : ℕ}
    (sub : Fin 3 → HDStrategy (BitString (3 ^ (r + 1))) (Fin (3 ^ (r + 1))) (2 * r))
    (p1 : BitString (3 ^ (r + 1)) → Bool) :
    HDObs → HDStrategy (BitString (3 ^ (r + 1))) (Fin (3 ^ (r + 1))) (2 * r + 1)
  | .sil => .node (fun _ => .recv) (fun _ => sub 0)
  | .got other1 =>
      .node (fun w => .send (p1 w ^^ other1))
        (fun _ => hdCond (fun w => p1 w ^^ other1) (sub 2) (sub 1))
  | .sent =>
      .node (fun _ => .recv) fun obs2 =>
        match obs2 with
        | .sil => sub 0
        | .got true => sub 1
        | _ => sub 2

/-- Recursive `2 * r`-round silent half-duplex strategy pair for `KW_{parity (3 ^ r)}`
[HooverImpagliazzoMihajlinSmal2018]: Alice and Bob recursively locate a differing third in
exactly `2` synchronous rounds per level. -/
private def parityThreePowHD :
    (r : ℕ) → HDStrategy (BitString (3 ^ r)) (Fin (3 ^ r)) (2 * r) ×
      HDStrategy (BitString (3 ^ r)) (Fin (3 ^ r)) (2 * r)
  | 0 => (.leaf fun _ => ⟨0, Nat.zero_lt_one⟩, .leaf fun _ => ⟨0, Nat.zero_lt_one⟩)
  | r + 1 =>
      let prev := parityThreePowHD r
      let subA (b : Fin 3) : HDStrategy (BitString (3 ^ (r + 1))) (Fin (3 ^ (r + 1))) (2 * r) :=
        hdMap (thirdIndex b) (hdComap (fun x => thirdSlice x b) prev.1)
      let subB (b : Fin 3) : HDStrategy (BitString (3 ^ (r + 1))) (Fin (3 ^ (r + 1))) (2 * r) :=
        hdMap (thirdIndex b) (hdComap (fun y => thirdSlice y b) prev.2)
      let p0 (w : BitString (3 ^ (r + 1))) : Bool := parity (3 ^ r) (thirdSlice w 0)
      let p1 (w : BitString (3 ^ (r + 1))) : Bool := parity (3 ^ r) (thirdSlice w 1)
      (.node (fun x => if p0 x then .recv else .send (p1 x)) (round2Strat subA p1),
       .node (fun y => if p0 y then .send (p1 y) else .recv) (round2Strat subB p1))

private theorem parityThreePowHD_solves :
    ∀ (r : ℕ) (x y : BitString (3 ^ r)),
      parity (3 ^ r) x ≠ parity (3 ^ r) y →
      (hdRun (parityThreePowHD r).1 (parityThreePowHD r).2 x y).1 =
        (hdRun (parityThreePowHD r).1 (parityThreePowHD r).2 x y).2 ∧
      DiffersAt x y (hdRun (parityThreePowHD r).1 (parityThreePowHD r).2 x y).1
  | 0, x, y, hne => by
      refine ⟨rfl, ?_⟩
      simp only [parityThreePowHD, hdRun, differsAt_iff]
      intro h0
      apply hne
      congr 1
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
        have hlt := i.isLt
        simp only [pow_zero] at hlt
        omega)
      rw [hi, h0]
  | r + 1, x, y, hne => by
      have hpx := parity_three_pow_succ x
      have hpy := parity_three_pow_succ y
      let sA (j : Fin 3) :=
        hdMap (thirdIndex j) (hdComap (fun z => thirdSlice z j) (parityThreePowHD r).1)
      let sB (j : Fin 3) :=
        hdMap (thirdIndex j) (hdComap (fun z => thirdSlice z j) (parityThreePowHD r).2)
      have hsub (j : Fin 3)
          (hj : parity (3 ^ r) (thirdSlice x j) ≠ parity (3 ^ r) (thirdSlice y j)) :
          (hdRun (sA j) (sB j) x y).1 = (hdRun (sA j) (sB j) x y).2 ∧
            DiffersAt x y (hdRun (sA j) (sB j) x y).1 := by
        rw [hdRun_hdMap_hdComap]
        obtain ⟨hag, hdiff⟩ := parityThreePowHD_solves r (thirdSlice x j) (thirdSlice y j) hj
        exact ⟨congrArg (thirdIndex j) hag, hdiff⟩
      set b := parity (3 ^ r) (thirdSlice x 1) ^^ parity (3 ^ r) (thirdSlice y 1)
      have hmatch
          (f : Fin 3 → HDStrategy (BitString (3 ^ (r + 1))) (Fin (3 ^ (r + 1))) (2 * r)) :
          (match HDObs.got b with | .sil => f 0 | .got true => f 1 | _ => f 2) =
            f (if b then 1 else 2) := by
        cases b <;> rfl
      have hdiag (F : Bool → Bool → Fin (3 ^ (r + 1)) × Fin (3 ^ (r + 1))) :
          cond b (F b true) (F b false) = cond b (F true true) (F false false) := by
        cases b <;> rfl
      have hcond_step (heq0 : parity (3 ^ r) (thirdSlice x 0) = parity (3 ^ r) (thirdSlice y 0))
          {res : Fin (3 ^ (r + 1)) × Fin (3 ^ (r + 1))}
          (hres : res = cond b (hdRun (sA 1) (sB 1) x y) (hdRun (sA 2) (sB 2) x y)) :
          res.1 = res.2 ∧ DiffersAt x y res.1 := by
        rw [hres]
        cases hb : b
        · refine hsub 2 fun heq2 => hne ?_
          have heq1 : parity (3 ^ r) (thirdSlice x 1) = parity (3 ^ r) (thirdSlice y 1) := by
            cases h1 : parity (3 ^ r) (thirdSlice x 1) <;>
              cases h2 : parity (3 ^ r) (thirdSlice y 1) <;> simp_all [b]
          rw [hpx, hpy, heq0, heq1, heq2]
        · refine hsub 1 fun heq1 => ?_
          simp only [b, heq1, Bool.xor_self, Bool.false_eq_true] at hb
      cases ha0 : parity (3 ^ r) (thirdSlice x 0) <;> cases hb0 : parity (3 ^ r) (thirdSlice y 0)
      · simp only [parityThreePowHD, round2Strat, hdRun, ha0, hb0, Bool.false_eq_true, ↓reduceIte,
          hdStep]
        refine hcond_step (ha0.trans hb0.symm) ?_
        have hcomm :
            (parity (3 ^ r) (thirdSlice y 1) ^^ parity (3 ^ r) (thirdSlice x 1)) = b :=
          Bool.xor_comm _ _
        change hdRun
          (match HDObs.got (parity (3 ^ r) (thirdSlice y 1) ^^ parity (3 ^ r) (thirdSlice x 1)) with
            | .sil => sA 0 | .got true => sA 1 | _ => sA 2)
          (hdCond (fun z => parity (3 ^ r) (thirdSlice z 1) ^^ parity (3 ^ r) (thirdSlice x 1))
            (sB 2) (sB 1)) x y = _
        rw [hcomm, hmatch sA]
        refine (hdRun_hdCond_right
          (fun z => parity (3 ^ r) (thirdSlice z 1) ^^ parity (3 ^ r) (thirdSlice x 1))
          (sA (if b then 1 else 2)) (sB 2) (sB 1) x y).trans ?_
        rw [hcomm]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hdiag fun b₁ b₂ => hdRun (sA (if b₁ then 1 else 2)) (sB (if b₂ then 1 else 2)) x y
      · simp only [parityThreePowHD, round2Strat, hdRun, ha0, hb0, Bool.false_eq_true, ↓reduceIte,
          hdStep]
        exact hsub 0 (by simp [ha0, hb0])
      · simp only [parityThreePowHD, round2Strat, hdRun, ha0, hb0, Bool.false_eq_true, ↓reduceIte,
          hdStep]
        exact hsub 0 (by simp [ha0, hb0])
      · simp only [parityThreePowHD, round2Strat, hdRun, ha0, hb0, ↓reduceIte, hdStep]
        refine hcond_step (ha0.trans hb0.symm) ?_
        change hdRun
          (hdCond (fun z => parity (3 ^ r) (thirdSlice z 1) ^^ parity (3 ^ r) (thirdSlice y 1))
            (sA 2) (sA 1))
          (match HDObs.got b with | .sil => sB 0 | .got true => sB 1 | _ => sB 2) x y = _
        rw [hmatch sB]
        exact (hdRun_hdCond_left
          (fun z => parity (3 ^ r) (thirdSlice z 1) ^^ parity (3 ^ r) (thirdSlice y 1))
          (sA 2) (sA 1) (sB (if b then 1 else 2)) x y).trans
          (by
            simpa only [Bool.false_eq_true, ↓reduceIte] using
              hdiag fun b₁ b₂ => hdRun (sA (if b₂ then 1 else 2)) (sB (if b₁ then 1 else 2)) x y)

/-- **HIMS (2018) Exact `2 * r`-Round Silent Half-Duplex Protocol for `KW_{parity (3 ^ r)}`**
[HooverImpagliazzoMihajlinSmal2018]: strictly beats classical `formulaDepth (parity (3 ^ r)) ≥
⌈2 r log₂ 3⌉` for every `r ≥ 1` (e.g., `2` rounds vs classical `4` bits at `r = 1`). -/
theorem hdSilentComplexity_kwParity_three_pow_le (r : ℕ) :
    hdSilentComplexity DiffersAt
      {x : BitString (3 ^ r) | parity (3 ^ r) x = true}
      {y : BitString (3 ^ r) | parity (3 ^ r) y = false} ≤ ((2 * r : ℕ) : ℕ∞) :=
  hdSilentComplexity_le (sA := (parityThreePowHD r).1) (sB := (parityThreePowHD r).2)
    fun x hx y hy => parityThreePowHD_solves r x y (by
      rw [hx, hy]
      decide)

/-- Concrete strict separation between silent half-duplex and classical KW complexity on `parity 3`:
`hdSilentComplexity (KW_{parity 3}) ≤ 2 < 4 ≤ formulaDepth (parity 3)`. -/
theorem hdSilentComplexity_kwParity_three_lt_formulaDepth :
    hdSilentComplexity DiffersAt
      {x : BitString 3 | parity 3 x = true} {y : BitString 3 | parity 3 y = false} <
      (formulaDepth (parity 3) : ℕ∞) := by
  have hhd : hdSilentComplexity DiffersAt
      {x : BitString 3 | parity 3 x = true} {y : BitString 3 | parity 3 y = false} ≤
      ((2 : ℕ) : ℕ∞) :=
    hdSilentComplexity_kwParity_three_pow_le 1
  have hcl : 4 ≤ formulaDepth (parity 3) := by
    have h := clog_sq_le_formulaDepth_parity 3
    have h4 : 4 ≤ Nat.clog 2 (3 ^ 2) := by decide
    exact h4.trans h
  calc hdSilentComplexity DiffersAt
        {x : BitString 3 | parity 3 x = true} {y : BitString 3 | parity 3 y = false}
      ≤ ((2 : ℕ) : ℕ∞) := hhd
    _ < ((4 : ℕ) : ℕ∞) := by decide
    _ ≤ (formulaDepth (parity 3) : ℕ∞) := Nat.cast_le.mpr hcl

end HalfDuplex

/-! ### Unconditional `c ≥ 1` additive slack witness for `KRWConjecture` -/

section KRWSlackWitness

/-- **Unconditional `c ≥ 1` additive slack witness on `parity 3 ⋄ parity 5 = parity 15`:**
`formulaDepth (parity 3) ≥ 4` (`3^2 = 9 > 8`), `formulaDepth (parity 5) ≥ 5` (`5^2 = 25 > 16`),
and `formulaDepth (parity 15) ≤ 2 * ⌈log₂ 15⌉ = 8`, so
`formulaDepth (parity 3 ⋄ parity 5) + 1 ≤ formulaDepth (parity 3) + formulaDepth (parity 5)`. -/
theorem parity_three_five_formulaDepth_slack :
    formulaDepth (parity 3 ⋄ parity 5) + 1 ≤
      formulaDepth (parity 3) + formulaDepth (parity 5) := by
  have h3 : 4 ≤ formulaDepth (parity 3) :=
    (by decide : 4 ≤ Nat.clog 2 (3 ^ 2)).trans (clog_sq_le_formulaDepth_parity 3)
  have h5 : 5 ≤ formulaDepth (parity 5) :=
    (by decide : 5 ≤ Nat.clog 2 (5 ^ 2)).trans (clog_sq_le_formulaDepth_parity 5)
  have h15 : formulaDepth (parity 3 ⋄ parity 5) ≤ 8 := by
    rw [blockCompose_parity]
    have hle := formulaDepth_parity_le_two_mul_clog 15
    have h8 : 2 * Nat.clog 2 15 ≤ 8 := by decide
    exact hle.trans h8
  omega

/-- Any additive slack constant `c : ℕ` witnessing `KRWConjecture` must satisfy `1 ≤ c` (refuting
strict zero-slack additivity `c = 0`). -/
theorem one_le_of_krwConjecture_witness {c : ℕ}
    (hc : ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
      Function.Surjective f → Function.Surjective g →
      formulaDepth f + formulaDepth g ≤ formulaDepth (f ⋄ g) + c) :
    1 ≤ c := by
  have h3surj : Function.Surjective (parity 3) :=
    surjective_of_pos_formulaDepth
      (lt_of_lt_of_le (by decide : 0 < 4)
        ((by decide : 4 ≤ Nat.clog 2 (3 ^ 2)).trans (clog_sq_le_formulaDepth_parity 3)))
  have h5surj : Function.Surjective (parity 5) :=
    surjective_of_pos_formulaDepth
      (lt_of_lt_of_le (by decide : 0 < 5)
        ((by decide : 5 ≤ Nat.clog 2 (5 ^ 2)).trans (clog_sq_le_formulaDepth_parity 5)))
  have hbound := hc (parity 3) (parity 5) h3surj h5surj
  have hslack := parity_three_five_formulaDepth_slack
  omega

end KRWSlackWitness

end Cslib.Communication
