/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# The Asymmetric `q`-DBDHI Hardness Assumption

This module defines the `q`-Decisional Bilinear Diffie–Hellman Inversion (`q`-DBDHI) hardness
assumption for an asymmetric `PairingGroupFamily`, novel to this library and inspired by the
symmetric `q`-DBDHI assumption of [DodisYampolskiy2005] (Section 3.2 and Section 4.2).

## Main definitions

- `Cslib.Crypto.PairingGroupFamily.QDBDHIInput`
- `Cslib.Crypto.PairingGroupFamily.powersEnc`
- `Cslib.Crypto.PairingGroupFamily.encQDBDHIInput`
- `Cslib.Crypto.PairingGroupFamily.QDBDHIDistinguisher`
- `Cslib.Crypto.PairingGroupFamily.QDBDHIDistinguisher.IsPPT`
- `Cslib.Crypto.PairingGroupFamily.qDbdhiRealGame`
- `Cslib.Crypto.PairingGroupFamily.qDbdhiRandomGame`
- `Cslib.Crypto.PairingGroupFamily.QDBDHI`
-/

public section

open Turing.MultiTapeTM Cslib.Probability

namespace Cslib.Crypto.PairingGroupFamily

/-- Input provided to a `q`-DBDHI distinguisher over an asymmetric pairing group family `P`. -/
structure QDBDHIInput (P : PairingGroupFamily) where
  /-- The security parameter. -/
  secParam : ℕ
  /-- The public group description. -/
  groupParameters : P.G₀.Desc
  /-- The list `[g₀, α • g₀, ..., α^(degree n) • g₀]` in `G₀`. -/
  powers₀ : List (P.G₀.Carrier groupParameters)
  /-- The element `α • g₁` in `G₁`. -/
  leftOne : P.G₁.Carrier groupParameters
  /-- The challenge element in `GT` (`α⁻¹ • gT` in the real game, uniform in the random game). -/
  targetChallenge : P.GT.Carrier groupParameters

/-- Binary bit-string embedding of `P.G₀` elements used inside `encQDBDHIInput`. -/
abbrev powersEnc (P : PairingGroupFamily) (d : P.G₀.Desc) :
    P.G₀.Carrier d ↪ List Bool :=
  ⟨P.G₀.encode d, P.G₀.encode_injective d⟩

/-- Structured polynomial-time encoding of `QDBDHIInput P`. -/
enc_structure encQDBDHIInput (P : PairingGroupFamily) : QDBDHIInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  powers₀ : (encList (powersEnc P groupParameters)) using
    ((encList (powersEnc P groupParameters)).injective),
  leftOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  targetChallenge : (P.GT.encode groupParameters) using (P.GT.encode_injective groupParameters)

/-- Projecting `powers₀` from `QDBDHIInput` as a list of encoded group words is computable in
polynomial time. -/
theorem encQDBDHIInput_powers₀_bits (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x => x.powers₀.map (P.G₀.encode x.groupParameters))
      P.encQDBDHIInput (encList encBits) := by
  refine (encQDBDHIInput_powers₀_polyTime P ComputableInPolyTime.id').of_enc_eq fun x => ?_
  simp [encList, powersEnc, List.flatMap_map, Function.comp_def]

/-- Type of distinguishers for the `q`-DBDHI assumption over `P`. -/
abbrev QDBDHIDistinguisher (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → List (P.G₀.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d →
    ProbComp Bool

/-- A `q`-DBDHI distinguisher is PPT if it runs in probabilistic polynomial time on
`encQDBDHIInput`. -/
@[expose] def QDBDHIDistinguisher.IsPPT {P : PairingGroupFamily}
    (D : P.QDBDHIDistinguisher) : Prop :=
  Cslib.Probability.IsPPTOn P.encQDBDHIInput encBool
    (fun x : QDBDHIInput P =>
      D x.secParam x.groupParameters x.powers₀ x.leftOne x.targetChallenge)

/-- The real `q`-DBDHI experiment, where the challenge element in `GT` is `α⁻¹ • gT`
(using Lean's convention `0⁻¹ = 0` in `ZMod q` when `α = 0`). -/
@[expose] noncomputable def qDbdhiRealGame (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (D : P.QDBDHIDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
  ProbComp.eval (D n d powers₀ (α • P.G₁.generator d) (α⁻¹ • P.GT.generator d))

/-- The random `q`-DBDHI experiment, where the challenge element in `GT` is `β • gT` for an
independent uniform scalar `β`. -/
@[expose] noncomputable def qDbdhiRandomGame (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (D : P.QDBDHIDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
  ProbComp.eval (D n d powers₀ (α • P.G₁.generator d) (β • P.GT.generator d))

/-- The `q`-Decisional Bilinear Diffie–Hellman Inversion (`q`-DBDHI) assumption over an asymmetric
pairing group family `P`, parameterized by a degree bound `degree : ℕ → ℕ` and arbitrary parameter
law `setup : ℕ → PMF P.G₀.Desc`. This asymmetric formulation is novel to this library.

**Relation to standard assumptions & plausibility:** [DodisYampolskiy2005] (Section 3.2 and
Section 4.2, pp. 417–421) state symmetric `q`-DBDHI over a single source group `G₀ = G₁` with
efficient parameter generation and `α ← (ZMod q)ˣ`. When `G₀ = G₁`, `setup` is efficient, and
`1 / q` is negligible, this definition specializes to symmetric `q`-DBDHI up to the single point
`α = 0`, where `qDbdhiRealGame` uses `ZMod q`'s inversion convention `0⁻¹ = 0` (`0⁻¹ • gT = 0`).
For asymmetric families, exposing `[g₀, α • g₀, ..., α^(degree n) • g₀]` only in `G₀` and a single
linear term `α • g₁` in `G₁` avoids exposing higher powers of `α` in `G₁` while keeping `q`-DBDHI
plausible in the generic bilinear group model (no bilinear pairing of `α^i • g₀` and `g₁` or
`α • g₁` yields `α⁻¹ • gT`). -/
@[expose] def QDBDHI (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  Game.Indistinguishable (P.qDbdhiRealGame degree setup) (P.qDbdhiRandomGame degree setup)
    QDBDHIDistinguisher.IsPPT

end Cslib.Crypto.PairingGroupFamily
