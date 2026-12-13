/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# The novel word-level Decision `ℓ`-BDHI assumption (`DecisionBDHIHard`)

This module defines the word-level Decision `ℓ`-Bilinear Diffie–Hellman Inversion
(`DecisionBDHIHard`) assumption for Sakai–Kasahara identity-based encryption over an asymmetric
pairing family `P : PairingGroupFamily`, reusing the generator power table
`Cslib.Crypto.BonehBoyenSig.qsdhPowers`.

`DecisionBDHIHard` is **novel to this library**: no implication in either direction between it and
textbook decisional `ℓ`-BDHI (Boneh–Boyen 2004 / Chen–Cheng 2005) is formalized here; see the
docstring of `DecisionBDHIHard` and `manual/programs-crypto-and-probability/assumptions.md` for
the full comparison and plausibility discussion.

## Main definitions

* `Cslib.Crypto.SakaiKasaharaIBE.BDHIInput`, `Cslib.Crypto.SakaiKasaharaIBE.encBDHIInput`,
  `Cslib.Crypto.SakaiKasaharaIBE.BDHIAdversary`,
  `Cslib.Crypto.SakaiKasaharaIBE.BDHIAdversary.IsPPT`: word-level Decision `ℓ`-BDHI instance
  bundle, `enc_structure` bit-string encoding, and uniform strict-PPT distinguisher interface.
* `Cslib.Crypto.SakaiKasaharaIBE.bdhiRealGame`, `Cslib.Crypto.SakaiKasaharaIBE.bdhiRandomGame`,
  `Cslib.Crypto.SakaiKasaharaIBE.DecisionBDHIHard`: the real and random Decision `ℓ`-BDHI games
  and the novel asymptotic hardness assumption.
-/

public section

namespace Cslib.Crypto.SakaiKasaharaIBE

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### The novel Decision `ℓ`-BDHI assumption -/

/-- A word-level Decision `ℓ`-BDHI challenge instance
`(d, [g₀, α•g₀, …, α^deg•g₀], α•g₁, r•g₁, candWord)`, whose fields are encoded in declaration
order as the framed nested pair `(desc, (g₁Powers, (uWord, (wWord, candWord))))` by
`encBDHIInput`. -/
structure BDHIInput (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded power table `[g₀, α • g₀, …, α ^ deg • g₀]` in `G₀`. -/
  g₁Powers : List (List Bool)
  /-- Encoded companion element `α • g₁` in `G₁`. -/
  uWord : List Bool
  /-- Encoded challenge base `r • g₁` in `G₁`. -/
  wWord : List Bool
  /-- Encoded challenge candidate word in `GT`. -/
  candWord : List Bool

/-- Encoding of `BDHIInput P`: `desc` under `P.G₀.encDesc`, `g₁Powers` under `encList encBits`, and
`uWord`, `wWord`, and `candWord` under `encBits`, framed as the nested pair
`(desc, (g₁Powers, (uWord, (wWord, candWord))))` in declaration order. -/
enc_structure encBDHIInput (P : PairingGroupFamily) : BDHIInput P where
  desc : P.G₀.encDesc,
  g₁Powers : (encList encBits),
  uWord : encBits,
  wWord : encBits,
  candWord : encBits

/-- Word-level Decision `ℓ`-BDHI distinguisher interface. -/
abbrev BDHIAdversary (P : PairingGroupFamily) := ℕ → BDHIInput P → ProbComp Bool

/-- Uniform strict-PPT predicate on Decision `ℓ`-BDHI distinguishers. -/
@[expose] def BDHIAdversary.IsPPT {P : PairingGroupFamily} (A : BDHIAdversary P) : Prop :=
  IsPPTOn (encProd encUnary (encBDHIInput P)) encBool (fun input => A input.1 input.2)

/-- Real Decision `ℓ`-BDHI game: `candWord = encode d ((r * α⁻¹) • gT)` for uniform
`α, r : ZMod q`. -/
@[expose] noncomputable def bdhiRealGame (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : BDHIAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let r ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let inp : BDHIInput P :=
    ⟨d, BonehBoyenSig.qsdhPowers P d (deg n) α, P.G₁.encode d (α • P.G₁.generator d),
      P.G₁.encode d (r • P.G₁.generator d), P.GT.encode d ((r * α⁻¹) • P.GT.generator d)⟩
  ProbComp.eval (adversary n inp)

/-- Ideal (random) Decision `ℓ`-BDHI game: `candWord = encode d (z • gT)` for independent uniform
`α, r, z : ZMod q`. -/
@[expose] noncomputable def bdhiRandomGame (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : BDHIAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let r ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let z ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let inp : BDHIInput P :=
    ⟨d, BonehBoyenSig.qsdhPowers P d (deg n) α, P.G₁.encode d (α • P.G₁.generator d),
      P.G₁.encode d (r • P.G₁.generator d), P.GT.encode d (z • P.GT.generator d)⟩
  ProbComp.eval (adversary n inp)

/-- The word-level Decision `ℓ`-Bilinear Diffie–Hellman Inversion (`ℓ`-BDHI) assumption for a
pairing family `P` and setup law `setup`: for every polynomially bounded degree schedule `deg`
with `1 ≤ deg n`, every uniform strict-PPT distinguisher has negligible advantage between
`bdhiRealGame` and `bdhiRandomGame`. This is novel to this library and is a hypothesis, not a
theorem.

Standard decisional `ℓ`-BDHI (Boneh and Boyen, EUROCRYPT 2004; Chen and Cheng, IMA 2005) asks a
PPT adversary, over an efficiently generated symmetric pairing (`G₀ = G₁`), to distinguish
`(g, α • g, …, α ^ ℓ • g, α⁻¹ • gT)` (with nonzero `α ← (ZMod q)ˣ`) from
`(g, α • g, …, α ^ ℓ • g, z • gT)`. No implication in either direction between standard decisional
`ℓ`-BDHI and `DecisionBDHIHard` is formalized here, and the masking/asymmetric differences below
remain unestablished in this library. The definition is plausible relative to standard `ℓ`-BDHI
for four reasons accounting for its differences from the textbook statement:

* *Asymmetric companion elements (`G₀` vs `G₁`).* `g₁Powers` contains
  `[g₀, α • g₀, …, α ^ (deg n) • g₀]` in `P.G₀`, while `uWord = α • g₁` and `wWord = r • g₁` lie in
  `P.G₁`. When `P.G₀ = P.G₁`, `α • g₁` duplicates the `i = 1` power entry; in a general asymmetric
  pairing without an efficient isomorphism `G₀ → G₁`, supplying `α • g₁` avoids requiring one while
  withholding `α` under discrete logarithm and asymmetric `ℓ`-BDHI.
* *Masked real target `(r * α⁻¹) • gT`.* Rather than exposing `α⁻¹ • gT` directly, `bdhiRealGame`
  pairs `wWord = r • g₁` with `candWord = (r * α⁻¹) • gT`. Intuitively, given an unmasked tuple
  `(α • g₁, T)` and uniform `r ← ZMod q`, re-randomizing `(g₁, T) ↦ (r • g₁, r • T)` sends
  `α⁻¹ • gT` to `(r * α⁻¹) • gT` and uniform `z • gT` to uniform `(r * z) • gT` whenever `r ≠ 0`
  (differing at `r = 0` by statistical distance `1 / q`), though no formal reduction from an
  unmasked variant is proved here.
* *Zero draws (`α = 0` and `r = 0`).* Both games draw `α, r, z ← ZMod q` uniformly via
  `PMF.uniformOfFintype` rather than `α, r ← (ZMod q)ˣ`. Under Lean's total inverse `0⁻¹ = 0`,
  `α = 0` (probability `1 / q`) forces `α • g₁ = 0` and `(r * α⁻¹) • gT = 0` in `bdhiRealGame` vs
  uniform `z • gT` in `bdhiRandomGame` (refuted at fixed groups in tests); similarly `r = 0`
  (probability `1 / q`) forces `wWord = 0` and `(r * α⁻¹) • gT = 0`. Whenever `1 / q` is negligible
  (superpolynomial order), `ZMod q` draws differ from `(ZMod q)ˣ` draws by at most `2 / q` in
  statistical distance; otherwise `DecisionBDHIHard` fails.
* *Arbitrary `setup` distribution.* `setup : ℕ → PMF P.G₀.Desc` is an arbitrary family of
  distributions (as for `PrimeOrderGroupFamily.DiscreteLog` and `PairingGroupFamily.DecisionBDH`)
  rather than an efficient PPT parameter generator, matching efficient-setup formulations when
  `setup` is efficiently samplable with negligible `1 / q`. -/
@[expose] def DecisionBDHIHard (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ deg : ℕ → ℕ, PolynomiallyBounded deg → (∀ n, 1 ≤ deg n) →
    ∀ adversary : BDHIAdversary P,
      adversary.IsPPT →
      Negligible fun n =>
        Game.advantage (bdhiRealGame P deg setup adversary n)
          (bdhiRandomGame P deg setup adversary n)

end Cslib.Crypto.SakaiKasaharaIBE
