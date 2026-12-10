/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Reduction
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Security
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.RealizePPT

/-!
# Native runtime of the leveled security reductions

The public-artifact test charges both adaptive adversary stages and the complete tagged
challenge. The zero-link adversary charges the generated key list, all zero-link encryptions,
public serialization and the adversary's saved state. `isPPT_leveledAdversary` certifies the
asymptotic runtime consequence of [Gentry2009, Section 2, Theorem 4, p. 171]: the unified
two-stage reduction is uniform strict PPT whenever the adversary, base scheme, depth and capacity
are (without proving the multiplicative `poly(ℓ, d)` runtime factor relative to the adversary).

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.isPPTOn_publicKeyGame`: native public-artifact postprocessing.
* `Cslib.Crypto.Homomorphic.Leveled.isPPT_zeroLinkAdversary`: native zero-link base-game
  admissibility.
* `Cslib.Crypto.Homomorphic.Leveled.isPPT_leveledAdversary`: native admissibility of the unified
  leveled reduction.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2, Theorem 4][Gentry2009]
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing.MultiTapeTM

variable {E : Scheme}
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)

include hencrypt hadversary

/-- Both stages of the adversary run after complete public-artifact serialization. -/
theorem isPPTOn_publicKeyGame (bit : Bool) :
    IsPPTOn (encProd encUnary encPublicKey) encBool
      (fun p => publicKeyGame E adversary bit p.1 p.2) := by
  realize_ppt [publicKeyGame, encPublicKey]

/-- The all-zero simulation is strict PPT with the parameter, complete input public key and
saved state charged. The supported-width hypothesis is needed only for the semantic proof. -/
theorem isPPT_zeroLinkAdversary
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    {depth : ℕ → ℕ} (hdepth : ComputableInPolyTime depth encUnary encUnary) :
    (zeroLinkAdversary E depth adversary).IsPPT := by
  have _ : IsPPTOn (encProd encUnary encBits) (encList (encProd encBits encBits))
      (fun p => OracleComp.replicate (depth p.1) (E.keyGen p.1)) := by realize_ppt
  refine ⟨by realize_ppt [zeroLinkAdversary, encPublicKey], by realize_ppt [zeroLinkAdversary]⟩

omit hencrypt hadversary in
/-- Prepending the two selector bits to a chosen message pair's saved state is polynomial time. -/
theorem computableInPolyTime_tagLeveledChoice (first second : Bool) :
    ComputableInPolyTime (tagLeveledChoice first second)
      (encProd (encProd encBool encBool) encBits)
      (encProd (encProd encBool encBool) encBits) := by
  fun_prop [tagLeveledChoice]

omit hencrypt hadversary in
/-- Swapping the two chosen messages is polynomial time. -/
theorem computableInPolyTime_swapLeveledChoice :
    ComputableInPolyTime swapLeveledChoice
      (encProd (encProd encBool encBool) encBits)
      (encProd (encProd encBool encBool) encBits) := by
  fun_prop [swapLeveledChoice]

/-- The unified leveled reduction is native strict PPT: its message selection charges both
selector coins, the dyadic index coins, and the selected sub-reduction (`zeroLinkAdversary` or
`E.linkAdversary`), while its guessing stage inspects the two prefix bits and charges the
forwarded saved state and challenge ciphertext. -/
theorem isPPT_leveledAdversary
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (leveledAdversary E depth capacity adversary).IsPPT := by
  have hzero := isPPT_zeroLinkAdversary hencrypt hadversary hkeyGen hdepth
  have hlinkFalse := Scheme.isPPT_linkAdversary hkeyGen hencrypt
    (isPPTOn_publicKeyGame hencrypt hadversary false) hdepth hcapacity
  have hlinkTrue := Scheme.isPPT_linkAdversary hkeyGen hencrypt
    (isPPTOn_publicKeyGame hencrypt hadversary true) hdepth hcapacity
  refine ⟨by realize_ppt [leveledAdversary, tagLeveledChoice, swapLeveledChoice,
    rejectLeveledChoice], by realize_ppt [leveledAdversary]⟩

end Cslib.Crypto.Homomorphic.Leveled
