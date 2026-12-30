/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.FEToIO.Hybrid

/-!
# Indistinguishability obfuscation from sublinear-encryption-time `CompactPKFE`

Assembles the full Ananth-Jain (CRYPTO 2015) / Bitansky-Vaikuntanathan (FOCS 2015 / JACM 2018) /
Jain-Lin-Sahai (STOC 2021, Theorem 5.4) transformation turning any uniform strict-PPT, perfectly
correct, sublinear-encryption-time, sub-exponentially IND-secure 1-key weakly-selective
`CompactPKFE` together with any sub-exponentially secure `NC⁰` PRG family (`PRG.SubExpNC0PRG`)
into a sub-exponential indistinguishability obfuscator
(`IndistinguishabilityObfuscator.IsSubExpIO`), with immediate nonuniform `P/poly`
(`IsNonuniformIO`) and uniform strict-PPT (`IsUniformIO`) corollaries.

## Main definitions

* `Cslib.Crypto.Obfuscation.FEToIO.feToIOKappaExp`: canonical complexity-leveraging exponent
  `max d_FE d_PRG + 1` strictly exceeding both the `CompactPKFE.IsSubExpIND` and
  `PRG.SubExpNC0PRG` reciprocal exponents.

## Main results

* `Cslib.Crypto.Obfuscation.FEToIO.feToIO_isSubExpIO_of_exp`: `feToIO E hEnc G κExp` satisfies
  `IndistinguishabilityObfuscator.IsSubExpIO` for any leveraging exponent `κExp` strictly above
  both the `CompactPKFE` and `NC⁰` PRG reciprocal exponents.
* `Cslib.Crypto.Obfuscation.FEToIO.feToIO_isSubExpIO`: `feToIO E hEnc G (feToIOKappaExp hIND hG)`
  satisfies `IndistinguishabilityObfuscator.IsSubExpIO`.
* `Cslib.Crypto.Obfuscation.FEToIO.feToIO_isNonuniformIO`: nonuniform `P/poly` `iO` corollary.
* `Cslib.Crypto.Obfuscation.FEToIO.feToIO_isUniformIO`: uniform strict-PPT `iO` corollary.
* `Cslib.Crypto.Obfuscation.FEToIO.exists_subExpIO_of_sublinearTimePKFE`,
  `exists_nonuniformIO_of_sublinearTimePKFE`, `exists_uniformIO_of_sublinearTimePKFE`: standalone
  existential headlines for downstream composition (`JLS21` Theorem 5.4 / Theorem 5.5).

## References

* P. Ananth, A. Jain, *Indistinguishability Obfuscation from Compact Functional Encryption*,
  CRYPTO 2015.
* N. Bitansky, V. Vaikuntanathan, *Indistinguishability Obfuscation from Functional Encryption*,
  FOCS 2015 / JACM 2018.
* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Theorem 5.4, pp. 21-22.
-/

public section

namespace Cslib.Crypto.Obfuscation.FEToIO

open Cslib Cslib.Crypto Cslib.Crypto.Obfuscation Cslib.Crypto.Obfuscation.FE

/-- Canonical complexity-leveraging exponent `max d_FE d_PRG + 1` strictly exceeding both the
`CompactPKFE.IsSubExpIND` and `PRG.SubExpNC0PRG` reciprocal exponents. -/
noncomputable def feToIOKappaExp {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) : ℕ :=
  max hIND.choose hG.choose + 1

/-- Explicit-exponent **AJ15/BV15 / JLS21 Theorem 5.4**: for any leveraging exponent `κExp`
strictly exceeding both the `CompactPKFE` reciprocal exponent `dFE` and the `NC⁰` PRG reciprocal
exponent `dPRG`, `feToIO E hEnc G κExp` is a sub-exponential indistinguishability obfuscator. -/
theorem feToIO_isSubExpIO_of_exp {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    {dFE dPRG κExp : ℕ} (hκFE : dFE < κExp) (hκPRG : dPRG < κExp)
    (hFE : ∀ (sizeBound : ℕ → ℕ) (ch : ℕ → FEChallenge),
      PolynomiallyBounded (fun k => sizeBound k + (encMultiBoolCircuit (ch k).circuit).length) →
      (∀ k, (ch k).Admissible (sizeBound k)) →
      ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ SubExpCircuitIndistinguishableWithExp dFE width
        (fun k => E.viewDist k (sizeBound k) (ch k).circuit (ch k).msg₀)
        (fun k => E.viewDist k (sizeBound k) (ch k).circuit (ch k).msg₁))
    (hG : PRG.IsSubexponentiallySecure G.doublingGen dPRG) :
    (feToIO E hEnc G κExp).IsSubExpIO :=
  ⟨feToIO_isPPT hEnc hPPT G κExp, feToIO_correct hEnc hCorr G κExp, 1, Nat.one_pos,
    fun _ _ hC₀ hShape hEq =>
      feToIOObf_subExp_of_exp hPPT hEnc G hκFE hκPRG hFE hG hC₀ hShape hEq⟩

/-- **AJ15/BV15 / JLS21 Theorem 5.4 (concrete obfuscator)**: `feToIO E hEnc G (feToIOKappaExp hIND
hG)` is a sub-exponential indistinguishability obfuscator from any uniform strict-PPT, perfectly
correct, sublinear-encryption-time, sub-exponentially IND-secure 1-key `CompactPKFE` and any
sub-exponentially secure `NC⁰` PRG family. -/
theorem feToIO_isSubExpIO {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    (feToIO E hEnc G (feToIOKappaExp hIND hG)).IsSubExpIO := by
  have hGdbl : PRG.IsSubexponentiallySecure G.doublingGen hG.choose := by
    filter_upwards [hG.choose_spec.2, G.eventually_two_mul_le_outLen] with n hn hle m hm
    exact G.secure_doublingGen_of_le hle (hn m hm)
  exact feToIO_isSubExpIO_of_exp hPPT hEnc hCorr
    (Nat.lt_succ_of_le (le_max_left _ _)) (Nat.lt_succ_of_le (le_max_right _ _))
    hIND.choose_spec.2 hGdbl

/-- Nonuniform `P/poly` indistinguishability obfuscation corollary for `feToIO`. -/
theorem feToIO_isNonuniformIO {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    (feToIO E hEnc G (feToIOKappaExp hIND hG)).IsNonuniformIO :=
  (feToIO_isSubExpIO hPPT hEnc hCorr hIND hG).toNonuniformIO

/-- Uniform strict-PPT indistinguishability obfuscation corollary for `feToIO`. -/
theorem feToIO_isUniformIO {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    (feToIO E hEnc G (feToIOKappaExp hIND hG)).IsUniformIO :=
  (feToIO_isSubExpIO hPPT hEnc hCorr hIND hG).toUniformIO

/-- **Headline existential AJ15/BV15 / JLS21 Theorem 5.4**: any uniform strict-PPT, perfectly
correct, sublinear-encryption-time, sub-exponentially IND-secure 1-key `CompactPKFE` together with
any sub-exponentially secure `NC⁰` PRG family implies the existence of a sub-exponential
indistinguishability obfuscator. -/
theorem exists_subExpIO_of_sublinearTimePKFE {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    ∃ O : IndistinguishabilityObfuscator, O.IsSubExpIO :=
  ⟨feToIO E hEnc G (feToIOKappaExp hIND hG), feToIO_isSubExpIO hPPT hEnc hCorr hIND hG⟩

/-- Existential nonuniform `P/poly` indistinguishability obfuscation corollary. -/
theorem exists_nonuniformIO_of_sublinearTimePKFE {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    ∃ O : IndistinguishabilityObfuscator, O.IsNonuniformIO :=
  ⟨feToIO E hEnc G (feToIOKappaExp hIND hG), feToIO_isNonuniformIO hPPT hEnc hCorr hIND hG⟩

/-- Existential uniform strict-PPT indistinguishability obfuscation corollary. -/
theorem exists_uniformIO_of_sublinearTimePKFE {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    ∃ O : IndistinguishabilityObfuscator, O.IsUniformIO :=
  ⟨feToIO E hEnc G (feToIOKappaExp hIND hG), feToIO_isUniformIO hPPT hEnc hCorr hIND hG⟩

end Cslib.Crypto.Obfuscation.FEToIO
