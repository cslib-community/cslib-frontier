/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Nonuniform
public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWEFamily
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Nonuniform

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Nonuniform.Map
import CslibFrontier.Tactic.RealizePPT

/-!
# Nonuniform Privacy of LWE-Based cPIR Families

Lifts the two-hop `DecisionLWE` privacy argument for LWE matrix cPIR families to nonuniform
privacy, tracked under #13761. A family whose server query at index `i` is the encoded real LWE
matrix with a scaled unit added to column `0` of a row `colOf κ (encIdx κ i)` is
`SingleServerCPIRFamily.IsNonuniformPrivate` under `NonuniformDecisionLWE`:
`real + Δ·e_{j₀} ≈ uniform + Δ·e_{j₀} = uniform = uniform + Δ·e_{j₁} ≈ real + Δ·e_{j₁}`. The rows
`j₀, j₁` come from arbitrary index sequences, so each hop postprocesses by a map whose parameter is
the encoded index pair, read from advice (`NonuniformlyIndistinguishable.map_param`).

## Main results

* `SingleServerCPIRFamily.nonuniformDecisionLWE_isNonuniformPrivate`: the generic lift.
* `nonuniformDecisionLWE_isNonuniformPrivate_lweBlockFamily`: nonuniform privacy of
  `lweBlockFamily` under `NonuniformDecisionLWE`.

## References

This module is an **original** nonuniform counterpart of
`Cslib.Crypto.Protocols.PIR.Computational.decisionLWE_chosenIndexPrivate`, motivated by the privacy
notion of [KushilevitzOstrovsky1997] (no internal theorem numbers are claimed).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace SingleServerCPIRFamily

variable {ι β : ℕ → Type}

/-- The encoded index pair `(encIdx κ a₀, encIdx κ a₁)` when both sequences are `some`. -/
private def pairWord (encIdx : ∀ n, ι n ↪ List Bool) (i₀ i₁ : ∀ n, Option (ι n)) (κ : ℕ) :
    List Bool :=
  encSilentOption (encProd encBits encBits)
    (match i₀ κ, i₁ κ with
      | some a₀, some a₁ => some (encIdx κ a₀, encIdx κ a₁)
      | _, _ => none)

private theorem polynomiallyBounded_pairWord {encIdx : ∀ n, ι n ↪ List Bool}
    {i₀ i₁ : ∀ n, Option (ι n)}
    (h₀ : PolynomiallyBounded (fun n => (encSilentOption encBits ((i₀ n).map (encIdx n))).length))
    (h₁ : PolynomiallyBounded (fun n => (encSilentOption encBits ((i₁ n).map (encIdx n))).length)) :
    PolynomiallyBounded (fun κ => (pairWord encIdx i₀ i₁ κ).length) := by
  refine (((PolynomiallyBounded.const 2).mul (h₀.add h₁)).add (.const 1)).mono_of_le fun κ => ?_
  simp only [pairWord]
  cases i₀ κ <;> cases i₁ κ <;> simp [encSilentOption]
  omega

/-- The hop map: when the pair word is present, add a scaled unit to column `0` of the row of
challenge index `bit`; otherwise output the empty word. -/
private def shiftByPair (n m w B : ℕ → ℕ) (colOf : ℕ → List Bool → ℕ) (bit : Bool) (κ : ℕ)
    (pair matWord : List Bool) : List Bool :=
  if pair.headD false then
    addScaleToCol0 (n κ) (m κ) (w κ) (B κ)
      (colOf κ (if bit then dropDelimited pair.tail else undelimit pair.tail)) matWord
  else []

private theorem map_shiftByPair_nil (n m w B : ℕ → ℕ) (colOf : ℕ → List Bool → ℕ) (bit : Bool)
    (κ : ℕ) (p : PMF (List Bool)) : p.map (shiftByPair n m w B colOf bit κ []) = PMF.pure [] :=
  PMF.map_const p []

private theorem shiftByPair_pair (n m w B : ℕ → ℕ) (colOf : ℕ → List Bool → ℕ) (bit : Bool)
    (κ : ℕ) (w₀ w₁ : List Bool) :
    shiftByPair n m w B colOf bit κ (true :: (delimit w₀ ++ w₁)) =
      addScaleToCol0 (n κ) (m κ) (w κ) (B κ) (colOf κ (if bit then w₁ else w₀)) := by
  have hpair : delimit w₀ ++ w₁ = encProd encBits encBits (w₀, w₁) := rfl
  funext matWord
  rw [hpair]
  cases bit <;> simp only [shiftByPair, List.headD_cons, List.tail_cons,
    undelimit_encProd_encBits, dropDelimited_encProd_encBits, ↓reduceIte, Bool.false_eq_true]

private theorem computableInPolyTime_shiftByPair {n m w B : ℕ → ℕ} {colOf : ℕ → List Bool → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hcol : ComputableInPolyTime (fun p : ℕ × List Bool => colOf p.1 p.2)
      (encProd encUnary encBits) encNat) (bit : Bool) :
    ComputableInPolyTime (fun q : ℕ × List Bool × List Bool => shiftByPair n m w B colOf bit q.1
      q.2.1 q.2.2) (encProd encUnary (encProd encBits encBits)) encBits := by
  cases bit <;> realize_ppt [shiftByPair]

/-- `NonuniformDecisionLWE` implies nonuniform family privacy: if the family's server query at
`i : ι κ` is the encoded real LWE matrix with a scaled unit `2 ^ (w κ - B κ)` added to column `0`
of row `colOf κ (encIdx κ i)`, for `colOf` polynomial-time on `(1^κ, encoded index)` and
polynomial-time dimensions, then the family is nonuniformly private. -/
theorem nonuniformDecisionLWE_isNonuniformPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} {n m w B : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))} {colOf : ℕ → List Bool → ℕ}
    (hLWE : NonuniformDecisionLWE n m w noise)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hcol : ComputableInPolyTime (fun p : ℕ × List Bool => colOf p.1 p.2)
      (encProd encUnary encBits) encNat)
    (hquery : ∀ κ i, ProbComp.eval (P.serverQuery κ i) =
      (LWE.realEnsemble n m w noise κ).map
        (addScaleToCol0 (n κ) (m κ) (w κ) (B κ) (colOf κ (encIdx κ i)))) :
    P.IsNonuniformPrivate encIdx := by
  intro i₀ i₁ h₀ h₁
  have hpair := polynomiallyBounded_pairWord h₀ h₁
  have hop (bit : Bool) := hLWE.map_param hpair
    (computableInPolyTime_shiftByPair hn hm hw hB hcol bit)
  have hunif (bit : Bool) : (fun κ => (LWE.uniformEnsemble n m w κ).map
      (shiftByPair n m w B colOf bit κ (pairWord encIdx i₀ i₁ κ))) =
      fun κ => match i₀ κ, i₁ κ with
        | some _, some _ => LWE.uniformEnsemble n m w κ
        | _, _ => PMF.pure [] := by
    funext κ
    cases h₀ : i₀ κ <;> cases h₁ : i₁ κ <;>
      simp [pairWord, encSilentOption, h₀, h₁, map_shiftByPair_nil, shiftByPair_pair,
        map_addScaleToCol0_uniformEnsemble]
  have hreal (bit : Bool) : (fun κ => (LWE.realEnsemble n m w noise κ).map
      (shiftByPair n m w B colOf bit κ (pairWord encIdx i₀ i₁ κ))) =
      fun κ => match i₀ κ, i₁ κ with
        | some a₀, some a₁ => ProbComp.eval (P.serverQuery κ (if bit then a₁ else a₀))
        | _, _ => PMF.pure [] := by
    funext κ
    cases h₀ : i₀ κ <;> cases h₁ : i₁ κ <;> cases bit <;>
      simp [pairWord, encSilentOption, h₀, h₁, map_shiftByPair_nil, shiftByPair_pair, hquery]
  have h0 := hop false
  have h1 := (hop true).symm
  rw [hunif, hreal] at h0
  rw [hunif, hreal] at h1
  convert h0.trans h1 using 2 with κ κ <;> cases i₀ κ <;> cases i₁ κ <;> rfl

end SingleServerCPIRFamily

/-- Under `NonuniformDecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ))` and polynomial-time
dimensions, `lweBlockFamily` is nonuniformly private for binary-encoded flat indices
`encFinNat (s κ ^ 2)`. -/
theorem nonuniformDecisionLWE_isNonuniformPrivate_lweBlockFamily {n w η s B : ℕ → ℕ}
    (hLWE : NonuniformDecisionLWE n s w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    (lweBlockFamily n w η s B).IsNonuniformPrivate fun κ => encFinNat (s κ ^ 2) :=
  SingleServerCPIRFamily.nonuniformDecisionLWE_isNonuniformPrivate
    (colOf := fun κ word => ofBits word % s κ) hLWE hn hs hw hB (by realize_ppt)
    (eval_serverQuery_lweBlockFamily n w η s B)

end Cslib.Crypto.Protocols.PIR.Computational
