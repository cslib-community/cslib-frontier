/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.PSI
public import Cslib.Probability.StatisticalDistance

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.MinEntropy.ChainRule
import Mathlib.Tactic.NormNum.Prime

/-!
# The VOLE-OPRF over a slack OKVS: unmatched outputs are uniform

In the VOLE-based OPRF [RindalSchoppmann2021] the receiver encodes `H` on its keys into a linear
OKVS store `P` and both parties use one length-`m` VOLE correlation. When the store is a random
encoding with slack (`Cslib.Crypto.OKVS.encodeDist`), a sender key whose OKVS row lies outside
the span of the receiver's rows (`Cslib.Crypto.OKVS.LinearOKVS.RowOutsideSpan`) gets an OPRF
output that is within `1 / |F|` of uniform given the receiver's whole view. Structure-aware PSI
[GarimellaRosulekSingh2022] uses this to hide a sender key that matches no receiver key.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.PSI.slackOPRFExecDist`: a random encoding `P` of `H` on the
  receiver's keys together with one ideal VOLE correlation.

## Main results

* `Cslib.Crypto.Protocols.VOLE.PSI.slackOPRF_unmatched_closeTo_uniform`: for one unmatched key,
  the receiver's view `(P, u, v)` together with the sender's OPRF output is within `1 / |F|` of
  the view together with an independent uniform value.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRosulekSingh2022]
-/

public section

open Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.VOLE.PSI

variable {K F : Type*} [Field F] [Fintype F] {m n : ℕ}

/-- A random encoding `P ← encodeDist` of `H` on the receiver's keys (reconstruction matrix `R`),
paired with one ideal VOLE correlation `c ← voleIdealDist F m`. -/
@[expose] noncomputable def slackOPRFExecDist (O : LinearOKVS K F m) (H : K → F) (keys : Fin n → K)
    (R : Matrix (Fin m) (Fin n) F) : PMF ((Fin m → F) × VOLECorrelation F m) :=
  (encodeDist (O.rowMatrix keys) R (H ∘ keys)).bind fun P => (voleIdealDist F m).map (P, ·)

/-- **One unmatched OPRF output is close to uniform.** If `RowOutsideSpan O keys x`, the
receiver's view `(P, c.senderView)` together with `senderOPRF O H c P x` is within `1 / |F|` of
the same view together with an independent uniform element of `F`. -/
theorem slackOPRF_unmatched_closeTo_uniform (O : LinearOKVS K F m) (H : K → F)
    (keys : Fin n → K) (R : Matrix (Fin m) (Fin n) F) {x : K} (hx : O.RowOutsideSpan keys x) :
    dist ((slackOPRFExecDist O H keys R).map fun p =>
          (p.1, p.2.senderView, senderOPRF O H p.2 p.1 x))
        ((slackOPRFExecDist O H keys R).bind fun p =>
          (PMF.uniformOfFintype F).map fun r => (p.1, p.2.senderView, r)) ≤
      1 / Fintype.card F := by
  let base : PMF ((Fin m → F) × (Fin m → F) × (Fin m → F)) :=
    (encodeDist (O.rowMatrix keys) R (H ∘ keys)).bind fun P =>
      (PMF.uniformOfFintype (Fin m → F)).bind fun u =>
        (PMF.uniformOfFintype (Fin m → F)).map fun v => (P, u, v)
  let reassoc : ((Fin m → F) × (Fin m → F) × (Fin m → F)) × F →
      (Fin m → F) × ((Fin m → F) × (Fin m → F)) × F := fun q => (q.1.1, q.1.2, q.2)
  have hreal : (slackOPRFExecDist O H keys R).map
        (fun p => (p.1, p.2.senderView, senderOPRF O H p.2 p.1 x)) =
      (base.bind fun t => ((PMF.uniformOfFintype F).map fun Δ =>
        senderOPRF O H (voleSample t.2.1 t.2.2 Δ) t.1 x).map (t, ·)).map reassoc := by
    simp only [slackOPRFExecDist, base, voleIdealDist, reassoc, pmf_norm]
    rfl
  have hideal : (slackOPRFExecDist O H keys R).bind (fun p =>
        (PMF.uniformOfFintype F).map fun r => (p.1, p.2.senderView, r)) =
      (base.bind fun t => (PMF.uniformOfFintype F).map (t, ·)).map reassoc := by
    simp only [slackOPRFExecDist, base, voleIdealDist, reassoc, pmf_norm,
      VOLECorrelation.senderView, voleSample_u, voleSample_v, PMF.bind_const]
  have hbad : (base.toOuterMeasure {t | O.decode t.1 x ≠ H x}ᶜ).toReal ≤ 1 / Fintype.card F := by
    have hfst : base.map Prod.fst = encodeDist (O.rowMatrix keys) R (H ∘ keys) := by
      simp only [base, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const, PMF.bind_pure]
    rw [← encodeDist_decode_eq_prob O keys R (H ∘ keys) hx (H x), ← hfst,
      PMF.toOuterMeasure_map_apply]
    exact le_of_eq (congrArg _ (congrArg _ (Set.ext fun t => by simp)))
  rw [hreal, hideal]
  refine (PMF.dist_map_le _ _ reassoc).trans ((PMF.dist_bind_pair_le_of_compl_le base _ _
    {t | O.decode t.1 x ≠ H x} le_rfl hbad fun t ht _ => ?_).trans_eq (add_zero _))
  rw [senderOPRF_uniform O H t.2.1 t.2.2 t.1 ht, dist_self]

/-- A concrete slack instance: the polynomial OKVS over `ZMod 17` with `4` slots storing the keys
`1, 2`, and the unmatched key `3`; the unmatched-output bound is `1 / 17 < 1`. -/
private example :
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    ∃ R : Matrix (Fin 4) (Fin 2) (ZMod 17),
      (vandermondeOKVS (ZMod 17) 4).rowMatrix ![1, 2] * R = 1 ∧
      dist ((slackOPRFExecDist (vandermondeOKVS (ZMod 17) 4) (· ^ 2) ![1, 2] R).map fun p =>
          (p.1, p.2.senderView, senderOPRF (vandermondeOKVS (ZMod 17) 4) (· ^ 2) p.2 p.1 3))
        ((slackOPRFExecDist (vandermondeOKVS (ZMod 17) 4) (· ^ 2) ![1, 2] R).bind fun p =>
          (PMF.uniformOfFintype (ZMod 17)).map fun r => (p.1, p.2.senderView, r)) ≤ 1 / 17 := by
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨R, hR⟩ := vandermondeOKVS_exists_rightInv (F := ZMod 17) (m := 4)
    (keys := ![1, 2]) (by decide) (by omega)
  have hx : (3 : ZMod 17) ∉ Set.range ![(1 : ZMod 17), 2] := by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd hi (by decide)
  refine ⟨R, hR, ?_⟩
  simpa [ZMod.card] using
    slackOPRF_unmatched_closeTo_uniform _ _ _ R (vandermondeOKVS_rowOutsideSpan (by omega) hx)

end Cslib.Crypto.Protocols.VOLE.PSI
