/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Security
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Verifiable

import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# vReinsPIRe: Single-Query Masked Soundness and Ideal Client Privacy

Single-query soundness and ideal query privacy for the linear-MAC verifiable ReInsPIRe protocol of
`ReInsPIRe.Verifiable`:

* `vReinsPIReIdealClientViewAt` / `vReinsPIReIdealClientView`: exact-law client view
  (`InspiRING.clientViewEnsemble`: key bundle plus encrypted LWE queries) of the flattened plaintext
  `vReinsPIRePlainMsg`, for a fixed or uniformly sampled MAC key `(M, γ)`.
* `vReinsPIRe_singleQuery_masked_statistical_soundness_le` and
  `vReinsPIRe_singleQuery_idealClient_soundness_le`: in the single-query plaintext-reply cheating
  game `vReinsPIReCheatGame`, any server view factoring through `v c = M c + γ c • e_{iStar}`
  (in particular `vReinsPIReIdealClientViewAt`) satisfies an unconditional `(1 / p) ^ κ_mac`
  cheating probability bound against every computationally unbounded plaintext adversary `A`
  (direct reduction to `vReinsPIRe_statistical_soundness_masked_le`).
* `vReinsPIRe_idealClient_private_of_automorphCircularSecure`: the ideal client views
  `vReinsPIReIdealClientView` for any two target indices are computationally indistinguishable under
  our novel `InspiRING.AutomorphCircularSecure` assumption and rank-1 `DecisionModuleLWEWith`.

## Scope

* **Single-query plaintext-reply soundness with client-private secret digest**:
  `vReinsPIReCheatGame` draws a fresh uniform MAC key `(M, γ)` for a single query, withholds the
  client-private digest `H = M * D` from `A` (secrecy of `H` from the server is load-bearing: if
  `A` sees `H` and `D iStar ≠ 0`, returning `(0, H)` wins with probability `1`), and lets `A`
  output plaintext `(y, z)` directly, omitting `vReinsPIReDecode` and the RLWE secret key `s`.
  Because `vReinsPIRePlainMsg` depends on `(M, γ)` solely through `v c = M c + γ c • e_{iStar}`,
  soundness in this model is unconditional and information-theoretic; full ciphertext-level
  (`vReinsPIReDecode`-mediated) soundness and multi-query MAC-key reuse are not formalized (tracked
  under #12909).
* **Exact-law views**: `vReinsPIReIdealClientView` samples from `InspiRING.clientViewEnsemble` and
  `PMF.uniformOfFintype`, rather than a fair-coin strict-PPT sampler as in `ReInsPIRe.Security`.
* **Novel assumption**: `InspiRING.AutomorphCircularSecure` is marked novel
  (`manual/programs-crypto-and-probability/assumptions.md`). The privacy statement keeps `κ_mac` and
  `N` fixed as `κ` grows, leaving `InspiRING.AutomorphCircularSecure` and rank-1
  `DecisionModuleLWEWith` as explicit hypotheses.
* **Unformalized gaps**: PPT query sampling for `vReinsPIRe`, concrete parameter instantiation,
  non-private/public or server-verifiable digests, preprocessing integrity, and runtime certificates
  are not formalized (tracked under #12909); no primary-source internal theorem/section locators
  or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIRePlainMsg`
* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReIdealClientViewAt`,
  `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReIdealClientView`
* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReCheatGame`

## Main results (in `Cslib.Crypto.Protocols.PIR.Computational`)

* `vReinsPIRe_singleQuery_masked_statistical_soundness_le`
* `vReinsPIRe_singleQuery_idealClient_soundness_le`
* `vReinsPIRe_idealClient_private_of_automorphCircularSecure`

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [L. de Castro and K. Lee, *VeriSimplePIR: Verifiability in SimplePIR at No Online Cost for
  Honest Servers*][deCastroLee2024], USENIX Security 2024.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Flattened `(1 + κ_mac) * N` plaintext message of the vReinsPIRe query in `ZMod (q κ)`: entry
`(c, r)` is `(vReinsPIRePlainVec M γ iStar c r).val * ⌊q κ / p⌋`. -/
@[expose] def vReinsPIRePlainMsg (F : ReInsPIReFamily) (N κ_mac : ℕ)
    (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p) (iStar : Fin N)
    (κ : ℕ) : Fin ((1 + κ_mac) * N) → ZMod (F.q κ) := fun idx =>
  (((vReinsPIRePlainVec M γ iStar (finProdFinEquiv.symm idx).1
    (finProdFinEquiv.symm idx).2).val * (F.q κ / F.p) : ℕ) : ZMod (F.q κ))

/-- Ideal exact-law client view of vReinsPIRe for fixed MAC key `(M, γ)` and target `iStar`:
the `InspiRING.clientViewEnsemble` (key bundle plus encrypted queries) of `vReinsPIRePlainMsg`. -/
@[expose] noncomputable def vReinsPIReIdealClientViewAt (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (N κ_mac : ℕ) (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p))
    (γ : Fin κ_mac → ZMod F.p) (iStar : Fin N) (κ : ℕ) : PMF (List Bool) :=
  InspiRING.clientViewEnsemble F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
    (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k)
    (fun k => F.queryErrorLaw ((1 + κ_mac) * N) k) (vReinsPIRePlainMsg F N κ_mac M γ iStar) κ

/-- Ideal exact-law client view of vReinsPIRe with a uniformly sampled MAC key `(M, γ)`. -/
@[expose] noncomputable def vReinsPIReIdealClientView (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] [NeZero F.p] (N κ_mac : ℕ) (iStar : Fin N) (κ : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod F.p) × (Fin κ_mac → ZMod F.p))).bind
    fun mg => vReinsPIReIdealClientViewAt F N κ_mac mg.1 mg.2 iStar κ

/-- Single-query plaintext-reply cheating game: sample a uniform MAC key `(M, γ)` with
client-private secret digest `H = M * D` withheld from the server, give the server a view drawn
from `qDist M γ`, and accept iff its plaintext reply `(y, z)` has `y ≠ D iStar` yet passes
`vReinsPIReVerify` (`vReinsPIReDecode` and the RLWE secret key `s` are omitted; incompatible with
public `H`). -/
@[expose] noncomputable def vReinsPIReCheatGame {p κ_mac N W : ℕ} [NeZero p]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N)
    (qDist : Matrix (Fin κ_mac) (Fin N) (ZMod p) → (Fin κ_mac → ZMod p) → PMF (List Bool))
    (A : List Bool → PMF ((Fin W → ZMod p) × (Fin κ_mac → Fin W → ZMod p))) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod p) × (Fin κ_mac → ZMod p))).bind
    fun mg => (qDist mg.1 mg.2).bind fun qW => (A qW).map fun yz =>
      decide (yz.1 ≠ D iStar ∧ vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 yz.1 yz.2 = true)

/-- **Single-query masked-query plaintext-reply statistical soundness**: in the single-query
plaintext-outputting cheating game `vReinsPIReCheatGame` (where the digest `H = M * D` is
client-private and withheld from the server), if the server's view depends on `(M, γ)` only through
the masked MAC rows `v c := M c + γ c • e_{iStar}` (as `view v`), then every computationally
unbounded plaintext adversary `A` cheats with probability at most `(1 / p) ^ κ_mac`
unconditionally.

Full ciphertext-level (`vReinsPIReDecode`-mediated) soundness, multi-query MAC-key reuse, and
public/server-computed digests are not formalized here (tracked under #12909). -/
theorem vReinsPIRe_singleQuery_masked_statistical_soundness_le {p κ_mac N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N)
    (view : (Fin κ_mac → Fin N → ZMod p) → PMF (List Bool))
    (A : List Bool → PMF ((Fin W → ZMod p) × (Fin κ_mac → Fin W → ZMod p))) :
    let e_i : Fin N → ZMod p := fun r => if r = iStar then 1 else 0
    (Game.succProbability
      (vReinsPIReCheatGame D iStar (fun M γ => view fun c => M c + γ c • e_i) A) : ℝ) ≤
      (1 / (p : ℝ)) ^ κ_mac := by
  intro e_i
  let M_of (v : Fin κ_mac → Fin N → ZMod p) (γ : Fin κ_mac → ZMod p) :=
    Matrix.of fun c => v c - γ c • e_i
  let shift : (Matrix (Fin κ_mac) (Fin N) (ZMod p) × (Fin κ_mac → ZMod p)) ≃
      ((Fin κ_mac → Fin N → ZMod p) × (Fin κ_mac → ZMod p)) :=
    { toFun := fun mg => (fun c => mg.1 c + mg.2 c • e_i, mg.2)
      invFun := fun vg => (M_of vg.1 vg.2, vg.2)
      left_inv := fun ⟨_, _⟩ => Prod.ext (Matrix.ext fun _ _ => by simp [M_of]) rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => funext fun _ => by simp [M_of]) rfl }
  let chk (v : Fin κ_mac → Fin N → ZMod p)
      (yz : (Fin W → ZMod p) × (Fin κ_mac → Fin W → ZMod p)) : PMF Bool :=
    (PMF.uniformOfFintype (Fin κ_mac → ZMod p)).map fun γ =>
      decide (yz.1 ≠ D iStar ∧
        vReinsPIReVerify (vReinsPIReDigest (M_of v γ) D) γ yz.1 yz.2 = true)
  have hshift (v : Fin κ_mac → Fin N → ZMod p) (γ : Fin κ_mac → ZMod p) :
      (fun c => (M_of v γ) c + γ c • e_i) = v :=
    funext fun _ => funext fun _ => sub_add_cancel _ _
  let f : (Matrix (Fin κ_mac) (Fin N) (ZMod p) × (Fin κ_mac → ZMod p)) → PMF Bool :=
    fun mg => (view fun c => mg.1 c + mg.2 c • e_i).bind fun qW => (A qW).map fun yz =>
      decide (yz.1 ≠ D iStar ∧ vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 yz.1 yz.2 = true)
  have hgame :
      vReinsPIReCheatGame D iStar (fun M γ => view fun c => M c + γ c • e_i) A =
        (PMF.uniformOfFintype (Fin κ_mac → Fin N → ZMod p)).bind fun v =>
          ((view v).bind A).bind (chk v) := by
    change (PMF.uniformOfFintype _).bind f = _
    rw [← PMF.uniformOfFintype_bind_bind_equiv shift.symm f]
    refine congrArg (PMF.bind _) (funext fun v => ?_)
    change (PMF.uniformOfFintype _).bind (fun γ => f (M_of v γ, γ)) = _
    dsimp only [f, chk]
    simp_rw [hshift v]
    pmf_swap
  have hpoint (v : Fin κ_mac → Fin N → ZMod p)
      (yz : (Fin W → ZMod p) × (Fin κ_mac → Fin W → ZMod p)) :
      Game.succProbability (chk v yz) ≤ Real.toNNReal ((1 / (p : ℝ)) ^ κ_mac) := by
    rw [← NNReal.coe_le_coe, Game.coe_succProbability, Real.coe_toNNReal _ (by positivity)]
    obtain ⟨y', z'⟩ := yz
    by_cases hy : y' = D iStar
    · dsimp only [chk]
      rw [PMF.map_apply]
      simp only [hy, ne_eq, not_true_eq_false, false_and, decide_false, Bool.true_eq_false,
        ↓reduceIte, tsum_zero, ENNReal.toReal_zero]
      positivity
    have hev : chk v (y', z') true =
        (PMF.uniformOfFintype (Fin κ_mac → ZMod p)).toOuterMeasure
          {γ | vReinsPIReVerify (vReinsPIReDigest (M_of v γ) D) γ y' z' = true} := by
      have hpt := Cslib.Probability.PMF.bind_pure_decide_apply_true
        (PMF.uniformOfFintype (Fin κ_mac → ZMod p))
        (fun γ => y' ≠ D iStar ∧ vReinsPIReVerify (vReinsPIReDigest (M_of v γ) D) γ y' z' = true)
      simpa only [chk, PMF.map, Function.comp_def, hy, ne_eq, not_false_eq_true, true_and] using
        hpt
    rw [hev]
    exact vReinsPIRe_statistical_soundness_masked_le D iStar v y' z' hy
  rw [hgame]
  change ((Game.succProbability ((PMF.uniformOfFintype (Fin κ_mac → Fin N → ZMod p)).bind
    fun v => ((view v).bind A).bind (chk v)) : ℝ≥0) : ℝ) ≤ (1 / (p : ℝ)) ^ κ_mac
  rw [← Real.coe_toNNReal ((1 / (p : ℝ)) ^ κ_mac) (by positivity)]
  exact_mod_cast Game.succProbability_bind_le_of_support _ _ fun v _ =>
    Game.succProbability_bind_le_of_support _ _ fun yz _ => hpoint v yz

private noncomputable def vReinsPIReViewOfVec (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N κ_mac : ℕ) (vec : Fin (1 + κ_mac) → Fin N → ZMod F.p) (κ : ℕ) : PMF (List Bool) :=
  InspiRING.clientViewEnsemble F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
    (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k)
    (fun k => F.queryErrorLaw ((1 + κ_mac) * N) k)
    (fun κ' idx => (((vec (finProdFinEquiv.symm idx).1
      (finProdFinEquiv.symm idx).2).val * (F.q κ' / F.p) : ℕ) : ZMod (F.q κ'))) κ

/-- **Single-query ideal-view plaintext-reply statistical soundness**: against the exact-law ideal
client view `vReinsPIReIdealClientViewAt`, every (computationally unbounded) plaintext adversary `A`
cheats in a single-query `vReinsPIReCheatGame` (with client-private digest `H = M * D` withheld
from the server) with probability at most `(1 / p) ^ κ_mac` unconditionally (no LWE,
circular-security, or PPT assumption needed because `vReinsPIRePlainMsg` exposes `(M, γ)` solely
through `M + γ • e_{iStar}`).

Full ciphertext-level (`vReinsPIReDecode`-mediated) soundness, multi-query MAC-key reuse, and
public/server-computed digests are not formalized here (tracked under #12909). -/
theorem vReinsPIRe_singleQuery_idealClient_soundness_le (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] [Fact F.p.Prime] {κ_mac N W : ℕ}
    (D : Matrix (Fin N) (Fin W) (ZMod F.p)) (iStar : Fin N) (κ : ℕ)
    (A : List Bool → PMF ((Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p))) :
    (Game.succProbability
      (vReinsPIReCheatGame D iStar
        (fun M γ => vReinsPIReIdealClientViewAt F N κ_mac M γ iStar κ) A) : ℝ) ≤
      (1 / (F.p : ℝ)) ^ κ_mac := by
  let e_i : Fin N → ZMod F.p := fun r => if r = iStar then 1 else 0
  let maskedVec (v : Fin κ_mac → Fin N → ZMod F.p) : Fin (1 + κ_mac) → Fin N → ZMod F.p :=
    fun c r => if hc : c.val = 0 then e_i r else v ⟨c.val - 1, by omega⟩ r
  have hview (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p) :
      vReinsPIReIdealClientViewAt F N κ_mac M γ iStar κ =
        vReinsPIReViewOfVec F N κ_mac (maskedVec fun c => M c + γ c • e_i) κ := by
    refine congrArg (vReinsPIReViewOfVec F N κ_mac · κ) (funext fun c => funext fun r => ?_)
    dsimp only [vReinsPIRePlainVec, maskedVec, e_i]
    by_cases hc : c.val = 0 <;>
      simp only [hc, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hview]
  exact vReinsPIRe_singleQuery_masked_statistical_soundness_le D iStar
    (fun v => vReinsPIReViewOfVec F N κ_mac (maskedVec v) κ) A

private theorem computableInPolyTime_vReinsPIRePlainMsg (F : ReInsPIReFamily)
    (hq : ComputableInPolyTime F.q encUnary encNat) (N κ_mac : ℕ)
    (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p) (iStar : Fin N) :
    ComputableInPolyTime
      (fun κ => InspiRING.msgCoeffs (vReinsPIRePlainMsg F N κ_mac M γ iStar κ))
      encUnary (encList encNat) := by
  let vals : List ℕ := List.ofFn fun idx : Fin ((1 + κ_mac) * N) =>
    (vReinsPIRePlainVec M γ iStar (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).val
  have heq : (fun κ => InspiRING.msgCoeffs (vReinsPIRePlainMsg F N κ_mac M γ iStar κ)) =
      fun κ => (List.range ((1 + κ_mac) * N)).map fun idx =>
        (vals.getD idx 0 * (F.q κ / F.p)) % F.q κ := by
    funext κ
    apply List.ext_getElem (by simp [InspiRING.msgCoeffs]) fun idx hidx _ => ?_
    have hlt : idx < (1 + κ_mac) * N := by simpa [InspiRING.msgCoeffs] using hidx
    rw [List.getElem_map, List.getElem_range]
    simp only [InspiRING.msgCoeffs, List.getElem_ofFn, vReinsPIRePlainMsg, ZMod.val_natCast]
    simp [vals, List.getD_eq_getElem?_getD, hlt]
  rw [heq]
  have hvals : ComputableInPolyTime (fun _ : ℕ × ℕ => vals) (encProd encUnary encUnary)
      (encList encNat) := .const vals
  realize_ppt

/-- Intermediate step toward PPT-sampler vReinsPIRe query privacy under our novel
`InspiRING.AutomorphCircularSecure` assumption and rank-1 `DecisionModuleLWEWith`: the ideal
exact-law client views `vReinsPIReIdealClientView` for any two target indices are computationally
indistinguishable. Here `vReinsPIReIdealClientView` samples from the exact laws
(`InspiRING.clientViewEnsemble` and `PMF.uniformOfFintype`) rather than from a fair-coin
strict-PPT protocol sampler (tracked under #12909). -/
theorem vReinsPIRe_idealClient_private_of_automorphCircularSecure (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] [NeZero F.p]
    {κ_mac N : ℕ} (i₀ i₁ : Fin N) (hF : F.IsPolyTime)
    (hcirc : InspiRING.AutomorphCircularSecure F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ))
    (hlwe : DecisionModuleLWEWith (fun _ => (1 + κ_mac) * N) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ)) :
    ComputationallyIndistinguishable
      (vReinsPIReIdealClientView F N κ_mac i₀) (vReinsPIReIdealClientView F N κ_mac i₁) := by
  intro adv hadv
  have hrew (i : Fin N) (κ : ℕ) :
      distinguishingGame (vReinsPIReIdealClientView F N κ_mac i κ) (adv κ) =
        (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod F.p) ×
          (Fin κ_mac → ZMod F.p))).bind fun mg =>
            distinguishingGame (vReinsPIReIdealClientViewAt F N κ_mac mg.1 mg.2 i κ) (adv κ) := by
    simp only [distinguishingGame_eq_bind, vReinsPIReIdealClientView]
    exact PMF.bind_bind _ _ _
  simp only [hrew]
  exact Game.negligible_advantage_bind _ _ _ fun mg _ =>
    InspiRING.fixedQueries_indistinguishable_of_automorphCircularSecure F.m
      (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ) (vReinsPIRePlainMsg F N κ_mac mg.1 mg.2 i₀)
      (vReinsPIRePlainMsg F N κ_mac mg.1 mg.2 i₁) hF.d_poly (.const _) hF.ℓ_poly hF.q_poly
      (computableInPolyTime_vReinsPIRePlainMsg F hF.q_poly N κ_mac mg.1 mg.2 i₀)
      (computableInPolyTime_vReinsPIRePlainMsg F hF.q_poly N κ_mac mg.1 mg.2 i₁) hcirc hlwe adv hadv

end Cslib.Crypto.Protocols.PIR.Computational
