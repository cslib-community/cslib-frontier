/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMDBasic
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMDWeight

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Enveloped Merkle-Damgard Indifferentiability

This module proves the query-bounded indifferentiability upper bound `Q * (Q + 1) / |H|` for
Enveloped Merkle-Damgard (EMD) with distinct initialization vectors `iv1 != iv2` (background credit:
Bellare and Ristenpart, ASIACRYPT 2006), instantiates it on bit strings
(`H = BitString c`, `B = BitString (c + d)`, `T = BitString d`), proves the simulator query budget
`simEMD_queryBounded`, and proves the universal same-IV length-extension lower bound
`le_indiffAdvantage_emdSameIV` (`1 - qS / |T| - 1 / |H|` against every `qS`-query simulator).

Definitions are re-exported from
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMDBasic`, while internal coupling
state, invariants, and weighted consistency lemmas from `EnvelopedMDSim` and `EnvelopedMDWeight`
are imported privately so they are not re-exported.

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers `D` and the simulator `simEMD`
  are arbitrary probabilistic oracle programs (`ProbOracleComp`) with no computational runtime
  bounds. `indiffAdvantage_emd_le` gives advantage at most `Q * (Q + 1) / |H|` against any
  distinguisher with compression-call cost at most `Q` (`IndiffDistinguisher.CostBounded`).
* **Simulator query budget (no runtime bound):** `simEMD` is `noncomputable` and carries no
  computational runtime bound; `simEMD_queryBounded` certifies
  `(simEMD iv1 iv2 env encInv).QueryBounded 1` (at most `1` ideal-functionality `F`-query per
  `P`-call, ignoring private uniform draws).
* **Independent formulation:** No verified bibliographic key or primary-PDF locator for
  Bellare-Ristenpart 2006 is claimed here; no multi-stage composition guarantees are claimed.

## Main results

* `Cslib.Crypto.simEMD_queryBounded`: `simEMD` makes at most `1` `F`-query per `P`-call.
* `Cslib.Crypto.indiffAdvantage_emd_le`: EMD query-bounded indifferentiability upper bound
  `Q * (Q + 1) / |H|`.
* `Cslib.Crypto.indiffAdvantage_emd_bitString_le`: bit-string instantiation with
  `H = BitString c`, `B = BitString (c + d)`, `T = BitString d`, and bound `Q * (Q + 1) / 2 ^ c`.
* `Cslib.Crypto.emdSameIVLenExtDistinguisher_isQueryBounded`,
  `Cslib.Crypto.emdSameIVLenExtDistinguisher_costBounded`: explicit query (`3`) and compression-call
  cost (`4`) bounds for `emdSameIVLenExtDistinguisher`.
* `Cslib.Crypto.le_indiffAdvantage_emdSameIV`: when `iv1 = iv2`, every simulator making at most
  `qS` ideal queries on its initial call suffers advantage at least `1 - qS / |T| - 1 / |H|`.

## References

* M. Bellare and T. Ristenpart, *Multi-Property-Preserving Hash Domain Extension and the EMD
  Transform*, ASIACRYPT 2006 (background credit only; no primary-PDF locator claimed).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Simulator query bound and same-IV length-extension lower bound -/

/-- `simEMD` makes at most `1` ideal-functionality `F`-query per `P`-call, ignoring private
uniform draws (with no computational runtime bound). -/
theorem simEMD_queryBounded {M H B T : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (encInv : List B × T → Option M) :
    (simEMD iv₁ iv₂ env encInv).QueryBounded 1 := by
  intro p (st : MDIndiffSimState H B)
  have hsample (f : H → MDIndiffSimState H B) :
      ProbOracleComp.IsQueryBounded
        (do
          let y ← ProbOracleComp.sample (spec := fun _ : M => H) (ProbComp.uniform H)
          pure (y, f y)) 1 :=
    ((ProbOracleComp.IsQueryBounded.sample (spec := fun _ : M => H)
      (ProbComp.uniform H)).bind fun y => .pure (y, f y) 0).mono (by decide)
  dsimp only [simEMD]
  split
  · exact .pure _ 1
  · split_ifs
    · split
      · split
        · exact (ProbOracleComp.IsQueryBounded.query (spec := fun _ : M => H) _).bind
            fun y => .pure (y, _) 0
        · exact hsample _
      · exact hsample _
    · split
      · exact hsample _
      · exact hsample _

/-- `emdSameIVLenExtDistinguisher` makes `3` external oracle calls (`2` to `H`, `1` to `P`). -/
theorem emdSameIVLenExtDistinguisher_isQueryBounded {H B T : Type}
    [Fintype T] [Nonempty T] [DecidableEq H] (iv : H) (env : B ≃ H × T) (t' : T) :
    ProbOracleComp.IsQueryBounded (emdSameIVLenExtDistinguisher iv env t') 3 :=
  indiffLenExtDistinguisher_isQueryBounded _ _ _

/-- Under EMD compression-call weighting (`emdIndiffCost id`), `emdSameIVLenExtDistinguisher`
has compression cost `4`. -/
theorem emdSameIVLenExtDistinguisher_costBounded {H B T : Type}
    [Fintype T] [Nonempty T] [DecidableEq H] (iv : H) (env : B ≃ H × T) (t' : T) :
    IndiffDistinguisher.CostBounded (emdIndiffCost id)
      (emdSameIVLenExtDistinguisher iv env t') 4 := by
  let cost : (List B × T) ⊕ (H × B) → ℕ := emdIndiffCost id
  unfold emdSameIVLenExtDistinguisher indiffLenExtDistinguisher indiffQueryH indiffQueryP
    IndiffDistinguisher.CostBounded
  exact ((ProbOracleComp.isCostBounded_sample (spec := IndiffSpec (List B × T) H (H × B) H) cost
      (ProbComp.uniform T)).bind fun t =>
    ((ProbOracleComp.isCostBounded_query (spec := IndiffSpec (List B × T) H (H × B) H) cost
      (Sum.inl ([], t))).mono (m := 1) le_rfl).bind fun h₁ =>
      ((ProbOracleComp.isCostBounded_query (spec := IndiffSpec (List B × T) H (H × B) H) cost
        (Sum.inr (iv, env.symm (h₁, t')))).mono (m := 1) le_rfl).bind fun h₂ =>
        ((ProbOracleComp.isCostBounded_query (spec := IndiffSpec (List B × T) H (H × B) H) cost
          (Sum.inl ([env.symm (iv, t)], t'))).mono (m := 2) le_rfl).bind fun h₂' =>
          .pure (decide (h₂ = h₂')) 0).mono (by decide)

/-- Universal same-IV length-extension lower bound: when `iv1 = iv2 = iv`, every simulator `S`
making at most `qS` ideal queries on its initial call `S.sim (iv, env.symm (h1, t')) S.init`
suffers distinguishing advantage at least `1 - qS / |T| - 1 / |H|` against the 3-query
distinguisher `emdSameIVLenExtDistinguisher iv env t'`, witnessing why `iv1 != iv2` is necessary
for indifferentiability whenever `qS / |T| + 1 / |H| < 1`. -/
theorem le_indiffAdvantage_emdSameIV {H B T : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B]
    [Fintype T] [Nonempty T] [DecidableEq T]
    (iv : H) (env : B ≃ H × T) (t' : T)
    (S : IndiffSimulator (List B × T) H (H × B) H) (qS : ℕ)
    (hS : ∀ h₁ : H, ProbOracleComp.IsQueryBounded (S.sim (iv, env.symm (h₁, t')) S.init) qS) :
    1 - (qS : ℝ) / Fintype.card T - 1 / Fintype.card H ≤
      indiffAdvantage (emdConstruction iv iv env id) (indiffEagerUniformFunc (H × B) H)
        (indiffLazyUniformRO (List B × T) H) S (emdSameIVLenExtDistinguisher iv env t') := by
  have hreal : indiffRealGame (emdConstruction iv iv env id) (indiffEagerUniformFunc (H × B) H)
      (emdSameIVLenExtDistinguisher iv env t') = PMF.pure true := by
    rw [indiffEagerUniformFunc, indiffRealGame_eagerOracle]
    have hfixed (f : H × B → H) :
        indiffRealFixed (emdConstruction iv iv env id) f
          (emdSameIVLenExtDistinguisher iv env t') = PMF.pure true := by
      simp only [indiffRealFixed, emdSameIVLenExtDistinguisher, indiffLenExtDistinguisher,
        indiffQueryH, indiffQueryP, interp_norm, pmf_norm, interpret_emdConstruction_pure,
        ProbComp.eval_uniform, emdEval, id_eq, mdEval_nil, mdEval_cons, decide_true,
        PMF.bind_const]
    simp [hfixed]
  exact le_indiffAdvantage_threeQueryLenExt (emdConstruction iv iv env id)
    (indiffEagerUniformFunc (H × B) H) (fun t => ([], t)) (fun t => ([env.symm (iv, t)], t'))
    (fun _ => by simp) (fun | ([], x) => some x | ([b], _) => some (env b).2 | _ => none)
    (fun _ => rfl) (fun _ => by simp) (fun h₁ => (iv, env.symm (h₁, t'))) hreal S qS hS

/-! ### Indifferentiability upper bounds -/

open scoped Classical in
/-- Query-bounded indifferentiability upper bound for Enveloped Merkle-Damgard (background credit:
Bellare-Ristenpart 2006): given distinct initialization vectors `iv1 != iv2`, a block-splitting
equivalence `env : B ~= H x T`, and an encoding `enc : M -> List B x T` with exact partial decoder
`encInv`, every distinguisher `D` of compression-call cost at most `Q` has advantage at most
`Q * (Q + 1) / |H|` against `simEMD iv1 iv2 env encInv` (which is `noncomputable` and satisfies
`QueryBounded 1` with no computational runtime bound). -/
theorem indiffAdvantage_emd_le {M H B T : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B]
    {iv₁ iv₂ : H} (hiv : iv₁ ≠ iv₂) (env : B ≃ H × T)
    (enc : M → List B × T) (encInv : List B × T → Option M)
    (hencInv : ∀ p m, encInv p = some m ↔ enc m = p)
    (D : IndiffDistinguisher M H (H × B) H) (Q : ℕ)
    (hQ : D.CostBounded (emdIndiffCost enc) Q) :
    indiffAdvantage (emdConstruction iv₁ iv₂ env enc) (indiffEagerUniformFunc (H × B) H)
      (indiffLazyUniformRO M H) (simEMD iv₁ iv₂ env encInv) D ≤
      ((Q * (Q + 1) : ℕ) : ℝ) / Fintype.card H := by
  have hB : ((Q * (Q + 1) : ℕ) : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  refine le_of_le_of_eq (indiffAdvantage_le_of_coupled_bound (emdConstruction iv₁ iv₂ env enc)
    (PMF.uniformOfFintype (H × B → H)) (fun f p => f p) (indiffLazyUniformRO M H)
    (simEMD iv₁ iv₂ env encInv) D (emdCoupledRun iv₁ iv₂ env enc encInv D)
    (fun s => s.bad = true) (fun f s => ∀ p ∈ s.table, f p.1 = p.2)
    (fun f s => emdConsistent iv₁ iv₂ env enc f s)
    (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length) hB
    (emdCoupledRun_map_fst iv₁ iv₂ env enc encInv D)
    (fun _ s hsupp hgood => by
      have hinv := (emdCoupledRun_good_inv_and_done hiv hencInv D hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      rw [toOuterMeasure_uniformOfFintype_forall_mem s.table hinv.table_nodup,
        ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))])
    (fun _ s f hsupp hgood =>
      (emdCoupledRun_good_inv_and_done hiv hencInv D hsupp (Bool.eq_false_iff.mpr hgood)).2 f)
    (fun f b => by
      have hc0 : emdConsistent iv₁ iv₂ env enc f (mdIndiffCoupledInit iv₁) :=
        ⟨rfl, emdGoodInv_init hiv env enc, fun _ h => by simp [mdIndiffCoupledInit] at h,
          fun _ h => by simp [mdIndiffCoupledInit] at h⟩
      have hw := indiffCoupled_weighted (emdConstruction iv₁ iv₂ env enc) f
        (fun m => emdEval f iv₁ iv₂ env enc m) (interpret_emdConstruction_pure f iv₁ iv₂ env enc)
        (emdPhase1Handler iv₁ iv₂ env encInv)
        (fun st => (emdPhase2All iv₁ iv₂ env enc encInv st.hQueries).run st)
        (emdConsistent iv₁ iv₂ env enc f) (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length)
        (fun s => (Fintype.card H : ℝ≥0∞) ^ (s.table.length + emdPending iv₁ iv₂ env enc s))
        (fun _ => True) (fun _ => rfl)
        (fun st hc => Internal.emdPhase2All_weighted hencInv f st.hQueries st hc
          hc.2.1.hQueries_in_cache hc.2.1.pending_in_hQueries)
        (fun q' st hc _ y1 y2 hy cont b' x2 hx hxcons => by
          have hmon := emdCoupled_run_mono iv₁ iv₂ env enc encInv (cont y1) y2 x2 b' hx
          have hybad : y2.bad = false := Bool.eq_false_iff.mpr fun hb =>
            Bool.noConfusion ((hmon.1 hb).symm.trans hxcons.1)
          refine ⟨⟨hybad, emdPhase1_preserves_goodInv hencInv (.inr q') st hc.2.1 y1 y2 hy
              hybad, fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
            fun e he => hxcons.2.2.2 e (hmon.2.2 e he)⟩, ?_⟩
          rcases q' with m | p
          · unfold emdPhase1Handler at hy
            cases hcm : st.cacheF.lookup m <;> simp only [hcm] at hy
            · supp_cases hy; exact (hxcons.2.2.2 _ (hmon.2.2 _ List.mem_cons_self)).symm
            · supp_cases hy; exact (hc.2.2.2 _ (List.mem_of_lookup_eq_some hcm)).symm
          · exact (hxcons.2.2.1 _ (hmon.2.1 _
              (emdPhase1_P_mem_table iv₁ iv₂ env encInv p st hy))).symm)
        (fun q' st hc _ c g hg => by
          rcases q' with m | p
          · exact Internal.emdWeighted_H_step f m st hc c g hg
          · exact Internal.emdWeighted_P_step hencInv f p st hc c g hg)
        D (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) D)
        b (mdIndiffCoupledInit iv₁) hc0
      simpa only [emdCoupledRun, emdCoupledFrom, mdIndiffCoupledInit, emdPending,
        mdIndiffPendingCount, List.length_nil, List.filter_nil, add_zero, pow_zero, mul_one]
        using hw)
    (Internal.emdCoupledRun_bad_le iv₁ iv₂ env enc encInv hQ)) ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv]

/-- Bit-string instantiation of `indiffAdvantage_emd_le` with chaining/digest space `BitString c`,
compression block space `BitString (c + d)`, tail space `BitString d`, block splitter
`(Fin.appendEquiv c d).symm`, and identity encoding on `List (BitString (c + d)) x BitString d`. -/
theorem indiffAdvantage_emd_bitString_le {c d : ℕ}
    {iv₁ iv₂ : BitString c} (hiv : iv₁ ≠ iv₂)
    (D : IndiffDistinguisher (List (BitString (c + d)) × BitString d) (BitString c)
      (BitString c × BitString (c + d)) (BitString c))
    (Q : ℕ) (hQ : D.CostBounded (emdIndiffCost id) Q) :
    indiffAdvantage (emdConstruction iv₁ iv₂ (Fin.appendEquiv c d).symm id)
      (indiffEagerUniformFunc (BitString c × BitString (c + d)) (BitString c))
      (indiffLazyUniformRO (List (BitString (c + d)) × BitString d) (BitString c))
      (simEMD iv₁ iv₂ (Fin.appendEquiv c d).symm some) D ≤
      ((Q * (Q + 1) : ℕ) : ℝ) / 2 ^ c := by
  have h := indiffAdvantage_emd_le hiv (Fin.appendEquiv c d).symm id some
    (fun _ _ => by simp [eq_comm]) D Q hQ
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using h

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let iv₁ : BitString 3 := fun _ => false
    let iv₂ : BitString 3 := fun _ => true
    let t₀ : BitString 1 := fun _ => false
    let D : ProbOracleComp (IndiffSpec (List (BitString (3 + 1)) × BitString 1) (BitString 3)
        (BitString 3 × BitString (3 + 1)) (BitString 3)) Bool := do
      let h₁ ← indiffQueryH ([], t₀)
      let h₂ ← indiffQueryP (iv₂, (Fin.appendEquiv 3 1) (iv₁, t₀))
      return decide (h₁ = h₂)
    indiffAdvantage (emdConstruction iv₁ iv₂ (Fin.appendEquiv 3 1).symm id)
      (indiffEagerUniformFunc (BitString 3 × BitString (3 + 1)) (BitString 3))
      (indiffLazyUniformRO (List (BitString (3 + 1)) × BitString 1) (BitString 3))
      (simEMD iv₁ iv₂ (Fin.appendEquiv 3 1).symm some) D ≤ (3 / 4 : ℝ) := by
  intro iv₁ iv₂ t₀ D
  have hiv : iv₁ ≠ iv₂ := fun h => Bool.noConfusion (congrFun h 0)
  have hQ : IndiffDistinguisher.CostBounded (emdIndiffCost id) D 2 := by
    let spec := IndiffSpec (List (BitString (3 + 1)) × BitString 1) (BitString 3)
      (BitString 3 × BitString (3 + 1)) (BitString 3)
    let cost : (List (BitString (3 + 1)) × BitString 1) ⊕ (BitString 3 × BitString (3 + 1)) → ℕ :=
      emdIndiffCost id
    unfold D indiffQueryH indiffQueryP IndiffDistinguisher.CostBounded
    exact (((ProbOracleComp.isCostBounded_query (spec := spec) cost (Sum.inl ([], t₀))).mono
        (m := 1) (by decide)).bind fun h₁ =>
      ((ProbOracleComp.isCostBounded_query (spec := spec) cost
        (Sum.inr (iv₂, (Fin.appendEquiv 3 1) (iv₁, t₀)))).mono (m := 1) (by decide)).bind fun h₂ =>
        .pure (decide (h₁ = h₂)) 0).mono (n := 2) (by decide)
  have h := indiffAdvantage_emd_bitString_le hiv D 2 hQ
  norm_num at h
  exact h

private example :
    let iv : BitString 4 := fun _ => false
    let t₁ : BitString 4 := fun _ => true
    let S := simEMD iv iv (Fin.appendEquiv 4 4).symm some
    (7 / 8 : ℝ) ≤
      indiffAdvantage (emdConstruction iv iv (Fin.appendEquiv 4 4).symm id)
        (indiffEagerUniformFunc (BitString 4 × BitString (4 + 4)) (BitString 4))
        (indiffLazyUniformRO (List (BitString (4 + 4)) × BitString 4) (BitString 4))
        S (emdSameIVLenExtDistinguisher iv (Fin.appendEquiv 4 4).symm t₁) := by
  intro iv t₁ S
  have h := le_indiffAdvantage_emdSameIV iv (Fin.appendEquiv 4 4).symm t₁ S 1 fun h₁ =>
    simEMD_queryBounded iv iv (Fin.appendEquiv 4 4).symm some _ _
  rw [BitString.card] at h
  norm_num at h
  exact h

private example :
    (simEMD (M := List (BitString (3 + 1)) × BitString 1) (H := BitString 3)
      (B := BitString (3 + 1)) (T := BitString 1)
      (fun _ => false) (fun _ => true) (Fin.appendEquiv 3 1).symm some).QueryBounded 1 :=
  simEMD_queryBounded _ _ _ _

end Cslib.Crypto
