/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.ChopMDBasic
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.ChopMDSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Tactic.SuppCases

/-!
# Chop-MD (Output-Truncated Merkle-Damgard) Indifferentiability

This module proves query-bounded indifferentiability of output-truncated Merkle-Damgard
(Chop-MD, after [CoronDodisMalinaudPuniya2005]) over a random compression function
`f : (O * C) * B -> O * C` whose chaining value splits into an output component `O` and a
chopped suffix component `C`.

Unlike prefix-free Merkle-Damgard, Chop-MD requires **no** prefix-free encoding: any decodable
nonempty encoding `enc : M -> List B` achieves distinguishing advantage at most `Q^2 / |C|`
against the explicit simulator `simChopMD` (`indiffAdvantage_chopMD_le`), including unpadded
iteration over all nonempty block sequences `{bs : List B // bs != []}`
(`indiffAdvantage_chopMD_unpadded_le`).

The construction (`chopMDConstruction`), simulator (`simChopMD`), query bound
(`simChopMD_queryBounded`), and decoder (`chopMDUnpaddedInv`) are re-exported from
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.ChopMDBasic`, while internal coupling
invariants and weighted consistency lemmas from
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.ChopMDSim` are imported privately so
they are not re-exported.

## Scope

* **Information-theoretic / query-bounded model:** `indiffAdvantage_chopMD_le` and
  `indiffAdvantage_chopMD_unpadded_le` hold against arbitrary probabilistic distinguishers with
  cost/query budgets (`IndiffDistinguisher.CostBounded`), with no computational runtime bound on
  `D` or `encInv`.
* **Simulator query bound (no runtime bound):** `simChopMD` is `noncomputable` and carries no
  computational runtime bound; `simChopMD_queryBounded` certifies only
  `(simChopMD iv encInv).QueryBounded 1` (at most `1` ideal-functionality `F`-query per
  `P`-call, ignoring private uniform draws).
* **Product representation and parameter regime:** Chaining values are modeled as pairs `O * C`
  (matching `n + s`-bit strings with `|O| = 2^n` and `|C| = 2^s`). The bound `Q^2 / |C|` is valid
  for all finite nonempty `O, C` and becomes non-vacuous when `Q^2 < |C|` (for `|C| = 1`, no bits
  are chopped and the bound exceeds `1` for every `Q >= 1`).
* **Citation status:** `[CoronDodisMalinaudPuniya2005]` is recorded from `references.bib`
  metadata without primary PDF inspection; exact theorem/page locators are marked `unverified` in
  `CslibFrontierResults.Entries.IndiffChopMD`.

## Main results

* `Cslib.Crypto.indiffAdvantage_chopMD_le`: Chop-MD indifferentiability bound `Q^2 / |C|` for
  any decodable nonempty encoding `enc : M -> List B`.
* `Cslib.Crypto.indiffAdvantage_chopMD_unpadded_le`: unpadded Chop-MD bound
  `(qH * L + qF)^2 / |C|` over all nonempty block sequences `{bs : List B // bs != []}`.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgard Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Main indifferentiability bounds -/

open scoped Classical in
/-- **Chop-MD query-bounded indifferentiability** (after [CoronDodisMalinaudPuniya2005]):
iterating any decodable nonempty encoding `enc : M -> List B` (not required to be prefix-free)
and truncating each output from `O * C` to `O` gives distinguishing advantage at most `Q^2 / |C|`
against the `noncomputable` simulator `simChopMD iv encInv` (which carries no computational
runtime bound, only `QueryBounded 1` by `simChopMD_queryBounded`) for every distinguisher `D` of
compression-call cost at most `Q`. -/
theorem indiffAdvantage_chopMD_le {M O C B : Type} [DecidableEq M]
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [Fintype B] [DecidableEq B]
    (iv : O × C) (enc : M → List B) (henc_ne : ∀ m, enc m ≠ [])
    (encInv : List B → Option M) (hencInv : ∀ blks m, encInv blks = some m ↔ enc m = blks)
    (D : IndiffDistinguisher M O ((O × C) × B) (O × C)) (Q : ℕ)
    (hQ : D.CostBounded (mdIndiffCost enc) Q) :
    indiffAdvantage (chopMDConstruction iv enc) (indiffEagerUniformFunc ((O × C) × B) (O × C))
      (indiffLazyUniformRO M O) (simChopMD iv encInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C := by
  refine indiffAdvantage_le_of_coupled (chopMDConstruction iv enc)
    (PMF.uniformOfFintype ((O × C) × B → O × C)) (fun f p => f p) (indiffLazyUniformRO M O)
    (simChopMD iv encInv) D (chopCoupledRun iv enc encInv D) (fun s => s.bad = true)
    (fun f s => ∀ p ∈ s.table, f p.1 = p.2) (fun f s => chopConsistent iv enc f s)
    (fun s => (Fintype.card (O × C) : ℝ≥0∞) ^ s.table.length) Fintype.card_pos
    (chopCoupledRun_map_fst iv enc encInv D)
    (fun _ s hsupp hgood => by
      have hinv := (chopCoupledRun_good_inv_and_done henc_ne hencInv D hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      rw [toOuterMeasure_uniformOfFintype_forall_mem s.table hinv.table_nodup,
        ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))])
    (fun _ s f hsupp hgood =>
      (chopCoupledRun_good_inv_and_done henc_ne hencInv D hsupp (Bool.eq_false_iff.mpr hgood)).2 f)
    (fun f b => by
      have hc0 : chopConsistent iv enc f (chopInit iv) :=
        ⟨rfl, chopGoodInv_init iv enc henc_ne, fun _ h => by simp [chopInit] at h,
          fun _ h => by simp [chopInit] at h⟩
      have hw := indiffCoupled_weighted (chopMDConstruction iv enc) f
        (fun m => (mdEval f iv (enc m)).1) (fun m => interpret_chopMDConstruction_pure f iv enc m)
        (chopPhase1Handler iv encInv)
        (fun st => (chopPhase2All iv enc encInv st.hQueries).run st)
        (chopConsistent iv enc f) (fun s => (Fintype.card (O × C) : ℝ≥0∞) ^ s.table.length)
        (Internal.chopWeight iv enc) (fun _ => True) (fun _ => rfl)
        (fun st hc => Internal.chopPhase2All_weighted hencInv f st.hQueries st hc
          hc.2.1.pending_in_hQueries)
        (fun q' st hc _ y1 y2 hy cont b' x2 hx hxcons => by
          have hmon := chopCoupled_run_mono iv enc encInv (cont y1) y2 x2 b' hx
          have hybad : y2.bad = false := Bool.eq_false_iff.mpr fun hb =>
            Bool.noConfusion ((hmon.1 hb).symm.trans hxcons.1)
          refine ⟨⟨hybad, chopPhase1_preserves_goodInv hencInv (.inr q') st hc.2.1 y1 y2 hy
              hybad, fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
            fun e he => hxcons.2.2.2 e (hmon.2.2 e he)⟩, ?_⟩
          rcases q' with m | p
          · unfold chopPhase1Handler at hy
            cases hcm : st.cacheF.lookup m <;> simp only [hcm] at hy
            · supp_cases hy; exact (hxcons.2.2.2 _ (hmon.2.2 _ List.mem_cons_self)).symm
            · supp_cases hy; exact (hc.2.2.2 _ (List.mem_of_lookup_eq_some hcm)).symm
          · exact (hxcons.2.2.1 _ (hmon.2.1 _ (chopPhase1_P_mem_table iv encInv p st hy))).symm)
        (fun q' st hc _ c g hg => by
          rcases q' with m | p
          · exact Internal.chopWeighted_H_step f m st hc c g hg
          · exact Internal.chopWeighted_P_step hencInv f p st hc c g hg)
        D (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) D)
        b (chopInit iv) hc0
      simpa only [chopCoupledRun, chopCoupledFrom, chopInit, Internal.chopWeight, chopPending,
        List.length_nil, List.filter_nil, pow_zero, mul_one] using hw)
    (Internal.chopCoupledRun_bad_le iv enc encInv hQ)

/-- **Unpadded Chop-MD indifferentiability** over all nonempty block sequences
`{bs : List B // bs != []}` (after [CoronDodisMalinaudPuniya2005]): for every distinguisher `D`
making at most `qH` hash queries of at most `L` blocks each and at most `qF` compression queries,
the advantage against `simChopMD iv chopMDUnpaddedInv` (`QueryBounded 1`, no runtime bound) is
at most `(qH * L + qF)^2 / |C|`. -/
theorem indiffAdvantage_chopMD_unpadded_le {O C B : Type}
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [Fintype B] [DecidableEq B]
    (iv : O × C)
    (D : IndiffDistinguisher {bs : List B // bs ≠ []} O ((O × C) × B) (O × C))
    (qH L qF : ℕ)
    (hH : D.CostBounded mdIndiffCountH qH)
    (hLen : ProbOracleComp.QueriesSatisfy
      (fun | .inl (m : {bs : List B // bs ≠ []}) => m.val.length ≤ L | .inr _ => True) D)
    (hF : D.CostBounded mdIndiffCountP qF) :
    indiffAdvantage (chopMDConstruction iv Subtype.val)
      (indiffEagerUniformFunc ((O × C) × B) (O × C))
      (indiffLazyUniformRO {bs : List B // bs ≠ []} O)
      (simChopMD iv chopMDUnpaddedInv) D ≤
      ((qH * L + qF : ℕ) : ℝ) ^ 2 / Fintype.card C := by
  have hcostH : D.CostBounded
      (fun | .inl (m : {bs : List B // bs ≠ []}) => m.val.length | .inr _ => 0) (qH * L) :=
    hH.mul_of_le_of_queriesSatisfy hLen fun
      | .inl _, _ | .inr (.inr _), _ => Nat.zero_le _
      | .inr (.inl m), hlen => by simpa [mdIndiffCountH] using hlen
  have hQ : D.CostBounded (mdIndiffCost (Subtype.val : {bs : List B // bs ≠ []} → List B))
      (qH * L + qF) :=
    (hcostH.add hF).of_le fun q => by
      rcases q with _ | (_ | _) <;> simp [mdIndiffCost, mdIndiffCountP]
  refine indiffAdvantage_chopMD_le iv Subtype.val (fun m => m.property) chopMDUnpaddedInv
    (fun blks m => by
      cases blks with
      | nil => simp [chopMDUnpaddedInv, m.property]
      | cons b bs =>
        simp only [chopMDUnpaddedInv, Option.some.injEq]
        exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩)
    D (qH * L + qF) hQ

/-! ### Closed non-vacuous parameter witnesses -/

private example :
    (simChopMD (M := {bs : List Bool // bs ≠ []}) (O := Bool) (C := Fin 4) (B := Bool)
      (false, 0) chopMDUnpaddedInv).QueryBounded 1 :=
  simChopMD_queryBounded (false, 0) chopMDUnpaddedInv

private example :
    let D : IndiffDistinguisher {bs : List Bool // bs ≠ []} Bool ((Bool × Fin 4) × Bool)
        (Bool × Fin 4) :=
      Bind.bind (m := ProbOracleComp
        (IndiffSpec {bs : List Bool // bs ≠ []} Bool ((Bool × Fin 4) × Bool) (Bool × Fin 4)))
        (indiffQueryP ((false, (0 : Fin 4)), false))
        (fun r : Bool × Fin 4 => pure r.1)
    indiffAdvantage (chopMDConstruction (false, (0 : Fin 4)) Subtype.val)
      (indiffEagerUniformFunc ((Bool × Fin 4) × Bool) (Bool × Fin 4))
      (indiffLazyUniformRO {bs : List Bool // bs ≠ []} Bool)
      (simChopMD (false, (0 : Fin 4)) chopMDUnpaddedInv) D ≤ 1 / 4 := by
  intro D
  have hQ : D.CostBounded (mdIndiffCost (Subtype.val : {bs : List Bool // bs ≠ []} → List Bool))
      1 := by
    dsimp only [D, IndiffDistinguisher.CostBounded, indiffQueryP]
    exact (ProbOracleComp.isCostBounded_query
      (spec := IndiffSpec {bs : List Bool // bs ≠ []} Bool ((Bool × Fin 4) × Bool) (Bool × Fin 4))
      (mdIndiffCost (Subtype.val : {bs : List Bool // bs ≠ []} → List Bool))
      (Sum.inr ((false, (0 : Fin 4)), false))).bind fun r : Bool × Fin 4 => .pure r.1 0
  have h := indiffAdvantage_chopMD_le (false, (0 : Fin 4))
    (Subtype.val : {bs : List Bool // bs ≠ []} → List Bool)
    (fun m => m.property) chopMDUnpaddedInv
    (fun blks m => by
      cases blks with
      | nil => simp [chopMDUnpaddedInv, m.property]
      | cons b bs =>
        simp only [chopMDUnpaddedInv, Option.some.injEq]
        exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩)
    D 1 hQ
  simpa using h

private example :
    let m0 : {bs : List Bool // bs ≠ []} := ⟨[false], List.cons_ne_nil _ _⟩
    let D : IndiffDistinguisher {bs : List Bool // bs ≠ []} Bool ((Bool × Fin 4) × Bool)
        (Bool × Fin 4) :=
      indiffQueryH m0
    indiffAdvantage (chopMDConstruction (false, (0 : Fin 4)) Subtype.val)
      (indiffEagerUniformFunc ((Bool × Fin 4) × Bool) (Bool × Fin 4))
      (indiffLazyUniformRO {bs : List Bool // bs ≠ []} Bool)
      (simChopMD (false, (0 : Fin 4)) chopMDUnpaddedInv) D ≤ 1 / 4 := by
  intro m0 D
  have hH : D.CostBounded mdIndiffCountH 1 :=
    ProbOracleComp.isCostBounded_query mdIndiffCountH (Sum.inl m0)
  have hF : D.CostBounded mdIndiffCountP 0 :=
    ProbOracleComp.isCostBounded_query mdIndiffCountP (Sum.inl m0)
  have h := indiffAdvantage_chopMD_unpadded_le (false, (0 : Fin 4)) D 1 1 0 hH
    (OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by simp [m0], fun b => .pure b⟩) hF
  simpa using h

end Cslib.Crypto
