/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM.Protocol
public import CslibFrontier.Crypto.Protocols.Ligero.IOP
import CslibFrontier.Foundations.Data.Code.ProximityGap.Unique
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.Ring

/-!
# Full Ligero Bad-Event, Column-Survival, and Straight-Line RBR Knowledge Soundness

Proves the complete single-repetition bad-event probability bound (`ligeroRepBadSet_prob_le`,
`≤ n / |F|` with zero factor-of-2 union loss across far LDT, near cross-row linear/copy, and
near quadratic-triple violations), the deterministic passing-column upper bound
(`card_passingColsOfResp_le`, `≤ max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1)`),
and straight-line deterministic round-by-round knowledge soundness
(`ligeroPublicCoinIOP_rbrKnowledgeSound`, `ligeroGoodStep_round0_escape_le`,
`ligeroGoodStep_round1_escape_le`) for `ligeroPublicCoinIOP` and `ligeroFullRel`.

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.ligeroRepBadSet`: per-repetition pre-response exceptional
  challenge set on `LigeroRepChal F m nLin nQuad`.
* `Cslib.Crypto.Protocols.Ligero.passingColsOfResp`: columns surviving all `rRep` repetitions
  (LDT + dot + quad).
* `Cslib.Crypto.Protocols.Ligero.ligeroDoomed`, `ligeroGoodStep`: transcript prefix state and
  non-escaping step predicates for 2-round `ligeroPublicCoinIOP`.

## Main results

* `Cslib.Crypto.Protocols.Ligero.ligeroRepBadSet_prob_le`: single-repetition bad-event probability
  `≤ n / |F|` with zero factor-of-2 loss across linear/copy and quadratic failures.
* `Cslib.Crypto.Protocols.Ligero.card_passingColsOfResp_le`: deterministic passing-column upper
  bound `≤ max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1)` whenever at least one
  repetition avoids `ligeroRepBadSet`.
* `Cslib.Crypto.Protocols.Ligero.ligeroPublicCoinIOP_rbrKnowledgeSound`:
  `IOPDeterministicRoundByRoundKnowledgeSoundness` for `ligeroPublicCoinIOP` with
  `ligeroIopExtract`.
* `Cslib.Crypto.Protocols.Ligero.ligeroGoodStep_round0_escape_le`,
  `ligeroGoodStep_round1_escape_le`, `ligeroGoodStep_escape_le`: per-round and combined challenge
  escape bounds `(n / |F|) ^ rRep`, `(gMax / n) ^ t`, and their maximum across all doomed prefixes.

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017, Sections 4.1–4.2,
  pp. 2092–2094.
* [S. M. Johnson, *A New Upper Bound for Error-Correcting Codes*][Johnson1962],
  IRE Trans. Inf. Theory, 1962 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Finset Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.Probability.PMF
open scoped ENNReal

section LigeroBadAndCols

private theorem exists_uniqueMaximal_of_near {F : Type} [Field F]
    {m n k e : ℕ} {α : Fin n → F} (hα : Function.Injective α) (he : 2 * e + k ≤ n)
    {u₀ : Fin n → F} {U : Fin m → Fin n → F} (hnear : HasInterleavedAgreement α k e u₀ U) :
    ∃ D' : Finset (Fin n), Fintype.card (Fin n) - e ≤ D'.card ∧
      ∃ v : Option (Fin m) → Fin n → F, (∀ j, v j ∈ reedSolomon α k) ∧
        (∀ i ∈ D', ∀ j, Option.elim' u₀ U j i = v j i) ∧
        ∀ D'' w, Fintype.card (Fin n) - e ≤ D''.card → (∀ j, w j ∈ reedSolomon α k) →
          (∀ i ∈ D'', ∀ j, Option.elim' u₀ U j i = w j i) → D'' ⊆ D' ∧ w = v := by
  classical
  rcases hnear with ⟨D₀, hD₀, v₀, hv₀, V, hV, hag⟩
  refine exists_uniqueMaximal_correlatedAgreement_of_exists hα
    (by simpa only [Fintype.card_fin] using he)
    ⟨D₀, hD₀, Option.elim' v₀ V, fun j => by cases j <;> simp only [Option.elim', hv₀, hV],
      fun i hi j => by cases j with
        | none => exact (hag i hi).1
        | some row => exact (hag i hi).2 row⟩

private noncomputable def extendRsFromS {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (k : ℕ)
    (S : Finset (Fin n)) (q : S → F) : Fin n → F :=
  open scoped Classical in
  if h : ∃ w : Fin n → F, w ∈ reedSolomon α (2 * k - 1) ∧ ∀ i : S, w i.val = q i then
    Classical.choose h
  else 0

private def linResidual {F : Type} [Field F] {m nLin nQuad w n k : ℕ} {α : Fin n → F}
    (x : LigeroFullStmt F m nLin nQuad w n k α) (V : Fin m → Fin n → F) (c : Fin nLin) : F :=
  x.verTarget (fun i => ∑ row : Fin m, x.A c row i * V row i) - x.b c

private def quadResidual {F : Type} [Field F] {m nLin nQuad w n k : ℕ} {α : Fin n → F}
    (x : LigeroFullStmt F m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (s : Fin w) (q : Fin nQuad) : F :=
  x.slotEval s (fun i => V (x.zRow q) i - V (x.xRow q) i * V (x.yRow q) i)

/-- Per-repetition pre-response bad challenge event on `LigeroRepChal F m nLin nQuad`:
deterministic pre-challenge split across far LDT, near linear/copy violation, and near quadratic
violation at a fixed violated slot `s₀`, incurring **zero** union-bound factor of 2. -/
noncomputable def ligeroRepBadSet {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) (r : Fin rRep) :
    Set (LigeroRepChal F m nLin nQuad) :=
  open scoped Classical in
  if hnear : HasInterleavedAgreement α k e (uLdtOfTable hnd π₀ r) (witOfTable hnd π₀) then
    let hmax := exists_uniqueMaximal_of_near hα he hnear
    let S := Classical.choose hmax
    let vFam := Classical.choose (Classical.choose_spec hmax).2
    let V : Fin m → Fin n → F := fun row => vFam (some row)
    if ligeroFullRel x V then ∅
    else if _ : ∃ c : Fin nLin, linResidual x V c ≠ 0 then
      {ch | (ch.cLdt, ch.cDot) ∈
        nearBadEvent α k S (uLdtOfTable hnd π₀ r) (vFam none) (witOfTable hnd π₀) V
          (uDotOfTable hnd π₀ r) (fun qW => x.verTarget (extendRsFromS α k S qW))
          (linResidual x V)}
    else if hq : ∃ s : Fin w, ∃ q : Fin nQuad, quadResidual x V s q ≠ 0 then
      let s₀ := Classical.choose hq
      {ch | (ch.cLdt, ch.cQuad) ∈
        nearBadEvent α k S (uLdtOfTable hnd π₀ r) (vFam none) (witOfTable hnd π₀) V
          (uQuadOfTable hnd π₀ r) (fun qW => x.slotEval s₀ (extendRsFromS α k S qW))
          (quadResidual x V s₀)}
    else ∅
  else
    {ch | ch.cLdt ∈ farBadEvent α k e (uLdtOfTable hnd π₀ r) (witOfTable hnd π₀)}

private lemma maximal_discrepancy_of_near {F : Type} [Field F] {m n k e : ℕ} {α : Fin n → F}
    {u₀ : Fin n → F} {U : Fin m → Fin n → F} {S : Finset (Fin n)}
    {vFam : Option (Fin m) → Fin n → F}
    (hS_card : Fintype.card (Fin n) - e ≤ S.card)
    (hv_rs : ∀ j, vFam j ∈ reedSolomon α k)
    (hv_ag : ∀ i ∈ S, ∀ j, Option.elim' u₀ U j i = vFam j i)
    (hv_max : ∀ D'' w, Fintype.card (Fin n) - e ≤ D''.card → (∀ j, w j ∈ reedSolomon α k) →
      (∀ i ∈ D'', ∀ j, Option.elim' u₀ U j i = w j i) → D'' ⊆ S ∧ w = vFam) :
    ∀ i ∈ Finset.univ \ S,
      u₀ i ≠ vFam none i ∨ ∃ row : Fin m, U row i ≠ vFam (some row) i := by
  intro i hiB
  have hiNotS : i ∉ S := (Finset.mem_sdiff.mp hiB).2
  by_contra hEq
  push Not at hEq
  have hSub : insert i S ⊆ S := (hv_max (insert i S) vFam
    (hS_card.trans (Finset.card_le_card (Finset.subset_insert i S))) hv_rs fun j hj idx => by
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · cases idx with
        | none => exact hEq.1
        | some row => exact hEq.2 row
      · exact hv_ag j hjS idx).1
  exact hiNotS (hSub (Finset.mem_insert_self i S))

private theorem ligeroRepBadSet_near_prob_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) (r : Fin rRep)
    (hnear : HasInterleavedAgreement α k e (uLdtOfTable hnd π₀ r) (witOfTable hnd π₀)) :
    (uniformOfFintype (LigeroRepChal F m nLin nQuad)).toOuterMeasure
        (ligeroRepBadSet hα he hnd x π₀ r) ≤
      (n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  set u₀ := uLdtOfTable hnd π₀ r
  set U := witOfTable hnd π₀
  have hmax := exists_uniqueMaximal_of_near hα he hnear
  set S := Classical.choose hmax
  have hS_spec := Classical.choose_spec hmax
  have hS_card : Fintype.card (Fin n) - e ≤ S.card := hS_spec.1
  set vFam := Classical.choose hS_spec.2
  rcases Classical.choose_spec hS_spec.2 with ⟨hv_rs, hv_ag, hv_max⟩
  set V : Fin m → Fin n → F := fun row => vFam (some row)
  have hS_deg : 2 * k - 1 ≤ S.card := by
    rw [Fintype.card_fin] at hS_card
    omega
  have hB_diff := maximal_discrepancy_of_near hS_card hv_rs hv_ag hv_max
  by_cases hrel : ligeroFullRel x V
  · rw [ligeroRepBadSet, dite_eq_left_of_eq_true (eq_true hnear),
      ite_eq_left_of_eq_true _ _ (eq_true hrel)]
    simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, zero_le]
  · by_cases hlin : ∃ c : Fin nLin, linResidual x V c ≠ 0
    · rw [ligeroRepBadSet, dite_eq_left_of_eq_true (eq_true hnear),
        ite_eq_right_of_eq_false _ _ (eq_false hrel), dite_eq_left_of_eq_true (eq_true hlin),
        toOuterMeasure_repChal_ldtDot]
      simpa only [Fintype.card_fin] using nearBadEvent_prob_le hα hk S hS_deg u₀ (vFam none)
        U V hB_diff (uDotOfTable hnd π₀ r) (fun qW => x.verTarget (extendRsFromS α k S qW))
        (linResidual x V) hlin
    · by_cases hquad : ∃ s : Fin w, ∃ q : Fin nQuad, quadResidual x V s q ≠ 0
      · rw [ligeroRepBadSet, dite_eq_left_of_eq_true (eq_true hnear),
          ite_eq_right_of_eq_false _ _ (eq_false hrel), dite_eq_right_of_eq_false (eq_false hlin),
          dite_eq_left_of_eq_true (eq_true hquad), toOuterMeasure_repChal_ldtQuad]
        simpa only [Fintype.card_fin] using nearBadEvent_prob_le hα hk S hS_deg u₀ (vFam none)
          U V hB_diff (uQuadOfTable hnd π₀ r)
          (fun qW => x.slotEval (Classical.choose hquad) (extendRsFromS α k S qW))
          (quadResidual x V (Classical.choose hquad)) (Classical.choose_spec hquad)
      · rw [ligeroRepBadSet, dite_eq_left_of_eq_true (eq_true hnear),
          ite_eq_right_of_eq_false _ _ (eq_false hrel), dite_eq_right_of_eq_false (eq_false hlin),
          dite_eq_right_of_eq_false (eq_false hquad)]
        simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, zero_le]

/-- **Every single repetition's pre-response bad set has uniform probability at most `n / |F|`**
(zero factor-of-2 union loss across far LDT, linear/copy, and quadratic). -/
theorem ligeroRepBadSet_prob_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) (r : Fin rRep) :
    (uniformOfFintype (LigeroRepChal F m nLin nQuad)).toOuterMeasure
        (ligeroRepBadSet hα he hnd x π₀ r) ≤
      (n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  by_cases hnear : HasInterleavedAgreement α k e (uLdtOfTable hnd π₀ r) (witOfTable hnd π₀)
  · exact ligeroRepBadSet_near_prob_le hα hk he hSdeg hnd x π₀ r hnear
  · simp only [ligeroRepBadSet, hnear, ↓reduceDIte]
    rw [toOuterMeasure_repChal_ldt]
    simpa only [Fintype.card_fin] using
      farBadEvent_prob_le hα (by simpa only [Fintype.card_fin] using he)
        (uLdtOfTable hnd π₀ r) (witOfTable hnd π₀) hnear

/-- Set of extension columns `i : Fin n` passing all `rRep` repetitions (LDT + dot + quad) of a
response `resp` against Round-0 table `π₀` and challenges `cRep`. -/
@[expose] noncomputable def passingColsOfResp {F : Type} [Field F]
    {m nLin nQuad w n k d rRep : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad)
    (resp : LigeroRespSym F n rRep) : Finset (Fin n) :=
  open scoped Classical in
  Finset.univ.filter fun i : Fin n =>
    ligeroColCheck x cRep resp (colOfTable hnd π₀ i) i

private lemma mem_passingColsOfResp {F : Type} [Field F]
    {m nLin nQuad w n k d rRep : ℕ} {α : Fin n → F} {hnd : n ≤ 2 ^ d}
    {x : LigeroFullStmt F m nLin nQuad w n k α}
    {π₀ : OracleTable d (LigeroOracleSym F m n rRep)}
    {cRep : Fin rRep → LigeroRepChal F m nLin nQuad}
    {resp : LigeroRespSym F n rRep} {i : Fin n}
    (hi : i ∈ passingColsOfResp hnd x π₀ cRep resp) :
    ligeroColCheck x cRep resp (colOfTable hnd π₀ i) i := by
  classical
  exact (Finset.mem_filter.mp hi).2

private lemma extendRsFromS_eq_of_mem {F : Type} [Field F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (S : Finset (Fin n)) (hS_deg : 2 * k - 1 ≤ S.card)
    {w : Fin n → F} (hw : w ∈ reedSolomon α (2 * k - 1)) :
    extendRsFromS α k S (fun i : S => w i.val) = w := by
  have hexW : ∃ u, u ∈ reedSolomon α (2 * k - 1) ∧ ∀ i : S, u i.val = w i.val :=
    ⟨w, hw, fun _ => rfl⟩
  rw [extendRsFromS, dite_eq_left_of_eq_true (eq_true hexW)]
  have hsp := Classical.choose_spec hexW
  exact eq_of_eqOn_reedSolomon hα.injOn hS_deg hsp.1 hw fun i hi => hsp.2 ⟨i, hi⟩

private lemma passingCols_mem_S_of_ldt_eq {F : Type} [Field F]
    {m nLin nQuad w n k d rRep : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad) (r₀ : Fin rRep) (resp : LigeroRespSym F n rRep)
    (S : Finset (Fin n)) (v₀ : Fin n → F) (V : Fin m → Fin n → F)
    (hBgood : ¬ ∃ i ∈ Finset.univ \ S,
      (uLdtOfTable hnd π₀ r₀ i - v₀ i) +
        ∑ row : Fin m, (cRep r₀).cLdt row * (witOfTable hnd π₀ row i - V row i) = 0)
    (hpEq : resp.pLdt r₀ = affineComb v₀ V (cRep r₀).cLdt)
    {i : Fin n} (hi : i ∈ passingColsOfResp hnd x π₀ cRep resp) : i ∈ S := by
  by_contra hiNotS
  apply hBgood
  refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiNotS⟩, ?_⟩
  have hldt := (mem_passingColsOfResp hi r₀).1
  rw [hpEq] at hldt
  simp only [affineComb, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hldt
  have hs0 : (uLdtOfTable hnd π₀ r₀ i +
      ∑ r : Fin m, (cRep r₀).cLdt r * witOfTable hnd π₀ r i) -
      (v₀ i + ∑ r : Fin m, (cRep r₀).cLdt r * V r i) = 0 := by
    dsimp only [uLdtOfTable, witOfTable]
    rw [← hldt, sub_self]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib] at hs0
  simpa only [← mul_sub] using hs0

private theorem card_passingCols_near_rel_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep e nConstr : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (hnd : n ≤ 2 ^ d) (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad) (r₀ : Fin rRep) (resp : LigeroRespSym F n rRep)
    (S : Finset (Fin n)) (hS_card : Fintype.card (Fin n) - e ≤ S.card)
    (hS_deg : 2 * k - 1 ≤ S.card) (v₀ : Fin n → F) (V : Fin m → Fin n → F)
    (hv₀ : v₀ ∈ reedSolomon α k) (hVrs : ∀ row, V row ∈ reedSolomon α k)
    (hagree : ∀ i ∈ S, uLdtOfTable hnd π₀ r₀ i = v₀ i ∧ ∀ row, witOfTable hnd π₀ row i = V row i)
    (uMask pRel : Fin n → F) (cRel : Fin nConstr → F)
    (evalLin : (Fin n → F) →ₗ[F] F) (rowTerm : Fin nConstr → Fin n → F)
    (target Δ : Fin nConstr → F) (hΔ : ∀ c, Δ c = evalLin (rowTerm c) - target c)
    (hrowRS : ∀ c, rowTerm c ∈ reedSolomon α (2 * k - 1))
    (hgood : ((cRep r₀).cLdt, cRel) ∉ nearBadEvent α k S (uLdtOfTable hnd π₀ r₀) v₀
      (witOfTable hnd π₀) V uMask (fun qW => evalLin (extendRsFromS α k S qW)) Δ)
    (hpLdt : resp.pLdt r₀ ∈ reedSolomon α k) (hpRel : pRel ∈ reedSolomon α (2 * k - 1))
    (hevalP : evalLin pRel = ∑ c : Fin nConstr, cRel c * target c)
    (hpEq : resp.pLdt r₀ = affineComb v₀ V (cRep r₀).cLdt)
    (hcol : ∀ i ∈ passingColsOfResp hnd x π₀ cRep resp, i ∈ S →
      pRel i = uMask i + ∑ c : Fin nConstr, cRel c * rowTerm c i) :
    (passingColsOfResp hnd x π₀ cRep resp).card ≤
      max (e + k - 1) (johnsonThreshold n k - 1) := by
  classical
  let vRel : Fin n → F := fun i => ∑ c : Fin nConstr, cRel c * rowTerm c i
  have heq_v : vRel = ∑ c : Fin nConstr, cRel c • rowTerm c := by
    ext i
    simp only [vRel, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hvRel_rs : vRel ∈ reedSolomon α (2 * k - 1) := by
    rw [heq_v]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hrowRS c)
  have hextS := extendRsFromS_eq_of_mem hα S hS_deg (Submodule.sub_mem _ hpRel hvRel_rs)
  simp only [Pi.sub_apply] at hextS
  have htarget : evalLin (extendRsFromS α k S (fun i : S => pRel i.val - vRel i.val)) +
      ∑ c : Fin nConstr, cRel c * Δ c = 0 := by
    rw [hextS, map_sub, hevalP, heq_v, map_sum]
    have hsum : ∑ c : Fin nConstr, evalLin (cRel c • rowTerm c) =
        ∑ c : Fin nConstr, cRel c * evalLin (rowTerm c) :=
      Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul]
    rw [hsum]
    simp only [hΔ, mul_sub, Finset.sum_sub_distrib]
    ring
  have hsub : passingColsOfResp hnd x π₀ cRep resp ⊆ Finset.univ.filter fun i : Fin n =>
      resp.pLdt r₀ i = affineComb (uLdtOfTable hnd π₀ r₀) (witOfTable hnd π₀) (cRep r₀).cLdt i ∧
      pRel i = uMask i + vRel i := fun i hi => by
    have hiS := passingCols_mem_S_of_ldt_eq hnd x π₀ cRep r₀ resp S v₀ V
      (fun h => hgood (Or.inl h)) hpEq hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, hcol i hi hiS⟩
    simpa only [affineComb, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      uLdtOfTable, witOfTable] using (mem_passingColsOfResp hi r₀).1
  have hnear_le := card_passingCols_near_le hα S hS_card (uLdtOfTable hnd π₀ r₀) v₀
    (witOfTable hnd π₀) V hv₀ hVrs hagree uMask (fun qW => evalLin (extendRsFromS α k S qW))
    Δ (cRep r₀).cLdt cRel hgood (resp.pLdt r₀) hpLdt pRel vRel hpRel hvRel_rs htarget
  simpa only [Fintype.card_fin] using (Finset.card_le_card hsub).trans hnear_le

private lemma passingColsOfResp_subset_ldt {F : Type} [Field F] [DecidableEq F]
    {m nLin nQuad w n k d rRep : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad) (r₀ : Fin rRep)
    (resp : LigeroRespSym F n rRep) :
    passingColsOfResp hnd x π₀ cRep resp ⊆
      Finset.univ.filter fun i : Fin n => resp.pLdt r₀ i =
        affineComb (uLdtOfTable hnd π₀ r₀) (witOfTable hnd π₀) (cRep r₀).cLdt i :=
  fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
    simpa only [affineComb, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      uLdtOfTable, witOfTable] using (mem_passingColsOfResp hi r₀).1⟩

/-- **Core deterministic column bound**: if challenge `cRep` avoids `ligeroRepBadSet` on at least
one repetition `r₀`, the extracted witness `ligeroExtractFromTable α k hnd e π₀` fails
`ligeroFullRel x`, and `resp` passes `ligeroRespValid`, then `passingColsOfResp` has size at most
`max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1)`. -/
theorem card_passingColsOfResp_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    (hnotRel : ¬ ligeroFullRel x (ligeroExtractFromTable α k hnd e π₀))
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad)
    (r₀ : Fin rRep) (hgood : cRep r₀ ∉ ligeroRepBadSet hα he hnd x π₀ r₀)
    (resp : LigeroRespSym F n rRep) (hresp : ligeroRespValid x cRep resp) :
    (passingColsOfResp hnd x π₀ cRep resp).card ≤
      max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) := by
  classical
  by_cases hnear : HasInterleavedAgreement α k e (uLdtOfTable hnd π₀ r₀) (witOfTable hnd π₀)
  · refine le_trans ?_ (max_le_max_right _ (le_max_right _ _))
    have hmax := exists_uniqueMaximal_of_near hα he hnear
    set S := Classical.choose hmax
    have hS_spec := Classical.choose_spec hmax
    set vFam := Classical.choose hS_spec.2
    rcases Classical.choose_spec hS_spec.2 with ⟨hv_rs, hv_ag, _⟩
    set V : Fin m → Fin n → F := fun row => vFam (some row)
    have hagree : ∀ i ∈ S, uLdtOfTable hnd π₀ r₀ i = vFam none i ∧
        ∀ row, witOfTable hnd π₀ row i = V row i :=
      fun i hi => ⟨hv_ag i hi none, fun row => hv_ag i hi (some row)⟩
    have hSc : n - e ≤ S.card := (Nat.sub_le_sub_right (Fintype.card_fin _).ge _).trans hS_spec.1
    have hV_notRel : ¬ ligeroFullRel x V := fun hVrel => hnotRel <|
      (ligeroExtractFromTable_eq_of_agreement hα he hnd π₀ (D' := S) hSc
        (fun row => hv_rs (some row)) (fun i hi => (hagree i hi).2)) ▸ hVrel
    have hS_deg : 2 * k - 1 ≤ S.card := hSdeg.trans hSc
    rcases hresp r₀ with ⟨hpLdt, hpDot, hpQuad, htar, hslot0⟩
    by_cases hpEq : resp.pLdt r₀ = affineComb (vFam none) V (cRep r₀).cLdt
    · by_cases hlin : ∃ c : Fin nLin, linResidual x V c ≠ 0
      · rw [ligeroRepBadSet, dite_eq_left_of_eq_true (eq_true hnear),
          ite_eq_right_of_eq_false _ _ (eq_false hV_notRel),
          dite_eq_left_of_eq_true (eq_true hlin)] at hgood
        exact card_passingCols_near_rel_le hα hnd x π₀ cRep r₀ resp S hS_spec.1 hS_deg (vFam none)
          V (hv_rs none) (fun row => hv_rs (some row)) hagree (uDotOfTable hnd π₀ r₀) (resp.pDot r₀)
          (cRep r₀).cDot x.verTarget (fun c i => ∑ row : Fin m, x.A c row i * V row i) x.b
          (linResidual x V) (fun _ => rfl) (linRowSum_mem_reedSolomon x fun row => hv_rs (some row))
          hgood hpLdt hpDot htar hpEq fun i hi hiS => by
            rw [(mem_passingColsOfResp hi r₀).2.1]
            exact congrArg (uDotOfTable hnd π₀ r₀ i + ·) (Finset.sum_congr rfl fun c _ =>
              congrArg _ (Finset.sum_congr rfl fun row _ => congrArg _ ((hagree i hiS).2 row)))
      · have hquad : ∃ s : Fin w, ∃ q : Fin nQuad, quadResidual x V s q ≠ 0 := by
          by_contra hnq
          push Not at hlin hnq
          exact hV_notRel
            ⟨fun r => hv_rs (some r), fun c => sub_eq_zero.mp (hlin c), fun q s => hnq s q⟩
        rw [ligeroRepBadSet, dite_eq_left_of_eq_true (eq_true hnear),
          ite_eq_right_of_eq_false _ _ (eq_false hV_notRel),
          dite_eq_right_of_eq_false (eq_false hlin),
          dite_eq_left_of_eq_true (eq_true hquad)] at hgood
        exact card_passingCols_near_rel_le hα hnd x π₀ cRep r₀ resp S hS_spec.1 hS_deg (vFam none)
          V (hv_rs none) (fun row => hv_rs (some row)) hagree (uQuadOfTable hnd π₀ r₀)
          (resp.pQuad r₀) (cRep r₀).cQuad (x.slotEval (Classical.choose hquad))
          (fun q i => V (x.zRow q) i - V (x.xRow q) i * V (x.yRow q) i) (fun _ => 0)
          (quadResidual x V (Classical.choose hquad)) (fun _ => (sub_zero _).symm)
          (quadDiff_mem_reedSolomon x fun row => hv_rs (some row)) hgood hpLdt hpQuad
          (by simp only [mul_zero, Finset.sum_const_zero, hslot0]) hpEq fun i hi hiS => by
            rw [(mem_passingColsOfResp hi r₀).2.2]
            exact congrArg (uQuadOfTable hnd π₀ r₀ i + ·) (Finset.sum_congr rfl fun q _ =>
              congrArg _ (congrArg₂ (· - ·) ((hagree i hiS).2 _)
                (congrArg₂ (· * ·) ((hagree i hiS).2 _) ((hagree i hiS).2 _))))
    · exact ((Finset.card_le_card (passingColsOfResp_subset_ldt hnd x π₀ cRep r₀ resp)).trans
        (card_passingCols_ldt_nonmatch_le hα S hS_spec.1 (uLdtOfTable hnd π₀ r₀) (vFam none)
          (witOfTable hnd π₀) V (hv_rs none) (fun row => hv_rs (some row)) hagree (cRep r₀).cLdt
          (resp.pLdt r₀) hpLdt hpEq)).trans (le_max_left _ _)
  · simp only [ligeroRepBadSet, hnear, ↓reduceDIte] at hgood
    exact ((Finset.card_le_card (passingColsOfResp_subset_ldt hnd x π₀ cRep r₀ resp)).trans <| by
      simpa only [Fintype.card_fin] using card_passingCols_far_le (uLdtOfTable hnd π₀ r₀)
        (witOfTable hnd π₀) (cRep r₀).cLdt hgood (resp.pLdt r₀) (hresp r₀).1).trans
      ((le_max_left _ _).trans (le_max_left _ _))

end LigeroBadAndCols

section RoundByRoundKnowledgeSoundness

/-- Transcript prefix state predicate for straight-line round-by-round knowledge soundness of
2-round `ligeroPublicCoinIOP`. -/
@[expose] noncomputable def ligeroDoomed {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α) :
    List (OracleTable d (LigeroOracleSym F m n rRep) × LigeroChal F m nLin nQuad n rRep t) → Prop
  | [] => True
  | [(π₀, c₀)] =>
      ligeroFullRel x (ligeroExtractFromTable α k hnd e π₀) ∨
        ∃ r₀ : Fin rRep, c₀.1 r₀ ∉ ligeroRepBadSet hα he hnd x π₀ r₀
  | [(π₀, c₀), (π₁, c₁)] =>
      ligeroFullRel x (ligeroExtractFromTable α k hnd e π₀) ∨
        match π₁ ⟨0, Nat.two_pow_pos d⟩ with
        | Sum.inl _ => True
        | Sum.inr resp =>
            ¬ ligeroRespValid x c₀.1 resp ∨
              ∃ q : Fin t, c₁.2 q ∉ passingColsOfResp hnd x π₀ c₀.1 resp
  | _ :: _ :: _ :: _ => True

/-- Non-escaping round step predicate for straight-line knowledge soundness of
`ligeroPublicCoinIOP`. -/
@[expose] noncomputable def ligeroGoodStep {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (pref : List (OracleTable d (LigeroOracleSym F m n rRep) × LigeroChal F m nLin nQuad n rRep t))
    (π : OracleTable d (LigeroOracleSym F m n rRep))
    (c : LigeroChal F m nLin nQuad n rRep t) : Prop :=
  ligeroDoomed hα he hnd x (pref ++ [(π, c)])

@[simp]
theorem ligeroGoodStep_nil {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    (c₀ : LigeroChal F m nLin nQuad n rRep t) :
    ligeroGoodStep hα he hnd x [] π₀ c₀ =
      (ligeroFullRel x (ligeroExtractFromTable α k hnd e π₀) ∨
        ∃ r₀ : Fin rRep, c₀.1 r₀ ∉ ligeroRepBadSet hα he hnd x π₀ r₀) :=
  rfl

@[simp]
theorem ligeroGoodStep_singleton {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    (c₀ : LigeroChal F m nLin nQuad n rRep t)
    (π₁ : OracleTable d (LigeroOracleSym F m n rRep))
    (c₁ : LigeroChal F m nLin nQuad n rRep t) :
    ligeroGoodStep hα he hnd x [(π₀, c₀)] π₁ c₁ =
      (ligeroFullRel x (ligeroExtractFromTable α k hnd e π₀) ∨
        match π₁ ⟨0, Nat.two_pow_pos d⟩ with
        | Sum.inl _ => True
        | Sum.inr resp =>
            ¬ ligeroRespValid x c₀.1 resp ∨
              ∃ q : Fin t, c₁.2 q ∉ passingColsOfResp hnd x π₀ c₀.1 resp) :=
  rfl

@[simp]
theorem ligeroGoodStep_cons_cons {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (e₀ e₁ : OracleTable d (LigeroOracleSym F m n rRep) × LigeroChal F m nLin nQuad n rRep t)
    (rest : List (OracleTable d (LigeroOracleSym F m n rRep) × LigeroChal F m nLin nQuad n rRep t))
    (π : OracleTable d (LigeroOracleSym F m n rRep))
    (c : LigeroChal F m nLin nQuad n rRep t) :
    ligeroGoodStep hα he hnd x (e₀ :: e₁ :: rest) π c = True := by
  simp only [ligeroGoodStep, List.cons_append]
  cases rest <;> rfl

/-- **Straight-line `IOPDeterministicRoundByRoundKnowledgeSoundness`** of `ligeroPublicCoinIOP`
with Round-0 UDR extractor `ligeroIopExtract` (for arbitrary honest blinding masks `masks`). -/
theorem ligeroPublicCoinIOP_rbrKnowledgeSound {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep) :
    IOPDeterministicRoundByRoundKnowledgeSoundness
      (ligeroPublicCoinIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
        (rRep := rRep) (t := t) α hnd masks)
      ligeroFullRel (ligeroIopExtract hnd e)
      (ligeroDoomed hα he hnd) (ligeroGoodStep hα he hnd) where
  init_doomed _ := trivial
  step_doomed _ _ _ _ _ hgood := hgood
  extract_of_doomed x oracles chals hd hver := by
    have hofFn : (List.ofFn fun j : Fin 2 => (oracles j, chals j)) =
        [(oracles 0, chals 0), (oracles 1, chals 1)] := rfl
    rw [hofFn] at hd
    rcases hd with hrel | hfail
    · exact hrel
    · exfalso
      simp only [iopVerify, iopAnswers, ligeroPublicCoinIOP, List.map_cons, List.map_ofFn] at hver
      cases h1 : oracles 1 ⟨0, Nat.two_pow_pos d⟩ with
      | inl col =>
        rw [h1] at hver
        exact Bool.false_ne_true hver
      | inr resp =>
        rw [h1] at hver hfail
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
        rcases hfail with hbadResp | ⟨q, hqNot⟩
        · exact hbadResp hver.1
        · have hq := hver.2.2 q
          simp only [List.getElem?_ofFn, q.isLt, ↓reduceDIte, Function.comp_apply] at hq
          cases h0 : oracles 0 ⟨((chals 1).2 q).val, lt_of_lt_of_le ((chals 1).2 q).isLt hnd⟩ with
          | inl col =>
            rw [h0] at hq
            apply hqNot
            classical
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa only [colOfTable, h0] using hq
          | inr _ =>
            rw [h0] at hq
            exact hq

/-- **Round-0 challenge escape bound** for `ligeroPublicCoinIOP`: across `rRep` independent
repetitions, a cheating Round-0 oracle escapes `ligeroGoodStep` with probability at most
`(n / |F|) ^ rRep`. -/
theorem ligeroGoodStep_round0_escape_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep t e : ℕ} [NeZero n] {α : Fin n → F} (hα : Function.Injective α)
    (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) :
    (uniformOfFintype (LigeroChal F m nLin nQuad n rRep t)).toOuterMeasure
        {c | ¬ ligeroGoodStep hα he hnd x [] π₀ c} ≤
      ((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep := by
  have hsub : {c : LigeroChal F m nLin nQuad n rRep t | ¬ ligeroGoodStep hα he hnd x [] π₀ c} ⊆
      {c | ∀ r : Fin rRep, c.1 r ∈ ligeroRepBadSet hα he hnd x π₀ r} := by
    intro c hc r
    by_contra hnot
    exact hc (Or.inr ⟨r, hnot⟩)
  calc (uniformOfFintype (LigeroChal F m nLin nQuad n rRep t)).toOuterMeasure
          {c | ¬ ligeroGoodStep hα he hnd x [] π₀ c}
      ≤ (uniformOfFintype (LigeroChal F m nLin nQuad n rRep t)).toOuterMeasure
          {c | ∀ r : Fin rRep, c.1 r ∈ ligeroRepBadSet hα he hnd x π₀ r} :=
        MeasureTheory.measure_mono hsub
    _ = (uniformOfFintype (Fin rRep → LigeroRepChal F m nLin nQuad)).toOuterMeasure
          {cRep | ∀ r : Fin rRep, cRep r ∈ ligeroRepBadSet hα he hnd x π₀ r} :=
        toOuterMeasure_uniformOfFintype_fst
          (Equiv.refl ((Fin rRep → LigeroRepChal F m nLin nQuad) × (Fin t → Fin n)))
          (fun cRep => ∀ r : Fin rRep, cRep r ∈ ligeroRepBadSet hα he hnd x π₀ r)
    _ ≤ ((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep :=
        toOuterMeasure_forall_bad_le_pow _ fun r =>
          ligeroRepBadSet_prob_le hα hk he hSdeg hnd x π₀ r

/-- **Round-1 column-query escape bound** for `ligeroPublicCoinIOP`: from any doomed Round-0
transcript `[(π₀, c₀)]`, an arbitrary Round-1 response oracle `π₁` escapes `ligeroGoodStep` across
`t` independent column queries with probability at most `(gMax / n) ^ t`, where
`gMax = max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1)`. -/
theorem ligeroGoodStep_round1_escape_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep t e : ℕ} [NeZero n] {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    (c₀ : LigeroChal F m nLin nQuad n rRep t)
    (hd : ligeroDoomed hα he hnd x [(π₀, c₀)])
    (π₁ : OracleTable d (LigeroOracleSym F m n rRep)) :
    (uniformOfFintype (LigeroChal F m nLin nQuad n rRep t)).toOuterMeasure
        {c | ¬ ligeroGoodStep hα he hnd x [(π₀, c₀)] π₁ c} ≤
      (((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
        (n : ℝ≥0∞)) ^ t := by
  have hEmpty : (∀ c : LigeroChal F m nLin nQuad n rRep t,
      ligeroGoodStep hα he hnd x [(π₀, c₀)] π₁ c) →
      (uniformOfFintype (LigeroChal F m nLin nQuad n rRep t)).toOuterMeasure
          {c | ¬ ligeroGoodStep hα he hnd x [(π₀, c₀)] π₁ c} ≤
        (((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
          (n : ℝ≥0∞)) ^ t := fun hAll => by
    rw [show {c : LigeroChal F m nLin nQuad n rRep t |
        ¬ ligeroGoodStep hα he hnd x [(π₀, c₀)] π₁ c} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun c hc => hc (hAll c), MeasureTheory.measure_empty]
    exact zero_le
  by_cases hrel : ligeroFullRel x (ligeroExtractFromTable α k hnd e π₀)
  · exact hEmpty fun _ => Or.inl hrel
  · obtain ⟨r₀, hgood⟩ := hd.resolve_left hrel
    cases h1 : π₁ ⟨0, Nat.two_pow_pos d⟩ with
    | inl _ => exact hEmpty fun _ => Or.inr (by simp only [h1])
    | inr resp =>
      by_cases hresp : ligeroRespValid x c₀.1 resp
      · have hsub : {c : LigeroChal F m nLin nQuad n rRep t |
            ¬ ligeroGoodStep hα he hnd x [(π₀, c₀)] π₁ c} ⊆
            {c | ∀ q : Fin t, c.2 q ∈ passingColsOfResp hnd x π₀ c₀.1 resp} := by
          intro c hc q
          by_contra hnot
          refine hc (Or.inr ?_)
          simp only [h1]
          exact Or.inr ⟨q, hnot⟩
        calc (uniformOfFintype (LigeroChal F m nLin nQuad n rRep t)).toOuterMeasure
                {c | ¬ ligeroGoodStep hα he hnd x [(π₀, c₀)] π₁ c}
            ≤ (uniformOfFintype (LigeroChal F m nLin nQuad n rRep t)).toOuterMeasure
                {c | ∀ q : Fin t, c.2 q ∈ passingColsOfResp hnd x π₀ c₀.1 resp} :=
              MeasureTheory.measure_mono hsub
          _ = (uniformOfFintype (Fin t → Fin n)).toOuterMeasure
                {Q | ∀ q : Fin t, Q q ∈ passingColsOfResp hnd x π₀ c₀.1 resp} :=
              toOuterMeasure_uniformOfFintype_fst
                (Equiv.prodComm (Fin rRep → LigeroRepChal F m nLin nQuad) (Fin t → Fin n))
                (fun Q => ∀ q : Fin t, Q q ∈ passingColsOfResp hnd x π₀ c₀.1 resp)
          _ ≤ (((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
                (n : ℝ≥0∞)) ^ t := by
              simpa only [Fintype.card_fin] using toOuterMeasure_colQuery_withRep_le
                (passingColsOfResp hnd x π₀ c₀.1 resp)
                (card_passingColsOfResp_le hα he hSdeg hnd x π₀ hrel c₀.1 r₀ hgood resp hresp) t
      · exact hEmpty fun _ => Or.inr (by
          simp only [h1]
          exact Or.inl hresp)

/-- **Combined per-round escape bound** for `ligeroPublicCoinIOP`: from any doomed transcript
prefix `pref`, any prover oracle `π` escapes `ligeroGoodStep` with probability at most
`max ((n / |F|) ^ rRep) ((gMax / n) ^ t)` (directly discharging `BCS` per-round escape premises). -/
theorem ligeroGoodStep_escape_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {m nLin nQuad w n k d rRep t e : ℕ} [NeZero n] {α : Fin n → F} (hα : Function.Injective α)
    (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e) (hnd : n ≤ 2 ^ d)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (pref : List (OracleTable d (LigeroOracleSym F m n rRep) × LigeroChal F m nLin nQuad n rRep t))
    (hd : ligeroDoomed hα he hnd x pref)
    (π : OracleTable d (LigeroOracleSym F m n rRep)) :
    (uniformOfFintype (LigeroChal F m nLin nQuad n rRep t)).toOuterMeasure
        {c | ¬ ligeroGoodStep hα he hnd x pref π c} ≤
      max (((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep)
        ((((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
          (n : ℝ≥0∞)) ^ t) := by
  match pref with
  | [] =>
    exact (ligeroGoodStep_round0_escape_le hα hk he hSdeg hnd x π).trans (le_max_left _ _)
  | [(π₀, c₀)] =>
    exact (ligeroGoodStep_round1_escape_le hα he hSdeg hnd x π₀ c₀ hd π).trans (le_max_right _ _)
  | e₀ :: e₁ :: rest =>
    rw [show {c : LigeroChal F m nLin nQuad n rRep t |
        ¬ ligeroGoodStep hα he hnd x (e₀ :: e₁ :: rest) π c} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ hc => hc (by
        rw [ligeroGoodStep_cons_cons]
        trivial), MeasureTheory.measure_empty]
    exact zero_le

-- Non-vacuous cheating-oracle witness over any finite field `F` (`n = 2`, `k = 1`, `e = 0`,
-- `d = 1`, `rRep = 1`): on an all-zero Round-0 oracle against `b = 1`, `ligeroRepBadSet` has
-- strictly positive probability `≤ 2 / |F|` (`cDot = 0` hits `0 ∈ johnsonMaskList`).
private example {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {α : Fin 2 → F} (hα : Function.Injective α) :
    let he : 2 * 0 + 1 ≤ 2 := by decide
    let hnd : 2 ≤ 2 ^ 1 := by decide
    let x : LigeroFullStmt F 1 1 0 1 2 1 α :=
      { A := fun _ _ _ => 0, hA := fun _ _ => Submodule.zero_mem _, b := fun _ => 1,
        xRow := Fin.elim0, yRow := Fin.elim0, zRow := Fin.elim0,
        slotEval := fun _ => LinearMap.proj (0 : Fin 2) }
    let π₀ : OracleTable 1 (LigeroOracleSym F 1 2 1) :=
      ligeroHonestColTable (fun _ _ => (0 : F)) (zeroBlinding F 2 1)
    0 < (uniformOfFintype (LigeroRepChal F 1 1 0)).toOuterMeasure
          (ligeroRepBadSet hα he hnd x π₀ 0) ∧
      (uniformOfFintype (LigeroRepChal F 1 1 0)).toOuterMeasure
          (ligeroRepBadSet hα he hnd x π₀ 0) ≤ (2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have he : 2 * 0 + 1 ≤ 2 := by decide
  have hSdeg : 2 * 1 - 1 ≤ 2 - 0 := by decide
  have hnd : 2 ≤ 2 ^ 1 := by decide
  let x : LigeroFullStmt F 1 1 0 1 2 1 α :=
    { A := fun _ _ _ => 0, hA := fun _ _ => Submodule.zero_mem _, b := fun _ => 1,
      xRow := Fin.elim0, yRow := Fin.elim0, zRow := Fin.elim0,
      slotEval := fun _ => LinearMap.proj (0 : Fin 2) }
  let π₀ : OracleTable 1 (LigeroOracleSym F 1 2 1) :=
    ligeroHonestColTable (fun _ _ => (0 : F)) (zeroBlinding F 2 1)
  have hnear : HasInterleavedAgreement α 1 0 (uLdtOfTable hnd π₀ 0) (witOfTable hnd π₀) :=
    ⟨Finset.univ, by decide, 0, Submodule.zero_mem _, fun _ => 0, fun _ => Submodule.zero_mem _,
      fun i _ => by simp only [uLdtOfTable, witOfTable, colOfTable, π₀, ligeroHonestColTable,
        zeroBlinding, i.isLt, ↓reduceDIte, Pi.zero_apply, and_self, implies_true]⟩
  have hmax := exists_uniqueMaximal_of_near hα he hnear
  set S : Finset (Fin 2) := Classical.choose hmax
  have hS_spec := Classical.choose_spec hmax
  set vFam := Classical.choose hS_spec.2
  have hS1 : 2 * 1 - 1 ≤ S.card := by
    have hcard : Fintype.card (Fin 2) - 0 ≤ S.card := hS_spec.1
    rw [Fintype.card_fin] at hcard
    omega
  have hrel : ¬ ligeroFullRel x (fun row => vFam (some row)) := fun h =>
    zero_ne_one <| by
      simpa only [x, LigeroFullStmt.verTarget, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, LinearMap.proj_apply, zero_mul, Finset.sum_const_zero] using h.2.1 0
  have hlin : ∃ c : Fin 1, linResidual x (fun row => vFam (some row)) c ≠ 0 :=
    ⟨0, by
      simp only [linResidual, x, LigeroFullStmt.verTarget, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, LinearMap.proj_apply, zero_mul, Finset.sum_const_zero, zero_sub,
        ne_eq, neg_eq_zero]
      exact one_ne_zero⟩
  have hmem : (⟨fun _ => 0, fun _ => 0, Fin.elim0⟩ : LigeroRepChal F 1 1 0) ∈
      ligeroRepBadSet hα he hnd x π₀ 0 := by
    rw [ligeroRepBadSet, dite_eq_left_of_eq_true (eq_true hnear),
      ite_eq_right_of_eq_false _ _ (eq_false hrel), dite_eq_left_of_eq_true (eq_true hlin)]
    refine Or.inr ⟨0, mem_johnsonMaskList.mpr ⟨Submodule.zero_mem _, ?_⟩, ?_⟩
    · have hu0 : (fun i : S => uDotOfTable hnd π₀ 0 i.val) = 0 := funext fun i => by
        simp only [uDotOfTable, colOfTable, π₀, ligeroHonestColTable, zeroBlinding, Pi.zero_apply]
        split_ifs <;> rfl
      rw [hu0, hammingDist_self, add_zero]
      exact johnsonThreshold_le_of_le hS1
    · dsimp only
      rw [show (0 : S → F) = fun i => (0 : Fin 2 → F) i.val from rfl,
        extendRsFromS_eq_of_mem hα S hS1 (Submodule.zero_mem _)]
      simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine ⟨?_, by simpa only [Nat.cast_ofNat] using
    ligeroRepBadSet_prob_le hα (by decide) he hSdeg hnd x π₀ 0⟩
  classical
  rw [toOuterMeasure_uniformOfFintype]
  exact ENNReal.mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)).ne'
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

-- Concrete Round-1 escape witness at `n = 2`, `k = 1`, `e = 0`, `t = 2`: `johnsonThreshold 2 1 = 2`
-- gives exact bound `(1 / 2) ^ 2`.
private example {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {α : Fin 2 → F} (hα : Function.Injective α)
    (x : LigeroFullStmt F 1 1 0 1 2 1 α)
    (π₀ π₁ : OracleTable 1 (LigeroOracleSym F 1 2 1))
    (c₀ : LigeroChal F 1 1 0 2 1 2)
    (hd : ligeroDoomed hα (by decide : 2 * 0 + 1 ≤ 2) (by decide : 2 ≤ 2 ^ 1) x [(π₀, c₀)]) :
    (uniformOfFintype (LigeroChal F 1 1 0 2 1 2)).toOuterMeasure
        {c | ¬ ligeroGoodStep hα (by decide : 2 * 0 + 1 ≤ 2) (by decide : 2 ≤ 2 ^ 1) x
          [(π₀, c₀)] π₁ c} ≤
      ((1 : ℝ≥0∞) / (2 : ℝ≥0∞)) ^ 2 := by
  have hj : johnsonThreshold 2 1 = 2 := by
    have hle2 : johnsonThreshold 2 1 ≤ 2 := johnsonThreshold_le_iff.mpr (by decide)
    have hnot1 : ¬ johnsonThreshold 2 1 ≤ 1 := johnsonThreshold_le_iff.not.mpr (by decide)
    omega
  have hmax1 : max (max (2 - 0 - 1) (0 + 1 - 1)) (johnsonThreshold 2 1 - 1) = 1 := by
    rw [hj]
    decide
  simpa only [hmax1, Nat.cast_one, Nat.cast_ofNat] using
    ligeroGoodStep_round1_escape_le hα (by decide : 2 * 0 + 1 ≤ 2)
      (by decide : 2 * 1 - 1 ≤ 2 - 0) (by decide : 2 ≤ 2 ^ 1) x π₀ c₀ hd π₁

end RoundByRoundKnowledgeSoundness

end Cslib.Crypto.Protocols.Ligero
