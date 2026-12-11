/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Defs
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round AFK22 Without-Replacement Tree-Finder & Presampling Coupling

Defines `InteractiveProver`, the recursive without-replacement AFK22 tree-finder (`scanChallenges`,
`treeExtract`), its soundness (`treeExtract_sound`) and hard run cap (`treeExtract_cost_le`), and
the deterministic presampling equivalence coupling `treeExtract` to `detExtract`.

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.InteractiveProver`, `.run`, `.acceptProb`: multi-round
  interactive prover.
* `Cslib.Crypto.Protocols.TreeSpecialSound.retainProb`, `.knowledgeErrorProd`, `.knowledgeErrorSum`:
  survival factor and
  AFK22 product/additive knowledge error formulas.
* `Cslib.Crypto.Protocols.TreeSpecialSound.scanChallenges`, `.mkNodeFromList`, `.treeExtract`,
  `.maxExtractRuns`:
  without-replacement multi-round tree-finder and its worst-case call cap.
* `Cslib.Crypto.Protocols.TreeSpecialSound.summary`, `.detScan`, `.detExtract`, `.detQueriedPos`:
  deterministic
  presampled oracle model for one round of `treeExtract`.

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.InteractiveProver.acceptProb_step`: single-round
  unfolding of acceptance.
* `Cslib.Crypto.Protocols.TreeSpecialSound.knowledgeErrorProd_le_sum`: `κ_tree ≤ ∑ (k_i - 1) /
  |Chal_i|`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_sound`: every returned tree passes
  `AllAccept`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_cost_le`: every outcome makes at most
  `maxExtractRuns rs` calls.
* `Cslib.Crypto.Protocols.TreeSpecialSound.scanChallenges_map_eq_detScan`,
  `.treeExtract_round_map_eq_detExtract`,
  `.equiv_eval_zero_uniform`: presampling coupling between `treeExtract` and `detExtract`.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat–Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], TCC 2022 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ## 1. Multi-Round Interactive Prover and AFK22 Knowledge Error -/

/-- Multi-round stateful public-coin prover over a protocol round list `rs`. -/
inductive InteractiveProver (Resp : Type) : List RoundSpec → Type 1 where
  /-- Leaf computation producing a final response `PMF Resp`. -/
  | done (resp : PMF Resp) : InteractiveProver Resp []
  /-- Round computation sampling `(msg, state)` and continuing on the verifier challenge. -/
  | step {hd : RoundSpec} {tl : List RoundSpec} (State : Type)
      (first : PMF (hd.Msg × State))
      (next : State → hd.Chal → InteractiveProver Resp tl) :
      InteractiveProver Resp (hd :: tl)

/-- Execute a multi-round interactive prover against uniform verifier challenges. -/
@[expose] noncomputable def InteractiveProver.run {Resp : Type} :
    {rs : List RoundSpec} → InteractiveProver Resp rs → PMF (AllMsgs rs × AllChals rs × Resp)
  | [], .done resp => resp.map fun r => (PUnit.unit, PUnit.unit, r)
  | hd :: _, .step _ first next => do
    let (m, st) ← first
    let c ← PMF.uniformOfFintype hd.Chal
    let (ms, cs, r) ← (next st c).run
    return ((m, ms), (c, cs), r)

/-- Real-valued single-run acceptance probability of an interactive prover against `check`. -/
@[expose] noncomputable def InteractiveProver.acceptProb {Resp : Type}
    {rs : List RoundSpec} (P : InteractiveProver Resp rs)
    (check : AllMsgs rs → AllChals rs → Resp → Bool) : ℝ :=
  ((P.run.map fun (ms, cs, r) => check ms cs r) true).toReal

/-- One-round unfolding of `InteractiveProver.acceptProb`. -/
theorem InteractiveProver.acceptProb_step {Resp : Type} {hd : RoundSpec} {tl : List RoundSpec}
    {State : Type} (first : PMF (hd.Msg × State))
    (next : State → hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    (InteractiveProver.step State first next).acceptProb check =
      ∑' p : hd.Msg × State, (first p).toReal *
        𝔼 c : hd.Chal, (next p.2 c).acceptProb fun ms cs r => check (p.1, ms) (c, cs) r := by
  classical
  have hrun : ((InteractiveProver.step State first next).run.map
      fun (ms, cs, r) => check ms cs r) =
      first.bind fun p => (PMF.uniformOfFintype hd.Chal).bind fun c =>
        (next p.2 c).run.map fun (ms, cs, r) => check (p.1, ms) (c, cs) r := by
    simp only [InteractiveProver.run, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    rfl
  rw [InteractiveProver.acceptProb, hrun, PMF.bind_apply]
  rw [ENNReal.tsum_toReal_eq (f := fun p =>
    first p * ((PMF.uniformOfFintype hd.Chal).bind fun c =>
      (next p.2 c).run.map fun (ms, cs, r) => check (p.1, ms) (c, cs) r) true)
    (fun p => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine tsum_congr fun p => ?_
  rw [ENNReal.toReal_mul]
  congr 1
  exact Probability.PMF.toReal_uniformOfFintype_bind_apply
    (fun c => (next p.2 c).run.map fun (ms, cs, r) => check (p.1, ms) (c, cs) r) true

/-- Multiplicative survival factor `∏ (1 - (k_i - 1) / |Chal_i|)` for AFK22 Theorem 1. -/
@[expose] noncomputable def retainProb : (rs : List RoundSpec) → (ks : List ℕ) → ℝ
  | [], _ => 1
  | _, [] => 1
  | hd :: tl, k :: rest =>
    (1 - ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal) * retainProb tl rest

/-- Product-form AFK22 knowledge error `κ_tree := 1 - ∏ (1 - (k_i - 1) / |Chal_i|)`. -/
@[expose] noncomputable def knowledgeErrorProd (rs : List RoundSpec) (ks : List ℕ) : ℝ :=
  1 - retainProb rs ks

/-- Additive union-bound knowledge error `∑ (k_i - 1) / |Chal_i|`. -/
@[expose] noncomputable def knowledgeErrorSum : (rs : List RoundSpec) → (ks : List ℕ) → ℝ
  | [], _ => 0
  | _, [] => 0
  | hd :: tl, k :: rest =>
    ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal + knowledgeErrorSum tl rest

/-- `retainProb rs ks` is strictly positive whenever `k_i ≤ |Chal_i|` for every round. -/
theorem retainProb_pos : ∀ (rs : List RoundSpec) (ks : List ℕ),
    (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) → 0 < retainProb rs ks
  | [], _, _ => by simp only [retainProb, zero_lt_one]
  | _ :: _, [], _ => by simp only [retainProb, zero_lt_one]
  | hd :: tl, k :: rest, h => by
    simp only [retainProb]
    have hhd : k ≤ Fintype.card hd.Chal := h (hd, k) (by simp only [List.zip_cons_cons,
      List.mem_cons, true_or])
    have hN : (0 : ℝ) < Fintype.card hd.Chal := Nat.cast_pos.mpr Fintype.card_pos
    have h1 : (0 : ℝ) < 1 - ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal := by
      have hk : ((k - 1 : ℕ) : ℝ) < Fintype.card hd.Chal := by
        cases k with
        | zero => simp only [Nat.zero_sub, Nat.cast_zero]; exact hN
        | succ k' =>
          simp only [Nat.add_sub_cancel]
          exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hhd
      rw [sub_pos, div_lt_one hN]
      exact hk
    exact mul_pos h1 (retainProb_pos tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true]))

/-- `retainProb rs ks` is at most `1` whenever `k_i ≤ |Chal_i|` for every round. -/
theorem retainProb_le_one : ∀ (rs : List RoundSpec) (ks : List ℕ),
    (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) → retainProb rs ks ≤ 1
  | [], _, _ => by simp only [retainProb, le_refl]
  | _ :: _, [], _ => by simp only [retainProb, le_refl]
  | hd :: tl, k :: rest, h => by
    simp only [retainProb]
    have h1 : 1 - ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal ≤ 1 := by
      have hdiv : 0 ≤ ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal := by positivity
      linarith
    have htl := retainProb_le_one tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    have htl0 := retainProb_pos tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    calc (1 - ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal) * retainProb tl rest
        ≤ 1 * retainProb tl rest := mul_le_mul_of_nonneg_right h1 htl0.le
      _ ≤ 1 := by linarith

/-- The product-form AFK22 knowledge error `1 - ∏ (1 - (k_i - 1) / N_i)` is bounded above by the
sum `∑ (k_i - 1) / N_i` whenever `k_i ≤ N_i`. -/
theorem knowledgeErrorProd_le_sum : ∀ (rs : List RoundSpec) (ks : List ℕ),
    (∀ rk ∈ rs.zip ks, rk.2 ≤ Fintype.card rk.1.Chal) →
      knowledgeErrorProd rs ks ≤ knowledgeErrorSum rs ks
  | [], _, _ => by simp only [knowledgeErrorProd, retainProb, knowledgeErrorSum, sub_self, le_refl]
  | _ :: _, [], _ => by
    simp only [knowledgeErrorProd, retainProb, knowledgeErrorSum, sub_self, le_refl]
  | hd :: tl, k :: rest, h => by
    simp only [knowledgeErrorProd, retainProb, knowledgeErrorSum]
    have htl_pos := retainProb_pos tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    have htl_le := retainProb_le_one tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    have ih := knowledgeErrorProd_le_sum tl rest fun rk hrk =>
      h rk (by simp only [List.zip_cons_cons, List.mem_cons, hrk, or_true])
    simp only [knowledgeErrorProd] at ih
    have hhd : ((k - 1 : ℕ) : ℝ) / Fintype.card hd.Chal ≥ 0 := by positivity
    nlinarith

/-! ## 2. Without-Replacement Tree-Finder (`scanChallenges`, `treeExtract`) -/

/-- Without-replacement sequential scan over a duplicate-free list `cs`, collecting `need`
successful subtrees from `sub` while tracking total recursive run count `cost`. -/
@[expose] noncomputable def scanChallenges {C : Type} {α : Type*} [DecidableEq C] (total : ℕ)
    (sub : C → PMF (Option α × ℕ)) :
    (need : ℕ) → (cs : List C) → (acc : List (C × α)) → (cost : ℕ) →
    (acc.length + need = total) → (acc.map Prod.fst).Nodup → cs.Nodup →
    (∀ x ∈ cs, x ∉ acc.map Prod.fst) →
    PMF (Option { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup } × ℕ)
  | 0, _, acc, cost, hLen, hNodup, _, _ =>
    PMF.pure (some ⟨acc, by simpa only [Nat.add_zero] using hLen, hNodup⟩, cost)
  | _ + 1, [], _, cost, _, _, _, _ =>
    PMF.pure (none, cost)
  | need' + 1, c :: cs', acc, cost, hLen, hNodup, hCsNodup, hDisj => do
    let (r, dc) ← sub c
    have hCs' : cs'.Nodup := (List.nodup_cons.mp hCsNodup).2
    have hcNot : c ∉ cs' := (List.nodup_cons.mp hCsNodup).1
    have hDisjKeep : ∀ x ∈ cs', x ∉ acc.map Prod.fst :=
      fun x hx => hDisj x (List.mem_cons_of_mem c hx)
    match r with
    | none =>
      scanChallenges total sub (need' + 1) cs' acc (cost + dc) hLen hNodup hCs' hDisjKeep
    | some t =>
      let acc' := (c, t) :: acc
      have hLen' : acc'.length + need' = total := by
        simp only [acc', List.length_cons]; omega
      have hNodup' : (acc'.map Prod.fst).Nodup := by
        simp only [acc', List.map_cons, List.nodup_cons]
        exact ⟨hDisj c List.mem_cons_self, hNodup⟩
      have hDisj' : ∀ x ∈ cs', x ∉ acc'.map Prod.fst := by
        intro x hx hmem
        simp only [acc', List.map_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact hcNot hx
        · exact hDisjKeep x hx hmem'
      scanChallenges total sub need' cs' acc' (cost + dc) hLen' hNodup' hCs' hDisj'

/-- Assembles a `TranscriptTree` node from a length-and-nodup certified list of child pairs. -/
@[expose] def mkNodeFromList {hd : RoundSpec} {tl : List RoundSpec} {Resp : Type}
    {k : ℕ} {rest : List ℕ} (msg : hd.Msg)
    (l : { acc : List (hd.Chal × TranscriptTree Resp tl rest) //
      acc.length = k ∧ (acc.map Prod.fst).Nodup }) :
    TranscriptTree Resp (hd :: tl) (k :: rest) :=
  let chal : Fin k → hd.Chal := fun i => (l.val[i.val]'(by omega)).1
  have hinj : Function.Injective chal := by
    intro i j hEq
    have hij := (List.nodup_iff_injective_getElem.mp l.property.2)
      (a₁ := ⟨i.val, by simp only [List.length_map, l.property.1]; exact i.isLt⟩)
      (a₂ := ⟨j.val, by simp only [List.length_map, l.property.1]; exact j.isLt⟩)
      (by simpa only [List.getElem_map, chal] using hEq)
    exact Fin.ext (congrArg (Fin.val (n := (l.val.map Prod.fst).length)) hij)
  let children : Fin k → TranscriptTree Resp tl rest :=
    fun i => (l.val[i.val]'(by omega)).2
  .node msg chal hinj children

/-- Decompose `List.ofFn π` into its head `π ⟨0, _⟩` and tail for nonempty finite `C`. -/
theorem list_ofFn_head_tail {C : Type} [Fintype C] [Nonempty C]
    (π : Fin (Fintype.card C) ≃ C) :
    List.ofFn π = π ⟨0, Fintype.card_pos⟩ :: (List.ofFn π).tail := by
  cases hl : List.ofFn π with
  | nil =>
    have hLen0 : (List.ofFn π).length = 0 := by rw [hl]; rfl
    rw [List.length_ofFn] at hLen0
    exact absurd hLen0 Fintype.card_pos.ne'
  | cons x xs =>
    have hx : x = π ⟨0, Fintype.card_pos⟩ := by
      have h0 : (List.ofFn π)[0]'(by rw [List.length_ofFn]; exact Fintype.card_pos) = x := by
        simp only [hl, List.getElem_cons_zero]
      rw [List.getElem_ofFn] at h0
      exact h0.symm
    simp only [List.tail_cons, hx]

/-- Recursive AFK22 without-replacement tree-finder over `InteractiveProver`: probes `π 0` first
and only scans `(List.ofFn π).tail` when `π 0` yields a valid subtree. Returns `some tree`
together with total base-leaf prover invocations `cost`. -/
@[expose] noncomputable def treeExtract {Resp : Type} :
    {rs : List RoundSpec} → {ks : List ℕ} → ks.length = rs.length →
    InteractiveProver Resp rs →
    (AllMsgs rs → AllChals rs → Resp → Bool) →
    PMF (Option (TranscriptTree Resp rs ks) × ℕ)
  | [], [], _, .done resp, check =>
    resp.map fun r =>
      if check PUnit.unit PUnit.unit r then (some (.leaf r), 1) else (none, 1)
  | hd :: _, 0 :: _, _, .step _ first _, _ =>
    first.map fun p =>
      (some (.node p.1 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)), 0)
  | hd :: tl, (k' + 1) :: rest, hLen, .step _ first next, check =>
    first.bind fun p =>
      let N := Fintype.card hd.Chal
      (@PMF.uniformOfFintype (Fin N ≃ hd.Chal) _ ⟨(Fintype.equivFin hd.Chal).symm⟩).bind fun π =>
        let c0 := π ⟨0, Fintype.card_pos⟩
        let sub : hd.Chal → PMF (Option (TranscriptTree Resp tl rest) × ℕ) := fun c =>
          treeExtract (Nat.succ.inj hLen) (next p.2 c)
            fun ms cs r => check (p.1, ms) (c, cs) r
        (sub c0).bind fun r0 =>
          match r0.1 with
          | none => PMF.pure (none, r0.2)
          | some t0 =>
            let tail := (List.ofFn π).tail
            have hOfFn : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
            have hConsNodup : (c0 :: tail).Nodup := (list_ofFn_head_tail π) ▸ hOfFn
            have hTailNodup : tail.Nodup := (List.nodup_cons.mp hConsNodup).2
            have hDisj : ∀ x ∈ tail, x ∉ ([c0] : List hd.Chal) := by
              intro x hx hmem
              rw [List.mem_singleton] at hmem
              subst hmem
              exact (List.nodup_cons.mp hConsNodup).1 hx
            (scanChallenges (k' + 1) sub k' tail [(c0, t0)] r0.2
              (by simp only [List.length_singleton]; omega)
              (by simp only [List.map_cons, List.map_nil, List.nodup_singleton])
              hTailNodup hDisj).bind fun accRes =>
                PMF.pure (accRes.1.map fun acc => mkNodeFromList p.1 acc, accRes.2)

/-- Support invariant for `scanChallenges`: every pair collected in a `some` result satisfies
`P`. -/
theorem mem_support_scanChallenges {C : Type} {α : Type*} [DecidableEq C] {total : ℕ}
    {sub : C → PMF (Option α × ℕ)} {P : C → α → Prop}
    (hSub : ∀ c t n, (some t, n) ∈ (sub c).support → P c t) :
    ∀ {need : ℕ} {cs : List C} {acc : List (C × α)} {cost : ℕ}
      {hLen : acc.length + need = total} {hNodup : (acc.map Prod.fst).Nodup}
      {hCsNodup : cs.Nodup} {hDisj : ∀ x ∈ cs, x ∉ acc.map Prod.fst}
      {l : { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup }} {costOut : ℕ},
      (∀ ct ∈ acc, P ct.1 ct.2) →
      (some l, costOut) ∈
        (scanChallenges total sub need cs acc cost hLen hNodup hCsNodup hDisj).support →
      ∀ ct ∈ l.val, P ct.1 ct.2
  | 0, _, acc, _, _, _, _, _, _, _, hAcc, hMem => by
    simp only [scanChallenges, PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMem
    rcases hMem with ⟨rfl, _⟩
    exact hAcc
  | _ + 1, [], _, _, _, _, _, _, _, _, _, hMem => by
    simp only [scanChallenges, PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq,
      false_and] at hMem
  | need' + 1, c :: cs', acc, cost, hLen, hNodup, hCsNodup, hDisj, l, costOut, hAcc, hMem => by
    simp only [scanChallenges, Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hMem
    obtain ⟨⟨r, dc⟩, hr, hNext⟩ := hMem
    cases r with
    | none =>
      exact mem_support_scanChallenges hSub hAcc hNext
    | some t =>
      refine mem_support_scanChallenges hSub (fun ct hct => ?_) hNext
      rcases List.mem_cons.mp hct with rfl | hct'
      · exact hSub c t dc hr
      · exact hAcc ct hct'

/-- **Soundness of `treeExtract`**: every `TranscriptTree` returned in `support` satisfies
`AllAccept check` along all root-to-leaf transcripts. -/
theorem treeExtract_sound {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ} {hLen : ks.length = rs.length}
      {P : InteractiveProver Resp rs} {check : AllMsgs rs → AllChals rs → Resp → Bool}
      {t : TranscriptTree Resp rs ks} {cost : ℕ},
      (some t, cost) ∈ (treeExtract hLen P check).support → t.AllAccept check
  | [], [], _, .done resp, check, t, cost, hMem => by
    simp only [treeExtract, PMF.mem_support_map_iff] at hMem
    obtain ⟨r, _, hEq⟩ := hMem
    by_cases hc : check PUnit.unit PUnit.unit r = true
    · simp only [hc, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hEq
      obtain ⟨rfl, _⟩ := hEq
      exact hc
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, reduceCtorEq,
        false_and] at hEq
  | hd :: _, 0 :: _, _, .step _ first _, check, t, cost, hMem => by
    simp only [treeExtract, PMF.mem_support_map_iff] at hMem
    obtain ⟨p, _, hEq⟩ := hMem
    obtain ⟨h1, _⟩ := Prod.mk.inj hEq
    have ht := Option.some.inj h1
    subst ht
    intro i
    exact i.elim0
  | hd :: tl, (k' + 1) :: rest, hLen, .step _ first next, check, t, cost, hMem => by
    simp only [treeExtract, PMF.mem_support_bind_iff] at hMem
    obtain ⟨p, _, π, _, ⟨r0, c0⟩, hr0, hRest⟩ := hMem
    cases r0 with
    | none =>
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hRest
    | some t0 =>
      supp_cases hRest with ⟨⟨lOpt, costOut⟩, hl, hSome, _⟩
      cases lOpt with
      | none => simp only [Option.map_none, reduceCtorEq] at hSome
      | some l =>
        have ht0 : t0.AllAccept (fun ms cs r =>
            check (p.1, ms) (π ⟨0, Fintype.card_pos⟩, cs) r) := treeExtract_sound hr0
        have hSub : ∀ c (t' : TranscriptTree Resp tl rest) (n : ℕ),
            (some t', n) ∈ (treeExtract (Nat.succ.inj hLen) (next p.2 c)
              fun ms cs r => check (p.1, ms) (c, cs) r).support →
            t'.AllAccept (fun ms cs r => check (p.1, ms) (c, cs) r) := fun c t' n hn =>
          treeExtract_sound hn
        have hAll := mem_support_scanChallenges hSub (fun ct hct => by
          simp only [List.mem_singleton] at hct
          subst hct
          exact ht0) hl
        have ht : mkNodeFromList p.1 l = t := (Option.some.inj hSome).symm
        subst ht
        intro i
        exact hAll _ (List.getElem_mem (by
          simp only [l.property.1]
          exact i.isLt))

/-- Hard worst-case leaf-call ceiling `∏ |Chal_i|` for `treeExtract`. -/
@[expose] def maxExtractRuns (rs : List RoundSpec) : ℕ :=
  (rs.map fun r => Fintype.card r.Chal).prod

/-- Hard call ceiling for `scanChallenges`: total cost increases by at most `cs.length * M`. -/
theorem scanChallenges_cost_le {C : Type} {α : Type*} [DecidableEq C] {total M : ℕ}
    {sub : C → PMF (Option α × ℕ)} (hM : ∀ c r dc, (r, dc) ∈ (sub c).support → dc ≤ M) :
    ∀ {need : ℕ} {cs : List C} {acc : List (C × α)} {cost : ℕ}
      {hLen : acc.length + need = total} {hNodup : (acc.map Prod.fst).Nodup}
      {hCsNodup : cs.Nodup} {hDisj : ∀ x ∈ cs, x ∉ acc.map Prod.fst}
      {out : Option { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup } × ℕ},
      out ∈ (scanChallenges total sub need cs acc cost hLen hNodup hCsNodup hDisj).support →
      out.2 ≤ cost + cs.length * M
  | 0, cs, acc, cost, _, _, _, _, out, hMem => by
    simp only [scanChallenges, PMF.mem_support_pure_iff] at hMem
    subst hMem
    exact Nat.le_add_right cost _
  | _ + 1, [], _, cost, _, _, _, _, out, hMem => by
    simp only [scanChallenges, PMF.mem_support_pure_iff] at hMem
    subst hMem
    simp only [List.length_nil, zero_mul, Nat.add_zero, le_refl]
  | need' + 1, c :: cs', acc, cost, hLen, hNodup, hCsNodup, hDisj, out, hMem => by
    simp only [scanChallenges, Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hMem
    obtain ⟨⟨r, dc⟩, hdc, hNext⟩ := hMem
    have hdc_le := hM c r dc hdc
    cases r with
    | none =>
      have hRec := scanChallenges_cost_le hM hNext
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | some t =>
      have hRec := scanChallenges_cost_le hM hNext
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- Every outcome in the support of `treeExtract` makes at most `maxExtractRuns rs` calls. -/
theorem treeExtract_cost_le {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ} {hLen : ks.length = rs.length}
      {P : InteractiveProver Resp rs} {check : AllMsgs rs → AllChals rs → Resp → Bool}
      {out : Option (TranscriptTree Resp rs ks) × ℕ},
      out ∈ (treeExtract hLen P check).support → out.2 ≤ maxExtractRuns rs
  | [], [], _, .done resp, check, out, hMem => by
    simp only [treeExtract, PMF.mem_support_map_iff] at hMem
    obtain ⟨r, _, rfl⟩ := hMem
    split_ifs <;> simp only [maxExtractRuns, List.map_nil, List.prod_nil, le_refl]
  | hd :: tl, 0 :: _, _, .step _ first _, _, out, hMem => by
    simp only [treeExtract, PMF.mem_support_map_iff] at hMem
    obtain ⟨p, _, rfl⟩ := hMem
    exact Nat.zero_le _
  | hd :: tl, (k' + 1) :: rest, hLen, .step _ first next, check, out, hMem => by
    simp only [treeExtract, PMF.mem_support_bind_iff] at hMem
    obtain ⟨p, _, π, _, ⟨r0, dc0⟩, hdc0, hRest⟩ := hMem
    have hdc0_le : dc0 ≤ maxExtractRuns tl := treeExtract_cost_le hdc0
    cases r0 with
    | none =>
      simp only [PMF.mem_support_pure_iff] at hRest
      subst hRest
      simp only [maxExtractRuns, List.map_cons, List.prod_cons]
      exact le_trans hdc0_le (Nat.le_mul_of_pos_left _ Fintype.card_pos)
    | some t0 =>
      supp_cases hRest with ⟨⟨accOpt, cost⟩, hScan, hEq⟩
      subst hEq
      have hScan_le := scanChallenges_cost_le
        (fun c r dc hdc => treeExtract_cost_le (rs := tl) hdc) hScan
      have hTailLen : (List.ofFn π).tail.length = Fintype.card hd.Chal - 1 := by
        simp only [List.length_tail, List.length_ofFn]
      have hNpos : 1 ≤ Fintype.card hd.Chal := Fintype.card_pos
      calc cost ≤ dc0 + (List.ofFn π).tail.length * maxExtractRuns tl := hScan_le
        _ ≤ maxExtractRuns tl + (Fintype.card hd.Chal - 1) * maxExtractRuns tl := by
          rw [hTailLen]
          exact Nat.add_le_add_right hdc0_le _
        _ = (1 + (Fintype.card hd.Chal - 1)) * maxExtractRuns tl := by ring
        _ = Fintype.card hd.Chal * maxExtractRuns tl := by
          rw [Nat.add_sub_cancel' hNpos]
        _ = maxExtractRuns (hd :: tl) := by
          simp only [maxExtractRuns, List.map_cons, List.prod_cons]

/-! ## 3. Deterministic Presampled Challenge Model (`detScan`, `detExtract`) -/

/-- Deterministic projection onto finite `Bool × Fin (M + 1)` for `PMF.pi` equivalence. -/
@[expose] def summary (M : ℕ) {α : Type*} (x : Option α × ℕ) : Bool × Fin (M + 1) :=
  (x.1.isSome, ⟨min x.2 M, Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- Deterministic challenge scan on presampled oracle summary `ω : C → Bool × Fin (M + 1)`. -/
@[expose] def detScan {C : Type} {M : ℕ} (ω : C → Bool × Fin (M + 1)) :
    ℕ → List C → ℕ → Bool × ℕ
  | 0, _, cost => (true, cost)
  | _ + 1, [], cost => (false, cost)
  | need + 1, c :: cs, cost =>
    let entry := ω c
    if entry.1 then detScan ω need cs (cost + entry.2.val)
    else detScan ω (need + 1) cs (cost + entry.2.val)

/-- Deterministic round extractor on presampled oracle `ω` and challenge ordering `π`. -/
@[expose] def detExtract {C : Type} [Fintype C] [Nonempty C] {M : ℕ}
    (k : ℕ) (ω : C → Bool × Fin (M + 1)) (π : Fin (Fintype.card C) ≃ C) : Bool × ℕ :=
  match k with
  | 0 => (true, 0)
  | k' + 1 =>
    let e0 := ω (π ⟨0, Fintype.card_pos⟩)
    if e0.1 then detScan ω k' (List.ofFn π).tail e0.2.val
    else (false, e0.2.val)

/-- Exact position-query indicator for `detExtract` (`1 ≤ k`). -/
@[expose] def detQueriedPos {C : Type} [Fintype C] [Nonempty C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (k : ℕ) (π : Fin (Fintype.card C) ≃ C)
    (i : Fin (Fintype.card C)) : Bool :=
  (i.val == 0) ||
    ((ω (π ⟨0, Fintype.card_pos⟩)).1 &&
      decide ((Finset.univ.filter fun j : Fin (Fintype.card C) =>
        j < i ∧ (ω (π j)).1 = true).card < k))

private theorem detScan_update_unused {C : Type} [DecidableEq C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (c : C) (v : Bool × Fin (M + 1)) :
    ∀ need cs cost, c ∉ cs →
      detScan (Function.update ω c v) need cs cost = detScan ω need cs cost
  | 0, _, _, _ => by simp only [detScan]
  | _ + 1, [], _, _ => by simp only [detScan]
  | need' + 1, x :: cs', cost, hNot => by
    have hne : x ≠ c := fun h => hNot (h ▸ List.mem_cons_self)
    have hNot' : c ∉ cs' := fun h => hNot (List.mem_cons_of_mem x h)
    simp only [detScan, Function.update_of_ne hne]
    split_ifs <;> exact detScan_update_unused ω c v _ cs' _ hNot'

/-- Two `PMF.bind` computations agree when their continuations match on `p.support`. -/
theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(p.apply_eq_zero_iff a).mpr ha, zero_mul, zero_mul]

private theorem pi_bind_update_unused {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)] {γ : Type*} (p : ∀ i, PMF (α i)) (c : ι)
    (v : α c) (F : (∀ i, α i) → PMF γ) (hUnused : ∀ ω v', F (Function.update ω c v') = F ω) :
    (Probability.PMF.pi (Function.update p c (PMF.pure v))).bind F =
      (Probability.PMF.pi p).bind F := by
  classical
  let f : ∀ i, α i → α i := fun i =>
    if h : i = c then fun _ => h ▸ v else id
  have hpi : Probability.PMF.pi (Function.update p c (PMF.pure v)) =
      (Probability.PMF.pi p).map fun ω i => f i (ω i) := by
    rw [← Probability.PMF.pi_map]
    congr 1
    funext i
    by_cases hi : i = c
    · subst hi
      simp only [Function.update_self, f, ↓reduceDIte]
      symm
      exact PMF.map_const (p i) v
    · simp only [Function.update_of_ne hi]
      have hfn : f i = id := by simp only [f, hi, ↓reduceDIte]
      rw [hfn, PMF.map_id]
  rw [hpi, PMF.bind_map]
  refine congrArg (PMF.bind (Probability.PMF.pi p)) (funext fun ω => ?_)
  have hupd : (fun i => f i (ω i)) = Function.update ω c v := by
    funext i
    by_cases hi : i = c
    · subst hi; simp only [f, ↓reduceDIte, Function.update_self]
    · simp only [f, hi, ↓reduceDIte, id_eq, Function.update_of_ne hi]
  change F (fun i => f i (ω i)) = F ω
  rw [hupd, hUnused ω v]

private theorem scanChallenges_cons_pi_bind {C : Type} [Fintype C]
    {M : ℕ} (sub : C → PMF (Bool × Fin (M + 1))) (c : C) (need' : ℕ) (cs' : List C)
    (hcNot : c ∉ cs') (cost : ℕ) :
    (sub c).bind (fun v =>
      (Probability.PMF.pi sub).map fun ω =>
        detScan ω (if v.1 then need' else need' + 1) cs' (cost + v.2.val)) =
      (Probability.PMF.pi sub).map fun ω => detScan ω (need' + 1) (c :: cs') cost := by
  classical
  have hUpd : (sub c).bind (fun v =>
        (Probability.PMF.pi sub).map fun ω =>
          detScan ω (if v.1 then need' else need' + 1) cs' (cost + v.2.val)) =
      (sub c).bind fun v =>
        (Probability.PMF.pi (Function.update sub c (PMF.pure v))).bind fun ω =>
          PMF.pure (detScan ω (need' + 1) (c :: cs') cost) := by
    refine congrArg (PMF.bind (sub c)) (funext fun v => ?_)
    rw [← PMF.bind_pure_comp]
    change (Probability.PMF.pi sub).bind (fun ω =>
        PMF.pure (detScan ω (if v.1 then need' else need' + 1) cs' (cost + v.2.val))) = _
    rw [← pi_bind_update_unused sub c v
      (fun ω => PMF.pure (detScan ω (if v.1 then need' else need' + 1) cs' (cost + v.2.val)))
      (fun ω v' => congrArg PMF.pure (detScan_update_unused ω c v' _ cs' _ hcNot))]
    refine pmf_bind_congr_support _ _ _ fun ω hω => ?_
    have hvc : ω c = v := by
      have h := (Probability.PMF.mem_support_pi_iff _ _).mp hω c
      simpa only [Function.update_self, PMF.mem_support_pure_iff] using h
    simp only [detScan, ← hvc]
    split_ifs <;> rfl
  rw [hUpd, Probability.PMF.bind_pi_update sub c fun _ ω =>
    PMF.pure (detScan ω (need' + 1) (c :: cs') cost)]
  rfl

/-- `scanChallenges` projected via `(isSome, cost)` equals `detScan` on presampled `ω`. -/
theorem scanChallenges_map_eq_detScan {C : Type} {α : Type*} [Fintype C] [DecidableEq C]
    {total M : ℕ} (sub : C → PMF (Option α × ℕ))
    (hM : ∀ c r dc, (r, dc) ∈ (sub c).support → dc ≤ M) :
    ∀ {need : ℕ} {cs : List C} {acc : List (C × α)} {cost : ℕ}
      {hLen : acc.length + need = total} {hNodup : (acc.map Prod.fst).Nodup}
      {hCsNodup : cs.Nodup} {hDisj : ∀ x ∈ cs, x ∉ acc.map Prod.fst},
      (scanChallenges total sub need cs acc cost hLen hNodup hCsNodup hDisj).map
          (fun x => (x.1.isSome, x.2)) =
        (Probability.PMF.pi fun c => (sub c).map (summary M)).map
          fun ω => detScan ω need cs cost
  | 0, cs, acc, cost, _, _, _, _ => by
    simp only [scanChallenges, detScan, PMF.pure_map, Option.isSome_some]
    exact (PMF.map_const _ _).symm
  | _ + 1, [], _, cost, _, _, _, _ => by
    simp only [scanChallenges, detScan, PMF.pure_map, Option.isSome_none]
    exact (PMF.map_const _ _).symm
  | need' + 1, c :: cs', acc, cost, hLen, hNodup, hCsNodup, hDisj => by
    have hcNot : c ∉ cs' := (List.nodup_cons.mp hCsNodup).1
    let pSub : ∀ x : C, PMF (Bool × Fin (M + 1)) := fun x => (sub x).map (summary M)
    simp only [scanChallenges, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    let proj : Option { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup } × ℕ →
        Bool × ℕ := fun x => (x.1.isSome, x.2)
    have hL : ((sub c).bind fun p =>
        (match p.1 with
        | none => scanChallenges total sub (need' + 1) cs' acc (cost + p.2)
            hLen hNodup (List.nodup_cons.mp hCsNodup).2
            fun x hx => hDisj x (List.mem_cons_of_mem c hx)
        | some t => scanChallenges total sub need' cs' ((c, t) :: acc) (cost + p.2)
            (by simp only [List.length_cons]; omega)
            (by simp only [List.map_cons, List.nodup_cons]
                exact ⟨hDisj c List.mem_cons_self, hNodup⟩)
            (List.nodup_cons.mp hCsNodup).2
            (fun x hx hmem => by
              simp only [List.map_cons, List.mem_cons] at hmem
              rcases hmem with rfl | hmem'
              · exact hcNot hx
              · exact hDisj x (List.mem_cons_of_mem c hx) hmem')).map proj) =
        (sub c).bind fun p =>
          (Probability.PMF.pi pSub).map fun ω =>
            detScan ω (if p.1.isSome then need' else need' + 1) cs' (cost + p.2) := by
      refine congrArg (PMF.bind (sub c)) (funext fun ⟨r, dc⟩ => ?_)
      cases r with
      | none =>
        simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
          scanChallenges_map_eq_detScan sub hM (need := need' + 1) (cs := cs')
      | some t =>
        simpa only [Option.isSome_some, ↓reduceIte] using
          scanChallenges_map_eq_detScan sub hM (need := need') (cs := cs')
    rw [hL]
    have hCongr : (sub c).bind (fun p =>
          (Probability.PMF.pi pSub).map fun ω =>
            detScan ω (if p.1.isSome then need' else need' + 1) cs' (cost + p.2)) =
        (sub c).bind (fun p =>
          (Probability.PMF.pi pSub).map fun ω =>
            detScan ω (if (summary M p).1 then need' else need' + 1) cs'
              (cost + (summary M p).2.val)) := by
      refine pmf_bind_congr_support (sub c) _ _ fun ⟨r, dc⟩ hdc => ?_
      simp only [summary, min_eq_left (hM c r dc hdc)]
    rw [hCongr]
    have hBindMap : ((sub c).bind fun p =>
          (Probability.PMF.pi pSub).map fun ω =>
            detScan ω (if (summary M p).1 then need' else need' + 1) cs'
              (cost + (summary M p).2.val)) =
        (pSub c).bind fun v =>
          (Probability.PMF.pi pSub).map fun ω =>
            detScan ω (if v.1 then need' else need' + 1) cs' (cost + v.2.val) := by
      simp only [pSub, PMF.bind_map, Function.comp_def]
    rw [hBindMap]
    exact scanChallenges_cons_pi_bind pSub c need' cs' hcNot cost

/-- Number of permutations `Fin |C| ≃ C` mapping `0` to `c` is independent of `c`. -/
theorem perm_zero_fiber_const (C : Type) [Fintype C] [Nonempty C] [DecidableEq C]
    (c₁ c₂ : C) :
    (Finset.univ.filter fun π : Fin (Fintype.card C) ≃ C =>
      π ⟨0, Fintype.card_pos⟩ = c₁).card =
    (Finset.univ.filter fun π : Fin (Fintype.card C) ≃ C =>
      π ⟨0, Fintype.card_pos⟩ = c₂).card := by
  refine Finset.card_bij (fun π _ => π.trans (Equiv.swap c₁ c₂)) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at hπ ⊢
    simp only [hπ, Equiv.swap_apply_left]
  · intro π₁ _ π₂ _ hEq
    ext i
    exact (Equiv.swap c₁ c₂).injective (congrFun (congrArg DFunLike.coe hEq) i)
  · intro π' hπ'
    refine ⟨π'.trans (Equiv.swap c₁ c₂), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at hπ' ⊢
      simp only [hπ', Equiv.swap_apply_right]
    · ext i
      simp only [Equiv.trans_apply]
      by_cases h1 : π' i = c₁
      · simp only [h1, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · by_cases h2 : π' i = c₂
        · simp only [h2, Equiv.swap_apply_right, Equiv.swap_apply_left]
        · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Evaluating a uniform bijection `Fin |C| ≃ C` at index `0` produces a uniform `C`. -/
theorem equiv_eval_zero_uniform (C : Type) [Fintype C] [Nonempty C] [DecidableEq C] :
    (@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _ ⟨(Fintype.equivFin C).symm⟩).map
        (fun π => π ⟨0, Fintype.card_pos⟩) =
      PMF.uniformOfFintype C := by
  classical
  let N := Fintype.card C
  let i0 : Fin N := ⟨0, Fintype.card_pos⟩
  have hNon : Nonempty (Fin N ≃ C) := ⟨(Fintype.equivFin C).symm⟩
  let fiber : C → ℕ := fun c => (Finset.univ.filter fun π : Fin N ≃ C => π i0 = c).card
  obtain ⟨c0⟩ := ‹Nonempty C›
  have hsum : N * fiber c0 = Fintype.card (Fin N ≃ C) := by
    have hcard : ∑ c : C, fiber c = Fintype.card (Fin N ≃ C) := by
      simp only [fiber]
      rw [← Finset.card_univ (α := Fin N ≃ C)]
      symm
      exact Finset.card_eq_sum_card_fiberwise (f := fun π : Fin N ≃ C => π i0)
        fun _ _ => Finset.mem_univ _
    calc N * fiber c0 = ∑ _ : C, fiber c0 := by simp only [N, Finset.sum_const, Finset.card_univ,
          smul_eq_mul]
      _ = ∑ c : C, fiber c := Finset.sum_congr rfl fun c _ => (perm_zero_fiber_const C c c0).symm
      _ = Fintype.card (Fin N ≃ C) := hcard
  ext c
  ennreal_to_real
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun π _ => by
      split_ifs <;> simp only [ne_eq, PMF.apply_ne_top, not_false_eq_true, ENNReal.zero_ne_top]),
    Probability.PMF.uniformOfFintype_apply]
  ennreal_to_real
  trans (fiber c : ℝ) / Fintype.card (Fin N ≃ C)
  · trans ∑ π : Fin N ≃ C, if π i0 = c then (Fintype.card (Fin N ≃ C) : ℝ)⁻¹ else 0
    · refine Finset.sum_congr rfl fun π _ => ?_
      split_ifs
      · rw [Probability.PMF.uniformOfFintype_apply]
        ennreal_to_real
        rfl
      · rename_i h1 h2
        exact absurd h1.symm h2
      · rename_i h1 h2
        exact absurd h2.symm h1
      · exact ENNReal.toReal_zero
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [fiber, i0, N, div_eq_mul_inv]
  · dsimp only [fiber, i0, N]
    rw [perm_zero_fiber_const C c c0]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
    have hFpos : (0 : ℝ) < Fintype.card (Fin N ≃ C) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp
    cast_linarith [hsum]

/-- Rewrites the initial-challenge draw + conditional `detScan` as `detExtract` on presampled
`ω`. -/
theorem detScan_c0_bind_eq_detExtract {C : Type} [Fintype C] [Nonempty C]
    {M : ℕ} (k' : ℕ) (pSub : C → PMF (Bool × Fin (M + 1)))
    (π : Fin (Fintype.card C) ≃ C) (hc0Not : π ⟨0, Fintype.card_pos⟩ ∉ (List.ofFn π).tail) :
    (pSub (π ⟨0, Fintype.card_pos⟩)).bind (fun v =>
      (Probability.PMF.pi pSub).map fun ω =>
        if v.1 then detScan ω k' (List.ofFn π).tail v.2.val else (false, v.2.val)) =
      (Probability.PMF.pi pSub).map fun ω => detExtract (k' + 1) ω π := by
  classical
  let c0 := π ⟨0, Fintype.card_pos⟩
  have hUpd : (pSub c0).bind (fun v =>
        (Probability.PMF.pi pSub).map fun ω =>
          if v.1 then detScan ω k' (List.ofFn π).tail v.2.val else (false, v.2.val)) =
      (pSub c0).bind fun v =>
        (Probability.PMF.pi (Function.update pSub c0 (PMF.pure v))).bind fun ω =>
          PMF.pure (detExtract (k' + 1) ω π) := by
    refine congrArg (PMF.bind (pSub c0)) (funext fun v => ?_)
    rw [← PMF.bind_pure_comp]
    change (Probability.PMF.pi pSub).bind (fun ω =>
        PMF.pure (if v.1 then detScan ω k' (List.ofFn π).tail v.2.val else (false, v.2.val))) = _
    rw [← pi_bind_update_unused pSub c0 v
      (fun ω => PMF.pure (if v.1 then detScan ω k' (List.ofFn π).tail v.2.val
        else (false, v.2.val)))
      (fun ω v' => by
        congr 1
        split_ifs
        · exact detScan_update_unused ω c0 v' k' _ _ hc0Not
        · rfl)]
    refine pmf_bind_congr_support _ _ _ fun ω hω => ?_
    have hvc : ω c0 = v := by
      have h := (Probability.PMF.mem_support_pi_iff _ _).mp hω c0
      simpa only [Function.update_self, PMF.mem_support_pure_iff] using h
    simp only [detExtract, c0, hvc]
  rw [hUpd, Probability.PMF.bind_pi_update pSub c0 fun _ ω => PMF.pure (detExtract (k' + 1) ω π)]
  rfl

private theorem treeExtract_scan_step_eq {Resp : Type} {hd : RoundSpec} {tl : List RoundSpec}
    {k' : ℕ} {rest : List ℕ} (sub : hd.Chal → PMF (Option (TranscriptTree Resp tl rest) × ℕ))
    (hM : ∀ c r dc, (r, dc) ∈ (sub c).support → dc ≤ maxExtractRuns tl)
    (msg : hd.Msg) (π : Fin (Fintype.card hd.Chal) ≃ hd.Chal) :
    let c0 := π ⟨0, Fintype.card_pos⟩
    let pSub : ∀ c : hd.Chal, PMF (Bool × Fin (maxExtractRuns tl + 1)) := fun c =>
      (sub c).map (summary (maxExtractRuns tl))
    ((sub c0).bind fun r0 =>
      PMF.map (fun x => (x.1.isSome, x.2)) (match r0.1 with
      | none => PMF.pure ((none : Option (TranscriptTree Resp (hd :: tl) ((k' + 1) :: rest))), r0.2)
      | some t0 =>
        let tail := (List.ofFn π).tail
        have hOfFn : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
        have hCons : (c0 :: tail).Nodup := (list_ofFn_head_tail π) ▸ hOfFn
        have hTail : tail.Nodup := (List.nodup_cons.mp hCons).2
        have hDisj : ∀ x ∈ tail, x ∉ ([c0] : List hd.Chal) := fun x hx hmem => by
          rw [List.mem_singleton] at hmem; subst hmem; exact (List.nodup_cons.mp hCons).1 hx
        (scanChallenges (k' + 1) sub k' tail [(c0, t0)] r0.2
          (by simp only [List.length_singleton]; omega)
          (by simp only [List.map_cons, List.map_nil, List.nodup_singleton]) hTail hDisj).bind
          fun accRes => PMF.pure (accRes.1.map fun acc => mkNodeFromList msg acc, accRes.2))) =
    (sub c0).bind fun r0 =>
      (Probability.PMF.pi pSub).map fun ω =>
        if r0.1.isSome then detScan ω k' (List.ofFn π).tail r0.2 else (false, r0.2) := by
  classical
  intro c0 pSub
  have hOfFn : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
  have hc0Not : c0 ∉ (List.ofFn π).tail := (List.nodup_cons.mp ((list_ofFn_head_tail π) ▸ hOfFn)).1
  refine congrArg (PMF.bind (sub c0)) (funext fun ⟨r0, cost0⟩ => ?_)
  cases r0 with
  | none =>
    simp only [PMF.pure_map, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact (PMF.map_const _ _).symm
  | some t0 =>
    have hLen0 : ([(c0, t0)] : List (hd.Chal × TranscriptTree Resp tl rest)).length + k' =
        k' + 1 := by simp only [List.length_singleton]; omega
    have hNodup0 : (([(c0, t0)] : List (hd.Chal × TranscriptTree Resp tl rest)).map
        Prod.fst).Nodup := by simp only [List.map_cons, List.map_nil, List.nodup_singleton]
    have hTailNodup : (List.ofFn π).tail.Nodup :=
      (List.nodup_cons.mp ((list_ofFn_head_tail π) ▸ hOfFn)).2
    have hDisj0 : ∀ x ∈ (List.ofFn π).tail,
        x ∉ ([(c0, t0)] : List (hd.Chal × TranscriptTree Resp tl rest)).map Prod.fst :=
      fun x hx hmem => by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; exact hc0Not hx
    simp only [Option.isSome_some, ↓reduceIte, PMF.map_bind, PMF.pure_map]
    have hIso : (fun x : Option { l : List (hd.Chal × TranscriptTree Resp tl rest) //
          l.length = k' + 1 ∧ (l.map Prod.fst).Nodup } × ℕ =>
        PMF.pure ((x.1.map fun acc => mkNodeFromList msg acc).isSome, x.2)) =
        fun x => PMF.pure (x.1.isSome, x.2) := by
      funext ⟨o, n⟩; cases o <;> simp only [Option.map_none, Option.map_some,
        Option.isSome_none, Option.isSome_some]
    trans (scanChallenges (k' + 1) sub k' (List.ofFn π).tail [(c0, t0)] cost0
        hLen0 hNodup0 hTailNodup hDisj0).map (fun x => (x.1.isSome, x.2))
    · exact congrArg (PMF.bind _) hIso
    · exact scanChallenges_map_eq_detScan sub hM (total := k' + 1)
        (need := k') (cs := (List.ofFn π).tail) (acc := [(c0, t0)]) (cost := cost0)

/-- Couples one round of `treeExtract` (projected to `(isSome, cost)`) to `detExtract` on
presampled sub-extractor summaries `ω` and uniform `π`. -/
theorem treeExtract_round_map_eq_detExtract {Resp : Type} {hd : RoundSpec}
    {tl : List RoundSpec} {k' : ℕ} {rest : List ℕ} (hLen : rest.length = tl.length)
    {State : Type} (first : PMF (hd.Msg × State))
    (next : State → hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    (treeExtract (rs := hd :: tl) (ks := (k' + 1) :: rest)
        (by simp only [List.length_cons, hLen]) (.step State first next) check).map
        (fun x => (x.1.isSome, x.2)) =
      first.bind fun p =>
        let pSub : ∀ c : hd.Chal, PMF (Bool × Fin (maxExtractRuns tl + 1)) := fun c =>
          (treeExtract hLen (next p.2 c) fun ms cs r => check (p.1, ms) (c, cs) r).map
            (summary (maxExtractRuns tl))
        (Probability.PMF.pi pSub).bind fun ω =>
          (@PMF.uniformOfFintype (Fin (Fintype.card hd.Chal) ≃ hd.Chal) _
            ⟨(Fintype.equivFin hd.Chal).symm⟩).map fun π => detExtract (k' + 1) ω π := by
  classical
  have hNon : Nonempty (Fin (Fintype.card hd.Chal) ≃ hd.Chal) := ⟨(Fintype.equivFin hd.Chal).symm⟩
  simp only [treeExtract, PMF.map_bind]
  refine congrArg (PMF.bind first) (funext fun p => ?_)
  let sub : hd.Chal → PMF (Option (TranscriptTree Resp tl rest) × ℕ) := fun c =>
    treeExtract hLen (next p.2 c) fun ms cs r => check (p.1, ms) (c, cs) r
  let M := maxExtractRuns tl
  have hM : ∀ c r dc, (r, dc) ∈ (sub c).support → dc ≤ M := fun c r dc h => treeExtract_cost_le h
  let pSub : ∀ c : hd.Chal, PMF (Bool × Fin (M + 1)) := fun c => (sub c).map (summary M)
  have hSwap : (@PMF.uniformOfFintype (Fin (Fintype.card hd.Chal) ≃ hd.Chal) _ hNon).bind
      (fun π => (Probability.PMF.pi pSub).map fun ω => detExtract (k' + 1) ω π) =
      (Probability.PMF.pi pSub).bind fun ω =>
        (@PMF.uniformOfFintype (Fin (Fintype.card hd.Chal) ≃ hd.Chal) _ hNon).map
          fun π => detExtract (k' + 1) ω π := by
    pmf_swap
  rw [← hSwap]
  refine congrArg (PMF.bind _) (funext fun π => ?_)
  let c0 := π ⟨0, Fintype.card_pos⟩
  have hOfFn : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
  have hc0Not : c0 ∉ (List.ofFn π).tail := (List.nodup_cons.mp ((list_ofFn_head_tail π) ▸ hOfFn)).1
  trans ((sub c0).bind fun r0 =>
      (Probability.PMF.pi pSub).map fun ω =>
        if r0.1.isSome then detScan ω k' (List.ofFn π).tail r0.2 else (false, r0.2))
  · exact treeExtract_scan_step_eq (k' := k') sub hM p.1 π
  · have hCongr : ((sub c0).bind fun r0 =>
        (Probability.PMF.pi pSub).map fun ω =>
          if r0.1.isSome then detScan ω k' (List.ofFn π).tail r0.2 else (false, r0.2)) =
        (pSub c0).bind fun v =>
          (Probability.PMF.pi pSub).map fun ω =>
            if v.1 then detScan ω k' (List.ofFn π).tail v.2.val else (false, v.2.val) := by
      have h1 : ((sub c0).bind fun r0 =>
          (Probability.PMF.pi pSub).map fun ω =>
            if r0.1.isSome then detScan ω k' (List.ofFn π).tail r0.2 else (false, r0.2)) =
          (sub c0).bind fun r0 =>
            (Probability.PMF.pi pSub).map fun ω =>
              if (summary M r0).1 then detScan ω k' (List.ofFn π).tail (summary M r0).2.val
              else (false, (summary M r0).2.val) :=
        pmf_bind_congr_support (sub c0) _ _ fun ⟨r, dc⟩ hdc => by
          simp only [summary, min_eq_left (hM c0 r dc hdc)]
      rw [h1]
      simp only [pSub, PMF.bind_map, Function.comp_def]
    rw [hCongr]
    exact detScan_c0_bind_eq_detExtract k' pSub π hc0Not

-- Concrete 1-round non-vacuous witness: 2-special-sound `Fin 3` challenge protocol with an always-
-- accepting prover extracts a 2-leaf valid tree within `maxExtractRuns = 3` calls.
private example :
    let r : RoundSpec := { Msg := Unit, Chal := Fin 3 }
    let P : InteractiveProver Unit [r] :=
      .step Unit (PMF.pure ((), ())) (fun _ _ => .done (PMF.pure ()))
    ∀ t cost,
      (some t, cost) ∈ (treeExtract (rs := [r]) (ks := [2]) rfl P (fun _ _ _ => true)).support →
      t.AllAccept (fun _ _ _ => true) ∧ cost ≤ 3 := fun _ _ hMem =>
  ⟨treeExtract_sound hMem, treeExtract_cost_le hMem⟩

end Cslib.Crypto.Protocols.TreeSpecialSound
