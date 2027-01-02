/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.StrongSEModel
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.StrongSEInvariant
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Simulation Extractability for `vole-mole-rs` `VoleVitH` in the ROM + Bidirectional ICM

Proves adaptive strong simulation extractability (`StrongSimExtWin`, closing part of
https://github.com/cslib-community/cslib-frontier/issues/24661) for the Rust
`Moderation-of-unLinkable-Endorsements/vole-mole-rs` `VoleVitH` (`653e0e88`,
`src/voleith/{mod,bavc,vole,kos,qs,hash,params}.rs`) in the finite-state ROM + bidirectional ICM.

## Main results
* `voleVitH_strongSimExt_bound`: adaptive strong SE bound in `ℝ` (`StrongSimExtWin`, `epsStrongSE`).
* `voleVitH_weakSimExt_bound`: weak SE (`WeakSimExtWin`) corollary.
* `voleVitH_strongSimExt_em128f_bound`: `FAEST-EM-128f` specialization (`λ=128, τ=17, w_grind=8`).

## Scope and references
Finite-state ROM + bidirectional ICM bound in `ℝ` (no PPT/Word-RAM runtime certificates), assuming
injective `encodeStmt`, `iv`-injective `ctrBlock`, `HasBitnessConstraints`, and injective `W`.
Refs: [BaumEtAl2026FAEST]; background [VoleMole2026] (`87af6871`); Rust `vole-mole-rs` (`653e0e88`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Crypto.FAEST Cslib.Crypto.Protocols.VOLE
open Cslib.OracleComp Cslib.Probability Cslib.RandomPermutation
open scoped BigOperators ENNReal Polynomial

/-! ### 1. Generic Measure, Support, Capacity, and Error-Term Helpers -/

private theorem measure_le_of_support {α : Type*} (μ : PMF α) {E F : Set α}
    (h : ∀ x ∈ μ.support, x ∈ E → x ∈ F) : μ.toOuterMeasure E ≤ μ.toOuterMeasure F := by
  classical
  have h0 : μ.toOuterMeasure {x | x ∉ μ.support} = 0 :=
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (Set.disjoint_left.mpr fun _ h1 h2 => h2 h1)
  exact (MeasureTheory.measure_mono fun x hx =>
    if hs : x ∈ μ.support then Or.inl (h x hs hx) else Or.inr hs).trans
    ((MeasureTheory.measure_union_le _ _).trans (by rw [h0, add_zero]))

private theorem uniform_hit_append_map_le {α β γ : Type} [Fintype α] [Nonempty α]
    (l₁ : List β) (f₁ : β → α) (l₂ : List γ) (f₂ : γ → α) {m₁ m₂ : ℕ}
    (h₁ : l₁.length ≤ m₁) (h₂ : l₂.length ≤ m₂) :
    (PMF.uniformOfFintype α).toOuterMeasure {a | a ∈ l₁.map f₁ ++ l₂.map f₂} ≤
      ((m₁ + m₂ : ℕ) : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
  gcongr
  exact (Finset.card_le_card (t := (l₁.map f₁ ++ l₂.map f₂).toFinset) fun _ hx =>
    List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2).trans ((List.toFinset_card_le _).trans
      (by simpa [List.length_append, List.length_map] using Nat.add_le_add h₁ h₂))

private theorem not_mem_map_left {α β : Type*} {l₁ : List α} {l₂ : List β} {f : α → β} {y : β}
    (h : y ∉ l₁.map f ++ l₂) : ∀ e ∈ l₁, f e ≠ y :=
  fun e he heq => h (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, heq⟩))

private theorem not_mem_map_right {α β : Type*} {l₁ : List β} {l₂ : List α} {f : α → β} {y : β}
    (h : y ∉ l₁ ++ l₂.map f) : ∀ e ∈ l₂, f e ≠ y :=
  fun e he heq => h (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, heq⟩))

private theorem lookup_sub_cons {α β : Type*} [DecidableEq α] {l : List (α × β)} {k : α} {v : β}
    (hnd : (l.map Prod.fst).Nodup) (hl : l.lookup k = none) :
    ∀ a b, l.lookup a = some b → ((k, v) :: l).lookup a = some b := fun _ _ hab =>
  (List.lookup_eq_some_iff_mem (nodup_cons_of_lookup_none hnd hl)).mpr
    (List.mem_cons_of_mem _ (List.mem_of_lookup_eq_some hab))

private theorem vithKosEta_nonneg (cF len cK : ℕ) : 0 ≤ vithKosEta cF len cK :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (le_min zero_le_one (by positivity)))

private theorem singleCap_add_mono {a b : CapVec} {i : CapIdx} {k m n : ℕ}
    (h1 : a ≤ b + singleCap i k) (h2 : k + m ≤ n) : a + singleCap i m ≤ b + singleCap i n :=
  fun j => by
    have hj := h1 j
    cases j <;> cases i <;>
      simp only [Pi.add_apply, singleCap, ↓reduceIte, reduceCtorEq] at hj ⊢ <;> omega

private theorem singleCap_le {a b : CapVec} {i : CapIdx} {m n : ℕ}
    (h1 : a ≤ b + singleCap i m) (h2 : m ≤ n) : a ≤ b + singleCap i n :=
  fun j => (h1 j).trans (by cases j <;> cases i <;> simp [singleCap, h2])

private theorem cap_le_of_add {a b N : CapVec} (h : a + b ≤ N) : a ≤ N :=
  fun i => (Nat.le_add_right (a i) (b i)).trans (h i)

private theorem foldlM_bad_and_cap {α σ : Type} (l : List α) (f : α → StateT σ PMF Unit)
    (inv : ℕ → σ → Prop) (err : ℝ≥0∞)
    (hstep : ∀ (k : ℕ) (hk : k < l.length) (st : σ), inv k st →
      (f l[k] st).toOuterMeasure {r | ¬ inv (k + 1) r.2} ≤ err) :
    ∀ (k : ℕ), k ≤ l.length → ∀ (st : σ), inv k st →
      ((l.drop k).foldlM (fun _ a => f a) () st).toOuterMeasure {r | ¬ inv l.length r.2} ≤
        ((l.length - k : ℕ) : ℝ≥0∞) * err := by
  intro k
  induction hn : l.length - k generalizing k with
  | zero =>
    intro hkle st hinv
    obtain rfl : k = l.length := by omega
    rw [List.drop_eq_nil_iff.mpr le_rfl]
    simp [List.foldlM, pure, StateT.pure, PMF.toOuterMeasure_pure_apply, hinv]
  | succ m ih =>
    intro hkle st hinv
    have hlt : k < l.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.foldlM_cons]
    refine (PMF.toOuterMeasure_bind_le_add (f l[k] st)
      (fun r => (l.drop (k + 1)).foldlM (fun _ a => f a) () r.2)
      {r | ¬ inv (k + 1) r.2} {r | ¬ inv l.length r.2} ((m : ℝ≥0∞) * err) ?_).trans ?_
    · rintro ⟨_, st'⟩ _ hgood
      simpa [show l.length - (k + 1) = m by omega] using
        ih (k + 1) (by omega) (by omega) st' (not_not.mp hgood)
    · refine (add_le_add (hstep k hlt st hinv) le_rfl).trans_eq ?_
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]

section StepDefs

variable {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
  [Field F] [CharP F 2] [Module (ZMod 2) F]
  (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)

private noncomputable def icmStepErr [Fintype Block] (N : CapVec) : ℝ≥0∞ :=
  ((N .icm + 2 * cfg.p.totalLeavesL * N .h01 +
    2 * (cfg.p.totalLeavesL - 1 + cfg.p.tau) * N .h04 : ℕ) : ℝ≥0∞) /
    ((Fintype.card Block - N .icm : ℕ) : ℝ≥0∞)

private noncomputable def baseChanErr [Fintype F] [Fintype K64] [Fintype Block]
    [Fintype MuDig] [Fintype CheckDig] (N : CapVec) : StrongSEChan → ℝ≥0∞
  | .icm => icmStepErr cfg N
  | .h08 => ((N .h08 + N .h09 : ℕ) : ℝ≥0∞) / (Fintype.card MuDig : ℝ≥0∞)
  | .h04 => ((2 * (cfg.p.totalLeavesL - 1 + cfg.p.tau) * N .icm : ℕ) : ℝ≥0∞) /
      (Fintype.card Block : ℝ≥0∞)
  | .h01 => ((N .h01 + N .h09 : ℕ) : ℝ≥0∞) / (Fintype.card CheckDig : ℝ≥0∞)
  | .h09 => ((N .h09 + N .h10 : ℕ) : ℝ≥0∞) / (Fintype.card (VithKosKey F K64) : ℝ≥0∞) +
      ENNReal.ofReal (((2 ^ cfg.p.nDelta).choose 3 : ℝ) *
        vithKosEta (Fintype.card F) (cfg.n + (cfg.D - 1)) (Fintype.card K64))
  | .h10 => ((N .h10 + N .h11 : ℕ) : ℝ≥0∞) / (Fintype.card (VithQsKey F K64) : ℝ≥0∞) +
      (cfg.M : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  | .h11 => (cfg.D : ℝ≥0∞) / (2 ^ cfg.p.lambdaBits : ℝ≥0∞)
  | .sim => 0

private noncomputable def chanStepErr [Fintype F] [Fintype K64] [Fintype Block]
    [Fintype MuDig] [Fintype CheckDig] (N : CapVec) : StrongSEChan → ℝ≥0∞
  | .sim => baseChanErr cfg N .h08 + (baseChanErr cfg N .h04 +
      (((4 * cfg.p.totalLeavesL : ℕ) : ℝ≥0∞) * icmStepErr cfg N +
      (baseChanErr cfg N .h01 + (baseChanErr cfg N .h09 + baseChanErr cfg N .h10))))
  | ch => baseChanErr cfg N ch

private noncomputable def remErrSum [Fintype F] [Fintype K64] [Fintype Block]
    [Fintype MuDig] [Fintype CheckDig] (N : CapVec) (rem : StrongSEChan → ℕ) : ℝ≥0∞ :=
  (rem .icm : ℝ≥0∞) * chanStepErr cfg N .icm + (rem .h08 : ℝ≥0∞) * chanStepErr cfg N .h08 +
  (rem .h04 : ℝ≥0∞) * chanStepErr cfg N .h04 + (rem .h01 : ℝ≥0∞) * chanStepErr cfg N .h01 +
  (rem .h09 : ℝ≥0∞) * chanStepErr cfg N .h09 + (rem .h10 : ℝ≥0∞) * chanStepErr cfg N .h10 +
  (rem .h11 : ℝ≥0∞) * chanStepErr cfg N .h11 + (rem .sim : ℝ≥0∞) * chanStepErr cfg N .sim

private theorem totalENNReal_toReal_eq [Fintype F] [Fintype K64] [Nonempty K64] [Fintype Block]
    [Nonempty Block] [Fintype MuDig] [Nonempty MuDig] [Fintype CheckDig] [Nonempty CheckDig]
    (B : StrongSEBudget)
    (hIcm : B.qIcm + 4 * cfg.p.totalLeavesL * (B.qSim + B.qOut) < Fintype.card Block) :
    let N := budgetCap cfg B
    let total := remErrSum cfg N B.chanBudget +
      (B.qOut : ℝ≥0∞) * (chanStepErr cfg N .sim + chanStepErr cfg N .h11)
    total ≠ ⊤ ∧ total.toReal = epsStrongSE cfg B := by
  intro N total
  have hNicm : N .icm = B.qIcm + 4 * cfg.p.totalLeavesL * (B.qSim + B.qOut) := rfl
  have hfin_icm : icmStepErr cfg N ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (hNicm ▸ Nat.cast_ne_zero.mpr (by omega))
  have hfin_b (ch : StrongSEChan) : baseChanErr cfg N ch ≠ ⊤ := by
    cases ch <;> simp only [baseChanErr] <;> first | exact hfin_icm | finiteness
  have hfin_c (ch : StrongSEChan) : chanStepErr cfg N ch ≠ ⊤ := by
    cases ch <;> simp only [chanStepErr] <;>
      first | exact hfin_b _ | exact ENNReal.add_ne_top.mpr ⟨hfin_b _, by finiteness⟩
  have heta0 := mul_nonneg (Nat.cast_nonneg ((2 ^ cfg.p.nDelta).choose 3))
    (vithKosEta_nonneg (Fintype.card F) (cfg.n + (cfg.D - 1)) (Fintype.card K64))
  refine ⟨?_, ?_⟩
  · simp only [total, remErrSum]
    finiteness
  · simp only [total, remErrSum, StrongSEBudget.chanBudget, chanStepErr, baseChanErr, icmStepErr,
      epsStrongSE, hNicm]
    ennreal_to_real
    dsimp only [N, budgetCap, capIdxToChan, StrongSEBudget.chanBudget]
    push_cast
    ring

private theorem memoize_id_supp {κ β : Type} [DecidableEq κ] [Fintype β] [Nonempty β]
    {l : List (κ × β)} {k : κ} {a : β} {st st' : StrongSEState cfg} {upd : β → StrongSEState cfg}
    (hs : (a, st') ∈ (match l.lookup k with
      | some v => PMF.pure (v, st)
      | none => (PMF.uniformOfFintype β).map fun x => (x, upd x)).support) :
    (l.lookup k = some a ∧ st' = st) ∨ (l.lookup k = none ∧ st' = upd a) := by
  cases hl : l.lookup k with
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa [hl] using hs)
    exact Or.inl ⟨rfl, rfl⟩
  | none => exact Or.inr ⟨rfl, (by simpa [hl] using hs : upd a = st').symm⟩

end StepDefs

/-! ### 2. Per-Step Support, ICM Warming, and Per-Channel Bad-Event Bounds -/

section DecidableSteps

variable {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
  [Field F] [CharP F 2] [Module (ZMod 2) F]
  [DecidableEq F] [DecidableEq K64] [DecidableEq Block] [DecidableEq EncStmt]
  [DecidableEq MuDig] [DecidableEq CheckDig] [DecidableEq CMult] [DecidableEq IVPre]
  (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)

private theorem stepH08_supp [Fintype MuDig] [Nonempty MuDig] {st st' : StrongSEState cfg}
    {m : EncStmt} {a : MuDig} (hnd : (st.h08.map Prod.fst).Nodup)
    (hs : (a, st') ∈ (stepH08 cfg m st).support) :
    stateCaps cfg st' ≤ stateCaps cfg st + singleCap .h08 1 ∧
    StateExtends cfg st st' ∧ st'.h08.lookup m = some a :=
  (memoize_id_supp cfg (upd := fun x => { st with h08 := (m, x) :: st.h08 }) hs).elim
    (fun ⟨hl, h⟩ => h.symm ▸ ⟨fun _ => Nat.le_add_right _ _, stateExtends_refl cfg _, hl⟩)
    (fun ⟨hl, h⟩ => h.symm ▸ ⟨fun i => by cases i <;> simp [stateCaps, singleCap],
      { stateExtends_refl cfg _ with h08Sub := lookup_sub_cons hnd hl }, by simp⟩)

private theorem stepH04_supp [Fintype Block] [Nonempty Block] {st st' : StrongSEState cfg}
    {p : IVPre × MuDig} {a : Block} (hnd : (st.h04.map Prod.fst).Nodup)
    (hs : (a, st') ∈ (stepH04 cfg p st).support) :
    stateCaps cfg st' ≤ stateCaps cfg st + singleCap .h04 1 ∧
    StateExtends cfg st st' ∧ st'.h04.lookup p = some a :=
  (memoize_id_supp cfg (upd := fun x => { st with h04 := (p, x) :: st.h04 }) hs).elim
    (fun ⟨hl, h⟩ => h.symm ▸ ⟨fun _ => Nat.le_add_right _ _, stateExtends_refl cfg _, hl⟩)
    (fun ⟨hl, h⟩ => h.symm ▸ ⟨fun i => by cases i <;> simp [stateCaps, singleCap],
      { stateExtends_refl cfg _ with h04Sub := lookup_sub_cons hnd hl }, by simp⟩)

private theorem stepH01_supp [Fintype CheckDig] [Nonempty CheckDig] {st st' : StrongSEState cfg}
    {d : BAVCLeafTable cfg.p (Block × Block)} {a : CheckDig} (hnd : (st.h01.map Prod.fst).Nodup)
    (hs : (a, st') ∈ (stepH01 cfg d st).support) :
    stateCaps cfg st' ≤ stateCaps cfg st + singleCap .h01 1 ∧
    StateExtends cfg st st' ∧ (st'.h01.lookup d).map Prod.fst = some a := by
  cases hl : st.h01.lookup d with
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa [stepH01, hl] using hs)
    exact ⟨fun _ => Nat.le_add_right _ _, stateExtends_refl cfg _, by simp [hl]⟩
  | none =>
    obtain rfl : { st with h01 := (d, a, st.icm) :: st.h01 } = st' := by
      simpa [stepH01, hl] using hs
    exact ⟨fun i => by cases i <;> simp [stateCaps, singleCap],
      { stateExtends_refl cfg _ with h01Sub := lookup_sub_cons hnd hl }, by simp⟩

private theorem stepH09_supp [Fintype F] [Fintype K64] [Nonempty K64] {st st' : StrongSEState cfg}
    {q : cfg.H09In} {a : VithKosKey F K64} (hnd : (st.h09.map Prod.fst).Nodup)
    (hs : (a, st') ∈ (stepH09 cfg q st).support) :
    stateCaps cfg st' ≤ stateCaps cfg st + singleCap .h09 1 ∧
    StateExtends cfg st st' ∧ (st'.h09.lookup q).map Prod.fst = some a := by
  cases hl : st.h09.lookup q with
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa [stepH09, hl] using hs)
    exact ⟨fun _ => Nat.le_add_right _ _, stateExtends_refl cfg _, by simp [hl]⟩
  | none =>
    obtain rfl : { st with h09 := (q, a, lookupH09Pre cfg st q) :: st.h09 } = st' := by
      simpa [stepH09, hl] using hs
    exact ⟨fun i => by cases i <;> simp [stateCaps, singleCap],
      { stateExtends_refl cfg _ with h09Sub := lookup_sub_cons hnd hl }, by simp⟩

private theorem stepH10_supp [Fintype F] [Fintype K64] [Nonempty K64] {st st' : StrongSEState cfg}
    {q : cfg.H10In} {a : VithQsKey F K64} (hnd : (st.h10.map Prod.fst).Nodup)
    (hs : (a, st') ∈ (stepH10 cfg q st).support) :
    stateCaps cfg st' ≤ stateCaps cfg st + singleCap .h10 1 ∧
    StateExtends cfg st st' ∧ (st'.h10.lookup q).map Prod.fst = some a := by
  cases hl : st.h10.lookup q with
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa [stepH10, hl] using hs)
    exact ⟨fun _ => Nat.le_add_right _ _, stateExtends_refl cfg _, by simp [hl]⟩
  | none =>
    obtain rfl : { st with h10 := (q, a,
        (st.h09.find? (fun (_, c1, _) => decide (c1 = q.chal1))).map
          fun (q09, _, pre) => (q09, pre)) :: st.h10 } = st' := by simpa [stepH10, hl] using hs
    exact ⟨fun i => by cases i <;> simp [stateCaps, singleCap],
      { stateExtends_refl cfg _ with h10Sub := lookup_sub_cons hnd hl }, by simp⟩

private theorem stepH11_supp {st st' : StrongSEState cfg} {q : cfg.H11In}
    {a : BitString cfg.p.lambdaBits} (hnd : (st.h11.map Prod.fst).Nodup)
    (hs : (a, st') ∈ (stepH11 cfg q st).support) :
    stateCaps cfg st' ≤ stateCaps cfg st + singleCap .h11 1 ∧
    StateExtends cfg st st' ∧ (st'.h11.lookup q).isSome := by
  cases hl : st.h11.lookup q with
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa [stepH11, hl] using hs)
    exact ⟨fun _ => Nat.le_add_right _ _, stateExtends_refl cfg _, by simp [hl]⟩
  | none =>
    obtain rfl : { st with h11 := (q, a, false,
        st.h10.any (fun (_, c2, _) => decide (c2 = q.chal2))) :: st.h11 } = st' := by
      simpa [stepH11, hl] using hs
    exact ⟨fun i => by cases i <;> simp [stateCaps, singleCap],
      { stateExtends_refl cfg _ with h11Sub := lookup_sub_cons hnd hl }, by simp⟩

section WithNonempty

variable [Nonempty K64] [Nonempty MuDig] [Nonempty CheckDig]

private theorem bind_good_step {α β : Type} (μ : PMF (α × StrongSEState cfg))
    (f : α × StrongSEState cfg → PMF β) {E : Set β} {e₁ e₂ : ℝ≥0∞}
    (h1 : μ.toOuterMeasure {r | ¬ StrongSEGoodState cfg r.2} ≤ e₁)
    (h2 : ∀ a st', (a, st') ∈ μ.support → StrongSEGoodState cfg st' →
      (f (a, st')).toOuterMeasure E ≤ e₂) :
    (μ.bind f).toOuterMeasure E ≤ e₁ + e₂ :=
  (PMF.toOuterMeasure_bind_le_add μ f {r | ¬ StrongSEGoodState cfg r.2} E e₂
    fun ⟨a, st'⟩ hs hnot => h2 a st' hs (not_not.mp hnot)).trans (add_le_add h1 le_rfl)

private theorem progComesFromSim_cons_h11_false {st : StrongSEState cfg}
    (hg : StrongSEGoodState cfg st) {q : cfg.H11In} {delta : BitString cfg.p.lambdaBits}
    {hasC2 : Bool}
    (hext : StateExtends cfg st { st with h11 := (q, delta, false, hasC2) :: st.h11 }) :
    ∀ {q11 d11 isProg hC2}, (q11, d11, isProg, hC2) ∈ (q, delta, false, hasC2) :: st.h11 →
      isProg = true →
      ∃ r ∈ st.simRecs, ∃ iDelta, decodeAllChallenge cfg.p.chal r.2.delta = some iDelta ∧
        voleVitHH11Query (oraclesOfState cfg { st with h11 := (q, delta, false, hasC2) :: st.h11 })
          r.1 r.2 iDelta = q11 := fun he11 hp => by
  rcases List.mem_cons.mp he11 with h1 | htl
  · cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h1).2).2).1.symm.trans hp
  · obtain ⟨r, hr, iD, hdec, hq11⟩ := hg.progComesFromSim htl hp
    exact ⟨r, hr, iD, hdec,
      ((transcriptVerify_mono cfg hext (hg.simRecsOk r hr).1).2 iD hdec).trans hq11⟩

private noncomputable def h11BadDeltaSet (q : cfg.H11In) (e10 : cfg.H10In × VithQsKey F K64 ×
    Option (cfg.H09In × Option (Stmt × Block × BAVCLeafTable cfg.p (Block × Block) ×
      ICMState Block Block))) : Set (BitString cfg.p.lambdaBits) :=
  match e10.2.2 with
  | some (q09, some (x, iv, digs, snapIcm)) =>
    match accKosLineOpt cfg iv digs snapIcm q09 e10.1 with
    | none => {d | ∃ iDelta, decodeAllChallenge cfg.p.chal d = some iDelta ∧
        ∃ op ∈ accKosOpenings cfg iv digs snapIcm q09 e10.1,
          op.chal = vithChalField cfg.p cfg.W iDelta}
    | some line => {d | lineErrorVec cfg x e10.1.witCorr line ≠ 0 ∧
        ∃ iDelta, decodeAllChallenge cfg.p.chal d = some iDelta ∧
          (vithQsBatchPoly cfg.D (cfg.C x) cfg.emb64 q.chal2
              (fun j => line.slope (Fin.castAdd (cfg.D - 1) j) + zmod2ToField (e10.1.witCorr j))
              (fun j => line.intercept (Fin.castAdd (cfg.D - 1) j))).eval
              (vithChalField cfg.p cfg.W iDelta) = qsPolySum cfg.D
            (fun j => vithQsFullReply cfg.D q.qsCheck q.qsProof j + qsMaskCoeff cfg.D
              (fun k => line.slope (Fin.natAdd cfg.n k))
              (fun k => line.intercept (Fin.natAdd cfg.n k)) j)
            (vithChalField cfg.p cfg.W iDelta)}
  | _ => ∅

private theorem stepH11_badDelta_le {st : StrongSEState cfg} (hg : StrongSEGoodState cfg st)
    (q : cfg.H11In) {e10 : cfg.H10In × VithQsKey F K64 × Option (cfg.H09In ×
      Option (Stmt × Block × BAVCLeafTable cfg.p (Block × Block) × ICMState Block Block))}
    (hm10 : e10 ∈ st.h10) (hc2 : e10.2.1 = q.chal2) :
    (PMF.uniformOfFintype (BitString cfg.p.lambdaBits)).toOuterMeasure
      (h11BadDeltaSet cfg q e10) ≤ (cfg.D : ℝ≥0∞) / (2 ^ cfg.p.lambdaBits : ℝ≥0∞) := by
  classical
  have h10ok := hg.h10PreOk hm10
  unfold h11BadDeltaSet
  rcases e10 with ⟨q10, c2, _ | ⟨q09, _ | ⟨x, iv, digs, snapIcm⟩⟩⟩
  · simp
  · simp
  · have h09ok := hg.h09PreOk h10ok.1
    cases hline : accKosLineOpt cfg iv digs snapIcm q09 q10 with
    | none =>
      have hcard1 : (Finset.univ.filter fun d : BitString cfg.p.lambdaBits =>
          ∃ iDelta, decodeAllChallenge cfg.p.chal d = some iDelta ∧
            ∃ op ∈ accKosOpenings cfg iv digs snapIcm q09 q10,
              op.chal = vithChalField cfg.p cfg.W iDelta).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ => ?_
        obtain ⟨i₁, hdec₁, op₁, hop₁, hch₁⟩ := (Finset.mem_filter.mp hd₁).2
        obtain ⟨i₂, hdec₂, op₂, hop₂, hch₂⟩ := (Finset.mem_filter.mp hd₂).2
        by_contra hne
        have hch_ne : op₁.chal ≠ op₂.chal := fun h => hne (decodeAllChallenge_injective
          cfg.p.chal hdec₁ hdec₂ (vithChalField_injective cfg.p cfg.hWinj
            (hch₁.symm.trans (h.trans hch₂))))
        obtain ⟨l, hl, hlu⟩ := exists_unique_kosLine_of_not_hasKOSBadTriple
          (vithKosHashLinear cfg.emb64 q10.chal1 (cfg.n + (cfg.D - 1)))
          (vithKosOpenings_graph cfg iv digs snapIcm q09.corrections q09.cmult) h09ok.2.2.2
          q10.voleCheck q10.hq (List.mem_filter.mp hop₁).1 (List.mem_filter.mp hop₂).1 hch_ne
          (by simpa using (List.mem_filter.mp hop₁).2) (by simpa using (List.mem_filter.mp hop₂).2)
        have hex_acc : ∃ a ∈ accKosOpenings cfg iv digs snapIcm q09 q10,
            ∃ b ∈ accKosOpenings cfg iv digs snapIcm q09 q10, a.chal ≠ b.chal ∧
              ∃! l' : KOSLine (Fin (cfg.n + (cfg.D - 1)) → F),
                ∀ op ∈ accKosOpenings cfg iv digs snapIcm q09 q10, l'.eval op.chal = op.resp :=
          ⟨op₁, hop₁, op₂, hop₂, hch_ne, l, fun op hop => hl op (List.mem_filter.mp hop).1
            (by simpa using (List.mem_filter.mp hop).2), fun l' hl' => hlu l' fun op hop ha =>
              hl' op (List.mem_filter.mpr ⟨hop, by simpa using ha⟩)⟩
        simp [accKosLineOpt, hex_acc] at hline
      simp only [hline, PMF.toOuterMeasure_uniformOfFintype, BitString.card, div_eq_mul_inv]
      gcongr
      · exact_mod_cast hcard1.trans cfg.hD
      · norm_num [Nat.cast_pow]
    | some line =>
      simp only [hline]
      by_cases herr : lineErrorVec cfg x q10.witCorr line = 0
      · simp [herr]
      · have hPne : (vithQsBatchPoly cfg.D (cfg.C x) cfg.emb64 q.chal2
            (fun j => line.slope (Fin.castAdd (cfg.D - 1) j) + zmod2ToField (q10.witCorr j))
            (fun j => line.intercept (Fin.castAdd (cfg.D - 1) j))).coeff cfg.D ≠ 0 := by
          rw [coeff_vithQsBatchPoly_eq (cfg.hdeg x)]
          have hlead := h10ok.2
          dsimp only at hlead
          rw [hline] at hlead
          exact hc2 ▸ hlead herr
        refine (MeasureTheory.measure_mono ?_).trans (toOuterMeasure_qsCheck_grinding_raw_le
          cfg.p.chal (vithNonGrindingToField cfg.p cfg.W cfg.hWinj)
          (natDegree_vithQsBatchPoly_le (cfg.hdeg x) _ _ _ _) hPne
          (fun j => vithQsFullReply cfg.D q.qsCheck q.qsProof j + qsMaskCoeff cfg.D
            (fun k => line.slope (Fin.natAdd cfg.n k))
            (fun k => line.intercept (Fin.natAdd cfg.n k)) j))
        rintro d ⟨_, iDelta, hdec, heval⟩
        have hg_acc : grindingAccepted cfg.p.chal d = true := by
          simpa only [hdec, Option.isSome_some] using
            (decodeAllChallenge_isSome_iff cfg.p.chal d).symm
        refine ⟨hg_acc, ?_⟩
        change Polynomial.eval (vithChalField cfg.p cfg.W (decodeNonGrinding cfg.p _)) _ =
          qsPolySum cfg.D _ (vithChalField cfg.p cfg.W (decodeNonGrinding cfg.p _))
        rw [decodeNonGrinding_grindingAcceptedEquiv cfg.p d hg_acc iDelta hdec]
        exact heval

section IcmSteps

variable [Fintype Block] [Nonempty Block]

private theorem stepIcm_bad_le (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (q : IdealCipher.Query Block Block) {N : CapVec}
    (hcap : stateCaps cfg st ≤ N) (hN : N .icm < Fintype.card Block) :
    (stepIcm cfg q st).toOuterMeasure {r | ¬ StrongSEGoodState cfg r.2} ≤ icmStepErr cfg N := by
  classical
  simp only [stepIcm, PMF.toOuterMeasure_map_apply]
  cases hh : cachedAnswer (icmTable st.icm q.1) q.2 with
  | some a =>
    simp [icmMemoizeProg, answer_of_cachedAnswer_eq_some hh, hh, PMF.toOuterMeasure_pure_apply, hg]
  | none =>
    have hc := icmMemoizeProg_fresh_targets_le st.icm q (icmTargets cfg st q.2) hN
      ((List.length_filterMap_le ..).trans (hcap .icm)) hh
    refine (measure_le_of_support (icmMemoizeProg q st.icm) ?_).trans (hc.trans ?_)
    · rintro ⟨b, t'⟩ hsupp hnot
      by_contra hb
      have ht'_eq : t' = (q.1, PermQuery.toCacheEntry ⟨q.2, b⟩) :: st.icm := by
        supp_cases hsupp [icmMemoizeProg, hh]
        rfl
      have hinv' := icmMemoizeProg_preserves hg.icmInv hsupp
      have hext : StateExtends cfg st { st with icm := t' } :=
        { stateExtends_refl cfg st with
          icmSub := fun _ hz => ht'_eq ▸ List.mem_cons_of_mem _ hz
          icmLookup := fun _ _ _ hl => ht'_eq ▸ icmTable_cons_lookup (ht'_eq ▸ hinv') hl }
      let e := PermQuery.toCacheEntry ⟨q.2, b⟩
      have hno_y : ∀ x', isCtrInput cfg st e.1 → ∀ k', (k', x', e.2) ∉ st.icm := by
        rcases q with ⟨j, x | y⟩
        · exact fun _ _ k' hk' => hb (List.mem_append_left _ (List.mem_map.mpr ⟨_, hk', rfl⟩))
        · rintro _ ⟨e04, he04, b0, t0, hxeq⟩ _ _
          exact hb (List.mem_flatMap.mpr ⟨e04, he04, List.mem_flatMap.mpr
            ⟨b0, by cases b0 <;> simp, List.mem_map.mpr ⟨t0, List.mem_finRange t0, hxeq.symm⟩⟩⟩)
      have hno_leaf : ∀ e01 ∈ st.h01, ∀ e04 ∈ st.h04,
          ∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)),
            e ≠ (cfg.ctrBlock e04.2 false (cfg.p.totalLeavesL - 1 + i.val), (e01.1 i j).1) ∧
            e ≠ (cfg.ctrBlock e04.2 true (cfg.p.totalLeavesL - 1 + i.val), (e01.1 i j).2) := by
        intro e01 he01 e04 he04 i j
        constructor <;> intro heq <;> apply hb
        all_goals
          rcases q with ⟨k0, x | y⟩
          · have hb_eq : b = _ := congrArg Prod.snd heq
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e01, he01, List.mem_flatMap.mpr
              ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
                by simp [hb_eq]⟩⟩⟩)
          · exact List.mem_flatMap.mpr ⟨e04, he04, List.mem_flatMap.mpr ⟨_, by simp,
              List.mem_map.mpr ⟨⟨cfg.p.totalLeavesL - 1 + i.val, by omega⟩, List.mem_finRange _,
                (congrArg Prod.fst heq).symm⟩⟩⟩
      exact hnot { hg with
        icmInv := hinv'
        fwdUnique := fun {k₁ x₁ k₂ x₂ y} h₁ h₂ hc₁ hc₂ => by
          rw [ht'_eq] at h₁ h₂
          rcases List.mem_cons.mp h₁ with h1 | h₁ <;> rcases List.mem_cons.mp h₂ with h2 | h₂
          · exact (Prod.mk.inj (h1.trans h2.symm)).imp id fun h => (Prod.mk.inj h).1
          · obtain ⟨rfl, hxy⟩ := Prod.mk.inj h1
            exact (hno_y _ ((Prod.mk.inj hxy).1 ▸ hc₁) k₂ ((Prod.mk.inj hxy).2 ▸ h₂)).elim
          · obtain ⟨rfl, hxy⟩ := Prod.mk.inj h2
            exact (hno_y _ ((Prod.mk.inj hxy).1 ▸ hc₂) k₁ ((Prod.mk.inj hxy).2 ▸ h₁)).elim
          · exact hg.fwdUnique h₁ h₂ hc₁ hc₂
        leafFrozen := fun {digs chk snap} he01 {p04 iv} he04 i j k =>
          have hnl := hno_leaf (digs, chk, snap) he01 (p04, iv) he04 i j
          have hlf := hg.leafFrozen he01 he04 i j k
          ht'_eq ▸ ⟨fun h => hlf.1 ((List.mem_cons.mp h).resolve_left fun c =>
              hnl.1 (Prod.mk.inj c).2.symm),
            fun h => hlf.2 ((List.mem_cons.mp h).resolve_left fun c =>
              hnl.2 (Prod.mk.inj c).2.symm)⟩
        snapSub := fun he01 z hz => ht'_eq ▸ List.mem_cons_of_mem _ (hg.snapSub he01 z hz)
        simRecsOk := simRecsOk_of_extends cfg hg hext rfl
        progComesFromSim := progComesFromSim_of_extends cfg hg hext rfl rfl
        h09PreOk := fun {q09 c1 pre09} he09 => by
          have h09 := hg.h09PreOk he09
          cases pre09 with
          | some _ => exact h09
          | none =>
            exact h09.imp id (Or.imp id fun h3 iv digs snap h04 h01 i j k hm =>
              (List.mem_cons.mp (ht'_eq ▸ hm)).elim
                (fun hh => (hno_leaf _ h01 _ h04 i j).1 (Prod.mk.inj hh).2.symm)
                (h3 iv digs snap h04 h01 i j k)) }
    · rw [icmStepErr, div_eq_mul_inv]
      gcongr
      exact_mod_cast (icmTargets_length_le cfg st q.2).trans
        (Nat.add_le_add (Nat.add_le_add (hcap .icm) (Nat.mul_le_mul_left _ (hcap .h01)))
          (Nat.mul_le_mul_left _ (hcap .h04)))

private theorem twoFwdIcm_step (st : StrongSEState cfg) (iv s : Block) (tw : ℕ) {N : CapVec}
    (hg : StrongSEGoodState cfg st) (hcap : stateCaps cfg st + singleCap .icm 2 ≤ N)
    (hN : N .icm < Fintype.card Block) :
    ((stepIcm cfg (s, .forward (cfg.ctrBlock iv false tw)) st).bind fun (_, st₁) =>
      (stepIcm cfg (s, .forward (cfg.ctrBlock iv true tw)) st₁).map fun (_, st₂) =>
        ((), st₂)).toOuterMeasure {r | ¬ (StrongSEGoodState cfg r.2 ∧
        stateCaps cfg r.2 ≤ stateCaps cfg st + singleCap .icm 2 ∧
        StateExtends cfg st r.2 ∧ icmTwoBlockCached cfg r.2.icm iv s tw = true)} ≤
      2 * icmStepErr cfg N := by
  refine (PMF.toOuterMeasure_bind_le_add _ _ {r | ¬ StrongSEGoodState cfg r.2} _
      (icmStepErr cfg N) ?_).trans ?_
  · rintro ⟨a0, st₁⟩ hsupp₁ hg₁
    simp only [Set.mem_ofPred_eq, not_not] at hg₁
    obtain ⟨hc₁, hext₁⟩ := stepIcm_support cfg st _ hsupp₁
    obtain ⟨he₁, hlk0⟩ := hext₁ hg.icmInv
    have hcap₁ : stateCaps cfg st₁ ≤ N := hc₁.trans ((singleCap_add_mono (i := .icm) (k := 0)
      (fun i => by simp [singleCap]) (by omega : 0 + 1 ≤ 2)).trans hcap)
    rw [PMF.toOuterMeasure_map_apply]
    refine (measure_le_of_support _ ?_).trans (stepIcm_bad_le cfg st₁ hg₁ _ hcap₁ hN)
    rintro ⟨a1, st₂⟩ hs₂ hnot hg₂
    obtain ⟨hc₂, hext₂⟩ := stepIcm_support cfg st₁ _ hs₂
    obtain ⟨he₂, hlk1⟩ := hext₂ hg₁.icmInv
    exact hnot ⟨hg₂, hc₂.trans (singleCap_add_mono hc₁ (by omega)), stateExtends_trans cfg he₁ he₂,
      by simp [icmTwoBlockCached, he₂.icmLookup _ _ _ (hlk0 _ rfl), hlk1 _ rfl]⟩
  · refine (add_le_add (stepIcm_bad_le cfg st hg _ (cap_le_of_add hcap) hN) le_rfl).trans_eq ?_
    rw [two_mul]

private theorem warmBavcIcm_bad_le (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (iv : Block) (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val))
    (openSeeds : Fin cfg.p.tOpen → Block) {N : CapVec}
    (hcap : stateCaps cfg st + singleCap .icm (4 * cfg.p.totalLeavesL) ≤ N)
    (hN : N .icm < Fintype.card Block) :
    let M := markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta)
    (warmBavcIcm cfg iv iDelta openSeeds st).toOuterMeasure {r | ¬ (StrongSEGoodState cfg r.2 ∧
      stateCaps cfg r.2 ≤ stateCaps cfg st + singleCap .icm (4 * cfg.p.totalLeavesL) ∧
      StateExtends cfg st r.2 ∧
      (∀ u : Fin (2 * cfg.p.totalLeavesL - 1), u.val < cfg.p.totalLeavesL - 1 → u ∉ M →
        icmTwoBlockCached cfg r.2.icm iv
          (reconstructOneTreeSeed ((oraclesOfState cfg r.2).expandNode iv) M
            (copathSeedMap cfg.zeroSeed cfg.p iDelta openSeeds) u) u.val = true) ∧
      (∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)), j ≠ iDelta i →
        icmTwoBlockCached cfg r.2.icm iv
          (bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg r.2).expandNode iv)
            iDelta openSeeds i j) (cfg.p.totalLeavesL - 1 + i.val) = true))} ≤
      ((4 * cfg.p.totalLeavesL : ℕ) : ℝ≥0∞) * icmStepErr cfg N := by
  intro M
  let L := cfg.p.totalLeavesL
  have hLpos := cfg.p.totalLeavesL_pos
  let invInt : ℕ → StrongSEState cfg → Prop := fun k s =>
    StrongSEGoodState cfg s ∧ stateCaps cfg s ≤ stateCaps cfg st + singleCap .icm (2 * k) ∧
    StateExtends cfg st s ∧ ∀ u : Fin (2 * L - 1), u.val < k → u ∉ M → icmTwoBlockCached cfg
      s.icm iv (reconstructOneTreeSeed ((oraclesOfState cfg s).expandNode iv) M
        (copathSeedMap cfg.zeroSeed cfg.p iDelta openSeeds) u) u.val = true
  unfold warmBavcIcm
  refine (PMF.toOuterMeasure_bind_le_add _ _ {r | ¬ invInt (L - 1) r.2} _
      ((L : ℝ≥0∞) * (2 * icmStepErr cfg N)) ?_).trans ?_
  · rintro ⟨_, st₁⟩ _ hgood₁
    obtain ⟨hg₁, hc₁, he₁, hint₁⟩ := not_not.mp hgood₁
    let lvs := allBavcLeaves cfg.p
    have hlvs : lvs.length = L := allBavcLeaves_length cfg.p
    let invLf : ℕ → StrongSEState cfg → Prop := fun k s =>
      StrongSEGoodState cfg s ∧ stateCaps cfg s ≤ stateCaps cfg st₁ + singleCap .icm (2 * k) ∧
      StateExtends cfg st₁ s ∧ ∀ idx (hi : idx < k) (hl : idx < lvs.length),
        let ij := lvs[idx]'hl
        ij.snd ≠ iDelta ij.fst → icmTwoBlockCached cfg s.icm iv (bavcReconstructLeafSeeds
          cfg.zeroSeed cfg.p ((oraclesOfState cfg s).expandNode iv) iDelta openSeeds ij.fst ij.snd)
          (L - 1 + ij.fst.val) = true
    refine (MeasureTheory.measure_mono (t := {r | ¬ invLf lvs.length r.2}) ?_).trans ?_
    · rintro ⟨_, st₂⟩ hnot ⟨hg₂, hc₂, he₂, hlf₂⟩
      have hrec₂ :=
        reconstructOneTreeSeed_eq_of_extends_lt cfg he₂ iv iDelta openSeeds (L - 1) hint₁
      exact hnot ⟨hg₂, hc₂.trans (singleCap_add_mono hc₁ (by omega)),
        stateExtends_trans cfg he₁ he₂, fun u hult hunm => (hrec₂ u (Or.inr rfl) hunm) ▸
          (icmTwoBlock_eq_of_extends cfg he₂ (hint₁ u hult hunm)).1,
        fun i j hji => by
          obtain ⟨idx, hidx, heq⟩ :=
            List.getElem_of_mem (mem_allBavcLeaves cfg.p i j : ⟨i, j⟩ ∈ lvs)
          have h := hlf₂ idx (by omega) hidx
          generalize lvs[idx] = p at heq h
          subst heq
          exact h hji⟩
    · rw [← List.drop_zero (l := lvs), ← hlvs, ← Nat.sub_zero lvs.length]
      exact foldlM_bad_and_cap lvs _ invLf (2 * icmStepErr cfg N)
        (fun k hk s ⟨hgs, hcs, hes, hcache⟩ => by
          dsimp only
          split_ifs with hhid
          · rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (show _ ∉ _ from not_not.mpr ⟨hgs,
              singleCap_le hcs (by omega), hes, fun idx hi hl hne =>
                match Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with
                | .inl rfl => (hne hhid).elim
                | .inr hlt => hcache idx hlt hl hne⟩)]
            exact zero_le
          · have hcap2 : stateCaps cfg s + singleCap .icm 2 ≤ N :=
              (singleCap_add_mono (hcs.trans (singleCap_add_mono hc₁ le_rfl))
                (by omega : 2 * (L - 1) + 2 * k + 2 ≤ 4 * L)).trans hcap
            refine (MeasureTheory.measure_mono ?_).trans (twoFwdIcm_step cfg s iv _ _ hgs hcap2 hN)
            rintro ⟨_, s'⟩ hnot ⟨hgs', hcs', hes', hnew⟩
            have hes'_st₁ := stateExtends_trans cfg hes hes'
            have hseeds := (bavcLeafSeeds_eq_of_extends cfg hes'_st₁ iv iDelta openSeeds
              hint₁).trans (bavcLeafSeeds_eq_of_extends cfg hes iv iDelta openSeeds hint₁).symm
            refine hnot ⟨hgs', hcs'.trans (singleCap_add_mono hcs (by omega)), hes'_st₁,
              fun idx hi hl hne => ?_⟩
            rw [hseeds]
            exact match Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with
              | .inl rfl => hnew
              | .inr hlt => (icmTwoBlock_eq_of_extends cfg hes' (hcache idx hlt hl hne)).1)
        0 (Nat.zero_le _) st₁
        ⟨hg₁, fun i => by simp [singleCap], stateExtends_refl cfg st₁, fun _ hi => by omega⟩
  · refine (add_le_add (b := ((L - 1 : ℕ) : ℝ≥0∞) * (2 * icmStepErr cfg N)) ?_ le_rfl).trans ?_
    · refine (MeasureTheory.measure_mono
          (t := {r | ¬ invInt (List.finRange (L - 1)).length r.2}) (by simp)).trans ?_
      refine (foldlM_bad_and_cap (List.finRange (L - 1)) _ invInt (2 * icmStepErr cfg N)
        (fun k hk s ⟨hgs, hcs, hes, hcache⟩ => by
          have hkL : k < L - 1 := by simpa using hk
          have hval : (List.finRange (L - 1))[k].val = k := by simp
          have hfin (u : Fin (2 * L - 1)) (hu : u.val < k + 1) (hlt : ¬ u.val < k) :
              u = ⟨(List.finRange (L - 1))[k].val, by omega⟩ :=
            Fin.ext ((Nat.le_antisymm (Nat.lt_succ_iff.mp hu) (Nat.not_lt.mp hlt)).trans hval.symm)
          dsimp only
          split_ifs with hmem
          · rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (show _ ∉ _ from not_not.mpr ⟨hgs,
              singleCap_le hcs (by omega), hes, fun u hu hunm =>
                if hlt : u.val < k then hcache u hlt hunm else (hunm (hfin u hu hlt ▸ hmem)).elim⟩)]
            exact zero_le
          · have hcap2 : stateCaps cfg s + singleCap .icm 2 ≤ N :=
              (singleCap_add_mono hcs (by omega : 2 * k + 2 ≤ 4 * L)).trans hcap
            refine (MeasureTheory.measure_mono ?_).trans (twoFwdIcm_step cfg s iv _ _ hgs hcap2 hN)
            rintro ⟨_, s'⟩ hnot ⟨hgs', hcs', hes', hnew⟩
            have hrec :=
              reconstructOneTreeSeed_eq_of_extends_lt cfg hes' iv iDelta openSeeds k hcache
            refine hnot ⟨hgs', hcs'.trans (singleCap_add_mono hcs (by omega)),
              stateExtends_trans cfg hes hes', fun u hu hunm => ?_⟩
            rw [hrec u (Or.inl (by omega)) hunm]
            exact if hlt : u.val < k then (icmTwoBlock_eq_of_extends cfg hes' (hcache u hlt hunm)).1
              else by simpa [hfin u hu hlt, hval] using hnew) 0 (Nat.zero_le _) st
        ⟨hg, fun i => by simp [singleCap], stateExtends_refl cfg st, fun _ hu => by omega⟩).trans_eq
        (by simp)
    · rw [← add_mul, ← Nat.cast_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      exact_mod_cast (show (L - 1 + L) * 2 ≤ 4 * L by omega)

end IcmSteps

section ChannelBounds

variable [Fintype F] [Fintype K64] [Fintype Block] [Fintype MuDig] [Fintype CheckDig]

private theorem stepH08_bad_le (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (m : EncStmt) {N : CapVec} (hcap : stateCaps cfg st ≤ N) :
    (stepH08 cfg m st).toOuterMeasure {r | ¬ StrongSEGoodState cfg r.2} ≤
      chanStepErr cfg N .h08 := by
  simp only [stepH08]
  cases hl : st.h08.lookup m with
  | some mu => simp [PMF.toOuterMeasure_pure_apply, hg]
  | none =>
    simp only [PMF.toOuterMeasure_map_apply, chanStepErr, baseChanErr]
    refine (MeasureTheory.measure_mono
        (t := {mu | mu ∈ st.h08.map Prod.snd ++ st.h09.map (fun e => e.1.mu)}) ?_).trans
      (uniform_hit_append_map_le st.h08 Prod.snd st.h09 (fun e => e.1.mu) (hcap .h08) (hcap .h09))
    intro mu hnot
    by_contra hmu
    have hext : StateExtends cfg st { st with h08 := (m, mu) :: st.h08 } :=
      { stateExtends_refl cfg st with h08Sub := lookup_sub_cons hg.nodup08 hl }
    exact hnot { hg with
      nodup08 := nodup_cons_of_lookup_none hg.nodup08 hl
      coll08 := coll_cons hg.coll08 (not_mem_map_left hmu)
      simRecsOk := simRecsOk_of_extends cfg hg hext rfl
      progComesFromSim := progComesFromSim_of_extends cfg hg hext rfl rfl
      h09PreOk := fun {q09 c1 pre09} he09 => by
        have h09 := hg.h09PreOk he09
        cases pre09 with
        | none =>
          exact h09.imp (fun h1 x hx => (List.mem_cons.mp hx).elim
            (fun hh => not_mem_map_right hmu (q09, c1, none) he09 (Prod.mk.inj hh).2) (h1 x)) id
        | some q => exact ⟨List.mem_cons_of_mem _ h09.1, h09.2⟩ }

private theorem stepH04_bad_le [Nonempty Block] (st : StrongSEState cfg)
    (hg : StrongSEGoodState cfg st) (p : IVPre × MuDig) {N : CapVec} (hcap : stateCaps cfg st ≤ N) :
    (stepH04 cfg p st).toOuterMeasure {r | ¬ StrongSEGoodState cfg r.2} ≤
      chanStepErr cfg N .h04 := by
  classical
  simp only [stepH04]
  cases hl : st.h04.lookup p with
  | some iv => simp [PMF.toOuterMeasure_pure_apply, hg]
  | none =>
    rw [PMF.toOuterMeasure_map_apply]
    let badSet : Set Block :=
      {iv | ∃ e ∈ st.icm, ∃ (b : Bool) (t : Fin (cfg.p.totalLeavesL - 1 + cfg.p.tau)),
        cfg.ctrBlock iv b t.val = e.2.1}
    have hcard_bad : (Finset.univ.filter fun iv : Block => iv ∈ badSet).card ≤
        2 * (cfg.p.totalLeavesL - 1 + cfg.p.tau) * st.icm.length := by
      have hsub : (Finset.univ.filter fun iv : Block => iv ∈ badSet) ⊆
          (st.icm.toFinset ×ˢ ((Finset.univ : Finset Bool) ×ˢ
            (Finset.univ : Finset (Fin (cfg.p.totalLeavesL - 1 + cfg.p.tau))))).biUnion
            fun q => Finset.univ.filter fun iv : Block =>
              cfg.ctrBlock iv q.2.1 q.2.2.val = q.1.2.1 := fun iv hiv => by
        obtain ⟨e, he, b, t, heq⟩ := (Finset.mem_filter.mp hiv).2
        exact Finset.mem_biUnion.mpr ⟨(e, b, t), Finset.mem_product.mpr
          ⟨List.mem_toFinset.mpr he, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
      have h1 := ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_card_nsmul _ _ 1 fun q _ => Finset.card_le_one.mpr fun a ha b hb =>
          cfg.ctrBlock_inj_iv q.2.1 q.2.2.val
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
      simp only [smul_eq_mul, mul_one, Finset.card_product, Finset.card_univ,
        Fintype.card_bool, Fintype.card_fin] at h1
      nlinarith [List.toFinset_card_le st.icm]
    refine (MeasureTheory.measure_mono (t := badSet) ?_).trans ?_
    · intro iv hnot
      by_contra hiv
      have hext : StateExtends cfg st { st with h04 := (p, iv) :: st.h04 } :=
        { stateExtends_refl cfg st with h04Sub := lookup_sub_cons hg.nodup04 hl }
      have hno_ctr : ∀ e ∈ st.icm, ∀ (b : Bool) (t : Fin (cfg.p.totalLeavesL - 1 + cfg.p.tau)),
          cfg.ctrBlock iv b t.val ≠ e.2.1 := fun e he b t heq => hiv ⟨e, he, b, t, heq⟩
      have hctr_old {k x y} (hm : (k, x, y) ∈ st.icm) :
          isCtrInput cfg { st with h04 := (p, iv) :: st.h04 } x → isCtrInput cfg st x
        | ⟨e04, he04, b, t, hxeq⟩ => (List.mem_cons.mp he04).elim
            (fun h => (hno_ctr _ hm b t ((congrArg (cfg.ctrBlock · b t.val)
              (Prod.mk.inj h).2).symm.trans hxeq.symm)).elim)
            (fun htl => ⟨e04, htl, b, t, hxeq⟩)
      exact hnot { hg with
        nodup04 := nodup_cons_of_lookup_none hg.nodup04 hl
        fwdUnique := fun h₁ h₂ hc₁ hc₂ => hg.fwdUnique h₁ h₂ (hctr_old h₁ hc₁) (hctr_old h₂ hc₂)
        leafFrozen := fun {_ _ _} he01 {_ _} he04 i j k => (List.mem_cons.mp he04).elim
          (fun h => ⟨fun hm => (hno_ctr _ hm false ⟨cfg.p.totalLeavesL - 1 + i.val, by omega⟩
              (congrArg (cfg.ctrBlock · false _) (Prod.mk.inj h).2.symm)).elim,
            fun hm => (hno_ctr _ hm true ⟨cfg.p.totalLeavesL - 1 + i.val, by omega⟩
              (congrArg (cfg.ctrBlock · true _) (Prod.mk.inj h).2.symm)).elim⟩)
          (fun htl => hg.leafFrozen he01 htl i j k)
        simRecsOk := simRecsOk_of_extends cfg hg hext rfl
        progComesFromSim := progComesFromSim_of_extends cfg hg hext rfl rfl
        h09PreOk := fun {q09 c1 pre09} he09 => by
          have h09 := hg.h09PreOk he09
          cases pre09 with
          | none =>
            exact h09.imp id (Or.imp id fun h3 iv' digs snap h04 h01 i j k hm =>
              (List.mem_cons.mp h04).elim
                (fun hh => hno_ctr _ hm false ⟨cfg.p.totalLeavesL - 1 + i.val, by omega⟩
                  (congrArg (cfg.ctrBlock · false _) (Prod.mk.inj hh).2.symm))
                (fun htl => h3 iv' digs snap htl h01 i j k hm))
          | some q => exact ⟨h09.1, List.mem_cons_of_mem _ h09.2.1, h09.2.2⟩ }
    · simp only [chanStepErr, baseChanErr, PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
      gcongr
      exact_mod_cast hcard_bad.trans (Nat.mul_le_mul_left _ (hcap .icm))

private theorem stepH01_bad_le (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (digs : BAVCLeafTable cfg.p (Block × Block)) {N : CapVec} (hcap : stateCaps cfg st ≤ N) :
    (stepH01 cfg digs st).toOuterMeasure {r | ¬ StrongSEGoodState cfg r.2} ≤
      chanStepErr cfg N .h01 := by
  simp only [stepH01]
  cases hl : st.h01.lookup digs with
  | some v => simp [PMF.toOuterMeasure_pure_apply, hg]
  | none =>
    simp only [PMF.toOuterMeasure_map_apply, chanStepErr, baseChanErr]
    refine (MeasureTheory.measure_mono
        (t := {c | c ∈ st.h01.map (fun e => e.2.1) ++ st.h09.map (fun e => e.1.check)}) ?_).trans
      (uniform_hit_append_map_le st.h01 (fun e => e.2.1) st.h09 (fun e => e.1.check)
        (hcap .h01) (hcap .h09))
    intro chk hnot
    by_contra hchk
    have hext : StateExtends cfg st { st with h01 := (digs, chk, st.icm) :: st.h01 } :=
      { stateExtends_refl cfg st with h01Sub := lookup_sub_cons hg.nodup01 hl }
    have hchk09 := not_mem_map_right hchk
    exact hnot { hg with
      nodup01 := nodup_cons_of_lookup_none hg.nodup01 hl
      coll01 := coll3_cons hg.coll01 fun k' v' g' hm => not_mem_map_left hchk (k', v', g') hm
      leafFrozen := fun {_ _ _} he01 {_ _} he04 i j k => by
        rcases List.mem_cons.mp he01 with h | h
        · obtain ⟨_, _, hsnap⟩ : _ ∧ _ ∧ _ = st.icm := by simpa using h
          exact hsnap ▸ ⟨id, id⟩
        · exact hg.leafFrozen h he04 i j k
      snapSub := fun he01 z hz => by
        rcases List.mem_cons.mp he01 with h | h
        · obtain ⟨_, _, hsnap⟩ : _ ∧ _ ∧ _ = st.icm := by simpa using h
          exact hsnap ▸ hz
        · exact hg.snapSub h z hz
      simRecsOk := simRecsOk_of_extends cfg hg hext rfl
      progComesFromSim := progComesFromSim_of_extends cfg hg hext rfl rfl
      h09PreOk := fun {q09 c1 pre09} he09 => by
        have h09 := hg.h09PreOk he09
        cases pre09 with
        | none =>
          exact h09.imp id (Or.imp
            (fun h2 d snap hm => (List.mem_cons.mp hm).elim
              (fun hh => hchk09 _ he09 (Prod.mk.inj (Prod.mk.inj hh).2).1) (h2 d snap))
            (fun h3 iv d snap h04 hm i j k hmem => (List.mem_cons.mp hm).elim
              (fun hh => hchk09 _ he09 (Prod.mk.inj (Prod.mk.inj hh).2).1)
              (fun htl => h3 iv d snap h04 htl i j k hmem)))
        | some q => exact ⟨h09.1, h09.2.1, List.mem_cons_of_mem _ h09.2.2.1, h09.2.2.2⟩ }

private theorem stepH09_bad_le (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (q : cfg.H09In) {N : CapVec} (hcap : stateCaps cfg st ≤ N) :
    (stepH09 cfg q st).toOuterMeasure {r | ¬ StrongSEGoodState cfg r.2} ≤
      chanStepErr cfg N .h09 := by
  classical
  simp only [stepH09]
  cases hl : st.h09.lookup q with
  | some v => simp [PMF.toOuterMeasure_pure_apply, hg]
  | none =>
    simp only [PMF.toOuterMeasure_map_apply, chanStepErr, baseChanErr]
    let badKos : Set (VithKosKey F K64) :=
      match lookupH09Pre cfg st q with
      | none => ∅
      | some (_, iv, digs, snapIcm) =>
        {c1 | HasKOSBadTriple (vithKosCheckLinear cfg.emb64 c1 (cfg.n + (cfg.D - 1)))
          ((vithKosOpenings cfg iv digs snapIcm q.corrections q.cmult).map VithKosOpening.toPair)}
    have hkos_le : (PMF.uniformOfFintype (VithKosKey F K64)).toOuterMeasure badKos ≤
        ENNReal.ofReal (((2 ^ cfg.p.nDelta).choose 3 : ℝ) *
          vithKosEta (Fintype.card F) (cfg.n + (cfg.D - 1)) (Fintype.card K64)) := by
      dsimp only [badKos]
      rcases lookupH09Pre cfg st q with _ | ⟨_, iv, digs, snapIcm⟩
      · simp
      · have hlen := Nat.choose_le_choose 3
          (vithKosOpenings_length_le cfg iv digs snapIcm q.corrections q.cmult)
        have heta0 := vithKosEta_nonneg (Fintype.card F) (cfg.n + (cfg.D - 1)) (Fintype.card K64)
        exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)).mpr
          ((toOuterMeasure_hasKOSBadTriple_vith_le cfg.emb64
            (vithKosOpenings cfg iv digs snapIcm q.corrections q.cmult)).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) heta0))
    refine (MeasureTheory.measure_mono
        (t := {c1 | c1 ∈ st.h09.map (fun e => e.2.1) ++ st.h10.map (fun e => e.1.chal1)} ∪
          badKos) ?_).trans ((MeasureTheory.measure_union_le _ _).trans (add_le_add
        (uniform_hit_append_map_le st.h09 (fun e => e.2.1) st.h10 (fun e => e.1.chal1)
          (hcap .h09) (hcap .h10)) hkos_le))
    intro c1 hnot
    by_contra hok
    rw [Set.mem_union, not_or] at hok
    have hext : StateExtends cfg st { st with h09 := (q, c1, lookupH09Pre cfg st q) :: st.h09 } :=
      { stateExtends_refl cfg st with h09Sub := lookup_sub_cons hg.nodup09 hl }
    exact hnot { hg with
      nodup09 := nodup_cons_of_lookup_none hg.nodup09 hl
      coll09 := coll3_cons hg.coll09 fun k' v' g' hm => not_mem_map_left hok.1 (k', v', g') hm
      simRecsOk := simRecsOk_of_extends cfg hg hext rfl
      progComesFromSim := progComesFromSim_of_extends cfg hg hext rfl rfl
      h09PreOk := fun {q09 c1' pre09} he09 => by
        rcases List.mem_cons.mp he09 with h1 | htl
        · obtain ⟨hq, hc, hp⟩ : q09 = q ∧ c1' = c1 ∧ pre09 = lookupH09Pre cfg st q := by
            simpa using h1
          subst q09 c1' pre09
          have hsp := lookupH09Pre_spec cfg st hg q
          have hnk := hok.2
          dsimp only [badKos] at hnk
          cases hpre : lookupH09Pre cfg st q with
          | none => simpa [hpre] using hsp
          | some v =>
            rw [hpre] at hsp hnk
            exact ⟨hsp.1, hsp.2.1, hsp.2.2, hnk⟩
        · exact hg.h09PreOk htl
      h10PreOk := fun {q10 c2 pre10} he10 => by
        have h10 := hg.h10PreOk he10
        cases pre10 with
        | none =>
          exact fun q09 c1' pre09 he09 => (List.mem_cons.mp he09).elim
            (fun hh => (Prod.mk.inj (Prod.mk.inj hh).2).1.symm ▸
              (not_mem_map_right hok.1 (q10, c2, none) he10).symm)
            (h10 q09 c1' pre09)
        | some v => exact ⟨List.mem_cons_of_mem _ h10.1, h10.2⟩ }

private theorem stepH10_bad_le (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (q : cfg.H10In) {N : CapVec} (hcap : stateCaps cfg st ≤ N) :
    (stepH10 cfg q st).toOuterMeasure {r | ¬ StrongSEGoodState cfg r.2} ≤
      chanStepErr cfg N .h10 := by
  classical
  simp only [stepH10]
  cases hl : st.h10.lookup q with
  | some v => simp [PMF.toOuterMeasure_pure_apply, hg]
  | none =>
    simp only [PMF.toOuterMeasure_map_apply, chanStepErr, baseChanErr]
    let pre09 :=
      (st.h09.find? (fun (_, c1, _) => decide (c1 = q.chal1))).map fun (q09, _, pre) => (q09, pre)
    let badQs : Set (VithQsKey F K64) :=
      match pre09 with
      | some (q09, some (x, iv, digs, snapIcm)) =>
        match accKosLineOpt cfg iv digs snapIcm q09 q with
        | some line => {c2 | lineErrorVec cfg x q.witCorr line ≠ 0 ∧
            vithQsLeadCoeff cfg.emb64 c2 (lineErrorVec cfg x q.witCorr line) = 0}
        | none => ∅
      | _ => ∅
    have hqs_le : (PMF.uniformOfFintype (VithQsKey F K64)).toOuterMeasure badQs ≤
        (cfg.M : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      dsimp only [badQs]
      rcases pre09 with _ | ⟨q09, _ | ⟨x, iv, digs, snapIcm⟩⟩
      · simp
      · simp
      · cases hline : accKosLineOpt cfg iv digs snapIcm q09 q with
        | none => simp [hline]
        | some line =>
          simp only [hline]
          by_cases herr : lineErrorVec cfg x q.witCorr line = 0
          · simp [herr]
          · rw [show (cfg.M : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
                ENNReal.ofReal ((cfg.M : ℝ) / (Fintype.card F : ℝ)) by
              rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
                ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]]
            exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _)
              (by positivity)).mpr ((ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
                (MeasureTheory.measure_mono (by exact fun _ h => h.2))).trans
                (toOuterMeasure_vithQsLeadCoeff_eq_zero_le cfg.emb64 herr))
    refine (MeasureTheory.measure_mono
        (t := {c2 | c2 ∈ st.h10.map (fun e => e.2.1) ++ st.h11.map (fun e => e.1.chal2)} ∪
          badQs) ?_).trans ((MeasureTheory.measure_union_le _ _).trans (add_le_add
        (uniform_hit_append_map_le st.h10 (fun e => e.2.1) st.h11 (fun e => e.1.chal2)
          (hcap .h10) (hcap .h11)) hqs_le))
    intro c2 hnot
    by_contra hok
    rw [Set.mem_union, not_or] at hok
    have hext : StateExtends cfg st { st with h10 := (q, c2, pre09) :: st.h10 } :=
      { stateExtends_refl cfg st with h10Sub := lookup_sub_cons hg.nodup10 hl }
    have hc211 := not_mem_map_right hok.1
    exact hnot { hg with
      nodup10 := nodup_cons_of_lookup_none hg.nodup10 hl
      coll10 := coll3_cons hg.coll10 fun k' v' g' hm => not_mem_map_left hok.1 (k', v', g') hm
      simRecsOk := simRecsOk_of_extends cfg hg hext rfl
      progComesFromSim := progComesFromSim_of_extends cfg hg hext rfl rfl
      h10PreOk := fun {q10 c2' pre10} he10 => by
        rcases List.mem_cons.mp he10 with h1 | htl
        · obtain ⟨hq, hc, hp⟩ : q10 = q ∧ c2' = c2 ∧ pre10 = pre09 := by simpa [pre09] using h1
          subst q10 c2' pre10
          dsimp only [pre09]
          cases hf : st.h09.find? (fun (_, c1, _) => decide (c1 = q.chal1)) with
          | none =>
            exact fun q09 c1 pre he09 heq =>
              (List.find?_eq_none.mp hf (q09, c1, pre) he09) (by simp [heq])
          | some e09 =>
            rcases e09 with ⟨q09, c1, po9⟩
            have hce : c1 = q.chal1 := by simpa using List.find?_some hf
            refine ⟨hce ▸ List.mem_of_find?_eq_some hf, ?_⟩
            have hnq := hok.2
            dsimp only [badQs, pre09] at hnq
            rw [hf, Option.map_some] at hnq
            rcases po9 with _ | ⟨x, iv, digs, snapIcm⟩
            · trivial
            · dsimp only at hnq ⊢
              cases hline : accKosLineOpt cfg iv digs snapIcm q09 q with
              | none => trivial
              | some line => exact fun herr hzero => (hline ▸ hnq) ⟨herr, hzero⟩
        · exact hg.h10PreOk htl
      h11UnprogOk := fun {q11 d11 isProg hasC2} he11 hup => by
        have h11 := hg.h11UnprogOk he11 hup
        split_ifs at h11 ⊢ with hc2f
        · exact fun q10 c2' pre10 he10 => (List.mem_cons.mp he10).elim
            (fun hh => (Prod.mk.inj (Prod.mk.inj hh).2).1.symm ▸ (hc211 _ he11).symm)
            (h11 q10 c2' pre10)
        · exact fun q10 c2' pre10 he10 heq => (List.mem_cons.mp he10).elim
            (fun hh => (hc211 _ he11 ((Prod.mk.inj (Prod.mk.inj hh).2).1.symm.trans heq).symm).elim)
            (fun htl => h11 q10 c2' pre10 htl heq) }

private theorem stepH11_bad_le (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (q : cfg.H11In) {N : CapVec} :
    (stepH11 cfg q st).toOuterMeasure {r | ¬ StrongSEGoodState cfg r.2} ≤
      chanStepErr cfg N .h11 := by
  classical
  simp only [stepH11, chanStepErr, baseChanErr]
  cases hl : st.h11.lookup q with
  | some v => simp [PMF.toOuterMeasure_pure_apply, hg]
  | none =>
    rw [PMF.toOuterMeasure_map_apply]
    cases hf : st.h10.find? (fun (_, c2, _) => decide (c2 = q.chal2)) with
    | none =>
      have hhasF : st.h10.any (fun (_, c2, _) => decide (c2 = q.chal2)) = false :=
        List.any_eq_false.mpr fun ⟨q10, c2, pre⟩ he => by
          simpa using List.find?_eq_none.mp hf (q10, c2, pre) he
      have hall (delta : BitString cfg.p.lambdaBits) :
          StrongSEGoodState cfg { st with h11 := (q, delta, false, false) :: st.h11 } :=
        have hext : StateExtends cfg st { st with h11 := (q, delta, false, false) :: st.h11 } :=
          { stateExtends_refl cfg st with h11Sub := lookup_sub_cons hg.nodup11 hl }
        { hg with
          nodup11 := nodup_cons_of_lookup_none hg.nodup11 hl
          simRecsOk := simRecsOk_of_extends cfg hg hext rfl
          progComesFromSim := progComesFromSim_cons_h11_false cfg hg hext
          h11UnprogOk := fun {q11 d11 isProg hasC2} he11 hup => by
            rcases List.mem_cons.mp he11 with h1 | htl
            · obtain ⟨rfl, rfl, rfl, rfl⟩ : q11 = q ∧ d11 = delta ∧ isProg = false ∧
                  hasC2 = false := by simpa using h1
              exact fun q10 c2 pre he10 heq =>
                (List.find?_eq_none.mp hf (q10, c2, pre) he10) (by simp [heq])
            · exact hg.h11UnprogOk htl hup }
      simp [hhasF, hall]
    | some e10 =>
      rcases e10 with ⟨q10', c2', pre'⟩
      have hm10 := List.mem_of_find?_eq_some hf
      have hc2 : c2' = q.chal2 := by simpa using List.find?_some hf
      have hhasT : st.h10.any (fun (_, c2, _) => decide (c2 = q.chal2)) = true :=
        List.any_eq_true.mpr ⟨(q10', c2', pre'), hm10, by simp [hc2]⟩
      have huniq10 : ∀ q10 c2 pre, (q10, c2, pre) ∈ st.h10 → c2 = q.chal2 →
          (q10, c2, pre) = (q10', c2', pre') := fun q10 c2 pre he heq => by
        have hk : q10 = q10' := hg.coll10 he hm10 (heq.trans hc2.symm)
        have h1 := (List.lookup_eq_some_iff_mem hg.nodup10).mpr he
        rw [hk, (List.lookup_eq_some_iff_mem hg.nodup10).mpr hm10] at h1
        exact Prod.ext hk (Option.some.inj h1.symm)
      refine (MeasureTheory.measure_mono (t := h11BadDeltaSet cfg q (q10', c2', pre')) ?_).trans
        (stepH11_badDelta_le cfg hg q hm10 hc2)
      intro delta hnot
      by_contra hok
      have hext : StateExtends cfg st { st with h11 := (q, delta, false, true) :: st.h11 } :=
        { stateExtends_refl cfg st with h11Sub := lookup_sub_cons hg.nodup11 hl }
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hhasT] at hnot
      exact hnot { hg with
        nodup11 := nodup_cons_of_lookup_none hg.nodup11 hl
        simRecsOk := simRecsOk_of_extends cfg hg hext rfl
        progComesFromSim := progComesFromSim_cons_h11_false cfg hg hext
        h11UnprogOk := fun {q11 d11 isProg hasC2} he11 hup => by
          rcases List.mem_cons.mp he11 with h1 | htl
          · obtain ⟨rfl, rfl, rfl, rfl⟩ : q11 = q ∧ d11 = delta ∧ isProg = false ∧
                hasC2 = true := by simpa using h1
            simp only [Bool.true_eq_false, ↓reduceIte]
            intro q10 c2 pre he10' heq'
            rw [← huniq10 q10 c2 pre he10' heq'] at hok
            unfold h11BadDeltaSet at hok
            rcases pre with _ | ⟨q09, _ | ⟨x, iv, digs, snapIcm⟩⟩
            · trivial
            · trivial
            · dsimp only at hok
              intro iDelta hdec
              cases hline : accKosLineOpt cfg iv digs snapIcm q09 q10 with
              | none => exact fun op hop hch => (hline ▸ hok) ⟨iDelta, hdec, op, hop, hch⟩
              | some line => exact fun herr hev => (hline ▸ hok) ⟨herr, iDelta, hdec, hev⟩
          · exact hg.h11UnprogOk htl hup }

/-! ### 3. Transcript Prefix Warming, Output Warming, Simulator Step, and Adaptive Induction -/

section WithNonemptyBlock

variable [Nonempty Block]

private theorem warmTranscriptPrefix_bad_and_cached (st : StrongSEState cfg)
    (hg : StrongSEGoodState cfg st) (x : Stmt) (prf : cfg.Proof)
    (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)) {N : CapVec}
    (hcap : stateCaps cfg st + prefixCapDelta cfg ≤ N) (hN : N .icm < Fintype.card Block) :
    (warmTranscriptPrefix cfg x prf iDelta st).toOuterMeasure {r | ¬ (StrongSEGoodState cfg r.2 ∧
      stateCaps cfg r.2 ≤ stateCaps cfg st + prefixCapDelta cfg ∧
      StateExtends cfg st r.2 ∧ VoleVitHPrefixCached cfg r.2 x prf iDelta ∧
      r.1 = voleVitHH11Query (oraclesOfState cfg r.2) x prf iDelta)} ≤
      chanStepErr cfg N .sim := by
  let L := cfg.p.totalLeavesL
  unfold warmTranscriptPrefix
  rw [chanStepErr]
  have hleN {a d : CapVec} (h1 : a ≤ stateCaps cfg st + d) (h2 : d ≤ prefixCapDelta cfg) : a ≤ N :=
    h1.trans ((add_le_add le_rfl h2).trans hcap)
  refine bind_good_step cfg _ _ (stepH08_bad_le cfg st hg _ (cap_le_of_add hcap))
    fun mu st1 hs1 hg1 => ?_
  obtain ⟨hc1, he1, hl1⟩ := stepH08_supp cfg hg.nodup08 hs1
  refine bind_good_step cfg _ _ (stepH04_bad_le cfg st1 hg1 _ (hleN hc1 fun i => by
      cases i <;> simp [singleCap, prefixCapDelta])) fun iv st2 hs2 hg2 => ?_
  obtain ⟨hc2, he2, hl2⟩ := stepH04_supp cfg hg1.nodup04 hs2
  have hc2' := (hc2.trans (add_le_add hc1 le_rfl)).trans_eq (add_assoc ..)
  have hcap2 : stateCaps cfg st2 + singleCap .icm (4 * L) ≤ N :=
    hleN ((add_le_add hc2' le_rfl).trans_eq (add_assoc ..)) fun i => by
      cases i <;> simp [singleCap, prefixCapDelta, L]
  refine (PMF.toOuterMeasure_bind_le_add _ _ _ _ _ ?_).trans
    (add_le_add (warmBavcIcm_bad_le cfg st2 hg2 iv iDelta prf.openSeeds hcap2 hN) le_rfl)
  rintro ⟨_, st3⟩ _ hgood3
  obtain ⟨hg3, hc3, he3, hint3, hlf3⟩ := not_not.mp hgood3
  have hc3' := (hc3.trans (add_le_add hc2' le_rfl)).trans_eq (add_assoc ..)
  refine bind_good_step cfg _ _ (stepH01_bad_le cfg st3 hg3 _ (hleN hc3' fun i => by
      cases i <;> simp [singleCap, prefixCapDelta])) fun chk st4 hs4 hg4 => ?_
  obtain ⟨hc4, he4, hl4⟩ := stepH01_supp cfg hg3.nodup01 hs4
  have hc4' := (hc4.trans (add_le_add hc3' le_rfl)).trans_eq (add_assoc ..)
  refine bind_good_step cfg _ _ (stepH09_bad_le cfg st4 hg4 _ (hleN hc4' fun i => by
      cases i <;> simp [singleCap, prefixCapDelta])) fun chal1 st5 hs5 hg5 => ?_
  obtain ⟨hc5, he5, hl5⟩ := stepH09_supp cfg hg4.nodup09 hs5
  have hc5' := (hc5.trans (add_le_add hc4' le_rfl)).trans_eq (add_assoc ..)
  rw [PMF.toOuterMeasure_map_apply]
  refine (measure_le_of_support _ ?_).trans (stepH10_bad_le cfg st5 hg5 _
    (hleN hc5' fun i => by cases i <;> simp [singleCap, prefixCapDelta]))
  rintro ⟨chal2, st6⟩ hs6 hnot hg6
  obtain ⟨hc6, he6, hl6⟩ := stepH10_supp cfg hg5.nodup10 hs6
  have hc6_tot : stateCaps cfg st6 ≤ stateCaps cfg st + prefixCapDelta cfg :=
    (hc6.trans (add_le_add hc5' le_rfl)).trans fun i => by
      cases i <;> simp [singleCap, prefixCapDelta]
  have he35 := stateExtends_trans cfg he4 he5
  have he36 := stateExtends_trans cfg he35 he6
  have he26 := stateExtends_trans cfg he3 he36
  have h08_6 := (stateExtends_trans cfg he2 he26).h08Sub _ _ hl1
  have h04_6 := he26.h04Sub _ _ hl2
  have hO08_6 := oraclesOfState_h08_eq cfg h08_6
  have hO04_6 := oraclesOfState_h04_eq cfg h04_6
  have hOf : (oraclesOfState cfg st6).encodeStmt = cfg.encodeStmt ∧
      (oraclesOfState cfg st6).zeroSeed = cfg.zeroSeed ∧
      (oraclesOfState cfg st6).kosTag = cfg.kosTag ∧
      (oraclesOfState cfg st6).qsCheck = cfg.qsCheck := ⟨rfl, rfl, rfl, rfl⟩
  have hrec36 :=
    reconstructOneTreeSeed_eq_of_extends_lt cfg he36 iv iDelta prf.openSeeds (L - 1) hint3
  have hseeds36 := bavcLeafSeeds_eq_of_extends cfg he36 iv iDelta prf.openSeeds hint3
  have hseeds56 := (bavcLeafSeeds_eq_of_extends cfg he35 iv iDelta prf.openSeeds hint3).trans
    hseeds36.symm
  have hdigs36 := bavcLeafDigests_eq_of_extends cfg he36 iv iDelta prf.openHidden prf.openSeeds
    hseeds36 hlf3
  obtain ⟨v01, hv01, hchk_eq⟩ := Option.map_eq_some_iff.mp hl4
  have h01_6 := (stateExtends_trans cfg he5 he6).h01Sub _ _ hv01
  have hq09_6 : voleVitHH09Query (oraclesOfState cfg st6) x prf iDelta =
      ⟨mu, chk, prf.corrections, prf.cmult, prf.ivPre⟩ := by
    simp [voleVitHH09Query, hOf.1, hOf.2.1, hO08_6, hO04_6, hdigs36,
      oraclesOfState_h01_eq cfg h01_6, hchk_eq]
  obtain ⟨v09, hv09, hc1_eq⟩ := Option.map_eq_some_iff.mp hl5
  have h09_6 := he6.h09Sub _ _ hv09
  have hq10_6 : voleVitHH10Query (oraclesOfState cfg st6) x prf iDelta =
      ⟨chal1, prf.voleCheck, cfg.kosTag chal1 iv prf.delta
        (bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg st5).expandNode iv)
          iDelta prf.openSeeds) prf.corrections prf.cmult prf.voleCheck, prf.witCorr⟩ := by
    simp [voleVitHH10Query, hOf.1, hOf.2.1, hOf.2.2.1, hO08_6, hO04_6, hq09_6,
      oraclesOfState_h09_eq cfg h09_6, hc1_eq, hseeds56]
  obtain ⟨v10, hv10, hc2_eq⟩ := Option.map_eq_some_iff.mp hl6
  have hO10_6 := (oraclesOfState_h10_eq cfg hv10).trans hc2_eq
  rw [hseeds56] at hO10_6
  refine hnot ⟨hg6, hc6_tot, stateExtends_trans cfg he1 (stateExtends_trans cfg he2 he26),
      ⟨by simp [h08_6], by simp [hO08_6, h04_6],
      fun u hult hunm => by
        simp only [hO08_6, hO04_6, hrec36 u (Or.inr rfl) hunm]
        exact (icmTwoBlock_eq_of_extends cfg he36 (hint3 u hult hunm)).1,
      fun i j hji => by
        simp only [hO08_6, hO04_6, congrFun (congrFun hseeds36 i) j]
        exact (icmTwoBlock_eq_of_extends cfg he36 (hlf3 i j hji)).1,
      by simp [hO08_6, hO04_6, hdigs36, h01_6], by simp [hq09_6, h09_6],
      by simp [hq10_6, hv10]⟩, ?_⟩
  simp only [voleVitHH11Query, hOf.1, hOf.2.1, hOf.2.2.2, hO08_6, hO04_6, hq10_6, hseeds56, hO10_6]

private theorem warmVerifyProof_bad_le (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (x : Stmt) (prf : cfg.Proof) {N : CapVec}
    (hcap : stateCaps cfg st + chanCapDelta cfg .sim ≤ N) (hN : N .icm < Fintype.card Block) :
    (warmVerifyProof cfg x prf st).toOuterMeasure {r | ¬ (StrongSEGoodState cfg r.2 ∧
      stateCaps cfg r.2 ≤ stateCaps cfg st + chanCapDelta cfg .sim ∧
      StateExtends cfg st r.2 ∧ ∀ iDelta, decodeAllChallenge cfg.p.chal prf.delta = some iDelta →
        VoleVitHCached cfg r.2 x prf iDelta)} ≤
      chanStepErr cfg N .sim + chanStepErr cfg N .h11 := by
  unfold warmVerifyProof
  cases hdec : decodeAllChallenge cfg.p.chal prf.delta with
  | none =>
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (show _ ∉ _ from not_not.mpr
      ⟨hg, fun i => Nat.le_add_right _ _, stateExtends_refl cfg st, fun _ h => by cases h⟩)]
    exact zero_le
  | some iDelta =>
    refine (PMF.toOuterMeasure_bind_le_add _ _ _ _ (chanStepErr cfg N .h11) ?_).trans
      (add_le_add (warmTranscriptPrefix_bad_and_cached cfg st hg x prf iDelta
        ((add_le_add le_rfl fun i => by cases i <;> simp [prefixCapDelta, chanCapDelta]).trans hcap)
        hN) le_rfl)
    rintro ⟨q11, st6⟩ _ hgood6
    obtain ⟨hg6, hc6, he6, hpref6, hq11_eq⟩ := not_not.mp hgood6
    rw [PMF.toOuterMeasure_map_apply]
    refine (measure_le_of_support _ ?_).trans (stepH11_bad_le cfg st6 hg6 q11)
    rintro ⟨d, st7⟩ hs7 hnot hg7
    obtain ⟨hc7, he7, hl7⟩ := stepH11_supp cfg hg6.nodup11 hs7
    obtain ⟨hpref7, hq11_7⟩ := prefixCached_mono cfg he7 hpref6
    exact hnot ⟨hg7, hc7.trans ((add_le_add hc6 le_rfl).trans fun i => by
        cases i <;> simp [prefixCapDelta, singleCap, chanCapDelta]),
      stateExtends_trans cfg he6 he7, fun iD hiD => (Option.some.inj hiD) ▸
        ⟨hpref7, by rwa [hq11_7, ← hq11_eq]⟩⟩

private theorem warmVerifyOutputs_bad_le (outputs : List (Stmt × cfg.Proof))
    (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st) {N : CapVec}
    (hcap : stateCaps cfg st + outputs.length • chanCapDelta cfg .sim ≤ N)
    (hN : N .icm < Fintype.card Block) :
    (warmVerifyOutputs cfg outputs st).toOuterMeasure {r | ¬ (StrongSEGoodState cfg r.2 ∧
      ∀ p ∈ outputs, ∀ iDelta, decodeAllChallenge cfg.p.chal p.2.delta = some iDelta →
        VoleVitHCached cfg r.2 p.1 p.2 iDelta)} ≤
      (outputs.length : ℝ≥0∞) * (chanStepErr cfg N .sim + chanStepErr cfg N .h11) := by
  let inv : ℕ → StrongSEState cfg → Prop := fun k s =>
    StrongSEGoodState cfg s ∧ stateCaps cfg s ≤ stateCaps cfg st + k • chanCapDelta cfg .sim ∧
    ∀ idx (hi : idx < k) (hl : idx < outputs.length),
      ∀ iDelta, decodeAllChallenge cfg.p.chal (outputs[idx]'hl).2.delta = some iDelta →
        VoleVitHCached cfg s (outputs[idx]'hl).1 (outputs[idx]'hl).2 iDelta
  have hfold := foldlM_bad_and_cap outputs (fun p => warmVerifyProof cfg p.1 p.2) inv
    (chanStepErr cfg N .sim + chanStepErr cfg N .h11)
    (fun k hk s ⟨hgs, hcs, hcache⟩ => by
      have hcap1 : stateCaps cfg s + chanCapDelta cfg .sim ≤ N :=
        (add_le_add hcs le_rfl).trans (le_trans (fun i => by
          dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith) hcap)
      refine (MeasureTheory.measure_mono ?_).trans (warmVerifyProof_bad_le cfg s hgs _ _ hcap1 hN)
      rintro ⟨_, s'⟩ hnot ⟨hgs', hcs', hes', hnew⟩
      refine hnot ⟨hgs', hcs'.trans ((add_le_add hcs le_rfl).trans fun i => by
          dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith),
        fun idx hi hl iD hdec => ?_⟩
      by_cases hlt : idx < k
      · obtain ⟨hp, hh11⟩ := hcache idx hlt hl iD hdec
        obtain ⟨hp', hq11⟩ := prefixCached_mono cfg hes' hp
        obtain ⟨v11, hv11⟩ := Option.isSome_iff_exists.mp hh11
        exact ⟨hp', by simp [hq11, hes'.h11Sub _ _ hv11]⟩
      · obtain rfl : idx = k := by omega
        exact hnew iD hdec) 0 (Nat.zero_le _) st
    ⟨hg, fun i => by simp, fun _ hi => by omega⟩
  refine (MeasureTheory.measure_mono ?_).trans (by simpa [warmVerifyOutputs] using hfold)
  rintro ⟨_, st'⟩ hnot ⟨hg', _, hcache⟩
  refine hnot ⟨hg', fun p hp iD hdec => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
  exact hcache idx hidx hidx iD hdec

section AdaptiveInduction

variable [Fintype CMult] [Nonempty CMult] [Fintype IVPre] [Nonempty IVPre]

private theorem stepSim_bad_le (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (x : Stmt) {N : CapVec} (hcap : stateCaps cfg st + chanCapDelta cfg .sim ≤ N)
    (hN : N .icm < Fintype.card Block) :
    (stepSim cfg x st).toOuterMeasure {r | ¬ (StrongSEGoodState cfg r.2 ∧
      stateCaps cfg r.2 ≤ stateCaps cfg st + chanCapDelta cfg .sim)} ≤
      chanStepErr cfg N .sim := by
  unfold stepSim
  refine PMF.toOuterMeasure_bind_le _ _ _ fun openHidden => PMF.toOuterMeasure_bind_le _ _ _
    fun accDelta => PMF.toOuterMeasure_bind_le _ _ _ fun ivPre => PMF.toOuterMeasure_bind_le _ _ _
    fun rawSeeds => PMF.toOuterMeasure_bind_le _ _ _ fun corrs => PMF.toOuterMeasure_bind_le _ _ _
    fun cmult => PMF.toOuterMeasure_bind_le _ _ _ fun voleCheck => PMF.toOuterMeasure_bind_le _ _ _
    fun witCorr => PMF.toOuterMeasure_bind_le _ _ _ fun qsProof => PMF.toOuterMeasure_bind_le _ _ _
    fun ctr => ?_
  let iDelta := Classical.choose accDelta.property
  obtain ⟨hdec, htopen⟩ : decodeAllChallenge cfg.p.chal accDelta.val = some iDelta ∧
      tOpenAccepted cfg.p iDelta = true := Classical.choose_spec accDelta.property
  let openSeeds : Fin cfg.p.tOpen → Block := fun k =>
    if k.val < (copathNodesList cfg.p iDelta).length then rawSeeds k else cfg.zeroSeed
  let prf : cfg.Proof :=
    ⟨corrs, cmult, voleCheck, witCorr, qsProof, openHidden, openSeeds, accDelta.val, ivPre, ctr⟩
  have hcap_pre : stateCaps cfg st + prefixCapDelta cfg ≤ N :=
    (add_le_add le_rfl (fun i => by cases i <;> simp [prefixCapDelta, chanCapDelta])).trans hcap
  refine (PMF.toOuterMeasure_bind_le_add _ _ _ _ 0 ?_).trans
    (by simpa only [add_zero] using
      warmTranscriptPrefix_bad_and_cached cfg st hg x prf iDelta hcap_pre hN)
  rintro ⟨q11, st6⟩ _ hgood6
  obtain ⟨hg6, hc6, _, hpref6, hq11_eq⟩ := not_not.mp hgood6
  dsimp only
  cases hl11 : st6.h11.lookup q11 with
  | some _ =>
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (show _ ∉ _ from not_not.mpr ⟨hg6, hc6.trans
      (add_le_add le_rfl fun i => by cases i <;> simp [prefixCapDelta, chanCapDelta])⟩)]
  | none =>
    rw [PMF.toOuterMeasure_pure_apply]
    split_ifs with hnot
    · exfalso
      let st7 : StrongSEState cfg := { st6 with
        h11 := (q11, accDelta.val, true, true) :: st6.h11
        simRecs := (x, prf) :: st6.simRecs }
      have hext67 : StateExtends cfg st6 st7 :=
        { stateExtends_refl cfg st6 with h11Sub := lookup_sub_cons hg6.nodup11 hl11 }
      obtain ⟨hpref7, hq11_7⟩ := prefixCached_mono cfg hext67 hpref6
      have hq11_7' : voleVitHH11Query (oraclesOfState cfg st7) x prf iDelta = q11 :=
        hq11_7.trans hq11_eq.symm
      have hdet7 : voleVitHVerifyDet (oraclesOfState cfg st7) x prf = true := by
        unfold voleVitHVerifyDet
        rw [show prf.delta = accDelta.val from rfl, hdec]
        dsimp only
        rw [hq11_7']
        simp only [bavcOpenPaddingOk, htopen, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun k hk => ite_eq_right (by omega), by simp [oraclesOfState, st7]⟩
      have hlk7 : st7.h11.lookup (voleVitHH11Query (oraclesOfState cfg st7) x prf iDelta) =
          some (accDelta.val, true, true) := by
        rw [hq11_7']
        simp [st7]
      exact hnot ⟨{ hg6 with
        nodup11 := nodup_cons_of_lookup_none hg6.nodup11 hl11
        simRecsOk := fun r hr => by
          rcases List.mem_cons.mp hr with rfl | htl
          · exact ⟨⟨hdet7, iDelta, hdec, hpref7, congrArg Option.isSome hlk7⟩, iDelta, hdec, hlk7⟩
          · obtain ⟨hv, iD, hd, hlk⟩ := hg6.simRecsOk r htl
            obtain ⟨hv', hq⟩ := transcriptVerify_mono cfg hext67 hv
            exact ⟨hv', iD, hd, (hq iD hd) ▸ hext67.h11Sub _ _ hlk⟩
        progComesFromSim := fun {q11' d11 isProg hasC2} he11 hp => by
          rcases List.mem_cons.mp he11 with h1 | htl
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h1
            exact ⟨(x, prf), List.mem_cons_self .., iDelta, hdec, hq11_7'⟩
          · obtain ⟨r, hr, iD, hd, hq⟩ := hg6.progComesFromSim htl hp
            exact ⟨r, List.mem_cons_of_mem _ hr, iD, hd,
              ((transcriptVerify_mono cfg hext67 (hg6.simRecsOk r hr).1).2 iD hd).trans hq⟩
        h11UnprogOk := fun {q11' d11 isProg hasC2} he11 hup =>
          (List.mem_cons.mp he11).elim
            (fun hh => by cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hh).2).2).1.symm.trans hup)
            (hg6.h11UnprogOk · hup) },
        fun i => by
          have hi := hc6 i
          cases i <;> simp only [stateCaps, Pi.add_apply, prefixCapDelta, chanCapDelta,
            List.length_cons] at hi ⊢ <;> omega⟩
    · exact le_rfl

private theorem stepSingle_bad_and_cap (q : StrongSEQuery cfg) (st : StrongSEState cfg)
    (hg : StrongSEGoodState cfg st) {N : CapVec}
    (hcap : stateCaps cfg st + chanCapDelta cfg (strongSEQueryChan q) ≤ N)
    (hN : N .icm < Fintype.card Block) :
    (strongSEHandler cfg q st).toOuterMeasure {r | ¬ (StrongSEGoodState cfg r.2 ∧
      stateCaps cfg r.2 ≤ stateCaps cfg st + chanCapDelta cfg (strongSEQueryChan q))} ≤
      chanStepErr cfg N (strongSEQueryChan q) :=
  let hcap0 : stateCaps cfg st ≤ N := cap_le_of_add hcap
  let w {α : Type} {μ : PMF (α × StrongSEState cfg)} {d : CapVec} {e : ℝ≥0∞}
      (hs : ∀ r ∈ μ.support, stateCaps cfg r.2 ≤ stateCaps cfg st + d)
      (hb : μ.toOuterMeasure {r | ¬ StrongSEGoodState cfg r.2} ≤ e) :
      μ.toOuterMeasure {r | ¬ (StrongSEGoodState cfg r.2 ∧
        stateCaps cfg r.2 ≤ stateCaps cfg st + d)} ≤ e :=
    (measure_le_of_support μ (F := {r | ¬ StrongSEGoodState cfg r.2})
      fun r h (hnot : ¬ _) hg' => hnot ⟨hg', hs r h⟩).trans hb
  match q with
  | .sim x => stepSim_bad_le cfg st hg x hcap hN
  | .icm q => w (fun _ h => (stepIcm_support cfg st q h).1) (stepIcm_bad_le cfg st hg q hcap0 hN)
  | .h08 m => w (fun _ h => (stepH08_supp cfg hg.nodup08 h).1) (stepH08_bad_le cfg st hg m hcap0)
  | .h04 p => w (fun _ h => (stepH04_supp cfg hg.nodup04 h).1) (stepH04_bad_le cfg st hg p hcap0)
  | .h01 d => w (fun _ h => (stepH01_supp cfg hg.nodup01 h).1) (stepH01_bad_le cfg st hg d hcap0)
  | .h09 q => w (fun _ h => (stepH09_supp cfg hg.nodup09 h).1) (stepH09_bad_le cfg st hg q hcap0)
  | .h10 q => w (fun _ h => (stepH10_supp cfg hg.nodup10 h).1) (stepH10_bad_le cfg st hg q hcap0)
  | .h11 q => w (fun _ h => (stepH11_supp cfg hg.nodup11 h).1) (stepH11_bad_le cfg st hg q)

private theorem toOuterMeasure_runWith_not_good_le {α : Type} {N : CapVec}
    (hN : N .icm < Fintype.card Block) (comp : ProbOracleComp (StrongSESpec cfg) α) :
    ∀ (rem : StrongSEChan → ℕ) (st : StrongSEState cfg), StrongSEGoodState cfg st →
      stateCaps cfg st + remCapUsage cfg rem ≤ N →
      (∀ ch, IsCostBounded (Sum.elim (fun _ => 0) (strongSEChanCost ch)) comp (rem ch)) →
      (ProbOracleComp.runWith (strongSEHandler cfg) comp st).toOuterMeasure
        {r | ¬ (StrongSEGoodState cfg r.2 ∧
          stateCaps cfg r.2 ≤ stateCaps cfg st + remCapUsage cfg rem)} ≤
        remErrSum cfg N rem := by
  induction comp with
  | pure a =>
    intro rem st hg _ _
    rw [show PFunctor.FreeM.pure a = (pure a : ProbOracleComp (StrongSESpec cfg) α) from rfl,
      ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply]
    simp [hg, show stateCaps cfg st ≤ stateCaps cfg st + remCapUsage cfg rem from
      fun i => Nat.le_add_right _ _]
  | liftBind op cont ih =>
    rcases op with n | q
    · intro rem st hg hcap hcost
      have hs : PFunctor.FreeM.liftBind (Sum.inl n) cont =
          (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont : ProbOracleComp _ α) := by
        rw [ProbOracleComp.sample_unifFin]
        rfl
      rw [hs, ProbOracleComp.runWith_sample_bind]
      exact PMF.toOuterMeasure_bind_le _ _ _ fun i => ih i rem st hg hcap fun ch => by
        simpa using (IsCostBounded.liftBind_iff.mp (hcost ch)).2 i
    · intro rem st hg hcap hcost
      let ch₀ := strongSEQueryChan q
      have h1 : 1 ≤ rem ch₀ := by
        simpa [strongSEChanCost, ch₀] using (IsCostBounded.liftBind_iff.mp (hcost ch₀)).1
      let rem' : StrongSEChan → ℕ := fun ch => if ch = ch₀ then rem ch - 1 else rem ch
      have hcont_cost (a : StrongSESpec cfg q) (ch : StrongSEChan) :
          IsCostBounded (Sum.elim (fun _ => 0) (strongSEChanCost ch)) (cont a) (rem' ch) := by
        have hlb := (IsCostBounded.liftBind_iff.mp (hcost ch)).2 a
        by_cases heq : ch = ch₀
        · subst heq
          simpa [rem', strongSEChanCost, ch₀] using hlb
        · simpa [rem', heq, strongSEChanCost, show strongSEQueryChan q ≠ ch from Ne.symm heq] using
            hlb
      obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_add_of_le' h1
      have hcap_split : chanCapDelta cfg ch₀ + remCapUsage cfg rem' = remCapUsage cfg rem := by
        funext i
        cases i <;> cases hch : ch₀
        all_goals
          rw [hch] at hm₀
          simp only [Pi.add_apply, chanCapDelta, singleCap, remCapUsage, capIdxToChan, rem', hch,
            ↓reduceIte, reduceCtorEq, hm₀, Nat.add_sub_cancel]
          ring
      have hcap_step : stateCaps cfg st + chanCapDelta cfg ch₀ ≤ N :=
        (add_le_add le_rfl (hcap_split ▸ fun i => Nat.le_add_right _ _)).trans hcap
      have herr_eq : chanStepErr cfg N ch₀ + remErrSum cfg N rem' = remErrSum cfg N rem := by
        have hsucc : ((rem ch₀ - 1 : ℕ) : ℝ≥0∞) + 1 = (rem ch₀ : ℝ≥0∞) := by
          exact_mod_cast Nat.sub_add_cancel h1
        cases hch : ch₀ <;>
          simp only [remErrSum, rem', hch, ↓reduceIte, reduceCtorEq] at hsucc ⊢
        all_goals
          rw [← hsucc]
          ring
      rw [show PFunctor.FreeM.liftBind (Sum.inr q) cont =
          (ProbOracleComp.query q >>= cont : ProbOracleComp (StrongSESpec cfg) α) from rfl,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      refine (PMF.toOuterMeasure_bind_le_add _ _ {r | ¬ (StrongSEGoodState cfg r.2 ∧
          stateCaps cfg r.2 ≤ stateCaps cfg st + chanCapDelta cfg ch₀)} _ (remErrSum cfg N rem')
          ?_).trans ?_
      · rintro ⟨a, st'⟩ _ hgood'
        obtain ⟨hg', hc'⟩ := not_not.mp hgood'
        have hle_sum : stateCaps cfg st' + remCapUsage cfg rem' ≤
            stateCaps cfg st + remCapUsage cfg rem :=
          (add_le_add hc' le_rfl).trans (by rw [add_assoc, hcap_split])
        exact (MeasureTheory.measure_mono (by
          exact fun _ hnot ⟨hg'', hc''⟩ => hnot ⟨hg'', hc''.trans hle_sum⟩)).trans
          (ih a rem' st' hg' (hle_sum.trans hcap) (hcont_cost a))
      · exact (add_le_add (stepSingle_bad_and_cap cfg q st hg hcap_step hN) le_rfl).trans_eq herr_eq

end AdaptiveInduction
end WithNonemptyBlock
end ChannelBounds
end WithNonempty
end DecidableSteps

/-! ### 4. Headline Strong and Weak Simulation Extractability Theorems -/

section HeadlineTheorems

variable {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
  [Field F] [CharP F 2] [Module (ZMod 2) F] [Fintype F] [Fintype K64] [Nonempty K64]
  [Fintype Block] [Nonempty Block] [Fintype MuDig] [Nonempty MuDig] [Fintype CheckDig]
  [Nonempty CheckDig] [Fintype CMult] [Nonempty CMult] [Fintype IVPre] [Nonempty IVPre]
  [DecidableEq F] [DecidableEq K64] [DecidableEq Block] [DecidableEq EncStmt]
  [DecidableEq MuDig] [DecidableEq CheckDig] [DecidableEq CMult] [DecidableEq IVPre]

/-- **Concrete Adaptive Strong Simulation Extractability for `vole-mole-rs` `VoleVitH`**
(closing part of #24661): any adaptive adversary `adv` budgeted by `B` across all 8 channels wins
`StrongSimExtWin` against `voleVitHVerifyDet` and straight-line trace extractor
`extractWitnessStrongSE` with probability at most `epsStrongSE cfg B`. -/
theorem voleVitH_strongSimExt_bound
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)
    (B : StrongSEBudget)
    (adv : ProbOracleComp (StrongSESpec cfg) {l : List (Stmt × cfg.Proof) // l.length ≤ B.qOut})
    (hcost : ∀ ch : StrongSEChan,
      IsCostBounded (Sum.elim (fun _ => 0) (strongSEChanCost ch)) adv (B.chanBudget ch))
    (hIcm : B.qIcm + 4 * cfg.p.totalLeavesL * (B.qSim + B.qOut) < Fintype.card Block) :
    ((strongSEExperiment cfg B.qOut adv).toOuterMeasure
        {r | StrongSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg r.2))
          (extractWitnessStrongSE cfg r.2) r.2.simRecs r.1}).toReal ≤
      epsStrongSE cfg B := by
  let N := budgetCap cfg B
  let total := remErrSum cfg N B.chanBudget +
    (B.qOut : ℝ≥0∞) * (chanStepErr cfg N .sim + chanStepErr cfg N .h11)
  have hcap0 : stateCaps cfg (StrongSEState.empty cfg) + remCapUsage cfg B.chanBudget ≤ N := by
    intro i
    cases i <;> simp only [Pi.add_apply, stateCaps, StrongSEState.empty, List.length_nil, zero_add,
      remCapUsage, capIdxToChan, N, budgetCap, StrongSEBudget.chanBudget] <;> nlinarith
  have hrun := toOuterMeasure_runWith_not_good_le cfg hIcm adv B.chanBudget
    (StrongSEState.empty cfg) (strongSEGoodState_empty cfg) hcap0 hcost
  have hle_enn : (strongSEExperiment cfg B.qOut adv).toOuterMeasure
      {r | StrongSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg r.2))
        (extractWitnessStrongSE cfg r.2) r.2.simRecs r.1} ≤ total := by
    unfold strongSEExperiment
    refine (PMF.toOuterMeasure_bind_le_add _ _ _ _
        ((B.qOut : ℝ≥0∞) * (chanStepErr cfg N .sim + chanStepErr cfg N .h11)) ?_).trans
      (add_le_add hrun le_rfl)
    rintro ⟨outs, st⟩ _ hgood
    obtain ⟨hg, hc⟩ := not_not.mp hgood
    have hcap_out : stateCaps cfg st + outs.val.length • chanCapDelta cfg .sim ≤ N :=
      (add_le_add hc le_rfl).trans fun i => by
        cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stateCaps,
          StrongSEState.empty, List.length_nil, zero_add, remCapUsage, capIdxToChan, chanCapDelta,
          N, budgetCap, StrongSEBudget.chanBudget] <;> nlinarith [outs.property]
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono ?_).trans
      ((warmVerifyOutputs_bad_le cfg outs.val st hg hcap_out hIcm).trans ?_)
    · rintro ⟨_, st'⟩ hwin ⟨hg', hcached⟩
      obtain ⟨⟨x, prf⟩, hmem, hdet, hfresh, hfail⟩ := hwin
      cases hdec : decodeAllChallenge cfg.p.chal prf.delta with
      | none => simp [voleVitHVerifyDet, hdec] at hdet
      | some iDelta =>
        exact hfail (strongSE_sound_of_goodState cfg hg'
          ⟨hdet, iDelta, hdec, hcached _ hmem iDelta hdec⟩ hfresh)
    · gcongr
      exact_mod_cast outs.property
  obtain ⟨hfin, heq⟩ := totalENNReal_toReal_eq cfg B hIcm
  exact (ENNReal.toReal_mono hfin hle_enn).trans_eq heq

/-- **Weak Simulation Extractability Corollary** via `weakSimExtWin_imp_strongSimExtWin`. -/
theorem voleVitH_weakSimExt_bound
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)
    (B : StrongSEBudget)
    (adv : ProbOracleComp (StrongSESpec cfg) {l : List (Stmt × cfg.Proof) // l.length ≤ B.qOut})
    (hcost : ∀ ch : StrongSEChan,
      IsCostBounded (Sum.elim (fun _ => 0) (strongSEChanCost ch)) adv (B.chanBudget ch))
    (hIcm : B.qIcm + 4 * cfg.p.totalLeavesL * (B.qSim + B.qOut) < Fintype.card Block) :
    ((strongSEExperiment cfg B.qOut adv).toOuterMeasure
        {r | WeakSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg r.2))
          (extractWitnessStrongSE cfg r.2) (r.2.simRecs.map Prod.fst) r.1}).toReal ≤
      epsStrongSE cfg B :=
  (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun _ hw => weakSimExtWin_imp_strongSimExtWin hw)).trans
      (voleVitH_strongSimExt_bound cfg B adv hcost hIcm)

/-- **Concrete `FAEST-EM-128f` Strong SE Specialization** (`λ=128, τ=17, w_grind=8, T_open=105`). -/
theorem voleVitH_strongSimExt_em128f_bound
    {n M D : ℕ} (hD : 1 ≤ D) (emb64 : K64 ↪ F) (zeroSeed : Block)
    (ctrBlock : Block → Bool → ℕ → Block)
    (ctrBlock_inj_iv : ∀ b t, Function.Injective (fun iv => ctrBlock iv b t))
    (encodeStmt : Stmt → EncStmt) (encodeStmt_inj : Function.Injective encodeStmt)
    (W : (∀ i : Fin em128fBavcParams.tau,
      Fin (em128fBavcParams.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] F)
    (hWinj : Function.Injective W) (expandWit : Block → BitString n)
    (reconstructQMask : Block → BAVCLeafTable em128fBavcParams Block → CMult →
      (∀ i : Fin em128fBavcParams.tau, Fin (2 ^ em128fBavcParams.treeDepth i.val)) →
        Fin (D - 1) → F)
    (reconstructQMask_congr : ∀ iv s₁ s₂ cm iDelta, (∀ i j, j ≠ iDelta i → s₁ i j = s₂ i j) →
      reconstructQMask iv s₁ cm iDelta = reconstructQMask iv s₂ cm iDelta)
    (reconstructQTag : Block → BAVCLeafTable em128fBavcParams Block → CMult →
      (∀ i : Fin em128fBavcParams.tau, Fin (2 ^ em128fBavcParams.treeDepth i.val)) → Fin 4 → F)
    (reconstructQTag_congr : ∀ iv s₁ s₂ cm iDelta, (∀ i j, j ≠ iDelta i → s₁ i j = s₂ i j) →
      reconstructQTag iv s₁ cm iDelta = reconstructQTag iv s₂ cm iDelta)
    (C : Stmt → Fin M → MvPolynomial (Fin n) F) (hdeg : ∀ x r, (C x r).totalDegree ≤ D)
    (hbit : ∀ x, HasBitnessConstraints (C x)) (B : StrongSEBudget) :
    let cfg := em128fStrongSEConfig (CheckDig := CheckDig) (MuDig := MuDig) (IVPre := IVPre)
      hD emb64 zeroSeed ctrBlock ctrBlock_inj_iv encodeStmt encodeStmt_inj W hWinj expandWit
      reconstructQMask reconstructQMask_congr reconstructQTag reconstructQTag_congr C hdeg hbit
    ∀ (adv : ProbOracleComp (StrongSESpec cfg) {l : List (Stmt × cfg.Proof) // l.length ≤ B.qOut}),
      (∀ ch : StrongSEChan,
        IsCostBounded (Sum.elim (fun _ => 0) (strongSEChanCost ch)) adv (B.chanBudget ch)) →
      B.qIcm + 4 * em128fBavcParams.totalLeavesL * (B.qSim + B.qOut) < Fintype.card Block →
      ((strongSEExperiment cfg B.qOut adv).toOuterMeasure
          {r | StrongSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg r.2))
            (extractWitnessStrongSE cfg r.2) r.2.simRecs r.1}).toReal ≤ epsStrongSE cfg B :=
  fun adv hcost hIcm => voleVitH_strongSimExt_bound _ B adv hcost hIcm

end HeadlineTheorems

end Cslib.Crypto.AnonymousToken.VoleVitH
