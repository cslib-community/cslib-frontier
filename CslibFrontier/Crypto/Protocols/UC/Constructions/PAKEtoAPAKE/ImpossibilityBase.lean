/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared Blind-Password and Global Offline-Check Machinery for `PAKE-to-aPAKE` Impossibilities

This module factors the common combinatorics, watched-password identical-until-bad simulation,
stateless `C = {0}` `fapake` reduction, and parametric global-setup offline-check bounds shared
across the three `PAKE-to-aPAKE` impossibility theorems:

* `PAKEtoAPAKE.ImpossibilityGRO` (non-programmable bitstring `UC.gRO`),
* `PAKEtoAPAKE.ImpossibilityGORO` (observable non-programmable `ObservableRO.obsResource`), and
* `PAKEtoAPAKE.StolenVerifier` (local stolen-verifier client-to-server impersonation).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.blindFapakeC0Step`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeC0State`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realFapakeC0Reply`: stateless `C = {0}` `fapake`
  transition and extracted offline password-guess tracker.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.globalOfflineCheckEnv`: parametric `4`-call global
  environment separating salted-hash `PAKE-to-aPAKE` from `fapakeUniform` under any global random
  oracle setup `G`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_bind_eq_one_of_mem`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_le_blind_with_watched`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_invariant`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.runWith_watched_length_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.bind_uniformList_blind_le`: watched-password
  identical-until-bad and union-bound lemmas.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.one_le_advantage_add_of_pure_true`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.one_le_advantage_add_div_pow`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_negligible_of_eventually_one_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.not_gRealizes_of_offlineCheck_ge`: advantage lower-bound
  and asymptotic non-realization helpers.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.globalOfflineCheckEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_pakeToApakeGlobal_offlineCheck`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_globalExec_fapake_global_offlineCheck_le`:
  parametric real-world acceptance (`= 1`) and ideal-world upper bound (`≤ pS(κ)/2^κ + outBound`)
  instantiated by both `ImpossibilityGRO` and `ImpossibilityGORO`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability ForMathlib.List
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open scoped NNReal ENNReal

/-! ### 1. Shared blind-password counting and identical-until-bad helpers -/

/-- A single `ProbOracleComp.query` has query cost `1`. -/
theorem isQueryBounded_probQuery {ι : Type} {Spec : ι → Type} (q : ι) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := Spec) q) 1 :=
  OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)

private theorem uniformList_eq_sum_le (n : ℕ) (w : List Bool) :
    (∑' pw : List Bool, BitString.uniformList n pw * if pw = w then (1 : ℝ≥0∞) else 0) ≤
      (1 : ℝ≥0∞) / 2 ^ n := by
  rw [tsum_eq_single w]
  · simp only [↓reduceIte, mul_one]
    exact BitString.uniformList_apply_le n w
  · intro pw hpw
    simp only [hpw, ↓reduceIte, mul_zero]

/-- Union bound: a uniform `n`-bit word belongs to a finite list `ws` with probability at most
`ws.length * (1 / 2 ^ n)`. -/
theorem uniformList_mem_sum_le (n : ℕ) (ws : List (List Bool)) :
    (∑' pw : List Bool, BitString.uniformList n pw * if pw ∈ ws then (1 : ℝ≥0∞) else 0) ≤
      (ws.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    have hpt : ∀ pw : List Bool,
        BitString.uniformList n pw * (if pw ∈ w :: rest then (1 : ℝ≥0∞) else 0) ≤
          BitString.uniformList n pw * (if pw = w then 1 else 0) +
            BitString.uniformList n pw * (if pw ∈ rest then (1 : ℝ≥0∞) else 0) := by
      intro pw
      by_cases h1 : pw = w
      · subst h1
        simp
      · simp [h1]
    calc
      (∑' pw : List Bool, BitString.uniformList n pw * if pw ∈ w :: rest then (1 : ℝ≥0∞) else 0)
        ≤ ∑' pw : List Bool,
            (BitString.uniformList n pw * (if pw = w then (1 : ℝ≥0∞) else 0) +
              BitString.uniformList n pw * (if pw ∈ rest then (1 : ℝ≥0∞) else 0)) :=
          tsum_le_tsum hpt
      _ = (∑' pw : List Bool, BitString.uniformList n pw * if pw = w then (1 : ℝ≥0∞) else 0) +
            (∑' pw : List Bool, BitString.uniformList n pw * if pw ∈ rest then (1 : ℝ≥0∞) else 0) :=
          tsum_add
      _ ≤ (1 : ℝ≥0∞) / 2 ^ n + (rest.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) :=
          add_le_add (uniformList_eq_sum_le n w) ih
      _ = ((w :: rest).length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

/-- A uniform `n`-bit string equals any fixed word `w` with probability at most `1 / 2 ^ n`. -/
theorem uniformList_decide_eq_le (n : ℕ) (w : List Bool) :
    ((BitString.uniformList n).map (fun v => decide (v = w))) true ≤ (1 : ℝ≥0∞) / 2 ^ n := by
  rw [PMF.map_apply, tsum_eq_single w]
  · simp only [decide_true, ↓reduceIte]
    exact BitString.uniformList_apply_le n w
  · intro v hv
    simp [hv]

/-- A uniform `Fin outBits → Bool` vector decodes via `List.ofFn` to any fixed list `rwVal` with
probability at most `1 / 2 ^ outBits`. -/
theorem uniformOfFintype_ofFn_eq_le (outBits : ℕ) (rwVal : List Bool) :
    ((PMF.uniformOfFintype (Fin outBits → Bool)).map
        (fun v => decide (List.ofFn v = rwVal))) true ≤
      (1 : ℝ≥0∞) / 2 ^ outBits := by
  rw [PMF.map_apply]
  by_cases h : ∃ v₀ : Fin outBits → Bool, List.ofFn v₀ = rwVal
  · obtain ⟨v₀, hv₀⟩ := h
    rw [tsum_eq_single v₀]
    · simp only [hv₀, decide_true, ↓reduceIte, PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        one_div, le_rfl]
    · intro v hv
      have hne : List.ofFn v ≠ rwVal := fun he => hv (List.ofFn_injective (he.trans hv₀.symm))
      simp [hne]
  · push Not at h
    simp [h]

/-- Support-invariant induction for `ProbOracleComp.runWith`. -/
theorem runWith_invariant {ι : Type} {Spec : ι → Type} {σ α : Type}
    (step : (q : ι) → σ → PMF (Spec q × σ))
    (Inv : σ → Prop)
    (hstep : ∀ q s, Inv s → ∀ r s', (r, s') ∈ (step q s).support → Inv s')
    (prog : ProbOracleComp Spec α) :
    ∀ s, Inv s → ∀ a s', (a, s') ∈ (ProbOracleComp.runWith step prog s).support → Inv s' := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro s hs a' s' hm
    rw [ProbOracleComp.runWith_pure] at hm
    supp_cases hm
    exact hs
  | sample_bind n k ih =>
    intro s hs a' s' hm
    rw [ProbOracleComp.runWith_sample_bind] at hm
    supp_cases hm with ⟨i, hi⟩
    exact ih i s hs a' s' hi
  | query_bind q k ih =>
    intro s hs a' s' hm
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hm
    supp_cases hm with ⟨⟨r, s₁⟩, hq, hk⟩
    exact ih r s₁ (hstep q s hs r s₁ hq) a' s' hk

/-- If `blindStep` preserves `pw ∈ ws` and `contB` outputs `true` with probability `1` whenever
`pw ∈ ws`, then running any `prog` from a state already satisfying `pw ∈ ws` outputs `true` with
probability `1`. -/
theorem runWith_bind_eq_one_of_mem {ι : Type} {Spec : ι → Type} {σB α : Type}
    (pw : List Bool)
    (blindStep : (q : ι) → σB × List (List Bool) → PMF (Spec q × (σB × List (List Bool))))
    (hmono : ∀ q sB ws r sB' ws',
      (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → pw ∈ ws → pw ∈ ws')
    (contB : α × (σB × List (List Bool)) → PMF Bool)
    (hcont_one : ∀ a sB ws, pw ∈ ws → contB (a, (sB, ws)) true = 1)
    (prog : ProbOracleComp Spec α) (sB : σB) (ws : List (List Bool)) (hpw : pw ∈ ws) :
    ((ProbOracleComp.runWith blindStep prog (sB, ws)).bind contB) true = 1 := by
  rw [PMF.bind_apply]
  have hEq : ∀ x : α × (σB × List (List Bool)),
      ProbOracleComp.runWith blindStep prog (sB, ws) x * contB x true =
        ProbOracleComp.runWith blindStep prog (sB, ws) x := by
    rintro ⟨a, sB', ws'⟩
    by_cases hx : ProbOracleComp.runWith blindStep prog (sB, ws) (a, (sB', ws')) = 0
    · simp [hx]
    · rw [hcont_one a sB' ws' (runWith_invariant blindStep (fun st => pw ∈ st.2)
        (fun q ⟨s₁, w₁⟩ hw r ⟨s₂, w₂⟩ hm => hmono q s₁ w₁ r s₂ w₂ hm hw) prog (sB, ws) hpw
        a (sB', ws') ((PMF.mem_support_iff _ _).mpr hx)), mul_one]
  simp_rw [hEq]
  exact PMF.tsum_coe _

/-- Composable identical-until-bad bound with a monotone watched-password list
`ws : List (List Bool)`: whenever `realStep` and `blindStep` agree on every step except queries
that deterministically place `pw` into `ws`, and `contB` outputs `true` with probability `1` once
`pw ∈ ws`, the probability that `cont` outputs `true` after `realStep` is bounded by `contB` after
`blindStep`. -/
theorem runWith_le_blind_with_watched {ι : Type} {Spec : ι → Type} {σR σB α : Type}
    (pw : List Bool)
    (realStep : (q : ι) → σR → PMF (Spec q × σR))
    (blindStep : (q : ι) → σB × List (List Bool) → PMF (Spec q × (σB × List (List Bool))))
    (Rel : σR → σB → Prop)
    (hmono : ∀ q sB ws r sB' ws',
      (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → pw ∈ ws → pw ∈ ws')
    (hstep : ∀ q sR sB ws, Rel sR sB → pw ∉ ws →
      (∀ r sB' ws', (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → pw ∈ ws') ∨
      ∃ f : σR → σB × List (List Bool),
        (∀ r sR', (r, sR') ∈ (realStep q sR).support → Rel sR' (f sR').1) ∧
        blindStep q (sB, ws) = PMF.map (fun x => (x.1, f x.2)) (realStep q sR))
    (prog : ProbOracleComp Spec α)
    (cont : α × σR → PMF Bool)
    (contB : α × (σB × List (List Bool)) → PMF Bool)
    (hcont : ∀ a sR sB ws, Rel sR sB → pw ∉ ws → cont (a, sR) true ≤ contB (a, (sB, ws)) true)
    (hcont_one : ∀ a sB ws, pw ∈ ws → contB (a, (sB, ws)) true = 1) :
    ∀ sR sB ws, Rel sR sB →
      ((ProbOracleComp.runWith realStep prog sR).bind cont) true ≤
        ((ProbOracleComp.runWith blindStep prog (sB, ws)).bind contB) true := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro sR sB ws hrel
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    by_cases hpw : pw ∈ ws
    · rw [hcont_one a sB ws hpw]
      exact PMF.coe_le_one _ _
    · exact hcont a sR sB ws hrel hpw
  | sample_bind n k ih =>
    intro sR sB ws hrel
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.bind_apply]
    exact tsum_le_tsum fun i => mul_le_mul_right (ih i sR sB ws hrel) _
  | query_bind q k ih =>
    intro sR sB ws hrel
    by_cases hpw : pw ∈ ws
    · rw [runWith_bind_eq_one_of_mem pw blindStep hmono contB hcont_one _ sB ws hpw]
      exact PMF.coe_le_one _ _
    · rcases hstep q sR sB ws hrel hpw with htrig | ⟨f, hfRel, hfEq⟩
      · suffices hRHS : ((ProbOracleComp.runWith blindStep
            (ProbOracleComp.query q >>= k) (sB, ws)).bind contB) true = 1 by
          rw [hRHS]
          exact PMF.coe_le_one _ _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
          PMF.bind_apply]
        have hEq : ∀ x : Spec q × (σB × List (List Bool)),
            blindStep q (sB, ws) x *
              ((ProbOracleComp.runWith blindStep (k x.1) x.2).bind contB) true =
              blindStep q (sB, ws) x := by
          rintro ⟨r, sB₁, ws₁⟩
          by_cases hx : blindStep q (sB, ws) (r, (sB₁, ws₁)) = 0
          · simp [hx]
          · rw [runWith_bind_eq_one_of_mem pw blindStep hmono contB hcont_one (k r) sB₁ ws₁
              (htrig r sB₁ ws₁ ((PMF.mem_support_iff _ _).mpr hx)), mul_one]
        simp_rw [hEq]
        exact PMF.tsum_coe _
      · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind, hfEq,
          PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
        refine tsum_le_tsum fun ⟨r, sR₁⟩ => ?_
        by_cases hx : realStep q sR (r, sR₁) = 0
        · simp [hx]
        · exact mul_le_mul_right
            (ih r sR₁ (f sR₁).1 (f sR₁).2 (hfRel r sR₁ ((PMF.mem_support_iff _ _).mpr hx))) _

/-- Running a `b`-query-bounded program against a blind step that adds at most `1` watched password
per query increases `ws.length` by at most `b`. -/
theorem runWith_watched_length_le {ι : Type} {Spec : ι → Type} {σB α : Type}
    (blindStep : (q : ι) → σB × List (List Bool) → PMF (Spec q × (σB × List (List Bool))))
    (hlen : ∀ q sB ws r sB' ws',
      (r, (sB', ws')) ∈ (blindStep q (sB, ws)).support → ws'.length ≤ ws.length + 1)
    {b : ℕ} (prog : ProbOracleComp Spec α) (hb : OracleComp.IsQueryBounded prog b)
    (sB : σB) (ws : List (List Bool)) {a : α} {sB' : σB} {ws' : List (List Bool)}
    (h : (a, (sB', ws')) ∈ (ProbOracleComp.runWith blindStep prog (sB, ws)).support) :
    ws'.length ≤ ws.length + b := by
  induction hb generalizing sB ws with
  | pure a m =>
    rw [ProbOracleComp.runWith_pure] at h
    supp_cases h
    exact Nat.le_add_right _ _
  | liftBind q cont m _ ih =>
    rcases q with n | q
    · have hs : (a, (sB', ws')) ∈
          (ProbOracleComp.runWith blindStep
            (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) (sB, ws)).support := h
      rw [ProbOracleComp.runWith_sample_bind] at hs
      supp_cases hs with ⟨i, hi⟩
      have h1 := ih i sB ws hi
      omega
    · have hs : (a, (sB', ws')) ∈
          (ProbOracleComp.runWith blindStep (ProbOracleComp.query q >>= cont) (sB, ws)).support := h
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hs
      supp_cases hs with ⟨⟨r, sB₁, ws₁⟩, hq, hi⟩
      have h1 := hlen q sB ws r sB₁ ws₁ hq
      have h2 := ih r sB₁ ws₁ hi
      omega

/-- Shared blind-distribution tail bound: if a password-independent distribution `p` emits `(a, ws)`
with `ws.length ≤ B` and `check pw a true ≤ outBound` whenever `pw ∉ ws`, then sampling
`pw ← uniformList κ` first and testing `pw ∈ ws ∨ check pw a` succeeds with probability at most
`B / 2 ^ κ + outBound`. -/
theorem bind_uniformList_blind_le {α : Type} (κ B : ℕ) (outBound : ℝ≥0∞)
    (p : PMF (α × List (List Bool))) (check : List Bool → α → PMF Bool)
    (hlen : ∀ a ws, (a, ws) ∈ p.support → ws.length ≤ B)
    (hcheck : ∀ pw a ws, (a, ws) ∈ p.support → pw ∉ ws → check pw a true ≤ outBound) :
    ((BitString.uniformList κ).bind fun pw =>
      p.bind fun x => if pw ∈ x.2 then PMF.pure true else check pw x.1) true ≤
      ((B : ℝ≥0∞) / 2 ^ κ) + outBound := by
  rw [PMF.bind_comm, PMF.bind_apply]
  calc
    (∑' x : α × List (List Bool), p x *
        ((BitString.uniformList κ).bind fun pw =>
          if pw ∈ x.2 then PMF.pure true else check pw x.1) true)
      ≤ ∑' x, p x * (((B : ℝ≥0∞) / 2 ^ κ) + outBound) := by
        refine tsum_le_tsum fun ⟨a, ws⟩ => ?_
        by_cases hx : p (a, ws) = 0
        · simp [hx]
        · gcongr
          have hmem : (a, ws) ∈ p.support := (PMF.mem_support_iff _ _).mpr hx
          rw [PMF.bind_apply]
          have hpt : ∀ pw : List Bool,
              BitString.uniformList κ pw *
                (if pw ∈ ws then PMF.pure true else check pw a) true ≤
              BitString.uniformList κ pw * (if pw ∈ ws then 1 else 0) +
                BitString.uniformList κ pw * outBound := by
            intro pw
            by_cases hpw : pw ∈ ws
            · simp only [hpw, ↓reduceIte, PMF.pure_apply, mul_one, le_self_add]
            · simp only [hpw, ↓reduceIte, mul_zero, zero_add]
              exact mul_le_mul_right (hcheck pw a ws hmem hpw) _
          calc
            (∑' pw, BitString.uniformList κ pw *
                (if pw ∈ ws then PMF.pure true else check pw a) true)
              ≤ ∑' pw, (BitString.uniformList κ pw * (if pw ∈ ws then 1 else 0) +
                  BitString.uniformList κ pw * outBound) := tsum_le_tsum hpt
            _ = (∑' pw, BitString.uniformList κ pw * (if pw ∈ ws then 1 else 0)) +
                  (∑' pw, BitString.uniformList κ pw * outBound) := tsum_add
            _ ≤ (ws.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ κ) + outBound := by
                refine add_le_add (uniformList_mem_sum_le κ ws) ?_
                rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            _ ≤ ((B : ℝ≥0∞) / 2 ^ κ) + outBound := by
                rw [mul_one_div]
                gcongr
                exact hlen a ws hmem
    _ = ((B : ℝ≥0∞) / 2 ^ κ) + outBound := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Helper turning `Pr[ideal = true] ≤ bound` and `Pr[real = true] = 1` into `1 ≤ adv + bound`. -/
theorem one_le_advantage_add_of_pure_true {p q : PMF Bool} {b : ℝ≥0}
    (hp : p = PMF.pure true) (hq : q true ≤ (b : ℝ≥0∞)) :
    (1 : ℝ≥0) ≤ Game.advantage p q + b := by
  rw [hp, Game.advantage_pure_true_left, Game.failProbability]
  have hsum : q false + q true = 1 := by
    have h1 := PMF.tsum_coe q
    rw [tsum_bool] at h1
    simpa [add_comm] using h1
  have hle : (1 : ℝ≥0∞) ≤ q false + (b : ℝ≥0∞) := by
    rw [← hsum]
    gcongr
  have hfin : q false ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one q false)
  have hnn : (1 : ℝ≥0∞) ≤ ((q false).toNNReal : ℝ≥0∞) + (b : ℝ≥0∞) := by
    simpa [ENNReal.coe_toNNReal hfin] using hle
  exact_mod_cast hnn

/-- Helper turning `Pr[real = true] = 1` and `Pr[ideal = true] ≤ B / 2 ^ κ + c` (in `ℝ≥0∞`) into
`1 ≤ advantage real ideal + B / 2 ^ κ + c` (in `ℝ≥0`). -/
theorem one_le_advantage_add_div_pow {p q : PMF Bool} {B κ : ℕ} {c : ℝ≥0}
    (hp : p = PMF.pure true)
    (hq : q true ≤ ((B : ℝ≥0∞) / 2 ^ κ) + (c : ℝ≥0∞)) :
    (1 : ℝ≥0) ≤ Game.advantage p q + ((B : ℝ≥0) / (2 : ℝ≥0) ^ κ) + c := by
  have hcast : q true ≤ ((((B : ℝ≥0) / (2 : ℝ≥0) ^ κ) + c : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_add, ENNReal.coe_div (by positivity : (2 : ℝ≥0) ^ κ ≠ 0),
      ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_natCast] using hq
  simpa only [add_assoc] using one_le_advantage_add_of_pure_true hp hcast

/-- Helper ruling out `Negligible ν` when `1 ≤ ν κ + poly(κ) / 2 ^ κ + c` eventually for `c < 1`.
-/
theorem not_negligible_of_eventually_one_le {ν : ℕ → ℝ≥0} {p : Polynomial ℕ} {c : ℝ≥0}
    (hc : c < 1)
    (hbound : ∀ᶠ κ in Filter.atTop,
      (1 : ℝ≥0) ≤ ν κ + ((p.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + c) :
    ¬ Negligible ν := by
  intro hν
  have hpoly : Negligible (fun κ => ((p.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
    have h2 : Negligible (fun κ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ κ) :=
      negligible_inv_two_pow_of_eventually_le (Filter.Eventually.of_forall fun _ => le_rfl)
    have hmul : Negligible (fun κ => ((p.eval κ : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ κ)) := by
      negligible
    simpa only [mul_one_div] using hmul
  have hsum : Negligible (fun κ => ν κ + ((p.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := hν.add hpoly
  have ht : Filter.Tendsto (fun κ => ν κ + ((p.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ)
      Filter.atTop (nhds 0) := by
    simpa using hsum 0
  have hpos : (0 : ℝ≥0) < 1 - c := tsub_pos_of_lt hc
  obtain ⟨κ, hκb, hκlt⟩ := (hbound.and (ht.eventually_lt_const hpos)).exists
  have hlt1 : ν κ + ((p.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + c < 1 := by
    have h1 : (1 - c) + c = 1 := tsub_add_cancel_of_le hc.le
    calc
      ν κ + ((p.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + c < (1 - c) + c := by gcongr
      _ = 1 := h1
  exact not_lt_of_ge hκb hlt1

/-! ### 2. Machine and GlobalSetup lifting helpers -/

/-- Polymorphic single-step unfolding for `Machine.comp`. -/
theorem comp_handle_run {ιI ιM ιE : Type} {I : ιI → Type} {M : ιM → Type} {E : ιE → Type}
    (M₁ : Machine M E) (M₂ : Machine I M) (q : ιE) (s₁ : M₁.State) (s₂ : M₂.State) :
    ((M₁.comp M₂).handle q).run (s₁, s₂) =
      Equiv.prodAssoc _ M₁.State M₂.State <$> M₂.runFrom ((M₁.handle q).run s₁) s₂ := rfl

/-- Polymorphic right-port pass-through for `shareRight`. -/
theorem shareRight_handle_inr_run {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (i : ιI) (s : M.State) :
    ((shareRight M).handle (.inr i)).run s =
      (fun v => (v, s)) <$> ProbOracleComp.query (spec := I) i :=
  (StateT.run_lift _ s).trans (bind_pure_comp _ _)

private theorem interpret_inl_eq_sample {ι α : Type} {Spec : ι → Type} (p : ProbComp α) :
    OracleComp.interpret (fun k => OracleComp.query (spec := probOracleSpec Spec) (Sum.inl k)) p =
      ProbOracleComp.sample (spec := Spec) p := by
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind n k ih =>
    have hq : ProbOracleComp.sample (spec := Spec) (OracleComp.query n) =
        OracleComp.query (Sum.inl n) := OracleComp.substitute_query _ _
    rw [ProbOracleComp.sample_freeMBind, hq]
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query]
    exact congrArg (OracleComp.query (Sum.inl n) >>= ·) (funext ih)

/-- `liftNetWithG` preserves `ProbOracleComp.sample` draws. -/
theorem liftNetWithG_sample_bind {n : ℕ} {In Out NetQ NetR ιG α β : Type} {GSpec : ιG → Type}
    (p : ProbComp α) (cont : α → ProbOracleComp (netSpec NetQ NetR ⊕ₒ GSpec) β) :
    liftNetWithG (n := n) (In := In) (Out := Out) (ProbOracleComp.sample p >>= cont) =
      ProbOracleComp.sample (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec) p >>=
        fun i => liftNetWithG (cont i) := by
  simp only [liftNetWithG, OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
    interpret_inl_eq_sample]

/-- `liftPartyWithG` preserves `ProbOracleComp.sample` draws. -/
theorem liftPartyWithG_sample_bind {n : ℕ} {In Out NetQ NetR ιG α β : Type} {GSpec : ιG → Type}
    (p : ProbComp α) (cont : α → ProbOracleComp (partySpec n In Out ⊕ₒ GSpec) β) :
    liftPartyWithG (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (ProbOracleComp.sample p >>= cont) =
      ProbOracleComp.sample (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec) p >>=
        fun i => liftPartyWithG (cont i) := by
  simp only [liftPartyWithG, OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
    interpret_inl_eq_sample]

/-- `liftPartyWithG` forwards right-hand `GSpec` queries unchanged. -/
theorem liftPartyWithG_query_inr_bind {n : ℕ} {In Out NetQ NetR ιG β : Type} {GSpec : ιG → Type}
    (g : ιG) (cont : GSpec g → ProbOracleComp (partySpec n In Out ⊕ₒ GSpec) β) :
    liftPartyWithG (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (ProbOracleComp.query (spec := partySpec n In Out ⊕ₒ GSpec) (.inr g) >>= cont) =
      ProbOracleComp.query (spec := protocolSpec n In Out NetQ NetR ⊕ₒ GSpec) (.inr g) >>=
        fun r => liftPartyWithG (cont r) := by
  simp only [liftPartyWithG, OracleComp.interpret_bind]
  rfl

/-! ### 3. Shared `C = {0}` stateless `fapake` reduction -/

/-- Blind single-step answer and optional password guess extracted from `fapake` under `C = {0}`
after registering user `⟨[]⟩` with an unknown password. -/
@[expose] def blindFapakeC0Step
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    RoutedNetR (APAKEOutput (List Bool)) APAKEBackR × Option (List Bool) :=
  match q with
  | .inl _ => (.inl none, none)
  | .inr .listFiles => (.inr (.fileList [(⟨[]⟩, true)]), none)
  | .inr .listSessions => (.inr (.sessionList []), none)
  | .inr (.readFile uid) =>
    (.inr (.fileStatus (if uid = ⟨[]⟩ then some true else none)), none)
  | .inr (.readSession _ _) => (.inr (.sessionView none), none)
  | .inr (.stealPwdFile uid) =>
    (.inr (.fileStatus (if uid = ⟨[]⟩ then some true else none)), none)
  | .inr (.offlineTestPwd uid pwGuess) =>
    (.inr (.testResult false), if uid = ⟨[]⟩ then some pwGuess else none)
  | .inr (.testPwd _ _ _) => (.inr (.testResult false), none)
  | .inr (.impersonate _ _) => (.inr (.testResult false), none)
  | .inr (.abort _ _) => (.inr (.keyDelivered none), none)
  | .inr (.newKey _ _ _) => (.inr (.keyDelivered none), none)

/-- Post-registration `fapake` state on `C = {0}` after honest client `1` registers `(⟨[]⟩, pw)`. -/
@[expose] def fapakeC0State (κ : ℕ) (pw : List Bool) : APAKEState (List Bool) :=
  { secParam := κ
    serverCorrupt := true
    clientCorrupt := false
    files := [(⟨[]⟩, { password := pw, compromised := true })]
    sessions := [] }

/-- Real single-step reply of `fapake` under `C = {0}` after registering `(⟨[]⟩, pw)`. -/
@[expose] def realFapakeC0Reply (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    RoutedNetR (APAKEOutput (List Bool)) APAKEBackR :=
  match q with
  | .inr (.offlineTestPwd uid pwGuess) =>
    .inr (.testResult (if uid = ⟨[]⟩ then decide (pwGuess = pw) else false))
  | _ => (blindFapakeC0Step q).1

/-- On `C = {0}` from `fapakeC0State κ pw`, every routed network/backdoor query to
`(fapakeUniform keyLen).toGlobalProtocol` leaves the state invariant and leaks `pw` solely through
`offlineTestPwd ⟨[]⟩ pwGuess`. -/
theorem handle_routeCorrupt_fapake_C0_pure {ιG : Type} {GSpec : ιG → Type}
    (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    ((routeCorrupt ({0} : Finset (Fin 2))
        ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0})).handle
        (.inr q)).run (fapakeC0State κ pw) =
      pure (realFapakeC0Reply pw q, fapakeC0State κ pw) := by
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · dsimp only [routeCorrupt, routeNet, IdealFunctionality.toGlobalProtocol, fapakeUniform,
        fapake]
      rw [ite_eq_left (by decide), StateT.run_map]
      simp [StateT.run, fapakeOnInput, fapakeC0State, APAKEState.isCorrupt, realFapakeC0Reply,
        blindFapakeC0Step, ProbOracleComp.sample_pure]
    · dsimp only [routeCorrupt, routeNet]
      rw [ite_eq_right (by decide)]
      rfl
  · dsimp only [routeCorrupt, routeNet, IdealFunctionality.toGlobalProtocol, fapakeUniform, fapake]
    rw [StateT.run_map]
    cases bq with
    | listFiles | listSessions | readSession _ _ | testPwd _ _ _ | impersonate _ _
    | abort _ _ | newKey _ _ _ =>
      simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.fileViews,
        APAKEState.sessionViews, APAKEState.getView, APAKEState.getRecord, realFapakeC0Reply,
        blindFapakeC0Step, ProbOracleComp.sample_pure]
    | readFile uid =>
      by_cases h : uid = ⟨[]⟩
      · subst h
        simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, realFapakeC0Reply,
          blindFapakeC0Step, ProbOracleComp.sample_pure]
      · simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, realFapakeC0Reply,
          blindFapakeC0Step, ProbOracleComp.sample_pure, h]
    | stealPwdFile uid =>
      by_cases h : uid = ⟨[]⟩
      · subst h
        simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, APAKEState.setFile,
          upsertAssoc, realFapakeC0Reply, blindFapakeC0Step, ProbOracleComp.sample_pure]
      · simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, List.lookup_cons,
          beq_false_of_ne h, realFapakeC0Reply, blindFapakeC0Step, ProbOracleComp.sample_pure, h]
    | offlineTestPwd uid pwGuess =>
      by_cases h : uid = ⟨[]⟩
      · subst h
        by_cases hp : pwGuess = pw
        · subst hp
          simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, realFapakeC0Reply,
            ProbOracleComp.sample_pure]
        · simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, realFapakeC0Reply,
            ProbOracleComp.sample_pure, hp]
      · simp [StateT.run, fapakeOnBackdoor, fapakeC0State, APAKEState.getFile, List.lookup_cons,
          beq_false_of_ne h, realFapakeC0Reply, ProbOracleComp.sample_pure, h]

/-! ### 4. Parametric global offline-check environment, real acceptance, and ideal upper bound -/

/-- Parametric `4`-call global environment separating salted-hash `PAKE-to-aPAKE` from
`fapakeUniform` under any global random-oracle setup `GSpec`: on `C = {0}`, draws `pw ← {0,1}^κ`,
registers `⟨[]⟩` on honest client `1`, reads `(salt, rw)` via `readPwdFile`, directly queries
`envHashQ (⟨[]⟩, salt, pw)` on `GSpec`, and outputs `decide (toBits _ v = rw)`. -/
@[expose] def globalOfflineCheckEnv {ιG : Type} {GSpec : ιG → Type}
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool) :
    GlobalEnvironment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec :=
  fun κ _ => do
    let pw ← ProbOracleComp.sample (BitString.uniformBits κ)
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
      (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))
    let r ← ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
      (.inl (.inr (.inr (.inl (.readPwdFile ⟨[]⟩)))))
    match r with
    | .inr (.inl (.pwdFile (some (salt, rw)))) =>
      let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
      let v ← ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput (List Bool))
          (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
          (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) ⊕ₒ GSpec)
        (.inr (envHashQ hq))
      return decide (toBits hq v = rw)
    | _ => return false

/-- `globalOfflineCheckEnv` makes at most `4` calls per execution (independent of `κ`). -/
theorem globalOfflineCheckEnv_polyBounded {ιG : Type} {GSpec : ιG → Type}
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool) :
    (globalOfflineCheckEnv envHashQ toBits).PolyBounded 4 := fun κ _ => by
  rw [Polynomial.eval_ofNat]
  refine ((Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded κ)).bind (m := 3)
    fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_probQuery _).bind (m := 2) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_probQuery _).bind (m := 1) fun r => ?_).mono (by omega)
  rcases r with _ | (nr | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
  rcases nr with (_ | ⟨salt, rw⟩) | _ | _ | _ <;> try exact OracleComp.IsCostBounded.pure _ 1
  exact ((isQueryBounded_probQuery _).bind (m := 0) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Real-world step 1 (`storePwdFile`) for any `pakeToApakeCore`-based global hybrid protocol
composed with `fpakeBundle` and a global setup `G`. -/
theorem pakeToApakeGlobal_step1_handle {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (partyHashQ : PAKEtoAPAKEHashQuery → ιG) (partyToBits : ∀ q, GSpec (partyHashQ q) → List Bool)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (hro1 : ∀ q, roCall 1 q =
      partyToBits q <$> ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inr (partyHashQ q)))
    (κ : ℕ) (pw : List Bool) (sG : (G κ).State) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
    let M := (shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).comp (G κ)
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
    let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
    let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
    Machine.closeEval ((M.handle (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))).run (mkM s0 sG)) =
      (BitString.uniformList (saltLen κ)).bind fun salt =>
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        (Machine.closeEval (((G κ).handle (partyHashQ hq)).run sG)).map fun x =>
          ((none : Option (APAKEOutput (List Bool))),
            mkM (s0.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq x.1, compromised := true })
              x.2) := by
  intro H P M s0 p0 mkM
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  let SR := shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)
  let subM := shareRight (routeCorrupt ({0} : Finset (Fin 2))
    ((fpakeBundle keyLen kcLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
  let p0Sub : subM.State := p0
  let mkH (s : PAKEtoAPAKEState) : (H κ {0}).State := s
  let mkP (s : PAKEtoAPAKEState) : P.State := (s, p0)
  let mkSR (s : PAKEtoAPAKEState) : SR.State := mkP s
  have hcore : ((H κ {0}).handle (.inl (1, .storePwdFile ⟨[]⟩ pw))).run (mkH s0) =
      (do
        let salt ← ProbOracleComp.sample (BitString.uniformBits (saltLen κ))
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        let v ← ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inr (partyHashQ hq))
        pure ((none : Option (APAKEOutput (List Bool))),
          mkH (s0.setFile ⟨[]⟩
            { salt := salt, rw := partyToBits hq v, compromised := true }))) := by
    simp only [H, pakeToApakeCore, StateT.run, h10, ↓reduceIte, s0, mkH, PAKEtoAPAKEState.getFile,
      List.lookup_nil, hro1, bind_map_left]
  have hP1 : (P.handle (.inl (1, .storePwdFile ⟨[]⟩ pw))).run (mkP s0) =
      (do
        let salt ← ProbOracleComp.sample (spec := GSpec) (BitString.uniformBits (saltLen κ))
        let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
        let v ← ProbOracleComp.query (spec := GSpec) (partyHashQ hq)
        pure ((none : Option (APAKEOutput (List Bool))),
          mkP (s0.setFile ⟨[]⟩
            { salt := salt, rw := partyToBits hq v, compromised := true }))) := by
    change Equiv.prodAssoc _ _ _ <$> subM.runFrom
      (liftPartyWithG (((H κ {0}).handle (.inl (1, .storePwdFile ⟨[]⟩ pw))).run (mkH s0))) p0Sub = _
    rw [hcore, liftPartyWithG_sample_bind, Machine.runFrom_sample_bind, map_bind]
    refine congrArg (ProbOracleComp.sample (BitString.uniformBits (saltLen κ)) >>= ·) ?_
    funext salt
    rw [liftPartyWithG_query_inr_bind, Machine.runFrom_bind, Machine.runFrom_query]
    erw [shareRight_handle_inr_run, bind_map_left, map_bind]
    refine congrArg (ProbOracleComp.query _ >>= ·) ?_
    funext v
    erw [Machine.runFrom_pure, map_pure]
    rfl
  have hrc : (SR.handle (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))).run (mkSR s0) =
      (P.handle (.inl (1, .storePwdFile ⟨[]⟩ pw))).run (mkP s0) := by
    dsimp only [SR, shareRight, routeCorrupt, mkSR]
    rw [ite_eq_right h10]
  change Machine.closeEval (((SR.comp (G κ)).handle _).run (mkSR s0, sG)) = _
  rw [Machine.closeEval_comp_handle SR (G κ) _ (mkSR s0) sG, hrc, hP1]
  erw [Machine.runFrom_sample_bind]
  rw [Machine.closeEval_bind, Machine.closeEval_sample, BitString.eval_uniformBits, PMF.map_bind]
  refine congrArg ((BitString.uniformList (saltLen κ)).bind ·) (funext fun salt => ?_)
  dsimp only
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [Machine.closeEval_bind, PMF.map_bind]
  refine congrArg ((Machine.closeEval _).bind ·) (funext fun ⟨v, sG'⟩ => ?_)
  erw [Machine.runFrom_pure]
  rw [Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Real-world step 2 (`readPwdFile`) for any `pakeToApakeCore`-based global hybrid protocol
composed with `fpakeBundle` and a global setup `G`. -/
theorem pakeToApakeGlobal_step2_readPwdFile {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (κ : ℕ) (salt rw : List Bool) (sG : (G κ).State) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
    let M := (shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)).comp (G κ)
    let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
    let s1 := s0.setFile ⟨[]⟩ { salt := salt, rw := rw, compromised := true }
    let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
    let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
    (M.handle (.inl (.inr (.inr (.inl (.readPwdFile ⟨[]⟩)))))).run (mkM s1 sG) =
      pure (.inr (.inl (.pwdFile (some (salt, rw)))), mkM s1 sG) := by
  intro H P M s0 s1 p0 mkM
  let SR := shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)
  let mkP (s : PAKEtoAPAKEState) : P.State := (s, p0)
  let mkSR (s : PAKEtoAPAKEState) : SR.State := mkP s
  have hP2 : (P.handle (.inr (.inl (.readPwdFile ⟨[]⟩)))).run (mkP s1) =
      pure (.inl (.pwdFile (some (salt, rw))), mkP s1) := by
    let mkH (s : PAKEtoAPAKEState) : (H κ {0}).State := s
    let W := gHybridWrap
      (NQ := RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
      (NR := RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR) (H κ {0})
    have hcore : ((H κ {0}).handle (.inr (.readPwdFile ⟨[]⟩))).run (mkH s1) =
        pure (.pwdFile (some (salt, rw)), mkH s1) := by
      simp [H, mkH, pakeToApakeCore, StateT.run, s1, s0, PAKEtoAPAKEState.setFile,
        PAKEtoAPAKEState.getFile, upsertAssoc]
    have hwrap : (W.handle (.inr (.inl (.readPwdFile ⟨[]⟩)))).run (mkH s1) =
        pure (.inl (.pwdFile (some (salt, rw))), mkH s1) := by
      change liftPartyWithG ((Sum.inl <$> (H κ {0}).handle (.inr (.readPwdFile ⟨[]⟩))).run
        (mkH s1)) = _
      rw [StateT.run_map, hcore, map_pure]
      rfl
    let subM := shareRight (routeCorrupt ({0} : Finset (Fin 2))
      ((fpakeBundle keyLen kcLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
    let p0Sub : subM.State := p0
    change Equiv.prodAssoc _ _ _ <$> subM.runFrom
      ((W.handle (.inr (.inl (.readPwdFile ⟨[]⟩)))).run (mkH s1)) p0Sub = _
    rw [hwrap]
    erw [Machine.runFrom_pure, map_pure]
    rfl
  have hSR2 : (SR.handle (.inl (.inr (.inr (.inl (.readPwdFile ⟨[]⟩)))))).run (mkSR s1) =
      pure (.inr (.inl (.pwdFile (some (salt, rw)))), mkSR s1) := by
    have h1 : (SR.handle (.inl (.inr (.inr (.inl (.readPwdFile ⟨[]⟩)))))).run (mkSR s1) =
        Prod.map Sum.inr id <$> (P.handle (.inr (.inl (.readPwdFile ⟨[]⟩)))).run (mkP s1) := by
      dsimp only [SR, shareRight, routeCorrupt, routeNet, mkSR]
      exact StateT.run_map _ _ _
    rw [h1, hP2, map_pure]
    rfl
  change ((SR.comp (G κ)).handle _).run (mkSR s1, sG) = _
  rw [comp_handle_run SR (G κ) _ (mkSR s1) sG, hSR2, Machine.runFrom_pure, map_pure]
  rfl

/-- Parametric real-world offline-check acceptance (`= PMF.pure true`): whenever the global setup
`G κ` starts at pure state `sG0` and querying `envHashQ q` immediately after party `1`'s
`partyHashQ q` returns the same bitstring with probability `1`, `globalOfflineCheckEnv` accepts the
real execution on `C = {0}` with probability `1`. -/
theorem eval_globalExec_pakeToApakeGlobal_offlineCheck {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (allowEnvCompromise : Bool) (saltLen keyLen kcLen : ℕ → ℕ)
    (partyHashQ envHashQ : PAKEtoAPAKEHashQuery → ιG)
    (partyToBits : ∀ q, GSpec (partyHashQ q) → List Bool)
    (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (roCall : Fin 2 → PAKEtoAPAKEHashQuery →
      ProbOracleComp (partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (List Bool))
    (hro1 : ∀ q, roCall 1 q =
      partyToBits q <$> ProbOracleComp.query
        (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inr (partyHashQ q)))
    (κ : ℕ) (z : List Bool) (sG0 : (G κ).State)
    (hGinit : (G κ).init = pure sG0)
    (hGcons : ∀ q : PAKEtoAPAKEHashQuery,
      ((Machine.closeEval (((G κ).handle (partyHashQ q)).run sG0)).bind fun x =>
        (Machine.closeEval (((G κ).handle (envHashQ q)).run x.2)).map fun y =>
          decide (toBits q y.1 = partyToBits q x.1)) = PMF.pure true) :
    let H : GlobalHybridProtocol 2 APAKEInput (APAKEOutput (List Bool))
        PAKEtoAPAKENetQ PAKEtoAPAKENetR PAKEInput (PAKEOutput PAKEKeyBundle) GSpec :=
      fun κ' C' => pakeToApakeCore allowEnvCompromise saltLen
        (fun p x => ProbOracleComp.query
          (spec := partySpec 2 PAKEInput (PAKEOutput PAKEKeyBundle) ⊕ₒ GSpec) (.inl (p, x)))
        roCall κ' C'
    (GlobalExec G (gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol)
      (gDummyAdversary 2 _ _ _) {0} (globalOfflineCheckEnv envHashQ toBits) κ z).eval =
      PMF.pure true := by
  intro H
  rw [gExec_dummyAdversary, ← Machine.run_comp]
  let P := gCompose H (fpakeBundle keyLen kcLen).toGlobalProtocol κ {0}
  let SR := shareRight (routeCorrupt ({0} : Finset (Fin 2)) P)
  let M := SR.comp (G κ)
  let s0 : PAKEtoAPAKEState := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
  let p0 : PAKEState PAKEKeyBundle := { secParam := κ, corrupt0 := true, corrupt1 := false }
  let mkM (s : PAKEtoAPAKEState) (g : (G κ).State) : M.State := ((s, p0), g)
  have hinit : M.init.eval = PMF.pure (mkM s0 sG0) := by
    simp [M, SR, P, H, mkM, s0, p0, Machine.comp, shareRight, routeCorrupt, gCompose,
      gHybridWrap, hybridWrapWith, pakeToApakeCore, fpakeBundle, fpake,
      IdealFunctionality.toGlobalProtocol, hGinit]
  rw [Machine.eval_run_of_init_pure M _ hinit]
  dsimp only [globalOfflineCheckEnv]
  rw [Machine.runFrom_sample_bind, Machine.closeEval_bind, Machine.closeEval_sample,
    BitString.eval_uniformBits, PMF.map_bind]
  drop_uniform with pw
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    pakeToApakeGlobal_step1_handle G allowEnvCompromise saltLen keyLen kcLen partyHashQ
      partyToBits roCall hro1 κ pw sG0, PMF.map_bind, PMF.bind_bind]
  drop_uniform with salt
  let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
  rw [PMF.bind_map]
  refine (congrArg ((Machine.closeEval (((G κ).handle (partyHashQ hq)).run sG0)).bind ·)
    (funext fun ⟨v1, sG1⟩ => ?_)).trans (hGcons hq)
  dsimp only [Function.comp_def]
  change PMF.map Prod.fst (Machine.closeEval (M.runFrom _
    (mkM (s0.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq v1, compromised := true }) sG1))) = _
  rw [Machine.runFrom_bind, Machine.runFrom_query,
    pakeToApakeGlobal_step2_readPwdFile G allowEnvCompromise saltLen keyLen kcLen roCall κ
      salt (partyToBits hq v1) sG1, pure_bind]
  dsimp only
  change PMF.map Prod.fst (Machine.closeEval (M.runFrom _
    (mkM (s0.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq v1, compromised := true }) sG1))) = _
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  have hstep3 : Machine.closeEval ((M.handle (.inr (envHashQ hq))).run
        (mkM (s0.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq v1, compromised := true })
          sG1)) =
      (Machine.closeEval (((G κ).handle (envHashQ hq)).run sG1)).map fun y =>
        (y.1, mkM (s0.setFile ⟨[]⟩ { salt := salt, rw := partyToBits hq v1, compromised := true })
          y.2) := by
    let mkSR (s : PAKEtoAPAKEState) : SR.State := (s, p0)
    change Machine.closeEval (((SR.comp (G κ)).handle (.inr (envHashQ hq))).run
      (mkSR _, sG1)) = _
    rw [Machine.closeEval_comp_handle SR (G κ) (.inr (envHashQ hq)) (mkSR _) sG1]
    erw [shareRight_handle_inr_run, Machine.runFrom_map, Machine.runFrom_query,
      Machine.closeEval_map, PMF.map_comp]
    rfl
  rw [hstep3, PMF.map_bind, PMF.bind_map]
  simp only [Function.comp_def, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Single-step real oracle transition on `C = {0}` combining `realFapakeC0Reply pw` with `G`. -/
@[expose] noncomputable def fapakeC0RealStep {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (κ : ℕ) (pw : List Bool)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) ⊕ ιG) (g : (G κ).State) :
    PMF ((netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec) q × (G κ).State) :=
  match q with
  | .inl nq => PMF.pure (realFapakeC0Reply pw nq, g)
  | .inr gq => Machine.closeEval (((G κ).handle gq).run g)

private noncomputable def fapakeC0BlindStep {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (queryPw : ιG → Option (List Bool)) (κ : ℕ)
    (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) ⊕ ιG)
    (st : (G κ).State × List (List Bool)) :
    PMF ((netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec) q ×
      ((G κ).State × List (List Bool))) :=
  match q with
  | .inl nq =>
    let (r, mw) := blindFapakeC0Step nq
    PMF.pure (r, (st.1, match mw with | some w => w :: st.2 | none => st.2))
  | .inr gq =>
    let ws' := match queryPw gq with | some w => w :: st.2 | none => st.2
    (Machine.closeEval (((G κ).handle gq).run st.1)).map fun x => (x.1, (x.2, ws'))

/-- Offline digest check performed by `globalOfflineCheckEnv` after the simulator reply. -/
@[expose] noncomputable def fapakeC0CheckStep {ιG : Type} {GSpec : ιG → Type} {σS : Type}
    (G : GlobalSetup GSpec) (envHashQ : PAKEtoAPAKEHashQuery → ιG)
    (toBits : ∀ q, GSpec (envHashQ q) → List Bool) (κ : ℕ) (pw : List Bool) :
    (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR × σS) × (G κ).State → PMF Bool
  | ((.inr (.inl (.pwdFile (some (salt, rw)))), _), sG) =>
    let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
    (Machine.closeEval (((G κ).handle (envHashQ hq)).run sG)).map fun y =>
      decide (toBits hq y.1 = rw)
  | _ => PMF.pure false

/-- Runs of `liftNetWithG prog` against `fapakeUniform` on `C = {0}` composed with any global
setup `G` evaluate via `ProbOracleComp.runWith` on `(realFapakeC0Reply pw, G.handle)`. -/
theorem closeEval_fapake_C0_liftNetWithG {ιG α : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
        (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec) α)
    (sG : (G κ).State) :
    let F := shareRight (routeCorrupt ({0} : Finset (Fin 2))
      ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
    let stC0 : F.State := fapakeC0State κ pw
    let mkI (g : (G κ).State) : (F.comp (G κ)).State := (stC0, g)
    Machine.closeEval ((F.comp (G κ)).runFrom (liftNetWithG prog) (mkI sG)) =
      (ProbOracleComp.runWith (fapakeC0RealStep G κ pw) prog sG).map fun x =>
        (x.1, mkI x.2) := by
  intro F stC0 mkI
  induction prog using ProbOracleComp.induction generalizing sG with
  | pure a =>
    rw [show liftNetWithG (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool))
        (pure a) = pure a from rfl,
      Machine.runFrom_pure, Machine.closeEval_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  | sample_bind n k ih =>
    rw [liftNetWithG_sample_bind, Machine.runFrom_sample_bind, Machine.closeEval_bind,
      Machine.closeEval_sample, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg ((ProbComp.unifFin n).eval.bind ·) (funext fun i => ih i sG)
  | query_bind q k ih =>
    rcases q with nq | gq
    · have hlift : liftNetWithG (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool))
          (ProbOracleComp.query (.inl nq) >>= k) =
          ProbOracleComp.query (.inl (.inr nq)) >>= fun r => liftNetWithG (k r) := by
        simp only [liftNetWithG, OracleComp.interpret_bind]
        rfl
      rw [hlift, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      have hq : Machine.closeEval (((F.comp (G κ)).handle (.inl (.inr nq))).run (mkI sG)) =
          PMF.pure (realFapakeC0Reply pw nq, mkI sG) := by
        rw [Machine.closeEval_comp_handle F (G κ) (.inl (.inr nq)) stC0 sG]
        have hF : (F.handle (.inl (.inr nq))).run stC0 = pure (realFapakeC0Reply pw nq, stC0) :=
          handle_routeCorrupt_fapake_C0_pure keyLen κ pw nq
        rw [hF, Machine.runFrom_pure, Machine.closeEval_pure]
        erw [PMF.pure_map]
        rfl
      rw [hq, PMF.pure_bind]
      dsimp only [fapakeC0RealStep]
      rw [PMF.pure_bind]
      exact ih _ sG
    · have hlift : liftNetWithG (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool))
          (ProbOracleComp.query (.inr gq) >>= k) =
          ProbOracleComp.query (.inr gq) >>= fun r => liftNetWithG (k r) := by
        simp only [liftNetWithG, OracleComp.interpret_bind]
        rfl
      rw [hlift, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      have hq : Machine.closeEval (((F.comp (G κ)).handle (.inr gq)).run (mkI sG)) =
          (Machine.closeEval (((G κ).handle gq).run sG)).map fun x => (x.1, mkI x.2) := by
        rw [Machine.closeEval_comp_handle F (G κ) (.inr gq) stC0 sG]
        erw [shareRight_handle_inr_run, Machine.runFrom_map, Machine.runFrom_query,
          Machine.closeEval_map, PMF.map_comp]
        rfl
      rw [hq, PMF.bind_map]
      dsimp only [fapakeC0RealStep]
      exact congrArg ((Machine.closeEval (((G κ).handle gq).run sG)).bind ·)
        (funext fun ⟨v, sG'⟩ => ih v sG')

/-- Ideal-world execution unfolding of `globalOfflineCheckEnv` against
`(fapakeUniform keyLen).toGlobalProtocol` and any pure-init global setup `G`. -/
theorem eval_globalExec_fapake_C0_offlineCheck {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
    (κ : ℕ) (z : List Bool) (sG0 : (G κ).State) (hGinit : (G κ).init = pure sG0) :
    let qRead : RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ := .inr (.inl (.readPwdFile ⟨[]⟩))
    (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z).eval =
      (S κ {0}).init.eval.bind fun sS =>
        (BitString.uniformList κ).bind fun pw =>
          (ProbOracleComp.runWith (fapakeC0RealStep G κ pw)
            (((S κ {0}).handle qRead).run sS) sG0).bind
            (fapakeC0CheckStep G envHashQ toBits κ pw) := by
  intro qRead
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  let F := shareRight (routeCorrupt ({0} : Finset (Fin 2))
    ((fapakeUniform keyLen).toGlobalProtocol (GSpec := GSpec) κ {0}))
  let LA := gLiftAdversary (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool)) (S κ {0})
  let LAF := LA.comp F
  let M := LAF.comp (G κ)
  let stInit : F.State := { secParam := κ, serverCorrupt := true, clientCorrupt := false }
  let stC0 (pw : List Bool) : F.State := fapakeC0State κ pw
  let mkLA (sS : (S κ {0}).State) : LA.State := sS
  let mkLAF (sS : (S κ {0}).State) (sF : F.State) : LAF.State := (mkLA sS, sF)
  let mkM (sS : (S κ {0}).State) (sF : F.State) (g : (G κ).State) : M.State := (mkLAF sS sF, g)
  rw [GlobalExec, Machine.eval_run_eq_bind_closeEval]
  have hMinit : M.init.eval = (S κ {0}).init.eval.map fun sS => mkM sS stInit sG0 := by
    simp [M, LAF, LA, F, mkM, mkLAF, mkLA, stInit, Machine.comp, gLiftAdversary, shareRight,
      routeCorrupt, IdealFunctionality.toGlobalProtocol, fapakeUniform, fapake, hGinit, PMF.map]
  change M.init.eval.bind (fun st => PMF.map Prod.fst (Machine.closeEval
    (M.runFrom (globalOfflineCheckEnv envHashQ toBits κ z) st))) = _
  rw [hMinit, PMF.bind_map]
  refine congrArg ((S κ {0}).init.eval.bind ·) (funext fun sS => ?_)
  dsimp only [Function.comp_def, globalOfflineCheckEnv]
  rw [Machine.runFrom_sample_bind, Machine.closeEval_bind, Machine.closeEval_sample,
    BitString.eval_uniformBits, PMF.map_bind]
  refine congrArg ((BitString.uniformList κ).bind ·) (funext fun pw => ?_)
  have hstep2 : (M.handle (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))).run (mkM sS stInit sG0) =
      pure ((none : Option (APAKEOutput (List Bool))), mkM sS (stC0 pw) sG0) := by
    have hrc : (F.handle (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))).run stInit =
        pure (none, stC0 pw) := by
      dsimp only [F, shareRight, routeCorrupt, IdealFunctionality.toGlobalProtocol, fapakeUniform,
        fapake]
      rw [ite_eq_right h10]
      simp [StateT.run, fapakeOnInput, stInit, stC0, fapakeC0State, APAKEState.isCorrupt,
        APAKEState.getFile, APAKEState.setFile, upsertAssoc, ProbOracleComp.sample_pure]
    have hLAF : (LAF.handle (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))).run (mkLAF sS stInit) =
        pure ((none : Option (APAKEOutput (List Bool))), mkLAF sS (stC0 pw)) := by
      have hLA : (LA.handle (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw)))).run (mkLA sS) =
          (fun a => (a, mkLA sS)) <$> ProbOracleComp.query
            (spec := protocolSpec 2 APAKEInput (APAKEOutput (List Bool))
              (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
              (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec)
            (.inl (.inl (1, .storePwdFile ⟨[]⟩ pw))) :=
        (StateT.run_lift _ _).trans (bind_pure_comp _ _)
      rw [comp_handle_run LA F, hLA]
      erw [Machine.runFrom_map, Machine.runFrom_query, hrc]
      simp only [mkLAF, mkLA, map_pure]
      rfl
    rw [comp_handle_run LAF (G κ), hLAF, Machine.runFrom_pure, map_pure]
    rfl
  rw [Machine.runFrom_bind, Machine.runFrom_query, hstep2, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  have hstep3 : Machine.closeEval ((M.handle (.inl (.inr qRead))).run (mkM sS (stC0 pw) sG0)) =
      (ProbOracleComp.runWith (fapakeC0RealStep G κ pw) (((S κ {0}).handle qRead).run sS) sG0).map
        fun x => (x.1.1, mkM x.1.2 (stC0 pw) x.2) := by
    rw [Machine.closeEval_comp_handle LAF (G κ) (.inl (.inr qRead)) (mkLAF sS (stC0 pw)) sG0]
    have hLAF : (LAF.handle (.inl (.inr qRead))).run (mkLAF sS (stC0 pw)) =
        (fun y => (y.1.1, mkLAF y.1.2 y.2)) <$>
          F.runFrom (liftNetWithG (((S κ {0}).handle qRead).run sS)) (stC0 pw) := rfl
    rw [hLAF, Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp]
    have hrun : Machine.closeEval ((F.comp (G κ)).runFrom
          (liftNetWithG (((S κ {0}).handle qRead).run sS)) (stC0 pw, sG0)) =
        (ProbOracleComp.runWith (fapakeC0RealStep G κ pw)
          (((S κ {0}).handle qRead).run sS) sG0).map fun x => (x.1, (stC0 pw, x.2)) :=
      closeEval_fapake_C0_liftNetWithG G keyLen κ pw (((S κ {0}).handle qRead).run sS) sG0
    rw [Machine.runFrom_comp] at hrun
    erw [Machine.closeEval_map] at hrun
    have hproj := congrArg (PMF.map (fun y => (y.1.1, (mkLAF y.1.2 y.2.1, y.2.2)))) hrun
    erw [PMF.map_comp, PMF.map_comp] at hproj
    exact hproj
  rw [hstep3, PMF.map_bind, PMF.bind_map]
  refine congrArg ((ProbOracleComp.runWith _ _ _).bind ·) (funext fun ⟨⟨r, sS'⟩, g⟩ => ?_)
  dsimp only [Function.comp_def]
  rcases r with _ | (nr | _) <;>
    try solve | simp [fapakeC0CheckStep, Machine.runFrom_pure, Machine.closeEval_pure]
  rcases nr with (_ | ⟨salt, rw⟩) | _ | _ | _ <;>
    try solve | simp [fapakeC0CheckStep, Machine.runFrom_pure, Machine.closeEval_pure]
  let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
  dsimp only [fapakeC0CheckStep]
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  have hstep4 : Machine.closeEval ((M.handle (.inr (envHashQ hq))).run (mkM sS' (stC0 pw) g)) =
      (Machine.closeEval (((G κ).handle (envHashQ hq)).run g)).map fun x =>
        (x.1, mkM sS' (stC0 pw) x.2) := by
    have hLA : (LA.handle (.inr (envHashQ hq))).run (mkLA sS') =
        (fun a => (a, mkLA sS')) <$> ProbOracleComp.query
          (spec := protocolSpec 2 APAKEInput (APAKEOutput (List Bool))
            (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
            (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) ⊕ₒ GSpec)
          (.inr (envHashQ hq)) :=
      (StateT.run_lift _ _).trans (bind_pure_comp _ _)
    have hLAF : (LAF.handle (.inr (envHashQ hq))).run (mkLAF sS' (stC0 pw)) =
        (fun v => (v, mkLAF sS' (stC0 pw))) <$> ProbOracleComp.query (envHashQ hq) := by
      rw [comp_handle_run LA F, hLA]
      erw [Machine.runFrom_map, Machine.runFrom_query, shareRight_handle_inr_run,
        Functor.map_map, Functor.map_map]
    rw [Machine.closeEval_comp_handle LAF (G κ) (.inr (envHashQ hq)) (mkLAF sS' (stC0 pw)) g,
      hLAF, Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
    rfl
  rw [hstep4, PMF.map_bind, PMF.bind_map]
  dsimp only [hq]
  simp [Function.comp_def, Machine.runFrom_pure, Machine.closeEval_pure, PMF.map]

/-- Parametric ideal-world offline-check upper bound: against `(fapakeUniform, G)` on `C = {0}`,
every `pS`-bounded simulator passes `globalOfflineCheckEnv` with probability at most
`pS.eval κ / 2 ^ κ + outBound` whenever `G` admits a password-tracking invariant whose fresh queries
match any fixed digest `rw` with probability at most `outBound`. -/
theorem eval_globalExec_fapake_global_offlineCheck_le {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (keyLen : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (queryPw : ιG → Option (List Bool))
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) (z : List Bool)
    (sG0 : (G κ).State) (hGinit : (G κ).init = pure sG0)
    (Inv : (G κ).State → List (List Bool) → Prop) (hInv0 : Inv sG0 [])
    (hInvStep : ∀ gq sG ws r sG', Inv sG ws →
      (r, sG') ∈ (Machine.closeEval (((G κ).handle gq).run sG)).support →
      Inv sG' (match queryPw gq with | some w => w :: ws | none => ws))
    (hInvMono : ∀ sG ws w, Inv sG ws → Inv sG (w :: ws))
    (outBound : ℝ≥0∞)
    (hInvFresh : ∀ sG ws pw salt rw, Inv sG ws → pw ∉ ws →
      let hq : PAKEtoAPAKEHashQuery := { uid := ⟨[]⟩, salt := salt, pw := pw }
      ((Machine.closeEval (((G κ).handle (envHashQ hq)).run sG)).map fun x =>
        decide (toBits hq x.1 = rw)) true ≤ outBound) :
    (GlobalExec G (fapakeUniform keyLen).toGlobalProtocol S {0}
        (globalOfflineCheckEnv envHashQ toBits) κ z).eval true ≤
      (((pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + outBound := by
  let qRead : RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ := .inr (.inl (.readPwdFile ⟨[]⟩))
  rw [eval_globalExec_fapake_C0_offlineCheck G keyLen envHashQ toBits S κ z sG0 hGinit,
    PMF.bind_apply]
  refine (tsum_le_tsum
      (g := fun sS => (S κ {0}).init.eval sS * ((((pS.eval κ : ℕ) : ℝ≥0∞) / 2 ^ κ) + outBound))
      fun sS => mul_le_mul_right ?_ _).trans ?_
  · let runB : PMF ((RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR ×
        (S κ {0}).State) × ((G κ).State × List (List Bool))) :=
      ProbOracleComp.runWith (fapakeC0BlindStep G queryPw κ)
        (((S κ {0}).handle qRead).run sS) (sG0, [])
    have hstepSupp : ∀ q g ws r g' ws',
        (r, (g', ws')) ∈ (fapakeC0BlindStep G queryPw κ q (g, ws)).support →
        ws'.length ≤ ws.length + 1 ∧ (∀ pw, pw ∈ ws → pw ∈ ws') ∧
        (Inv g ws → Inv g' ws') := by
      intro q g ws r g' ws' hm
      cases q with
      | inl nq =>
        dsimp only [fapakeC0BlindStep] at hm
        supp_cases hm
        cases (blindFapakeC0Step nq).2 with
        | none => exact ⟨Nat.le_succ _, fun _ h => h, id⟩
        | some w => exact ⟨le_rfl, fun _ h => List.mem_cons_of_mem w h, hInvMono g' ws w⟩
      | inr gq =>
        dsimp only [fapakeC0BlindStep] at hm
        supp_cases hm with ⟨⟨v, g2⟩, hm2, rfl, rfl, rfl⟩
        exact ⟨by cases queryPw gq <;> simp, fun _ h => by cases queryPw gq <;> simp [h],
          fun h0 => hInvStep gq g ws v g2 h0 hm2⟩
    have hpw_le : ∀ pw : List Bool,
        ((ProbOracleComp.runWith (fapakeC0RealStep G κ pw)
          (((S κ {0}).handle qRead).run sS) sG0).bind
          (fapakeC0CheckStep G envHashQ toBits κ pw)) true ≤
        (runB.bind fun ⟨a, g, ws⟩ =>
          if pw ∈ ws then PMF.pure true
          else fapakeC0CheckStep G envHashQ toBits κ pw (a, g)) true := fun pw =>
      runWith_le_blind_with_watched pw (fapakeC0RealStep G κ pw)
        (fapakeC0BlindStep G queryPw κ) Eq
        (fun q g ws r g' ws' hm hmem => (hstepSupp q g ws r g' ws' hm).2.1 pw hmem)
        (fun q g gB ws heq _ => by
          subst heq
          cases q with
          | inl nq =>
            by_cases hhit : nq = .inr (.offlineTestPwd ⟨[]⟩ pw)
            · subst hhit
              exact .inl fun r g' ws' hm => by
                dsimp only [fapakeC0BlindStep, blindFapakeC0Step] at hm
                supp_cases hm
                simp
            · refine .inr ⟨fun g' => (g', match (blindFapakeC0Step nq).2 with
                  | some w => w :: ws | none => ws), fun _ _ _ => rfl, ?_⟩
              have hrep : realFapakeC0Reply pw nq = (blindFapakeC0Step nq).1 := by
                rcases nq with _ | (_ | _ | _ | _ | _ | ⟨uid, pwGuess⟩ | _ | _ | _) <;> try rfl
                by_cases hu : uid = ⟨[]⟩
                · subst hu
                  simp [realFapakeC0Reply, blindFapakeC0Step, show pwGuess ≠ pw from fun h =>
                    hhit (by rw [h])]
                · simp [realFapakeC0Reply, blindFapakeC0Step, hu]
              simp [fapakeC0BlindStep, fapakeC0RealStep, hrep]
          | inr gq =>
            exact .inr ⟨fun g' => (g', match queryPw gq with | some w => w :: ws | none => ws),
              fun _ _ _ => rfl, rfl⟩)
        (((S κ {0}).handle qRead).run sS) (fapakeC0CheckStep G envHashQ toBits κ pw)
        (fun ⟨a, g, ws⟩ =>
          if pw ∈ ws then PMF.pure true else fapakeC0CheckStep G envHashQ toBits κ pw (a, g))
        (fun _ _ _ _ heq hnot => by subst heq; simp [hnot])
        (fun _ _ _ hmem => by simp [hmem]) sG0 sG0 [] rfl
    let pB : PMF (((RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR ×
        (S κ {0}).State) × (G κ).State) × List (List Bool)) :=
      runB.map fun x => ((x.1, x.2.1), x.2.2)
    have hstep_le :
        ((BitString.uniformList κ).bind fun pw =>
          (ProbOracleComp.runWith (fapakeC0RealStep G κ pw)
            (((S κ {0}).handle qRead).run sS) sG0).bind
            (fapakeC0CheckStep G envHashQ toBits κ pw)) true ≤
        ((BitString.uniformList κ).bind fun pw =>
          pB.bind fun x =>
            if pw ∈ x.2 then PMF.pure true
            else fapakeC0CheckStep G envHashQ toBits κ pw x.1) true := by
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun pw => mul_le_mul_right ?_ _
      simpa only [pB, PMF.bind_map, Function.comp_def] using hpw_le pw
    refine hstep_le.trans (bind_uniformList_blind_le κ (pS.eval κ) outBound pB
      (fapakeC0CheckStep G envHashQ toBits κ) ?_ ?_)
    · intro ⟨a, g⟩ ws hm
      dsimp only [pB] at hm
      supp_cases hm with ⟨⟨a', g', ws'⟩, hm', ⟨⟨rfl, rfl⟩, rfl⟩⟩
      simpa using runWith_watched_length_le (fapakeC0BlindStep G queryPw κ)
        (fun q g0 w0 r g1 w1 hs => (hstepSupp q g0 w0 r g1 w1 hs).1)
        (((S κ {0}).handle qRead).run sS) ((hS κ {0}).2 qRead sS) sG0 [] hm'
    · intro pw ⟨⟨r, sS'⟩, g⟩ ws hm hpw
      dsimp only [pB] at hm
      supp_cases hm with ⟨⟨a', g', ws'⟩, hm', ⟨⟨rfl, rfl⟩, rfl⟩⟩
      have hInv := runWith_invariant (fapakeC0BlindStep G queryPw κ) (fun st => Inv st.1 st.2)
        (fun q ⟨g0, w0⟩ h0 r ⟨g1, w1⟩ hs => (hstepSupp q g0 w0 r g1 w1 hs).2.2 h0)
        (((S κ {0}).handle qRead).run sS) (sG0, []) hInv0 (r, sS') (g', ws') hm'
      rcases r with _ | (nr | _) <;> try solve | simp [fapakeC0CheckStep]
      rcases nr with (_ | ⟨salt, rw⟩) | _ | _ | _ <;> try solve | simp [fapakeC0CheckStep]
      exact hInvFresh g' ws' pw salt rw hInv hpw
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Turns an eventual `1 ≤ gAdvantage + pS(κ) / 2 ^ κ + 1 / 2 ^ bits κ` lower bound for the `4`-call
offline-check environment (with `1 ≤ bits κ` eventually) into `¬ GRealizes`. -/
theorem not_gRealizes_of_offlineCheck_ge {ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec)
    (proto : GlobalProtocol 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKEGlobalNetQ PAKEtoAPAKEGlobalNetR GSpec)
    (keyLen bits : ℕ → ℕ)
    (envHashQ : PAKEtoAPAKEHashQuery → ιG) (toBits : ∀ q, GSpec (envHashQ q) → List Bool)
    (hbits : ∀ᶠ κ in Filter.atTop, 1 ≤ bits κ)
    (hge : ∀ (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
        (APAKEBackQ (List Bool)) APAKEBackR
        (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR) GSpec)
        (pS : Polynomial ℕ), S.PolyBounded pS → ∀ κ,
        (1 : ℝ≥0) ≤
          gAdvantage G proto (fapakeUniform keyLen).toGlobalProtocol
            (gDummyAdversary 2 _ _ _) S {0} (globalOfflineCheckEnv envHashQ toBits) κ [] +
          ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (1 : ℝ≥0) / (2 : ℝ≥0) ^ (bits κ)) :
    ¬ GRealizes G proto (fapakeUniform keyLen) := by
  intro hreal
  obtain ⟨S, pS, hS, hsim⟩ := hreal _ _ (gDummyAdversary 2 _ _ _) 1
    (gDummyAdversary_polyBounded 2 _ _ _)
  obtain ⟨ν, hν, hadv⟩ := hsim 4
  refine not_negligible_of_eventually_one_le (p := pS) (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_ hν
  filter_upwards [hbits] with κ hκ
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ (bits κ) := by
    calc (2 : ℝ≥0) = (2 : ℝ≥0) ^ 1 := (pow_one _).symm
      _ ≤ (2 : ℝ≥0) ^ (bits κ) := pow_le_pow_right₀ (by norm_num) hκ
  have hinv : (1 : ℝ≥0) / (2 : ℝ≥0) ^ (bits κ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  calc
    (1 : ℝ≥0) ≤
        gAdvantage G proto (fapakeUniform keyLen).toGlobalProtocol
          (gDummyAdversary 2 _ _ _) S {0} (globalOfflineCheckEnv envHashQ toBits) κ [] +
        ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (1 : ℝ≥0) / (2 : ℝ≥0) ^ (bits κ) :=
      hge S pS hS κ
    _ ≤ ν κ + ((pS.eval κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ + (1 / 2 : ℝ≥0) := by
      have ha := hadv {0} (globalOfflineCheckEnv envHashQ toBits)
        (globalOfflineCheckEnv_polyBounded _ _) κ []
      gcongr

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
