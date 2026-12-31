/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.CRS.Protocol
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Impossibility Trade-Offs for Ideal UC CRS (`fcrs`)

Original quantitative lower bounds and impossibility theorems against the two-party single-session
local ideal Common Reference String functionality `fcrs 2 sample`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/CRS.lean`) at `C = empty` without setup or
authenticated channels, in the static-corruption, call-bounded, statistical UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`).

A `PlainCRSProtocol Msg0 Msg1 CRS` pairs two local reactive party machines with independent
private initialization (no shared setup) and unauthenticated ports (`step0`, `step1`). For any
round schedule `r : Nat -> Nat`:
1. `honestCRSEnv r pred` relays `step0` and `step1` verbatim for `r kappa` rounds (external budget
   `2 * r kappa + 2`), polls both parties, and returns `pred out0 out1`.
2. `splitCRSEnv P r` drives real parties `0` and `1` against independent local clones of `party1`
   and `party0`, polls both, and accepts iff both return `some` with `c0 != c1`. Real success is
   exact `disagreeProb (honestMarg0 P kappa (r kappa)) (honestMarg1 P kappa (r kappa))`; ideal
   success against `fcrs 2 sample` is exact `0` for every simulator `S` (even unbounded).

Combining `splitCRSEnv` with three honest-run checks gives the round-independent bound
`1 - maxAtom (sample kappa).eval <= 3 * epsH + epsS` (`r = 0` suffices for asymptotic `Realizes`
against eager `fcrs`; `not_emulatesDummyWithin_fcrs` and `not_realizesWithin_fcrs` cover arbitrary
polynomial schedules `pR`).

## Honest scope and model boundaries

- `UC.EmulatesDummyWithin`, `UC.RealizesWithin`, `UC.Realizes` are statistical and call-bounded
  (unbounded local computation; no implication to computational PPT ITM UC [Canetti2020]).
- Unauthenticated-network split-execution partition at `C = empty` (no setup, no authenticated
  channels), not authenticated-channel impossibility (compare [CanettiFischlin2001], Section 3)
  or environment-dependent simulators.
- Closed witnesses: `constCRSProtocol` (`0`), `coinCRSProtocol` (2-round XOR coin flip,
  `0 < 1/2 < 1`), and `localCoinCRSProtocol` (0-round, `1/2`).

## References

* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Sec. 3.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and static corruptions.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Unpredictability and disagreement bounds -/

private theorem toNNReal_apply_le_one {α : Type} (ρ : PMF α) (x : α) :
    (ρ x).toNNReal ≤ 1 := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top ρ x), ENNReal.coe_one]
  exact PMF.coe_le_one ρ x

private theorem toNNReal_apply_le_maxAtom {CRS : Type} (ρ : PMF CRS) (c : CRS) :
    (ρ c).toNNReal ≤ maxAtom ρ :=
  le_ciSup (f := fun x => (ρ x).toNNReal)
    ⟨1, by rintro _ ⟨x, rfl⟩; exact toNNReal_apply_le_one ρ x⟩ c

private theorem maxAtom_le_one {CRS : Type} (ρ : PMF CRS) : maxAtom ρ ≤ 1 := by
  by_cases hne : Nonempty CRS
  · exact ciSup_le fun c => toNNReal_apply_le_one ρ c
  · simp [maxAtom, not_nonempty_iff.mp hne]

private theorem tsum_option_ennreal {CRS : Type} (f : Option CRS → ℝ≥0∞) :
    ∑' o : Option CRS, f o = f none + ∑' c : CRS, f (some c) := by
  rw [tsum_eq_add_tsum_ite none]
  refine congrArg (f none + ·) ?_
  have h := Function.Injective.tsum_eq (Option.some_injective CRS)
    (f := fun o : Option CRS => if o = none then 0 else f o)
    (by rintro (_ | c) hx
        · simp at hx
        · exact Set.mem_range_self c)
  exact ((tsum_congr fun x => by cases x <;> simp).trans h.symm).trans
    (tsum_congr fun _ => by simp)

private theorem someProb_eq_tsum_ennreal {CRS : Type} (μ : PMF (Option CRS)) :
    (someProb μ : ℝ≥0∞) = ∑' c : CRS, μ (some c) := by
  rw [someProb, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), PMF.map_apply, tsum_option_ennreal]
  simp

private theorem bind_eq_pure_of_support {α β : Type} (μ : PMF α) (f : α → PMF β) (b : β)
    (h : ∀ a ∈ μ.support, f a = PMF.pure b) : μ.bind f = PMF.pure b :=
  (Cslib.Probability.PMF.bind_congr_on_support μ f (fun _ => PMF.pure b) h).trans
    (PMF.bind_const μ (PMF.pure b))

private theorem disagree_add_agree_eq_mul_someProb {CRS : Type} [DecidableEq CRS]
    (μ0 μ1 : PMF (Option CRS)) :
    (disagreeProb μ0 μ1 : ℝ≥0∞) + ∑' c, μ0 (some c) * μ1 (some c) =
      (someProb μ0 : ℝ≥0∞) * (someProb μ1 : ℝ≥0∞) := by
  have hd : (disagreeProb μ0 μ1 : ℝ≥0∞) =
      ∑' c0, μ0 (some c0) * (∑' c1, if c0 ≠ c1 then μ1 (some c1) else 0) := by
    rw [disagreeProb, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
      PMF.bind_apply, tsum_option_ennreal]
    simp only [PMF.map_apply, disagreePred, reduceCtorEq, ↓reduceIte, tsum_zero, mul_zero, zero_add]
    refine tsum_congr fun c0 => congrArg (μ0 (some c0) * ·) ?_
    rw [tsum_option_ennreal]; simp only [reduceCtorEq, ↓reduceIte, zero_add]
    exact tsum_congr fun c1 => by by_cases h : c0 = c1 <;> simp [h]
  rw [hd, someProb_eq_tsum_ennreal, someProb_eq_tsum_ennreal, ← tsum_add, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun c0 => ?_
  rw [← mul_add, add_comm, tsum_eq_add_tsum_ite c0 (f := fun c1 => μ1 (some c1))]
  exact congrArg (μ0 (some c0) * ·) <| congrArg (μ1 (some c0) + ·) <|
    tsum_congr fun c1 => by by_cases h : c1 = c0 <;> simp [h, Ne.symm]

private theorem agree_tsum_le {CRS : Type} (μ0 μ1 : PMF (Option CRS)) (ρ : PMF CRS)
    {ε : ℝ≥0} (h1 : ∀ c, (μ1 (some c)).toNNReal ≤ (ρ c).toNNReal + ε) :
    ∑' c, μ0 (some c) * μ1 (some c) ≤ ((maxAtom ρ + ε : ℝ≥0) : ℝ≥0∞) := by
  have hpt (c : CRS) : μ1 (some c) ≤ ((maxAtom ρ + ε : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top μ1 (some c)), ENNReal.coe_le_coe]
    exact (h1 c).trans (by gcongr; exact toNNReal_apply_le_maxAtom ρ c)
  exact (tsum_le_tsum fun c => mul_le_mul_of_nonneg_left (hpt c) zero_le).trans <| by
    rw [ENNReal.tsum_mul_right (f := fun c => μ0 (some c))]
    refine (mul_le_mul_of_nonneg_right (?_ : ∑' c, μ0 (some c) ≤ 1) zero_le).trans_eq
      (one_mul _)
    rw [← someProb_eq_tsum_ennreal, ← ENNReal.coe_one, ENNReal.coe_le_coe]
    exact toNNReal_apply_le_one _ true

private theorem one_sub_maxAtom_le_disagreeProb_add {CRS : Type} [DecidableEq CRS]
    (μ0 μ1 : PMF (Option CRS)) (ρ : PMF CRS) {ε0 ε1 εc : ℝ≥0}
    (h0 : 1 ≤ someProb μ0 + ε0) (h1 : 1 ≤ someProb μ1 + ε1)
    (hc : ∀ c, (μ1 (some c)).toNNReal ≤ (ρ c).toNNReal + εc) :
    1 - maxAtom ρ ≤ ε0 + ε1 + εc + disagreeProb μ0 μ1 := by
  have hne : ∑' c, μ0 (some c) * μ1 (some c) ≠ ⊤ :=
    ((agree_tsum_le μ0 μ1 ρ hc).trans_lt ENNReal.coe_lt_top).ne
  have heq : (disagreeProb μ0 μ1 : ℝ) + (∑' c, μ0 (some c) * μ1 (some c)).toReal =
      (someProb μ0 : ℝ) * (someProb μ1 : ℝ) := by
    have h := congrArg ENNReal.toReal (disagree_add_agree_eq_mul_someProb μ0 μ1)
    rwa [ENNReal.toReal_add ENNReal.coe_ne_top hne, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  have hag : (∑' c, μ0 (some c) * μ1 (some c)).toReal ≤ (maxAtom ρ : ℝ) + (εc : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top (agree_tsum_le μ0 μ1 ρ hc)
    rwa [ENNReal.coe_toReal, NNReal.coe_add] at h
  have hmul : 1 - (ε0 : ℝ) - (ε1 : ℝ) ≤ (someProb μ0 : ℝ) * (someProb μ1 : ℝ) := by
    by_cases hε0 : (ε0 : ℝ) ≤ 1 <;> by_cases hε1 : (ε1 : ℝ) ≤ 1
    · have hs0 := NNReal.coe_le_coe.mpr h0; have hs1 := NNReal.coe_le_coe.mpr h1
      push_cast at hs0 hs1
      nlinarith [mul_le_mul (show 1 - (ε0 : ℝ) ≤ someProb μ0 by linarith)
        (show 1 - (ε1 : ℝ) ≤ someProb μ1 by linarith) (by linarith) (NNReal.coe_nonneg _),
        mul_nonneg (NNReal.coe_nonneg ε0) (NNReal.coe_nonneg ε1)]
    all_goals nlinarith [NNReal.coe_nonneg ε0, NNReal.coe_nonneg ε1,
      NNReal.coe_nonneg (someProb μ0), NNReal.coe_nonneg (someProb μ1)]
  refine NNReal.coe_le_coe.mp ?_
  rw [NNReal.coe_sub (maxAtom_le_one ρ)]; push_cast; linarith

/-! ### Generic ideal `fcrs` invariance for poll-both environments -/

/-- Environment that executes `pref kappa z`, polls parties `0` and `1`, and returns `pred o0 o1`.
-/
def pollBothEnv {CRS AdvQ AdvR : Type}
    (pref : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit CRS AdvQ AdvR) Unit)
    (pred : Option CRS → Option CRS → Bool) : Environment 2 Unit CRS AdvQ AdvR :=
  fun κ z => do
    let _ ← pref κ z
    let o0 ← queryParty 0 ()
    let o1 ← queryParty 1 ()
    return pred o0 o1

private theorem mem_support_pure_eq {α : Type} {a b : α} (h : a ∈ (PMF.pure b).support) :
    a = b := by
  simpa [PMF.mem_support_iff, PMF.pure_apply] using h

private theorem fcrs_runWith_preserves_crs {CRS α : Type}
    {sample : ℕ → ProbComp CRS} (κ : ℕ) (m : ProbOracleComp (netSpec _ _) α) (t : CRS)
    {x : α} {t' : CRS}
    (hx : (x, t') ∈ (ProbOracleComp.runWith
      (fun nq s => Machine.closeEval
        (((corruptRouter ∅ ((fcrs 2 sample).toProtocol κ ∅)).handle (.inr nq)).run s))
      m t).support) : t' = t := by
  induction m using OracleComp.induction generalizing t with
  | pure a => exact (Prod.mk.inj (mem_support_pure_eq hx)).2
  | query_bind nq k ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hx
    let orch : (q : RoutedNetQ 2 Unit Unit) → CRS → PMF (RoutedNetR CRS CRS × CRS) :=
      fun nq s => Machine.closeEval
        (((corruptRouter ∅ ((fcrs 2 sample).toProtocol κ ∅)).handle (.inr nq)).run s)
    obtain ⟨⟨nr, t1⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp
      ((ProbOracleComp.runWith_bind orch (OracleComp.query nq) k t) ▸ hx)
    have ht1 : t1 = t := by
      cases nq with
      | inl c =>
        have hs : ProbOracleComp.runWith orch (OracleComp.query (Sum.inl c)) t =
            (ProbComp.eval (OracleComp.query c)).map (·, t) :=
          ProbOracleComp.runWith_sample orch (OracleComp.query c) t
        rw [hs, PMF.support_map] at h1
        obtain ⟨y, _, hy⟩ := h1; exact (Prod.mk.inj hy).2.symm
      | inr nq =>
        have hq : ProbOracleComp.runWith orch (OracleComp.query (.inr nq)) t = orch nq t :=
          ProbOracleComp.runWith_query _ _ _
        rw [hq] at h1
        rcases nq with ⟨j, ⟨⟩⟩ | ⟨⟩
        · have h0 : orch (.inl (j, ())) t = PMF.pure (.inl none, t) := by
            uc_norm [orch, corruptRouter, routeNet, StateT.run]
          exact (Prod.mk.inj (mem_support_pure_eq (h0 ▸ h1))).2
        · have h0 : orch (.inr ()) t = PMF.pure (.inr t, t) := by
            uc_norm [orch, corruptRouter, routeNet, IdealFunctionality.toProtocol, fcrs, StateT.run]
          exact (Prod.mk.inj (mem_support_pure_eq (h0 ▸ h1))).2
    exact (ih nr t1 h2).trans ht1

private theorem fcrs_handle_preserves_crs {CRS AdvQ AdvR : Type}
    {sample : ℕ → ProbComp CRS} (S : ExecAdversary 2 Unit CRS Unit CRS AdvQ AdvR) (κ : ℕ)
    (q : (Fin 2 × Unit) ⊕ AdvQ) (sA : (S κ ∅).State) (crs : CRS)
    {r : execSpec 2 Unit CRS AdvQ AdvR q} {sA' : (S κ ∅).State} {crs' : CRS}
    (hmem : (r, (sA', crs')) ∈ (Machine.closeEval
      (((execMachine (fcrs 2 sample).toProtocol S κ ∅).handle q).run (sA, crs))).support) :
    crs' = crs := by
  rcases q with ⟨i, ⟨⟩⟩ | a
  · have heq : Machine.closeEval
        (((execMachine (fcrs 2 sample).toProtocol S κ ∅).handle (.inl (i, ()))).run (sA, crs)) =
        PMF.pure (some crs, (sA, crs)) := by
      uc_norm [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i),
        IdealFunctionality.toProtocol, fcrs, StateT.run]
    exact (Prod.mk.inj (Prod.mk.inj (mem_support_pure_eq (heq ▸ hmem))).2).2
  · have hstep := execMachine_handle_inr (fcrs 2 sample).toProtocol S κ ∅ a (sA, crs)
    rw [hstep, Machine.closeEval, Machine.closeProgram_map, ProbComp.eval_map,
      PMF.support_map] at hmem
    obtain ⟨⟨⟨nr, sA1⟩, crs1⟩, h1, h2⟩ := hmem
    have hcr : crs1 = crs' := by cases h2; rfl
    rw [← hcr]
    change ((nr, sA1), crs1) ∈ (Machine.closeEval ((corruptRouter ∅ ((fcrs 2 sample).toProtocol
      κ ∅)).runFrom (liftNet (((S κ ∅).handle a).run sA)) crs)).support at h1
    exact fcrs_runWith_preserves_crs κ (((S κ ∅).handle a).run sA) crs
      ((closeEval_runFrom_liftNet (corruptRouter ∅ ((fcrs 2 sample).toProtocol κ ∅))
        (((S κ ∅).handle a).run sA) crs) ▸ h1)

private theorem fcrsExec_closeEval_bind {CRS AdvQ AdvR α β : Type}
    {sample : ℕ → ProbComp CRS} (S : ExecAdversary 2 Unit CRS Unit CRS AdvQ AdvR) (κ : ℕ)
    (p : ProbOracleComp (execSpec 2 Unit CRS AdvQ AdvR) α)
    (k : α → ProbOracleComp (execSpec 2 Unit CRS AdvQ AdvR) β)
    (sA : (S κ ∅).State) (crs : CRS) :
    Machine.closeEval ((execMachine (fcrs 2 sample).toProtocol S κ ∅).runFrom (p >>= k) (sA, crs)) =
      (Machine.closeEval ((execMachine (fcrs 2 sample).toProtocol S κ ∅).runFrom p (sA, crs))).bind
        fun (x : α × (S κ ∅).State × CRS) =>
          Machine.closeEval ((execMachine (fcrs 2 sample).toProtocol S κ ∅).runFrom (k x.1) x.2) :=
  (congrArg Machine.closeEval (Machine.runFrom_bind _ _ _ _)).trans (Machine.closeEval_bind _ _)

private theorem fcrs_runFrom_preserves_crs {CRS AdvQ AdvR α : Type}
    {sample : ℕ → ProbComp CRS} (S : ExecAdversary 2 Unit CRS Unit CRS AdvQ AdvR) (κ : ℕ)
    (m : ProbOracleComp (execSpec 2 Unit CRS AdvQ AdvR) α)
    (sA : (S κ ∅).State) (crs : CRS) {x : α} {sA' : (S κ ∅).State} {crs' : CRS}
    (hmem : (x, (sA', crs')) ∈ (Machine.closeEval
      ((execMachine (fcrs 2 sample).toProtocol S κ ∅).runFrom m (sA, crs))).support) :
    crs' = crs := by
  induction m using OracleComp.induction generalizing sA crs with
  | pure a => exact (Prod.mk.inj (Prod.mk.inj (mem_support_pure_eq hmem)).2).2
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind, fcrsExec_closeEval_bind] at hmem
    obtain ⟨⟨r, ⟨sA1, crs1⟩⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    cases q with
    | inl c =>
      have hs : Machine.closeEval ((execMachine (fcrs 2 sample).toProtocol S κ ∅).runFrom
          (OracleComp.query (Sum.inl c)) (sA, crs)) =
          (ProbComp.eval (OracleComp.query c)).map
            (fun y => (y, ((sA : (S κ ∅).State), (crs : CRS)))) :=
        (congrArg Machine.closeEval
          (Machine.runFrom_sample (execMachine (fcrs 2 sample).toProtocol S κ ∅)
            (OracleComp.query c) (sA, crs))).trans (by
          rw [Machine.closeEval_map, Machine.closeEval_sample]; rfl)
      obtain ⟨y, _, hy⟩ := (PMF.support_map _ _ ▸ (hs ▸ h1 : (r, (sA1, crs1)) ∈ _))
      cases hy; exact ih r sA crs h2
    | inr q =>
      have hq : (execMachine (fcrs 2 sample).toProtocol S κ ∅).runFrom
          (OracleComp.query (Sum.inr q)) (sA, crs) =
          ((execMachine (fcrs 2 sample).toProtocol S κ ∅).handle q).run (sA, crs) :=
        Machine.runFrom_query _ _ _
      exact (ih r sA1 crs1 h2).trans (fcrs_handle_preserves_crs S κ q sA crs (hq ▸ h1))

private theorem pmf_map_fst_pure_bind2 {α β γ σ : Type} (g : σ → α) (h : σ → β) (s : σ)
    (f : α → β → γ) :
    ((PMF.pure (g s, s)).bind fun x => (PMF.pure (h x.2, x.2)).bind fun y =>
      PMF.pure (f x.1 y.1, y.2)).map Prod.fst = PMF.pure (f (g s) (h s)) := by
  simp [PMF.pure_bind, PMF.pure_map]

/-- Against `fcrs 2 sample` and **any** simulator `S` (even unbounded), every `pollBothEnv`
execution at `C = empty` yields `(sample kappa).eval.map (fun c => pred (some c) (some c))`. -/
theorem eval_exec_fcrs_pollBothEnv {CRS AdvQ AdvR : Type}
    (sample : ℕ → ProbComp CRS) (S : ExecAdversary 2 Unit CRS Unit CRS AdvQ AdvR)
    (pref : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit CRS AdvQ AdvR) Unit)
    (pred : Option CRS → Option CRS → Bool) (κ : ℕ) (z : List Bool) :
    (exec (fcrs 2 sample).toProtocol S ∅ (pollBothEnv pref pred) κ z).eval =
      (sample κ).eval.map (fun c => pred (some c) (some c)) := by
  let M := execMachine (fcrs 2 sample).toProtocol S κ ∅
  have hq (i : Fin 2) (s : M.State) :
      Machine.closeEval (M.runFrom (ProbOracleComp.query (.inl (i, ()))) s) =
        PMF.pure (some s.2, s) := by
    rcases s with ⟨sA1, c⟩
    refine (congrArg Machine.closeEval (Machine.runFrom_query M _ _)).trans ?_
    uc_norm [M, execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i),
      IdealFunctionality.toProtocol, fcrs, StateT.run]
  have hpoll (s : M.State) :
      (Machine.closeEval (M.runFrom
        (queryParty 0 () >>= fun o0 => queryParty 1 () >>= fun o1 => pure (pred o0 o1))
        s)).map Prod.fst = PMF.pure (pred (some s.2) (some s.2)) := by
    simp only [queryParty, Machine.runFrom_bind, Machine.closeEval_bind, hq,
      Machine.runFrom_pure, Machine.closeEval_pure]
    exact pmf_map_fst_pure_bind2 (fun t => some t.2) (fun t => some t.2) s pred
  have hstep (sA : (S κ ∅).State) (crs : CRS) :
      (Machine.closeEval (M.runFrom (pollBothEnv pref pred κ z) (sA, crs))).map Prod.fst =
        PMF.pure (pred (some crs) (some crs)) := by
    have hrun : (Machine.closeEval (M.runFrom (pollBothEnv pref pred κ z) (sA, crs))).map Prod.fst =
        (Machine.closeEval (M.runFrom (pref κ z) (sA, crs))).bind fun x =>
          PMF.pure (pred (some x.2.2) (some x.2.2)) := by
      have hb := (congrArg (PMF.map Prod.fst ∘ Machine.closeEval)
        (M.runFrom_bind (pref κ z)
          (fun _ => queryParty 0 () >>= fun o0 => queryParty 1 () >>= fun o1 => pure (pred o0 o1))
          (sA, crs))).trans ((congrArg (PMF.map Prod.fst) (Machine.closeEval_bind _ _)).trans
            (PMF.map_bind _ _ _))
      exact hb.trans (congrArg (PMF.bind _) <| funext fun x => hpoll x.2)
    rw [hrun]
    exact bind_eq_pure_of_support _ _ _ fun ⟨_, sA', crs'⟩ hmem => by
      rw [fcrs_runFrom_preserves_crs S κ (pref κ z) sA crs hmem]
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : M.init.eval =
      (sample κ).eval.bind fun crs => (S κ ∅).init.eval.map fun sA => (sA, crs) := by
    uc_norm [M, execMachine, Machine.comp, IdealFunctionality.toProtocol, fcrs]
  rw [show (execMachine (fcrs 2 sample).toProtocol S κ ∅).init.eval = M.init.eval from rfl, hinit]
  change (((sample κ).eval.bind fun crs => (S κ ∅).init.eval.map fun sA =>
    (sA, crs)).bind fun s => (Machine.closeEval (M.runFrom (pollBothEnv pref pred κ z) s)).map
      Prod.fst) = _
  rw [PMF.bind_bind]
  exact congrArg (PMF.bind (sample κ).eval) <| funext fun crs => by
    rw [PMF.bind_map]; exact bind_eq_pure_of_support _ _ _ fun sA _ => hstep sA crs

/-- Disagreement tests accept with exact probability `0` against `fcrs 2 sample`. -/
theorem eval_exec_fcrs_pollBothEnv_disagree {CRS AdvQ AdvR : Type} [DecidableEq CRS]
    (sample : ℕ → ProbComp CRS) (S : ExecAdversary 2 Unit CRS Unit CRS AdvQ AdvR)
    (pref : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit CRS AdvQ AdvR) Unit)
    (κ : ℕ) (z : List Bool) :
    (exec (fcrs 2 sample).toProtocol S ∅ (pollBothEnv pref disagreePred) κ z).eval =
      PMF.pure false := by
  rw [eval_exec_fcrs_pollBothEnv,
    show (fun c => disagreePred (some c) (some c)) = Function.const CRS false from
      funext fun _ => by simp [disagreePred], PMF.map_const]

/-- Output-presence tests accept with exact probability `1` against `fcrs 2 sample`. -/
theorem eval_exec_fcrs_pollBothEnv_some {CRS AdvQ AdvR : Type}
    (sample : ℕ → ProbComp CRS) (S : ExecAdversary 2 Unit CRS Unit CRS AdvQ AdvR)
    (pref : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit CRS AdvQ AdvR) Unit)
    (side : Fin 2) (κ : ℕ) (z : List Bool) :
    (exec (fcrs 2 sample).toProtocol S ∅
      (pollBothEnv pref fun o0 o1 => (if side = 0 then o0 else o1).isSome) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_fcrs_pollBothEnv]
  by_cases h : side = 0 <;> simp only [h, ↓reduceIte, Option.isSome_some]
  all_goals exact PMF.map_const _ true

/-- Point-mass tests accept with exact probability `(sample kappa).eval c` against `fcrs 2 sample`.
-/
theorem eval_exec_fcrs_pollBothEnv_eq {CRS AdvQ AdvR : Type} [DecidableEq CRS]
    (sample : ℕ → ProbComp CRS) (S : ExecAdversary 2 Unit CRS Unit CRS AdvQ AdvR)
    (pref : ℕ → List Bool → ProbOracleComp (execSpec 2 Unit CRS AdvQ AdvR) Unit)
    (c : CRS) (κ : ℕ) (z : List Bool) :
    (exec (fcrs 2 sample).toProtocol S ∅
      (pollBothEnv pref fun _ o1 => decide (o1 = some c)) κ z).eval =
      (sample κ).eval.map (fun x => decide (x = c)) := by
  rw [eval_exec_fcrs_pollBothEnv]; simp

/-! ### Query-step helpers and honest relaying environment -/

private theorem qb_exec_step {Msg0 Msg1 CRS α : Type}
    (q : (Fin 2 × Unit) ⊕ RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
    (k : crsExecSpec Msg0 Msg1 CRS q → ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) α)
    (b : ℕ) (hk : ∀ r, OracleComp.IsQueryBounded (k r) b) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (b + 1) := by
  have hq : OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := crsExecSpec Msg0 Msg1 CRS) q) 1 :=
    OracleComp.IsCostBounded.query (Sum.inr q)
  simpa [Nat.add_comm] using hq.bind hk

private theorem extQB_exec_step {Msg0 Msg1 CRS α : Type}
    (q : (Fin 2 × Unit) ⊕ RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
    (k : crsExecSpec Msg0 Msg1 CRS q → ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) α)
    (b : ℕ) (hk : ∀ r, ProbOracleComp.IsQueryBounded (k r) b) :
    ProbOracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (b + 1) := by
  simpa [Nat.add_comm] using (ProbOracleComp.IsQueryBounded.query q).bind hk

/-- Relay `r` simultaneous rounds verbatim between parties `0` and `1`. -/
def runHonestLoop {Msg0 Msg1 CRS : Type} :
    ℕ → Option Msg0 → Option Msg1 → ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) Unit
  | 0, _, _ => pure ()
  | r + 1, prev0, prev1 => do
      let r0 ← ProbOracleComp.query (spec := crsExecSpec Msg0 Msg1 CRS)
        (.inr (.inr (.step0 prev1)))
      let r1 ← ProbOracleComp.query (spec := crsExecSpec Msg0 Msg1 CRS)
        (.inr (.inr (.step1 prev0)))
      match r0, r1 with
      | .inr (.reply0 m0), .inr (.reply1 m1) => runHonestLoop r (some m0) (some m1)
      | _, _ => pure ()

/-- Honest-execution environment for round schedule `r` and output predicate `pred`. -/
def honestCRSEnv {Msg0 Msg1 CRS : Type} (r : ℕ → ℕ)
    (pred : Option CRS → Option CRS → Bool) :
    Environment 2 Unit CRS (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
      (RoutedNetR CRS (CRSNetR Msg0 Msg1)) :=
  pollBothEnv (fun κ _ => runHonestLoop (r κ) none none) pred

private theorem isQueryBounded_runHonestLoop {Msg0 Msg1 CRS : Type} (r : ℕ)
    (prev0 : Option Msg0) (prev1 : Option Msg1) :
    OracleComp.IsQueryBounded (runHonestLoop (CRS := CRS) r prev0 prev1) (2 * r) := by
  induction r generalizing prev0 prev1 with
  | zero => exact .pure _ 0
  | succ r ih =>
    refine (qb_exec_step _ _ (2 * r + 1) fun r0 =>
      qb_exec_step _ _ (2 * r) fun r1 => ?_).mono (by omega)
    rcases r0 with _ | (_ | m0) <;> rcases r1 with _ | (_ | m1)
    all_goals first | exact ih _ _ | exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

private theorem isQueryBounded_pollBothEnv {Msg0 Msg1 CRS : Type}
    {pref : ℕ → List Bool → ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) Unit}
    {pred : Option CRS → Option CRS → Bool} {κ b : ℕ} {z : List Bool}
    (hp : OracleComp.IsQueryBounded (pref κ z) b) :
    OracleComp.IsQueryBounded (pollBothEnv pref pred κ z) (b + 2) :=
  hp.bind (m := 2) fun _ =>
    qb_exec_step _ _ 1 fun _ => qb_exec_step _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Total call budget `2 * r kappa + 2` for `honestCRSEnv r pred`. -/
theorem isQueryBounded_honestCRSEnv {Msg0 Msg1 CRS : Type} (r : ℕ → ℕ)
    (pred : Option CRS → Option CRS → Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (honestCRSEnv (Msg0 := Msg0) (Msg1 := Msg1) r pred κ z)
      (2 * r κ + 2) :=
  isQueryBounded_pollBothEnv (isQueryBounded_runHonestLoop (r κ) none none)

/-- External query budget `2 * r kappa + 2` for `honestCRSEnv r pred` (for `UC.TypedPush`). -/
theorem isExtQueryBounded_honestCRSEnv {Msg0 Msg1 CRS : Type} (r : ℕ → ℕ)
    (pred : Option CRS → Option CRS → Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestCRSEnv (Msg0 := Msg0) (Msg1 := Msg1) r pred κ z)
      (2 * r κ + 2) :=
  (isQueryBounded_honestCRSEnv r pred κ z).of_le fun q => by cases q <;> simp

/-- Polynomial call budget `2 * pR + 2` for `honestCRSEnv`. -/
theorem honestCRSEnv_polyBounded {Msg0 Msg1 CRS : Type} {pR : Polynomial ℕ}
    (pred : Option CRS → Option CRS → Bool) :
    (honestCRSEnv (Msg0 := Msg0) (Msg1 := Msg1) (fun κ => pR.eval κ) pred).PolyBounded
      (2 * pR + 2) := fun κ z =>
  (isQueryBounded_honestCRSEnv _ pred κ z).mono (by simp [Polynomial.eval_add, Polynomial.eval_mul])

private theorem crsRouter_closeEval_bind {Msg0 Msg1 CRS α β : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ : ℕ)
    (p : ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) α)
    (k : α → ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) β)
    (st : P.party0.State × P.party1.State) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom (p >>= k) st) =
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom p st)).bind
        fun (x : α × P.party0.State × P.party1.State) =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom (k x.1) x.2) :=
  (congrArg Machine.closeEval (Machine.runFrom_bind _ _ _ _)).trans (Machine.closeEval_bind _ _)

private theorem closeEval_step0 {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ : ℕ) (m1 : Option Msg1)
    (s0 : P.party0.State) (s1 : P.party1.State) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (ProbOracleComp.query (.inr (.inr (.step0 m1)))) (s0, s1)) =
      (P.party0.step κ s0 m1).eval.map fun p =>
        ((Sum.inr (CRSNetR.reply0 p.1) : RoutedNetR CRS (CRSNetR Msg0 Msg1)),
          (p.2, s1)) := by
  refine (congrArg Machine.closeEval (Machine.runFrom_query _ _ _)).trans ?_
  rw [corruptRouter_handle_inr_inr]
  have h : Machine.closeEval (ProbOracleComp.sample
      ((fun p => (CRSNetR.reply0 (Msg1 := Msg1) p.1, (p.2, s1))) <$> P.party0.step κ s0 m1) >>=
      fun x : CRSNetR Msg0 Msg1 × P.party0.State × P.party1.State =>
        pure (Sum.inr (α := Option CRS) x.1, x.2)) =
      (P.party0.step κ s0 m1).eval.map fun p =>
        ((Sum.inr (CRSNetR.reply0 p.1) : RoutedNetR CRS (CRSNetR Msg0 Msg1)),
          (p.2, s1)) := by
    rw [Machine.closeEval_bind, Machine.closeEval_sample, ProbComp.eval_map, PMF.bind_map]
    simp only [Machine.closeEval_pure]; rfl
  exact h

private theorem closeEval_step1 {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ : ℕ) (m0 : Option Msg0)
    (s0 : P.party0.State) (s1 : P.party1.State) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (ProbOracleComp.query (.inr (.inr (.step1 m0)))) (s0, s1)) =
      (P.party1.step κ s1 m0).eval.map fun p =>
        ((Sum.inr (CRSNetR.reply1 p.1) : RoutedNetR CRS (CRSNetR Msg0 Msg1)),
          (s0, p.2)) := by
  refine (congrArg Machine.closeEval (Machine.runFrom_query _ _ _)).trans ?_
  rw [corruptRouter_handle_inr_inr]
  have h : Machine.closeEval (ProbOracleComp.sample
      ((fun p => (CRSNetR.reply1 (Msg0 := Msg0) p.1, (s0, p.2))) <$> P.party1.step κ s1 m0) >>=
      fun x : CRSNetR Msg0 Msg1 × P.party0.State × P.party1.State =>
        pure (Sum.inr (α := Option CRS) x.1, x.2)) =
      (P.party1.step κ s1 m0).eval.map fun p =>
        ((Sum.inr (CRSNetR.reply1 p.1) : RoutedNetR CRS (CRSNetR Msg0 Msg1)),
          (s0, p.2)) := by
    rw [Machine.closeEval_bind, Machine.closeEval_sample, ProbComp.eval_map, PMF.bind_map]
    simp only [Machine.closeEval_pure]; rfl
  exact h

private theorem closeEval_pollBoth_real {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ : ℕ) (pred : Option CRS → Option CRS → Bool)
    (s0 : P.party0.State) (s1 : P.party1.State) :
    (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (queryParty 0 () >>= fun o0 => queryParty 1 () >>= fun o1 => pure (pred o0 o1))
      (s0, s1))).map Prod.fst =
      PMF.pure (pred (P.party0.output κ s0) (P.party1.output κ s1)) := by
  uc_norm [queryParty, corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _),
    PlainCRSProtocol.toProtocol, StateT.run]

private theorem pmf_bind_map' {α β γ : Type} (f : α → β) (p : PMF α) (g : β → PMF γ) :
    (p.map f).bind g = p.bind fun a => g (f a) := PMF.bind_map p f g

private theorem closeEval_runHonestLoop {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ r : ℕ)
    (s0 : P.party0.State) (s1 : P.party1.State) (prev0 : Option Msg0) (prev1 : Option Msg1) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (runHonestLoop r prev0 prev1) (s0, s1)) =
      (runPair P κ r s0 s1 prev0 prev1).eval.map fun st => ((), st) := by
  induction r generalizing s0 s1 prev0 prev1 with
  | zero => uc_norm [runHonestLoop, runPair]
  | succ r ih =>
    rw [runHonestLoop, crsRouter_closeEval_bind, closeEval_step0]
    refine (pmf_bind_map' _ _ _).trans ?_
    rw [runPair, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) <| funext fun ⟨m0, s0'⟩ => ?_
    refine (crsRouter_closeEval_bind P κ _ _ (s0', s1)).trans ?_
    rw [closeEval_step1]
    refine (pmf_bind_map' _ _ _).trans ?_
    rw [ProbComp.eval_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) <| funext fun ⟨m1, s1'⟩ => ih s0' s1' (some m0) (some m1)

/-- Exact real evaluation of `honestCRSEnv r pred` with `dummyAdversary` at `C = empty`. -/
theorem eval_exec_real_honestCRSEnv {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (r : ℕ → ℕ)
    (pred : Option CRS → Option CRS → Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
        (RoutedNetR CRS (CRSNetR Msg0 Msg1))) ∅ (honestCRSEnv r pred) κ z).eval =
      (honestRun P κ (r κ)).eval.map fun p => pred p.1 p.2 := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hinit : (corruptRouter ∅ (P.toProtocol κ ∅)).init.eval =
      (P.party0.init κ).eval.bind fun s0 =>
        (P.party1.init κ).eval.map fun s1 => ((s0, s1) : P.party0.State × P.party1.State) := by
    uc_norm [corruptRouter, PlainCRSProtocol.toProtocol]
  rw [hinit]
  change (((P.party0.init κ).eval.bind fun s0 =>
    (P.party1.init κ).eval.map fun s1 => (s0, s1)).bind fun st =>
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (honestCRSEnv r pred κ z) st)).map Prod.fst) = _
  simp only [honestRun, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map,
    PMF.pure_map, PMF.bind_bind]
  refine congrArg (PMF.bind (P.party0.init κ).eval) <| funext fun s0 =>
    congrArg (PMF.bind (P.party1.init κ).eval) <| funext fun s1 => ?_
  change (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
    (runHonestLoop (r κ) none none >>= fun _ =>
      queryParty 0 () >>= fun o0 => queryParty 1 () >>= fun o1 => pure (pred o0 o1))
    (s0, s1))).map Prod.fst = _
  rw [crsRouter_closeEval_bind, closeEval_runHonestLoop]
  refine (congrArg (PMF.map Prod.fst) (PMF.bind_map _ _ _)).trans ?_
  rw [PMF.map_bind]
  exact congrArg (PMF.bind (runPair P κ (r κ) s0 s1 none none).eval) <|
    funext fun ⟨s0', s1'⟩ => closeEval_pollBoth_real P κ pred s0' s1'

/-! ### Split-execution partition environment -/

/-- Session A of the split-execution attack: drive real party `0` against a local copy of `1`. -/
def runSplitA {Msg0 Msg1 CRS : Type} (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ : ℕ) :
    ℕ → P.party1.State → Option Msg0 → Option Msg1 →
    ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) Unit
  | 0, _, _, _ => pure ()
  | r + 1, s1', prev0, prev1 => do
      let rep ← ProbOracleComp.query (spec := crsExecSpec Msg0 Msg1 CRS)
        (.inr (.inr (.step0 prev1)))
      let (m1', s1'') ← ProbOracleComp.sample (P.party1.step κ s1' prev0)
      match rep with
      | .inr (.reply0 m0) => runSplitA P κ r s1'' (some m0) (some m1')
      | _ => pure ()

/-- Session B of the split-execution attack: drive real party `1` against a local copy of `0`. -/
def runSplitB {Msg0 Msg1 CRS : Type} (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ : ℕ) :
    ℕ → P.party0.State → Option Msg0 → Option Msg1 →
    ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) Unit
  | 0, _, _, _ => pure ()
  | r + 1, s0', prev0, prev1 => do
      let (m0', s0'') ← ProbOracleComp.sample (P.party0.step κ s0' prev1)
      let rep ← ProbOracleComp.query (spec := crsExecSpec Msg0 Msg1 CRS)
        (.inr (.inr (.step1 prev0)))
      match rep with
      | .inr (.reply1 m1) => runSplitB P κ r s0'' (some m0') (some m1)
      | _ => pure ()

/-- Prefix of `splitCRSEnv`: sample independent local clones `(s0', s1')` and run both split
sessions independently for `r kappa` rounds. -/
def splitPrefix {Msg0 Msg1 CRS : Type} (P : PlainCRSProtocol Msg0 Msg1 CRS)
    (r : ℕ → ℕ) (κ : ℕ) (_ : List Bool) : ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) Unit := do
  let s1' ← ProbOracleComp.sample (P.party1.init κ)
  let s0' ← ProbOracleComp.sample (P.party0.init κ)
  runSplitA P κ (r κ) s1' none none
  runSplitB P κ (r κ) s0' none none

/-- Split-execution partition environment for `PlainCRSProtocol`: runs party `0` and party `1`
against independent local counterparties and accepts iff both output `some` with distinct values.
-/
def splitCRSEnv {Msg0 Msg1 CRS : Type} [DecidableEq CRS]
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (r : ℕ → ℕ) :
    Environment 2 Unit CRS (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
      (RoutedNetR CRS (CRSNetR Msg0 Msg1)) :=
  pollBothEnv (splitPrefix P r) disagreePred

private theorem isQueryBounded_runSplitA {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) {κ r bS1 : ℕ}
    (hS1 : ∀ s1 m0, (P.party1.step κ s1 m0).IsQueryBounded bS1)
    (s1' : P.party1.State) (prev0 : Option Msg0) (prev1 : Option Msg1) :
    OracleComp.IsQueryBounded (runSplitA P κ r s1' prev0 prev1) (r * (bS1 + 1)) := by
  induction r generalizing s1' prev0 prev1 with
  | zero => rw [Nat.zero_mul]; exact OracleComp.IsCostBounded.pure _ 0
  | succ r ih =>
    refine (qb_exec_step _ _ (bS1 + r * (bS1 + 1)) fun rep => ?_).mono
      (by rw [Nat.succ_mul]; omega)
    refine (Machine.isQueryBounded_sample (hS1 s1' prev0)).bind
      (m := r * (bS1 + 1)) fun ⟨m1', s1''⟩ => ?_
    rcases rep with _ | (_ | m0)
    all_goals
      first | exact ih _ _ _ | exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

private theorem isQueryBounded_runSplitB {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) {κ r bS0 : ℕ}
    (hS0 : ∀ s0 m1, (P.party0.step κ s0 m1).IsQueryBounded bS0)
    (s0' : P.party0.State) (prev0 : Option Msg0) (prev1 : Option Msg1) :
    OracleComp.IsQueryBounded (runSplitB P κ r s0' prev0 prev1) (r * (bS0 + 1)) := by
  induction r generalizing s0' prev0 prev1 with
  | zero => rw [Nat.zero_mul]; exact OracleComp.IsCostBounded.pure _ 0
  | succ r ih =>
    refine ((Machine.isQueryBounded_sample (hS0 s0' prev1)).bind
      (m := r * (bS0 + 1) + 1) fun ⟨m0', s0''⟩ =>
        qb_exec_step _ _ (r * (bS0 + 1)) fun rep => ?_).mono (by rw [Nat.succ_mul]; omega)
    rcases rep with _ | (_ | m1)
    all_goals
      first | exact ih _ _ _ | exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- Total call budget for `splitCRSEnv P r` (counting private samples and external queries). -/
theorem isQueryBounded_splitCRSEnv {Msg0 Msg1 CRS : Type} [DecidableEq CRS]
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (r : ℕ → ℕ) {κ bI0 bI1 bS0 bS1 : ℕ} (z : List Bool)
    (hI0 : (P.party0.init κ).IsQueryBounded bI0)
    (hI1 : (P.party1.init κ).IsQueryBounded bI1)
    (hS0 : ∀ s0 m1, (P.party0.step κ s0 m1).IsQueryBounded bS0)
    (hS1 : ∀ s1 m0, (P.party1.step κ s1 m0).IsQueryBounded bS1) :
    OracleComp.IsQueryBounded (splitCRSEnv P r κ z)
      (bI0 + bI1 + r κ * (bS0 + bS1 + 2) + 2) := by
  refine isQueryBounded_pollBothEnv ?_
  refine ((Machine.isQueryBounded_sample hI1).bind
    (m := bI0 + (r κ * (bS1 + 1) + r κ * (bS0 + 1))) fun s1' =>
    (Machine.isQueryBounded_sample hI0).bind
      (m := r κ * (bS1 + 1) + r κ * (bS0 + 1)) fun s0' =>
      (isQueryBounded_runSplitA P hS1 s1' none none).bind fun _ =>
        isQueryBounded_runSplitB P hS0 s0' none none).mono (by ring_nf; omega)

private theorem isExtQueryBounded_runSplitA {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ r : ℕ)
    (s1' : P.party1.State) (prev0 : Option Msg0) (prev1 : Option Msg1) :
    ProbOracleComp.IsQueryBounded (runSplitA P κ r s1' prev0 prev1) r := by
  induction r generalizing s1' prev0 prev1 with
  | zero => exact OracleComp.IsCostBounded.pure _ 0
  | succ r ih =>
    refine extQB_exec_step _ _ r fun rep =>
      ((ProbOracleComp.IsQueryBounded.sample (P.party1.step κ s1' prev0)).bind
        (m := r) fun ⟨m1', s1''⟩ => ?_).mono (by omega)
    rcases rep with _ | (_ | m0)
    all_goals
      first | exact ih _ _ _ | exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

private theorem isExtQueryBounded_runSplitB {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ r : ℕ)
    (s0' : P.party0.State) (prev0 : Option Msg0) (prev1 : Option Msg1) :
    ProbOracleComp.IsQueryBounded (runSplitB P κ r s0' prev0 prev1) r := by
  induction r generalizing s0' prev0 prev1 with
  | zero => exact OracleComp.IsCostBounded.pure _ 0
  | succ r ih =>
    refine ((ProbOracleComp.IsQueryBounded.sample (P.party0.step κ s0' prev1)).bind
      (m := r + 1) fun ⟨m0', s0''⟩ => extQB_exec_step _ _ r fun rep => ?_).mono (by omega)
    rcases rep with _ | (_ | m1)
    all_goals
      first | exact ih _ _ _ | exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- External query budget `2 * r kappa + 2` for `splitCRSEnv P r` (independent of local sampling).
-/
theorem isExtQueryBounded_splitCRSEnv {Msg0 Msg1 CRS : Type} [DecidableEq CRS]
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (r : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (splitCRSEnv P r κ z) (2 * r κ + 2) := by
  have hsp : splitCRSEnv P r κ z =
      (ProbOracleComp.sample (P.party1.init κ) >>= fun s1' =>
        ProbOracleComp.sample (P.party0.init κ) >>= fun s0' =>
          runSplitA P κ (r κ) s1' none none >>= fun _ =>
            runSplitB P κ (r κ) s0' none none >>= fun _ =>
              queryParty 0 () >>= fun o0 => queryParty 1 () >>= fun o1 =>
                pure (disagreePred o0 o1)) := by
    simp [splitCRSEnv, pollBothEnv, splitPrefix, bind_assoc]
  rw [hsp]
  exact ((ProbOracleComp.IsQueryBounded.sample _).bind (m := 2 * r κ + 2) fun s1' =>
    ((ProbOracleComp.IsQueryBounded.sample _).bind (m := 2 * r κ + 2) fun s0' =>
      ((isExtQueryBounded_runSplitA P κ (r κ) s1' none none).bind (m := r κ + 2) fun _ =>
        ((isExtQueryBounded_runSplitB P κ (r κ) s0' none none).bind (m := 2) fun _ =>
          extQB_exec_step _ _ 1 fun _ => extQB_exec_step _ _ 0 fun _ => .pure _ 0).mono
          (by omega)).mono (by omega)).mono (by omega)).mono (by omega)

/-- Polynomial call budget for `splitCRSEnv`. -/
theorem splitCRSEnv_polyBounded {Msg0 Msg1 CRS : Type} [DecidableEq CRS]
    (P : PlainCRSProtocol Msg0 Msg1 CRS) {pI0 pI1 pS0 pS1 pR : Polynomial ℕ}
    (hI0 : ∀ κ, (P.party0.init κ).IsQueryBounded (pI0.eval κ))
    (hI1 : ∀ κ, (P.party1.init κ).IsQueryBounded (pI1.eval κ))
    (hS0 : ∀ κ s0 m1, (P.party0.step κ s0 m1).IsQueryBounded (pS0.eval κ))
    (hS1 : ∀ κ s1 m0, (P.party1.step κ s1 m0).IsQueryBounded (pS1.eval κ)) :
    (splitCRSEnv P (fun κ => pR.eval κ)).PolyBounded
      (pI0 + pI1 + pR * (pS0 + pS1 + 2) + 2) := fun κ z =>
  (isQueryBounded_splitCRSEnv P _ z (hI0 κ) (hI1 κ) (hS0 κ) (hS1 κ)).mono (by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]; omega)

private theorem closeEval_sample_runFrom {Msg0 Msg1 CRS α β : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ : ℕ) (p : ProbComp α)
    (k : α → ProbOracleComp (crsExecSpec Msg0 Msg1 CRS) β)
    (s : P.party0.State × P.party1.State) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (ProbOracleComp.sample p >>= k) s) =
      p.eval.bind fun a => Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (k a) s) := by
  have hs : Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (ProbOracleComp.sample p) s) = p.eval.map (·, s) :=
    (congrArg Machine.closeEval (Machine.runFrom_sample _ _ _)).trans (by
      rw [Machine.closeEval_map, Machine.closeEval_sample]; rfl)
  rw [crsRouter_closeEval_bind, hs]; exact PMF.bind_map _ _ _

private theorem closeEval_runSplitA {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ r : ℕ)
    (s0 : P.party0.State) (s1 s1' : P.party1.State) (prev0 : Option Msg0) (prev1 : Option Msg1) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (runSplitA P κ r s1' prev0 prev1) (s0, s1)) =
      (runPair P κ r s0 s1' prev0 prev1).eval.map fun (s0', _) => ((), (s0', s1)) := by
  induction r generalizing s0 s1 s1' prev0 prev1 with
  | zero => uc_norm [runSplitA, runPair]
  | succ r ih =>
    rw [runSplitA, crsRouter_closeEval_bind, closeEval_step0]
    refine (PMF.bind_map _ _ _).trans ?_
    rw [runPair, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) <| funext fun ⟨m0, s0'⟩ => ?_
    change Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (ProbOracleComp.sample (P.party1.step κ s1' prev0) >>= fun p1 =>
        runSplitA P κ r p1.2 (some m0) (some p1.1)) (s0', s1)) = _
    rw [closeEval_sample_runFrom, ProbComp.eval_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) <| funext fun ⟨m1', s1''⟩ => ih s0' s1 s1'' (some m0) (some m1')

private theorem closeEval_runSplitB {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (κ r : ℕ)
    (s0 s0' : P.party0.State) (s1 : P.party1.State) (prev0 : Option Msg0) (prev1 : Option Msg1) :
    Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (runSplitB P κ r s0' prev0 prev1) (s0, s1)) =
      (runPair P κ r s0' s1 prev0 prev1).eval.map fun (_, s1') => ((), (s0, s1')) := by
  induction r generalizing s0 s0' s1 prev0 prev1 with
  | zero => uc_norm [runSplitB, runPair]
  | succ r ih =>
    rw [runSplitB, closeEval_sample_runFrom, runPair, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind (P.party0.step κ s0' prev1).eval) <| funext fun ⟨m0', s0''⟩ => ?_
    rw [crsRouter_closeEval_bind, closeEval_step1]
    refine (PMF.bind_map _ _ _).trans ?_
    rw [ProbComp.eval_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) <| funext fun ⟨m1, s1'⟩ => ih s0 s0'' s1' (some m0') (some m1)

private theorem split_reorder {α β γ δ : Type} (μ0 : PMF α) (μ1 : PMF β)
    (f : α → β → PMF γ) (g : α → β → PMF δ) (h : γ → δ → Bool) :
    (μ0.bind fun a => μ1.bind fun b => μ1.bind fun b' => μ0.bind fun a' =>
      (f a b').bind fun x => (g a' b).map fun y => h x y) =
    (μ0.bind fun a => μ1.bind fun b' => f a b').bind fun x =>
      (μ0.bind fun a' => μ1.bind fun b => g a' b).map fun y => h x y := by
  simp only [PMF.bind_bind, PMF.map_bind]
  refine congrArg (PMF.bind μ0) <| funext fun a => by
    rw [PMF.bind_comm μ1 μ1]; refine congrArg (PMF.bind μ1) <| funext fun b' => by
      rw [PMF.bind_comm μ1 μ0]; conv_lhs => arg 2; ext a'; rw [PMF.bind_comm μ1 (f a b')]
      rw [PMF.bind_comm μ0 (f a b')]

/-- Exact real evaluation of `splitCRSEnv P r` with `dummyAdversary` at `C = empty`. -/
theorem eval_exec_real_splitCRSEnv {Msg0 Msg1 CRS : Type} [DecidableEq CRS]
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (r : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
        (RoutedNetR CRS (CRSNetR Msg0 Msg1))) ∅ (splitCRSEnv P r) κ z).eval =
      (honestMarg0 P κ (r κ)).bind fun o0 =>
        (honestMarg1 P κ (r κ)).map fun o1 => disagreePred o0 o1 := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hinit : (corruptRouter ∅ (P.toProtocol κ ∅)).init.eval =
      (P.party0.init κ).eval.bind fun s0 =>
        (P.party1.init κ).eval.map fun s1 => ((s0, s1) : P.party0.State × P.party1.State) := by
    uc_norm [corruptRouter, PlainCRSProtocol.toProtocol]
  rw [hinit]
  change (((P.party0.init κ).eval.bind fun s0 =>
    (P.party1.init κ).eval.map fun s1 => (s0, s1)).bind fun st =>
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (splitCRSEnv P r κ z) st)).map Prod.fst) = _
  have hbody (s0 : P.party0.State) (s1 : P.party1.State) :
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (splitCRSEnv P r κ z) (s0, s1))).map Prod.fst =
      (P.party1.init κ).eval.bind fun s1' => (P.party0.init κ).eval.bind fun s0' =>
        (runPair P κ (r κ) s0 s1' none none).eval.bind fun pA =>
          (runPair P κ (r κ) s0' s1 none none).eval.map fun pB =>
            disagreePred (P.party0.output κ pA.1) (P.party1.output κ pB.2) := by
    have hsp : splitCRSEnv P r κ z = (ProbOracleComp.sample (P.party1.init κ) >>= fun s1' =>
      ProbOracleComp.sample (P.party0.init κ) >>= fun s0' =>
        runSplitA P κ (r κ) s1' none none >>= fun _ => runSplitB P κ (r κ) s0' none none >>=
          fun _ => queryParty 0 () >>= fun o0 => queryParty 1 () >>= fun o1 =>
            pure (disagreePred o0 o1)) := by
      simp [splitCRSEnv, pollBothEnv, splitPrefix, bind_assoc]
    rw [hsp, closeEval_sample_runFrom, PMF.map_bind]
    refine congrArg (PMF.bind _) <| funext fun s1' => by
      rw [closeEval_sample_runFrom, PMF.map_bind]
      refine congrArg (PMF.bind _) <| funext fun s0' => by
        rw [crsRouter_closeEval_bind, closeEval_runSplitA]
        refine (congrArg (PMF.map Prod.fst) (PMF.bind_map _ _ _)).trans ?_
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) <| funext fun ⟨sA, _⟩ => by
          change (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (runSplitB P κ (r κ) s0' none none >>= fun _ =>
              queryParty 0 () >>= fun o0 => queryParty 1 () >>= fun o1 =>
                pure (disagreePred o0 o1)) (sA, s1))).map Prod.fst = _
          rw [crsRouter_closeEval_bind, closeEval_runSplitB]
          refine (congrArg (PMF.map Prod.fst) (PMF.bind_map _ _ _)).trans ?_
          rw [PMF.map_bind]
          exact congrArg (PMF.bind _) <| funext fun ⟨_, sB⟩ =>
            closeEval_pollBoth_real P κ disagreePred sA sB
  simp only [PMF.bind_bind, PMF.bind_map, hbody]
  simpa only [honestMarg0, honestMarg1, honestRun, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.bind_pure, PMF.map_comp,
    Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind] using
    split_reorder (P.party0.init κ).eval (P.party1.init κ).eval
      (fun s0 s1' => (runPair P κ (r κ) s0 s1' none none).eval.map fun pA => P.party0.output κ pA.1)
      (fun s0' s1 => (runPair P κ (r κ) s0' s1 none none).eval.map fun pB => P.party1.output κ pB.2)
      disagreePred

/-- Real success probability of `splitCRSEnv P r` equals `disagreeProb` of the honest marginals. -/
theorem succProbability_exec_real_splitCRSEnv {Msg0 Msg1 CRS : Type} [DecidableEq CRS]
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (r : ℕ → ℕ) (κ : ℕ) (z : List Bool) :
    Game.succProbability (exec P.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
        (RoutedNetR CRS (CRSNetR Msg0 Msg1))) ∅ (splitCRSEnv P r) κ z).eval =
      disagreeProb (honestMarg0 P κ (r κ)) (honestMarg1 P κ (r κ)) := by
  rw [eval_exec_real_splitCRSEnv, disagreeProb]

/-! ### Quantitative trade-offs and plain-model UC impossibility against `fcrs` -/

/-- Exact split-execution advantage lower bound against `fcrs 2 sample` for every simulator `S`. -/
theorem disagreeProb_le_advantage_split {Msg0 Msg1 CRS : Type} [DecidableEq CRS]
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS) (r : ℕ → ℕ)
    (S : ExecAdversary 2 Unit CRS Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)))
    (κ : ℕ) (z : List Bool) :
    disagreeProb (honestMarg0 P κ (r κ)) (honestMarg1 P κ (r κ)) ≤
      advantage P.toProtocol (fcrs 2 sample).toProtocol
        (dummyAdversary 2 (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
          (RoutedNetR CRS (CRSNetR Msg0 Msg1))) S ∅ (splitCRSEnv P r) κ z := by
  rw [advantage, show (exec (fcrs 2 sample).toProtocol S ∅ (splitCRSEnv P r) κ z).eval =
    PMF.pure false from eval_exec_fcrs_pollBothEnv_disagree sample S (splitPrefix P r) κ z,
    Game.advantage_pure_false, succProbability_exec_real_splitCRSEnv]

/-- **Quantitative Plain-Model Trade-Off against `fcrs`:** if every `honestCRSEnv` check has
advantage at most `epsH` and `splitCRSEnv` has advantage at most `epsS` against `S` at `C = empty`,
then `1 - maxAtom (sample kappa).eval <= 3 * epsH + epsS`. -/
theorem one_sub_maxAtom_le_advantages {Msg0 Msg1 CRS : Type} [DecidableEq CRS]
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS) (r : ℕ → ℕ)
    (S : ExecAdversary 2 Unit CRS Unit CRS
      (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1)) (RoutedNetR CRS (CRSNetR Msg0 Msg1)))
    (κ : ℕ) (z : List Bool) {εH εS : ℝ≥0}
    (hH : ∀ pred, advantage P.toProtocol (fcrs 2 sample).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
        (RoutedNetR CRS (CRSNetR Msg0 Msg1))) S ∅ (honestCRSEnv r pred) κ z ≤ εH)
    (hS : advantage P.toProtocol (fcrs 2 sample).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 Unit (CRSNetQ Msg0 Msg1))
        (RoutedNetR CRS (CRSNetR Msg0 Msg1))) S ∅ (splitCRSEnv P r) κ z ≤ εS) :
    1 - maxAtom (sample κ).eval ≤ 3 * εH + εS := by
  have hsome (side : Fin 2) :
      1 ≤ someProb (if side = 0 then honestMarg0 P κ (r κ) else honestMarg1 P κ (r κ)) + εH := by
    have hbd := hH (fun o0 o1 => (if side = 0 then o0 else o1).isSome)
    rw [advantage, eval_exec_real_honestCRSEnv, show (exec (fcrs 2 sample).toProtocol S ∅
      (honestCRSEnv r fun o0 o1 => (if side = 0 then o0 else o1).isSome) κ z).eval = PMF.pure true
      from eval_exec_fcrs_pollBothEnv_some sample S _ side κ z,
      Game.advantage_pure_true, Game.failProbability_eq] at hbd
    have heq : Game.succProbability ((honestRun P κ (r κ)).eval.map
        fun p => (if side = 0 then p.1 else p.2).isSome) =
        someProb (if side = 0 then honestMarg0 P κ (r κ) else honestMarg1 P κ (r κ)) := by
      by_cases hs : side = 0 <;>
        simp [hs, someProb, honestMarg0, honestMarg1, Game.succProbability, PMF.map_comp]
    rw [heq] at hbd
    have hreal := NNReal.coe_le_coe.mpr hbd
    have hle1 : someProb (if side = 0 then honestMarg0 P κ (r κ) else honestMarg1 P κ (r κ)) ≤ 1 :=
      toNNReal_apply_le_one _ true
    rw [NNReal.coe_sub hle1] at hreal
    exact NNReal.coe_le_coe.mp (by push_cast at hreal ⊢; linarith)
  have hpt (c : CRS) :
      (honestMarg1 P κ (r κ) (some c)).toNNReal ≤ ((sample κ).eval c).toNNReal + εH := by
    have hbd := hH (fun _ o1 => decide (o1 = some c))
    rw [advantage, eval_exec_real_honestCRSEnv, show (exec (fcrs 2 sample).toProtocol S ∅
      (honestCRSEnv r fun _ o1 => decide (o1 = some c)) κ z).eval =
      (sample κ).eval.map (fun x => decide (x = c)) from
      eval_exec_fcrs_pollBothEnv_eq sample S _ c κ z] at hbd
    have h1 := Game.succProbability_le_add_of_advantage_le hbd
    have hm1 : Game.succProbability ((honestRun P κ (r κ)).eval.map
        fun p => decide (p.2 = some c)) = (honestMarg1 P κ (r κ) (some c)).toNNReal := by
      rw [Game.succProbability, honestMarg1]; refine congrArg ENNReal.toNNReal ?_
      rw [PMF.map_apply, PMF.map_apply]
      exact tsum_congr fun p => by by_cases h : p.2 = some c <;> simp [h, Ne.symm]
    have hsc : Game.succProbability ((sample κ).eval.map fun x => decide (x = c)) =
        ((sample κ).eval c).toNNReal := by
      rw [Game.succProbability]; refine congrArg ENNReal.toNNReal ?_
      rw [PMF.map_apply, tsum_eq_single c (fun x hx => by simp [hx])]; simp
    rwa [hm1, hsc] at h1
  have hmain := one_sub_maxAtom_le_disagreeProb_add
    (honestMarg0 P κ (r κ)) (honestMarg1 P κ (r κ)) (sample κ).eval
    (by simpa using hsome 0) (by simpa using hsome 1) hpt
  have hd := (disagreeProb_le_advantage_split P sample r S κ z).trans hS
  exact hmain.trans (NNReal.coe_le_coe.mp (by push_cast; linarith [NNReal.coe_le_coe.mpr hd]))

/-- **Concrete Impossibility against `dummyAdversary`.** -/
theorem not_emulatesDummyWithin_fcrs {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS)
    {pI0 pI1 pS0 pS1 pR : Polynomial ℕ}
    (hI0 : ∀ κ, (P.party0.init κ).IsQueryBounded (pI0.eval κ))
    (hI1 : ∀ κ, (P.party1.init κ).IsQueryBounded (pI1.eval κ))
    (hS0 : ∀ κ s0 m1, (P.party0.step κ s0 m1).IsQueryBounded (pS0.eval κ))
    (hS1 : ∀ κ s1 m0, (P.party1.step κ s1 m0).IsQueryBounded (pS1.eval κ))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 3 * ε (2 * pR + 2) κ + ε (pI0 + pI1 + pR * (pS0 + pS1 + 2) + 2) κ <
      1 - maxAtom (sample κ).eval) :
    ¬ EmulatesDummyWithin P.toProtocol (fcrs 2 sample).toProtocol pD ε := by
  let _ : DecidableEq CRS := Classical.decEq CRS; rintro ⟨S, _, hadv⟩
  exact not_lt_of_ge (one_sub_maxAtom_le_advantages P sample (fun κ' => pR.eval κ') S κ []
    (fun pred => hadv ∅ _ _ (honestCRSEnv_polyBounded pred) κ [])
    (hadv ∅ _ _ (splitCRSEnv_polyBounded P hI0 hI1 hS0 hS1) κ [])) hgap

/-- **Concrete Impossibility of Plain-Model UC CRS (`RealizesWithin`).** -/
theorem not_realizesWithin_fcrs {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS)
    {pI0 pI1 pS0 pS1 pR : Polynomial ℕ}
    (hI0 : ∀ κ, (P.party0.init κ).IsQueryBounded (pI0.eval κ))
    (hI1 : ∀ κ, (P.party1.init κ).IsQueryBounded (pI1.eval κ))
    (hS0 : ∀ κ s0 m1, (P.party0.step κ s0 m1).IsQueryBounded (pS0.eval κ))
    (hS1 : ∀ κ s1 m0, (P.party1.step κ s1 m0).IsQueryBounded (pS1.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 3 * ε 1 (2 * pR + 2) κ + ε 1 (pI0 + pI1 + pR * (pS0 + pS1 + 2) + 2) κ <
      1 - maxAtom (sample κ).eval) :
    ¬ RealizesWithin P.toProtocol (fcrs 2 sample) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fcrs P sample hI0 hI1 hS0 hS1 pD (ε 1) κ hgap hd

/-- **Asymptotic Plain-Model UC Impossibility of `fcrs`:** no polynomial-call-bounded
`PlainCRSProtocol` realizes `fcrs 2 sample` whenever `1 - maxAtom (sample kappa).eval` is
eventually at least a positive constant `c` (`r = 0` suffices for eager `fcrs`). -/
theorem not_realizes_fcrs {Msg0 Msg1 CRS : Type}
    (P : PlainCRSProtocol Msg0 Msg1 CRS) (sample : ℕ → ProbComp CRS)
    {pI0 pI1 pS0 pS1 : Polynomial ℕ}
    (hI0 : ∀ κ, (P.party0.init κ).IsQueryBounded (pI0.eval κ))
    (hI1 : ∀ κ, (P.party1.init κ).IsQueryBounded (pI1.eval κ))
    (hS0 : ∀ κ s0 m1, (P.party0.step κ s0 m1).IsQueryBounded (pS0.eval κ))
    (hS1 : ∀ κ s1 m0, (P.party1.step κ s1 m0).IsQueryBounded (pS1.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hnondeg : ∀ᶠ κ in Filter.atTop, c ≤ 1 - maxAtom (sample κ).eval) :
    ¬ Realizes P.toProtocol (fcrs 2 sample) := by
  let _ : DecidableEq CRS := Classical.decEq CRS; intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨εH, hεH_neg, hεH⟩ := hsim (2 * (0 : Polynomial ℕ) + 2)
  obtain ⟨εS, hεS_neg, hεS⟩ := hsim (pI0 + pI1 + (0 : Polynomial ℕ) * (pS0 + pS1 + 2) + 2)
  have ht : Filter.Tendsto (fun κ => 3 * εH κ + εS κ) Filter.atTop (nhds 0) := by
    simpa using ((hεH_neg.const_mul 3).add hεS_neg) 0
  obtain ⟨κ, hκ_nd, hκ_lt⟩ := (hnondeg.and (ht.eventually_lt_const hc)).exists
  exact not_lt_of_ge (hκ_nd.trans <|
    one_sub_maxAtom_le_advantages P sample (fun κ' => (0 : Polynomial ℕ).eval κ') S κ []
      (fun pred => hεH ∅ _ (honestCRSEnv_polyBounded pred) κ [])
      (hεS ∅ _ (splitCRSEnv_polyBounded P hI0 hI1 hS0 hS1) κ [])) hκ_lt

/-! ### Closed non-vacuous witnesses -/

private def constCRSProtocol : PlainCRSProtocol Unit Unit Bool :=
  ⟨⟨Unit, fun _ => pure (), fun _ _ _ => pure ((), ()), fun _ _ => some false⟩,
   ⟨Unit, fun _ => pure (), fun _ _ _ => pure ((), ()), fun _ _ => some false⟩⟩

private def coinCRSProtocol : PlainCRSProtocol Bool Bool Bool :=
  let p : LocalCRSParty Bool Bool Bool := ⟨Bool × Option Bool, fun _ => (·, none) <$> unifBool,
    fun _ (b, _) prev => pure (b, (b, prev.map (b ^^ ·))), fun _ (_, o) => o⟩
  ⟨p, p⟩

private def localCoinCRSProtocol : PlainCRSProtocol Unit Unit Bool :=
  let p : LocalCRSParty Unit Unit Bool :=
    ⟨Bool, fun _ => unifBool, fun _ b _ => pure ((), b), fun _ b => some b⟩
  ⟨p, p⟩

private theorem maxAtom_unifBool : maxAtom unifBool.eval = (1 / 2 : ℝ≥0) := by
  refine le_antisymm (ciSup_le fun _ => by
      rw [eval_unifBool_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div])
    ((toNNReal_apply_le_maxAtom unifBool.eval false).trans_eq' <| by
      rw [eval_unifBool_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div])

private theorem disagreeProb_uniform_bool :
    disagreeProb (unifBool.eval.map some) (unifBool.eval.map some) = (1 / 2 : ℝ≥0) := by
  rw [disagreeProb, Game.succProbability, ← ENNReal.coe_inj,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), PMF.bind_map, PMF.bind_apply, eval_unifBool]
  have h1 (b : Bool) : ((unifBool.eval.map some).map (disagreePred (some b))) true = 2⁻¹ := by
    rw [PMF.map_comp, PMF.map_apply, tsum_eq_single (!b) fun x hx => by
      cases b <;> cases x <;> simp_all [disagreePred]]
    cases b <;> simp [disagreePred]
  simp only [Function.comp_apply, tsum_bool, ← eval_unifBool, h1, eval_unifBool_apply]
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  simp [one_div, ENNReal.coe_inv]

private theorem honestMarg_coinCRS (κ : ℕ) :
    honestMarg0 coinCRSProtocol κ 2 = unifBool.eval.map some ∧
    honestMarg1 coinCRSProtocol κ 2 = unifBool.eval.map some := by
  have hrun : (honestRun coinCRSProtocol κ 2).eval =
      unifBool.eval.map fun c => (some c, some c) := by
    simp only [honestRun, runPair, coinCRSProtocol, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind, Option.map_some, Bool.xor_comm]
    exact (congrArg (PMF.bind unifBool.eval) <| funext fun b0 =>
      eval_unifBool_bind_xor_left b0 (fun c => PMF.pure (some c, some c))).trans
      (PMF.bind_const _ _)
  exact ⟨by rw [honestMarg0, hrun, PMF.map_comp]; rfl,
    by rw [honestMarg1, hrun, PMF.map_comp]; rfl⟩

-- Witness 1: deterministic baseline achieves exact `0 = 1 - maxAtom (pure false)`.
private example :
    1 - maxAtom (ProbComp.eval (pure false : ProbComp Bool)) = 0 ∧
    disagreeProb (honestMarg0 constCRSProtocol 0 0) (honestMarg1 constCRSProtocol 0 0) = 0 := by
  refine ⟨by rw [le_antisymm (maxAtom_le_one _)
      ((toNNReal_apply_le_maxAtom _ false).trans_eq' (by simp))]; simp,
    by simp [disagreeProb, honestMarg0, honestMarg1, honestRun, runPair, constCRSProtocol,
      disagreePred, Game.succProbability_pure_false]⟩

-- Witness 2: fractional interactive `coinCRSProtocol` achieves `0 < 1/2 < 1` and refutes
-- `Realizes coinCRSProtocol.toProtocol (fcrs 2 (fun _ => unifBool))`.
private example :
    0 < disagreeProb (honestMarg0 coinCRSProtocol 0 2) (honestMarg1 coinCRSProtocol 0 2) ∧
    disagreeProb (honestMarg0 coinCRSProtocol 0 2) (honestMarg1 coinCRSProtocol 0 2) < 1 ∧
    ¬ Realizes coinCRSProtocol.toProtocol (fcrs 2 fun _ => unifBool) := by
  have hm := honestMarg_coinCRS 0
  have hd : disagreeProb (honestMarg0 coinCRSProtocol 0 2) (honestMarg1 coinCRSProtocol 0 2) =
      (1 / 2 : ℝ≥0) := by rw [hm.1, hm.2, disagreeProb_uniform_bool]
  have hI : ((·, (none : Option Bool)) <$> unifBool).IsQueryBounded
      ((1 : Polynomial ℕ).eval 0) := by
    rw [Polynomial.eval_one]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr unifBool_isQueryBounded
  refine ⟨by rw [hd]; norm_num, by rw [hd]; norm_num,
    not_realizes_fcrs coinCRSProtocol (fun _ => unifBool) (pI0 := 1) (pI1 := 1) (pS0 := 0)
      (pS1 := 0) (c := 1 / 2) (fun _ => by simpa [coinCRSProtocol] using hI)
      (fun _ => by simpa [coinCRSProtocol] using hI)
      (fun _ _ _ => by dsimp only [coinCRSProtocol]; rw [Polynomial.eval_zero]; exact .pure _ 0)
      (fun _ _ _ => by dsimp only [coinCRSProtocol]; rw [Polynomial.eval_zero]; exact .pure _ 0)
      (by norm_num)
      (Filter.Eventually.of_forall fun _ => by
        rw [maxAtom_unifBool, ← NNReal.coe_le_coe, NNReal.coe_sub (by norm_num)]; norm_num)⟩

-- Witness 3: zero-round `localCoinCRSProtocol` achieves exact `disagreeProb = 1/2`.
private example :
    disagreeProb (honestMarg0 localCoinCRSProtocol 0 0) (honestMarg1 localCoinCRSProtocol 0 0) =
      (1 / 2 : ℝ≥0) := by
  have h0 : honestMarg0 localCoinCRSProtocol 0 0 = unifBool.eval.map some := by
    simp [honestMarg0, honestRun, runPair, localCoinCRSProtocol, PMF.bind_const, PMF.map]; rfl
  have h1 : honestMarg1 localCoinCRSProtocol 0 0 = unifBool.eval.map some := by
    simp [honestMarg1, honestRun, runPair, localCoinCRSProtocol, PMF.bind_const, PMF.map]; rfl
  rw [h0, h1, disagreeProb_uniform_bool]

end Cslib.Crypto.Protocols.UC
