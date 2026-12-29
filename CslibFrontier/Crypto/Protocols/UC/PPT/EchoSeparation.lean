/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared echo-doubling separation helpers

Original library infrastructure (no cited theorem; related context: #10521), factoring the
repeated echo-doubling `IsOraclePPTOn`, `RepliesFitOn`, and super-polynomial reply-cap helper
lemmas used across `GlobalSetupExecCut`, `HetMultiSessionExecCut`, and
`AdaptiveExecCut.Separations`.

## Main results

* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_lowerWith_iterate`: strict oracle-PPT closure for
  bounded-growth `OracleComp.iterate` lowered over a `WordInterface`.
* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_echoLoop`: strict oracle-PPT closure for a
  `(κ + 1)`-round bitstring echo-feedback environment starting from `[true]`.
* `Cslib.Crypto.Protocols.UC.repliesFitOn_query_pure_iff`: `RepliesFitOn` elimination/introduction
  across a single query handled purely with no lower-layer oracle calls.
* `Cslib.Crypto.Protocols.UC.echoLoop_repliesFitOn_iff`: exact `2 ^ k * w.length + tag ≤ L`
  `RepliesFitOn` threshold for a `k`-round echo-doubling feedback loop.
* `Cslib.Crypto.Protocols.UC.not_computable_ge_two_pow`: no unary polytime-computable `EnvParam`
  cap can dominate `κ ↦ 2 ^ (κ + 1)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Lowered `OracleComp.iterate` preserves `IsOraclePPTOn` under polynomial additive growth of the
encoded loop state. -/
theorem isOraclePPTOn_lowerWith_iterate {ιE α σ : Type} {E : ιE → Type}
    (iE : WordInterface E) {encIn : α ↪ List Bool} {encSt : σ ↪ List Bool}
    {lim count : α → ℕ} {init : α → σ} {step : α → σ → ProbOracleComp E σ} {growth : α → ℕ}
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encSt)
    (hstep : IsOraclePPTOn (encProd encIn encSt) encSt fun p =>
      ProbOracleComp.lowerWith iE (lim p.1) (step p.1 p.2))
    (hgrowth : PolyBounded (fun a => (encIn a).length) growth)
    (hle : ∀ a s s', s' ∈ OracleComp.support (ProbOracleComp.lowerWith iE (lim a) (step a s)) →
      (encSt s').length ≤ (encSt s).length + growth a) :
    IsOraclePPTOn encIn encSt fun a =>
      ProbOracleComp.lowerWith iE (lim a) (OracleComp.iterate (count a) (step a) (init a)) :=
  (IsOraclePPTOn.iterateWith_of_bounded_growth (stateEncoding := encSt)
    (step := fun a s => ProbOracleComp.lowerWith iE (lim a) (step a s))
    hcount hinit hstep hgrowth hle).of_eq fun _ => by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate,
        OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]

/-- A `(κ + 1)`-round bitstring echo-feedback environment starting from `[true]` is strict oracle
PPT over `iE` whenever each lowered round queries channel `ch` via a polytime `mkReq` and extracts
the next state via a non-lengthening polytime `getRep`. -/
theorem isOraclePPTOn_echoLoop {ιE : Type} {E : ιE → Type} (iE : WordInterface E)
    (ch : iE.Channel) (mkReq getRep : List Bool → List Bool)
    (hreq : ComputableInPolyTime mkReq encBits encBits)
    (hrep : ComputableInPolyTime getRep encBits encBits)
    (hrepLe : ∀ u, (getRep u).length ≤ u.length)
    (step : List Bool → ProbOracleComp E (List Bool))
    (hstepEq : ∀ (b : ℕ) (w : List Bool), ProbOracleComp.lowerWith iE b (step w) =
      getRep <$> (List.take b <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool) (ch, mkReq w))) :
    IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith iE e.replyBound
        (OracleComp.iterate (e.secParam + 1) step [true] >>= fun _ => pure true) := by
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hstep := ((IsOraclePPTOn.query_take (Operation := iE.Channel) ch
    (hreq.comp (.snd encEnvParam encBits))
    (limit := fun p : EnvParam × List Bool => p.1.replyBound) (by fun_prop)).map hrep).of_eq
    fun p => (hstepEq p.1.replyBound p.2).symm
  refine ((isOraclePPTOn_lowerWith_iterate iE (encSt := encBits)
    (count := fun e : EnvParam => e.secParam + 1) (init := fun _ => [true])
    (step := fun _ => step) (by fun_prop) (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length) (fun e w _ hnext => by
      rw [hstepEq, Functor.map_map] at hnext
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact ((hrepLe _).trans (List.length_take_le _ u)).trans (Nat.le_add_left _ _))).map
    (ComputableInPolyTime.const true)).of_eq fun _ => by
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
        map_eq_bind_pure_comp, Function.comp_def]

/-- `RepliesFitOn` across a single query handled purely as `pure (r, s')` splits into the reply
length bound and `RepliesFitOn` on the continuation from `s'`. -/
theorem repliesFitOn_query_pure_iff {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {M : Machine I E} {b L : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {r : E q} {s s' : M.State} {sO : State} {cont : E q → ProbOracleComp E α}
    (hM : (M.handle q).run s = pure (r, s')) :
    RepliesFitOn M iI iE b L o (ProbOracleComp.query q >>= cont) s sO ↔
      (iE.reply q r).length ≤ L ∧ RepliesFitOn M iI iE b L o (cont r) s' sO := by
  have hrun : ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) sO =
      PMF.pure ((r, s'), sO) := by
    rw [hM, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => .query (fun x hx => ?_) (fun x hx => ?_)⟩
  · cases h with
    | query fits next =>
      have hm := hrun.symm ▸ (PMF.mem_support_pure_iff ((r, s'), sO) _).mpr rfl
      exact ⟨fits _ hm, by simpa only [PFunctor.FreeM.pure_bind] using next _ hm⟩
  · cases (PMF.mem_support_pure_iff _ _).mp (hrun ▸ hx)
    exact h1
  · cases (PMF.mem_support_pure_iff _ _).mp (hrun ▸ hx)
    simpa only [PFunctor.FreeM.pure_bind] using h2

/-- Exact `RepliesFitOn` threshold `2 ^ k * w.length + tag ≤ L` for a `k`-round (`0 < k`) feedback
loop against a machine whose pure handler doubles `w` with constant reply framing overhead `tag`. -/
theorem echoLoop_repliesFitOn_iff {ιI ιE State : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {M : Machine I E} {b L tag : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    (qOf : List Bool → ιE) (toBits : ∀ w, E (qOf w) → List Bool)
    (ofBits : ∀ w, List Bool → E (qOf w)) (hto : ∀ w u, toBits w (ofBits w u) = u)
    (hlen : ∀ w u, (iE.reply (qOf w) (ofBits w u)).length = u.length + tag)
    (hM : ∀ w s, ∃ s', (M.handle (qOf w)).run s = pure (ofBits w (w ++ w), s'))
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State) (sO : State) :
    RepliesFitOn M iI iE b L o
      (OracleComp.iterate k (fun u => toBits u <$> ProbOracleComp.query (qOf u)) w >>=
        fun _ => pure true) s sO ↔ 2 ^ k * w.length + tag ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    obtain ⟨s', hs'⟩ := hM w s
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_map_left,
      repliesFitOn_query_pure_iff hs', hlen, hto]
    rcases k.eq_zero_or_pos with rfl | hk'
    · simp only [OracleComp.iterate_zero, pure_bind, List.length_append, Nat.zero_add, pow_one,
        two_mul, and_iff_left_iff_imp]
      exact fun _ => .pure true s' sO
    · rw [ih hk' (w ++ w) s', List.length_append, ← two_mul, ← mul_assoc, ← pow_succ,
        and_iff_right_iff_imp]
      intro hbig
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) k.succ_pos
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right w.length hpow) tag).trans hbig

/-- No unary polynomial-time `EnvParam → ℕ` reply cap satisfies `2 ^ (κ + 1) ≤ cap ⟨κ, 0, []⟩` for
all `κ`. -/
theorem not_computable_ge_two_pow {cap : EnvParam → ℕ}
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hge : ∀ κ : ℕ, 2 ^ (κ + 1) ≤ cap ⟨κ, 0, []⟩) : False := by
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have _ : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  have h2 := hge κ
  rw [pow_succ] at h2
  omega

end Cslib.Crypto.Protocols.UC
