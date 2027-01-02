/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-!
# Pathwise output predicates and linear cost combinators for `ProbOracleComp`

Defines `Cslib.ProbOracleComp.OutputSatisfies`, a pathwise predicate holding when every terminal
output on any execution path of a `ProbOracleComp` satisfies `P`, together with its propagation
lemmas across `Bind.bind`, `Functor.map`, `ProbOracleComp.simulate`, `ProbOracleComp.simulateState`,
`ProbOracleComp.runWith`, and `ProbOracleComp.run`, plus linear cost-bound combination
(`isCostBounded_add_scale`) and output-guarded sequential cost accounting
(`isCostBounded_bind_of_outputSatisfies`).

## Main definitions

* `Cslib.ProbOracleComp.OutputSatisfies`: pathwise terminal-output predicate on `ProbOracleComp`.

## Main results

* `Cslib.ProbOracleComp.OutputSatisfies.of_mem_support_runWith`,
  `Cslib.ProbOracleComp.OutputSatisfies.of_mem_support_eval_run`: every supported output of
  `runWith` or `eval ∘ run` satisfies `P`.
* `Cslib.ProbOracleComp.isCostBounded_bind_of_outputSatisfies`: sequential cost bound guarded by a
  pathwise output invariant on the first program.
* `Cslib.ProbOracleComp.outputSatisfies_bind`, `Cslib.ProbOracleComp.outputSatisfies_bind_of`,
  `Cslib.ProbOracleComp.outputSatisfies_map`, `Cslib.ProbOracleComp.outputSatisfies_simulate`,
  `Cslib.ProbOracleComp.outputSatisfies_simulateState`,
  `Cslib.ProbOracleComp.outputSatisfies_simulateState_cost`: structural propagation rules.
* `Cslib.ProbOracleComp.isCostBounded_add_scale`: linear combination of two external cost bounds.
-/

public section

namespace Cslib.ProbOracleComp

open Cslib.OracleComp

/-- Pathwise output predicate: every terminal output `a` on any execution path of `p` satisfies
`P a`. -/
@[expose] def OutputSatisfies {Q α : Type} {R : Q → Type} (P : α → Prop) :
    ProbOracleComp R α → Prop
  | .pure a => P a
  | .liftBind _ cont => ∀ r, OutputSatisfies P (cont r)

/-- Any output in the support of `ProbOracleComp.runWith h p s` satisfies `P` when
`OutputSatisfies P p`. -/
theorem OutputSatisfies.of_mem_support_runWith {Q α S : Type} {R : Q → Type} {P : α → Prop}
    {h : (q : Q) → S → PMF (R q × S)} {p : ProbOracleComp R α} (hp : OutputSatisfies P p)
    {s s' : S} {a : α} (hmem : (a, s') ∈ (ProbOracleComp.runWith h p s).support) :
    P a := by
  induction p generalizing s with
  | pure x =>
    have hp' : ProbOracleComp.runWith h (.pure x) s = PMF.pure (x, s) :=
      ProbOracleComp.runWith_pure h x s
    rw [hp', PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.1 ▸ hp
  | liftBind op cont ih =>
    rcases op with k | q
    · have hstep : ProbOracleComp.runWith h (.liftBind (.inl k) cont) s =
          (ProbComp.eval (ProbComp.unifFin k)).bind fun x =>
            ProbOracleComp.runWith h (cont x) s :=
        ProbOracleComp.runWith_sample_bind h (ProbComp.unifFin k) cont s
      rw [hstep, PMF.mem_support_bind_iff] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      exact ih x (hp x) hx
    · have hstep : ProbOracleComp.runWith h (.liftBind (.inr q) cont) s =
          (h q s).bind fun x => ProbOracleComp.runWith h (cont x.1) x.2 := by
        change ProbOracleComp.runWith h (ProbOracleComp.query q >>= cont) s = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      rw [hstep, PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨r, _⟩, _, hr⟩ := hmem
      exact ih r (hp r) hr

/-- Any output in the support of `ProbComp.eval (prog.run evalO)` satisfies `P` when
`OutputSatisfies P prog`. -/
theorem OutputSatisfies.of_mem_support_eval_run {Q α : Type} {R : Q → Type} {P : α → Prop}
    {evalO : (q : Q) → ProbComp (R q)} {prog : ProbOracleComp R α}
    (hp : OutputSatisfies P prog) {a : α}
    (hmem : a ∈ (ProbComp.eval (prog.run evalO)).support) : P a := by
  have hro := ProbOracleComp.runWith_readOnly (s := ())
    (oracle := fun q (_ : Unit) => ProbComp.eval (evalO q)) prog
  rw [ProbOracleComp.eval_run, ← OracleComp.evalWith_eq_interpret] at hmem
  exact OutputSatisfies.of_mem_support_runWith hp (by
    rw [hro, PMF.mem_support_map_iff]
    exact ⟨a, hmem, rfl⟩)

/-- Sequential cost bound using a pathwise `OutputSatisfies` invariant on the first program. -/
theorem isCostBounded_bind_of_outputSatisfies {Q α β : Type} {R : Q → Type}
    {c : ℕ ⊕ Q → ℕ} {P : α → Prop} {p : ProbOracleComp R α} {f : α → ProbOracleComp R β}
    {n m : ℕ} (hp : IsCostBounded c p n) (hP : OutputSatisfies P p)
    (hf : ∀ a, P a → IsCostBounded c (f a) m) :
    IsCostBounded c (p >>= f) (n + m) := by
  induction hp with
  | pure a n => exact (hf a hP).mono (Nat.le_add_left m n)
  | liftBind q cont a _ ih =>
    have hstep := IsCostBounded.liftBind q (fun r => cont r >>= f) (a + m) fun r => ih r (hP r)
    simpa only [bind_assoc, Nat.add_assoc, Nat.add_comm m (c q)] using hstep

/-- `OutputSatisfies` under `Bind.bind` when every continuation satisfies `P`. -/
theorem outputSatisfies_bind {Q α β : Type} {R : Q → Type} {P : β → Prop}
    (m : ProbOracleComp R α) {f : α → ProbOracleComp R β}
    (hf : ∀ a, OutputSatisfies P (f a)) :
    OutputSatisfies P (m >>= f) := by
  induction m with
  | pure a => exact hf a
  | liftBind _ _ ih => exact fun r => ih r

/-- `OutputSatisfies` under `Bind.bind` using a pathwise invariant on the first computation. -/
theorem outputSatisfies_bind_of {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop}
    {m : ProbOracleComp R α} (hm : OutputSatisfies P m) {f : α → ProbOracleComp R β}
    (hf : ∀ a, P a → OutputSatisfies P' (f a)) :
    OutputSatisfies P' (m >>= f) := by
  induction m with
  | pure a => exact hf a hm
  | liftBind _ _ ih => exact fun r => ih r (hm r)

/-- `OutputSatisfies` under `Functor.map`. -/
theorem outputSatisfies_map {Q α β : Type} {R : Q → Type}
    {P : α → Prop} {P' : β → Prop} {f : α → β} (hPP' : ∀ a, P a → P' (f a))
    {p : ProbOracleComp R α} (hp : OutputSatisfies P p) :
    OutputSatisfies P' (f <$> p) := by
  induction p with
  | pure a => exact hPP' a hp
  | liftBind _ _ ih => exact fun r => ih r (hp r)

/-- `OutputSatisfies` propagates through `ProbOracleComp.simulate`. -/
theorem outputSatisfies_simulate {Q₁ Q₂ α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    (f : (q : Q₁) → ProbOracleComp R₂ (R₁ q)) {P : α → Prop}
    {p : ProbOracleComp R₁ α} (hp : OutputSatisfies P p) :
    OutputSatisfies P (ProbOracleComp.simulate f p) := by
  induction p with
  | pure a => exact hp
  | liftBind op _ ih =>
    rcases op with _ | q
    · exact fun r => ih r (hp r)
    · exact outputSatisfies_bind (f q) fun r => ih r (hp r)

/-- `OutputSatisfies` propagates through `ProbOracleComp.simulateState`. -/
theorem outputSatisfies_simulateState {Q₁ Q₂ S α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    {P : α → Prop} (step : (q : Q₁) → StateT S (ProbOracleComp R₂) (R₁ q))
    {prog : ProbOracleComp R₁ α} (hP : OutputSatisfies P prog) (s : S) :
    OutputSatisfies (fun x : α × S => P x.1) ((ProbOracleComp.simulateState step prog).run s) := by
  induction prog generalizing s with
  | pure a => exact hP
  | liftBind op cont ih =>
    rcases op with _ | q
    · exact fun x => ih x (hP x) s
    · exact outputSatisfies_bind ((step q).run s) fun rs => ih rs.1 (hP rs.1) rs.2

/-- Cost-indexed state invariant propagation through `ProbOracleComp.simulateState`. -/
theorem outputSatisfies_simulateState_cost {Q₁ Q₂ S α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    (h : (q : Q₁) → StateT S (ProbOracleComp R₂) (R₁ q)) (c : Q₁ → ℕ) (Inv : S → ℕ → Prop)
    (hAnti : ∀ s m n, m ≤ n → Inv s n → Inv s m)
    (hStep : ∀ q s n, Inv s (n + c q) → OutputSatisfies (fun x => Inv x.2 n) ((h q).run s))
    {prog : ProbOracleComp R₁ α} {n : ℕ} (hc : IsCostBounded (Sum.elim (fun _ => 0) c) prog n)
    {s : S} (hs : Inv s n) :
    OutputSatisfies (fun x => Inv x.2 0) ((ProbOracleComp.simulateState h prog).run s) := by
  induction hc generalizing s with
  | pure _ k => exact hAnti s 0 k (Nat.zero_le k) hs
  | liftBind op cont a _ ih =>
    rcases op with _ | q
    · exact fun x => ih x (by simpa using hs)
    · change OutputSatisfies _ (((h q).run s) >>= fun rs =>
        (ProbOracleComp.simulateState h (cont rs.1)).run rs.2)
      exact outputSatisfies_bind_of (hStep q s a hs) fun rs hrs => ih rs.1 hrs

/-- Combine two independent external cost bounds on a `ProbOracleComp` into `c₁ + k * c₂`. -/
theorem isCostBounded_add_scale {Q α : Type} {R : Q → Type}
    {c₁ c₂ : Q → ℕ} {prog : ProbOracleComp R α} {n₁ n₂ k : ℕ}
    (h₁ : IsCostBounded (Sum.elim (fun _ => 0) c₁) prog n₁)
    (h₂ : IsCostBounded (Sum.elim (fun _ => 0) c₂) prog n₂) :
    IsCostBounded (Sum.elim (fun _ => 0) (fun q => c₁ q + k * c₂ q)) prog (n₁ + k * n₂) := by
  induction h₁ generalizing n₂ with
  | pure a n₁ => exact .pure a (n₁ + k * n₂)
  | liftBind op cont a _ ih =>
    obtain ⟨h2le, h2cont⟩ := IsCostBounded.liftBind_iff.mp h₂
    rcases op with m | q
    · simp only [Sum.elim_inl, Nat.add_zero, Nat.sub_zero] at h2cont ⊢
      exact (IsCostBounded.liftBind (cost := Sum.elim (fun _ => 0) (fun q => c₁ q + k * c₂ q))
        (Sum.inl m) cont (a + k * n₂) fun x => ih x (h2cont x)).mono (by simp)
    · simp only [Sum.elim_inr] at h2le h2cont ⊢
      obtain ⟨n₂', rfl⟩ := Nat.exists_eq_add_of_le' h2le
      rw [Nat.add_sub_cancel] at h2cont
      refine (IsCostBounded.liftBind (cost := Sum.elim (fun _ => 0) (fun q => c₁ q + k * c₂ q))
        (Sum.inr q) cont (a + k * n₂') fun r => ih r (h2cont r)).mono ?_
      simp only [Sum.elim_inr, Nat.mul_add]
      omega

end Cslib.ProbOracleComp
