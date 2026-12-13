/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PMFSwap

/-! # The tactics `pmf_swap` and `pmf_hoist` -/

namespace CslibFrontierTests.PMFSwap

variable {α β γ δ : Type}

/-! ## `pmf_swap` -/

-- Three independent samples, drawn in opposite orders.
example (p : PMF α) (q : PMF β) (r : PMF γ) (f : α → β → γ → PMF δ) :
    (p.bind fun a => q.bind fun b => r.bind fun c => f a b c) =
      r.bind fun c => q.bind fun b => p.bind fun a => f a b c := by
  pmf_swap

-- Two samples of the same distribution, swapped: the samples are matched in the order that makes
-- the two sides equal. `simp [PMF.bind_comm]` loops on this goal.
example (c : PMF α) (f : α → α → PMF β) :
    (c.bind fun a => c.bind fun b => f a b) = c.bind fun b => c.bind fun a => f a b := by
  pmf_swap

-- A final `PMF.map` is a sample like the others.
example (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map fun b => f a b) = q.bind fun b => p.map fun a => f a b := by
  pmf_swap

-- A goal after `have`, which annotates the target.
example (p : PMF α) (q : PMF β) (f : α → β → PMF γ) :
    (p.bind fun a => q.bind fun b => f a b) = q.bind fun b => p.bind fun a => f a b := by
  have _h : True := trivial
  pmf_swap

-- Common samples are stripped, and what remains is left as a goal, with the stripped samples
-- named by `with`.
example (p : PMF α) (q : PMF β) (f g : α → β → PMF γ) (h : ∀ a b, f a b = g a b) :
    (p.bind fun a => q.bind fun b => f a b) = q.bind fun b => p.bind fun a => g a b := by
  pmf_swap with b a
  exact h a b

-- Only the path to a stripped sample is normalized: the map and the nested bind in the remaining
-- continuation stay as written, so the caller's pointwise equation applies to the goal directly.
example (p : PMF α) (q : PMF β) (s : α → PMF δ) (t : δ → PMF α) (f : β → α → β)
    (r : β → PMF β) (h : ∀ x, (p.bind fun y => ((s y).bind t).map (f x)) = r x) :
    (p.bind fun y => q.bind fun x => ((s y).bind t).map (f x)) = q.bind r := by
  pmf_swap with x
  guard_target =ₐ ((p.bind fun y => ((s y).bind t).map (f x)) = r x)
  exact h x

-- `with x` strips exactly one sample. A sample whose distribution occurs once on each side, here
-- `r`, has only one possible partner and is stripped before the ambiguous samples of `p`.
example (p : PMF α) (r : PMF β) (t : PMF γ) (f : α → α → β → PMF δ) (g : α → β → γ → PMF δ)
    (h : ∀ x, (p.bind fun a => p.bind fun b => f a b x) = p.bind fun a => t.bind fun y => g a x y) :
    (p.bind fun a => p.bind fun b => r.bind fun x => f a b x) =
      p.bind fun a => r.bind fun x => t.bind fun y => g a x y := by
  pmf_swap with x
  exact h x

-- `with` fails when fewer samples than named can be stripped.
/--
error: pmf_swap: only 2 of the 3 named samples can be stripped; what remains is
  f a b = g a b
-/
#guard_msgs in
example (p : PMF α) (q : PMF β) (f g : α → β → PMF γ) :
    (p.bind fun a => q.bind fun b => f a b) = q.bind fun b => p.bind fun a => g a b := by
  pmf_swap with b a c

-- `with` skips the search: it strips the named samples even when the search would close the goal.
example (p : PMF α) (q : PMF β) (f : α → β → PMF γ) :
    (p.bind fun a => q.bind fun b => f a b) = q.bind fun b => p.bind fun a => f a b := by
  pmf_swap with b a
  rfl

-- The search has a budget. Six samples of one distribution, reversed, exceed it, and the tactic
-- fails instead of stripping samples in an order that leaves a false equation.
/--
error: pmf_swap: the search for an order of the samples ran out of its budget of 256 steps.
Strip samples with `pmf_swap with x …`, or reorder them with `pmf_hoist` or `PMF.bind_comm`, to leave fewer samples to match.
-/
#guard_msgs in
example (c : PMF α) (f : α → α → α → α → α → α → PMF β) :
    (c.bind fun a₁ => c.bind fun a₂ => c.bind fun a₃ => c.bind fun a₄ => c.bind fun a₅ =>
      c.bind fun a₆ => f a₁ a₂ a₃ a₄ a₅ a₆) =
      c.bind fun b₁ => c.bind fun b₂ => c.bind fun b₃ => c.bind fun b₄ => c.bind fun b₅ =>
        c.bind fun b₆ => f b₆ b₅ b₄ b₃ b₂ b₁ := by
  pmf_swap

-- Monad notation is normalized without a separate simplifier call.
example (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (do let a ← p; let b ← q; pure (f a b) : PMF γ) =
      (do let b ← q; let a ← p; pure (f a b) : PMF γ) := by
  pmf_swap

-- A goal produced by `simp only [pmf_norm]` from monad notation.
example (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (do let a ← p; let b ← q; pure (f a b) : PMF γ) =
      (do let b ← q; let a ← p; pure (f a b) : PMF γ) := by
  simp only [pmf_norm]
  pmf_swap

-- Nested binds and maps are reassociated before matching independent samples.
example (p : PMF α) (q : PMF β) (r : PMF γ) (f : α → β → γ → δ) :
    ((p.bind fun a => q.map fun b => (a, b)).bind fun ab => r.map fun c => f ab.1 ab.2 c) =
      r.bind fun c => q.bind fun b => p.map fun a => f a b c := by
  pmf_swap

-- Single-branch structure matchers (`fun ⟨a, b⟩ => ...`, including nested tuples) are reduced by
-- structure eta along the spine so inner maps and binds still align.
example (p : PMF α) (J : PMF (β × γ)) (proj : α → δ) (post : (β × γ) × δ → Bool) :
    (p.bind fun a => J.map fun ⟨y, y'⟩ => post ((y, y'), proj a)) =
      (J.bind fun ⟨y, y'⟩ => (p.map proj).map fun x => ((y, y'), x)).map post := by
  pmf_swap

-- Dead binds (`PMF.bind_const`) on either side are eliminated while closing the equation.
example (p : PMF α) (q : PMF β) (r : PMF γ) (f : α → γ → δ) :
    (p.bind fun a => q.bind fun _ => r.map fun c => f a c) =
      r.bind fun c => p.map fun a => f a c := by
  pmf_swap

-- Deep dead-bind elimination and trailing `PMF.bind_pure`: a sample whose outcome disappears only
-- after reassociating maps and projecting a pair is dropped cleanly.
example (p : PMF α) (q : PMF β) :
    ((p.bind fun a => q.map (a, ·)).map fun xy => (xy.2, xy.1)).map Prod.fst = q := by
  pmf_swap

-- Nested 3-tuple destructuring combined with dead-bind elimination and trailing `PMF.map`.
example {ε : Type} (μ : PMF α) (px : α → PMF β) (py : α → PMF γ) (u : PMF δ)
    (obs : α → γ → ε) :
    (((μ.bind fun τ => (px τ).bind fun x => (py τ).map fun y => (τ, x, y)).map
        fun ⟨τ, _, y⟩ => obs τ y).bind fun o => u.map fun v => (o, v)) =
      (μ.bind fun τ => ((py τ).bind fun y => u.map fun v => (obs τ y, v)).map (τ, ·)).map
        Prod.snd := by
  pmf_swap

-- A live sample whose value is genuinely used on one side is never dropped as a dead bind.
/--
error: pmf_swap: the two sides have no independent sample in common.
Left side samples:
  p
Right side samples:
  q
A sample can move to the front only when its distribution does not depend on earlier samples.
-/
#guard_msgs in
example (p : PMF α) (q : PMF β) (a₀ : α) (f : α → β → γ) :
    (p.bind fun a => PMF.pure (f a)) = q.bind fun _ => PMF.pure (f a₀) := by
  pmf_swap

-- A terminal head reduction can close the equation without peeling another sample.
example (x : α) (f : α → PMF β) : (PMF.pure x).bind f = f x := by
  pmf_swap

-- Named peeling retains right-side binder order after monadic normalization.
example (p : PMF α) (q : PMF β) (f g : α → β → PMF γ) (h : ∀ a b, f a b = g a b) :
    (do let a ← p; let b ← q; f a b) = (do let b ← q; let a ← p; g a b) := by
  pmf_swap with b a
  exact h a b

-- Samples without a counterpart on the other side.
/--
error: pmf_swap: the two sides have no independent sample in common.
Left side samples:
  p
  p
Right side samples:
  p'
  p'
A sample can move to the front only when its distribution does not depend on earlier samples.
-/
#guard_msgs in
example (p p' : PMF α) (f : α → α → PMF β) :
    (p.bind fun a => p.bind fun b => f a b) = p'.bind fun a => p'.bind fun b => f a b := by
  pmf_swap

-- A sample that depends on an earlier sample does not move past it.
/--
error: pmf_swap: the two sides have no independent sample in common.
Left side samples:
  p
  q a (depends on an earlier sample)
Right side samples:
  q a₀
A sample can move to the front only when its distribution does not depend on earlier samples.
-/
#guard_msgs in
example (p : PMF α) (q : α → PMF β) (a₀ : α) (f : α → β → PMF γ) :
    (p.bind fun a => (q a).bind fun b => f a b) = (q a₀).bind fun b => f a₀ b := by
  pmf_swap

-- The goal must be an equation of distributions.
/--
error: pmf_swap: the goal is an equation in
  ℕ
not an equation of distributions `PMF α`
-/
#guard_msgs in
example (m n : ℕ) (h : m = n) : m = n := by
  pmf_swap

/-! ## Naming and closing -/

-- `with` names the stripped samples in the order they occur in the right side. Here `r` has a
-- single partner and is stripped first, but `a`, the first name, goes to the sample of `p`.
example (p : PMF α) (r : PMF β) (f : α → α → β → PMF δ) (g : α → β → PMF δ)
    (h : ∀ a x, (p.bind fun b => f a b x) = g a x) :
    (p.bind fun a => p.bind fun b => r.bind fun x => f a b x) =
      p.bind fun a => r.bind fun x => g a x := by
  pmf_swap with a x
  exact h a x

/-- A definition that reducible unfolding does not see through. -/
def twice (a : α) : α × α := (a, a)

-- What remains after stripping is closed when `rfl` proves it, at default transparency.
example (p : PMF α) (q : PMF β) (f : α → β → α × α → PMF γ) :
    (p.bind fun a => q.bind fun b => f a b (twice a)) =
      q.bind fun b => p.bind fun a => f a b (a, a) := by
  pmf_swap

/-! ## Commutation lemmas -/

section Comm

variable (step : (α → PMF γ) → PMF γ)
  (hstep : ∀ {ε : Type} (μ : PMF ε) (k : ε → α → PMF γ),
    (μ.bind fun b => step (k b)) = step fun a => μ.bind fun b => k b a)

include hstep in
-- A sample moves past the sampler `step`, and the sampler past a sample.
example (p : PMF β) (q : PMF δ) (f : β → δ → α → PMF γ) :
    (p.bind fun b => step fun a => q.bind fun d => f b d a) =
      q.bind fun d => step fun a => p.bind fun b => f b d a := by
  pmf_swap [hstep]

-- Without the lemma, `step` ends the chain.
/--
error: pmf_swap: the two sides have no independent sample in common.
Left side samples:
  p
Right side samples:
  q
A sample can move to the front only when its distribution does not depend on earlier samples.
-/
#guard_msgs in
example (p : PMF β) (q : PMF δ) (f : β → δ → α → PMF γ) :
    (p.bind fun b => step fun a => q.bind fun d => f b d a) =
      q.bind fun d => step fun a => p.bind fun b => f b d a := by
  pmf_swap

include hstep in
-- A custom sampler can be hoisted across several PMF draws using its supplied rule.
example (p : PMF β) (q : PMF δ) (f : β → δ → α → PMF γ) :
    (p.bind fun b => q.bind fun d => step (f b d)) =
      step fun a => p.bind fun b => q.bind fun d => f b d a := by
  pmf_hoist [hstep] step

include hstep in
-- The same interface moves an ordinary distribution past a custom sampler.
example (p : PMF β) (q : PMF δ) (f : β → δ → α → PMF γ) :
    (p.bind fun b => step fun a => q.bind fun d => f b d a) =
      q.bind fun d => p.bind fun b => step fun a => f b d a := by
  pmf_hoist [hstep] q

end Comm

-- A lemma of another form is rejected.
/--
error: pmf_swap: PMF.pure_bind is not a commutation lemma for a sampler `F`.
The expected form is
  μ.bind (fun b => F (k b)) = F (fun a => μ.bind fun b => k b a)
for every distribution `μ`.
-/
#guard_msgs in
example (p : PMF α) (q : PMF β) (f : α → β → PMF γ) :
    (p.bind fun a => q.bind fun b => f a b) = q.bind fun b => p.bind fun a => f a b := by
  pmf_swap [PMF.pure_bind]

-- The stateless oracle runner of `Crypto/Game/UntilBad.lean` commutes with independent samples.
open Cslib.Probability Cslib.Crypto in
example (o : List Bool → List Bool) (prog : FunctionOracleComp Unit α) (p : PMF β) (q : PMF γ)
    (next : β → γ → α → Game) :
    (p.bind fun b => Game.runStatelessOracle o prog fun a => q.bind fun c => next b c a) =
      q.bind fun c => p.bind fun b => Game.runStatelessOracle o prog (next b c) := by
  pmf_swap [Game.bind_runStatelessOracle_comm]

/-! ## `pmf_hoist` -/

-- A sample moves to the front inside a probability.
example (p : PMF α) (q : PMF β) (f : α → β → PMF Bool) :
    (p.bind fun a => q.bind fun b => f a b) true =
      (q.bind fun b => p.bind fun a => f a b) true := by
  pmf_hoist q

-- In a hypothesis.
example (p : PMF α) (q : PMF β) (f : α → β → PMF Bool) (x : ENNReal)
    (h : (p.bind fun a => q.bind fun b => f a b) true ≤ x) :
    (q.bind fun b => p.bind fun a => f a b) true ≤ x := by
  pmf_hoist q at h
  exact h

-- Only the path to a moved sample is normalized. A chain whose sample is already in front keeps
-- its map, so a rewrite with the caller's lemma still applies after hoisting.
example (p : PMF α) (q : PMF β) (m : α → PMF (γ × δ)) (f : β → α → γ)
    (h : ∀ a, (m a).map Prod.fst = q.bind fun b => PMF.pure (f b a)) :
    (p.bind fun a => (m a).map Prod.fst) = q.bind fun b => p.bind fun a => PMF.pure (f b a) := by
  pmf_hoist p
  guard_target =ₐ ((p.bind fun a => (m a).map Prod.fst) =
    p.bind fun a => q.bind fun b => PMF.pure (f b a))
  simp_rw [h]

-- A sample already at the front does not move.
/--
error: pmf_hoist: no sample of
  q
can move toward the front of its chain
-/
#guard_msgs in
example (p : PMF α) (q : PMF β) (f : α → β → PMF Bool) :
    (q.bind fun b => p.bind fun a => f a b) true = 0 := by
  pmf_hoist q

-- When both sides draw the same samples in the same order, the goal does not say which sample to
-- strip; `pmf_hoist` chooses it.
example (p : PMF α) (q : PMF β) (f g : α → β → PMF γ)
    (h : ∀ b, (p.bind fun a => f a b) = p.bind fun a => g a b) :
    (p.bind fun a => q.bind fun b => f a b) = p.bind fun a => q.bind fun b => g a b := by
  pmf_hoist q
  congr 1 with b : 1
  exact h b

-- `occ` chooses which of two samples of `c` moves. Here the second sample of `c` on the left
-- pairs with the first on the right; plain `pmf_swap` would pair the first with the first.
example (c : PMF α) (f g : α → α → PMF β)
    (h : ∀ x, (c.bind fun a => f a x) = c.bind fun y => g x y) :
    (c.bind fun a => c.bind fun b => f a b) = c.bind fun x => c.bind fun y => g x y := by
  pmf_hoist (occ := 2) c
  congr 1 with b : 1
  exact h b

-- Occurrences are counted through the chains in order, the left side before the right.
/--
error: pmf_hoist: there is no sample 3 of
  q
the chains draw it independently 2 times
-/
#guard_msgs in
example (p : PMF α) (q : PMF β) (f : α → β → PMF Bool) :
    (p.bind fun a => q.bind fun b => f a b) true =
      (q.bind fun b => p.bind fun a => f a b) true := by
  pmf_hoist (occ := 3) q

-- The chosen sample must be able to move.
/--
error: pmf_hoist: sample 2 of
  q
is already at the front of its chain
-/
#guard_msgs in
example (p : PMF α) (q : PMF β) (f : α → β → PMF Bool) :
    (p.bind fun a => q.bind fun b => f a b) true =
      (q.bind fun b => p.bind fun a => f a b) true := by
  pmf_hoist (occ := 2) q

-- `pmf_hoist` also moves independent draws past single-branch structure matchers.
example (J : PMF (α × β)) (q : PMF γ) (f : α → β → γ → Bool) :
    (J.bind fun ⟨a, b⟩ => q.map fun c => f a b c) true =
      (q.bind fun c => J.bind fun ⟨a, b⟩ => PMF.pure (f a b c)) true := by
  pmf_hoist q

-- Deep identity-bind (`PMF.bind_pure`) eliminates a nested dead sample and 4-tuple destructuring.
example (P : PMF (α × β × γ)) (cond : α → PMF β) :
    (P.bind fun ⟨c, a, b⟩ => (cond c).map fun a' => (c, a, b, a')).map
      (fun ⟨c, a, b, _⟩ => (c, a, b)) = P := by
  pmf_swap

-- Duplicate-sampler dead-bind elimination drops an extra dead copy of a distribution still drawn
-- elsewhere on the same side.
example (p q r : PMF α) (f : α → α → β) :
    let ν := p.bind fun x => q.bind fun y => r.map fun z => (x, y, z)
    ν.map (fun (x, y, z) => (f x y, z)) =
      (ν.map fun (x, y, _) => f x y).bind fun u => r.map (u, ·) := by
  intro ν
  pmf_swap

-- Point-free identity binds `p.bind PMF.pure` and `p.bind pure` are eliminated directly.
example (p : PMF α) : p.bind PMF.pure = p := by
  pmf_swap

example (p : PMF α) : (p.bind pure) = p := by
  pmf_swap

-- Disjoint 5-vs-4 chains do not exhaust `searchBudget` via symmetric dead-bind interleavings;
-- they fail cleanly with `noCommonSample`.
/--
error: pmf_swap: the two sides have no independent sample in common.
Left side samples:
  p
  p
  p
  p
  p
Right side samples:
  q
  q
  q
  q
A sample can move to the front only when its distribution does not depend on earlier samples.
-/
#guard_msgs in
example (p q : PMF α) (f : α → α → α → α → α → PMF β) (g : α → α → α → α → PMF β) :
    (p.bind fun a => p.bind fun b => p.bind fun c => p.bind fun d => p.bind fun e =>
      f a b c d e) =
      q.bind fun w => q.bind fun x => q.bind fun y => q.bind fun z => g w x y z := by
  pmf_swap

/-! ## Universe polymorphism, `ProbComp.eval`, depth-0 hoist, and `let`/`match` spines -/

section UniversePoly

universe u v w

-- Universe-polymorphic `pmf_swap` across distinct universes `u ≠ v ≠ w`.
example {A : Type u} {B : Type v} {C : Type w}
    (p : PMF A) (q : PMF B) (f : A → B → PMF C) :
    (p.bind fun a => q.bind fun b => f a b) =
      q.bind fun b => p.bind fun a => f a b := by
  pmf_swap

-- Universe-polymorphic `pmf_hoist` with `PMF.bind_map` across distinct universes `u ≠ v ≠ w`.
example {A : Type u} {B : Type v} {C : Type w}
    (p : PMF A) (q : PMF B) (g : B → C) (f : A → C → PMF Bool) :
    (p.bind fun a => (q.map g).bind fun c => f a c) true =
      (q.bind fun b => p.bind fun a => f a (g b)) true := by
  pmf_hoist q

end UniversePoly

-- `ProbComp.eval` bind/map/pure normalization through direct `mkConst` builders.
example (m₁ : Cslib.ProbComp α) (m₂ : Cslib.ProbComp β) (g : α → γ) (f : γ → β → δ) :
    Cslib.ProbComp.eval (do
      let y ← m₂
      let x ← g <$> m₁
      pure (f x y)) =
      (Cslib.ProbComp.eval m₁).bind fun a =>
        (Cslib.ProbComp.eval m₂).map fun y => f (g a) y := by
  pmf_swap

-- Depth-0 identity hoist (`s.head == q.head`) with `let` and single-branch `match` spine stripping.
example (p : PMF α) (q : PMF (β × γ)) (f g : α → β → γ → PMF δ)
    (h : ∀ a b c, f a b c = g a b c) :
    (let r := p; r.bind fun a => q.bind fun ⟨b, c⟩ => f a b c) =
      p.bind fun a => q.bind fun ⟨b, c⟩ => g a b c := by
  pmf_swap with a bc
  exact h a bc.1 bc.2

-- Beta-exposed `no_index` metadata at depth 1 (`pmf_swap`, `pmf_hoist`) and depth 0
-- (`pmf_swap with`).
example (p : PMF ℕ) (q : PMF Bool) (f : ℕ → Bool → PMF ℕ) :
    (p.bind fun a => (fun _ : Unit => no_index (q.bind fun b => f a b)) ()) =
      q.bind fun b => p.bind fun a => f a b := by
  pmf_swap

example (q : PMF Bool) (f g : Bool → PMF ℕ) (h : ∀ b, f b = g b) :
    ((fun _ : Unit => no_index (q.bind f)) ()) = q.bind g := by
  pmf_swap with b
  exact h b

example (p : PMF ℕ) (q : PMF Bool) (f : ℕ → Bool → PMF Bool) :
    (p.bind fun a => (fun _ : Unit => no_index (q.bind fun b => f a b)) ()) true =
      (q.bind fun b => p.bind fun a => f a b) true := by
  pmf_hoist q

end CslibFrontierTests.PMFSwap
