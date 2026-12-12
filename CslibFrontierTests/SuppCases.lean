/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-! # Inverting support memberships with `supp_cases` and `supp_norm` -/

set_option linter.privateModule false

namespace CslibFrontierTests.SuppCases

open Cslib

universe u v w

/-! ### `PMF` -/

-- A bind followed by a map: one witness per bind, and the map's equation is substituted.
example (μ : PMF ℕ) (ν : ℕ → PMF ℕ) (f : ℕ → ℕ) (hf : ∀ n, 0 < f n) (x : ℕ)
    (h : x ∈ (μ.bind fun a => (ν a).map f).support) : 0 < x := by
  supp_cases h
  exact hf _

-- The same with monad notation, naming the parts with an `rcases` pattern.
example (μ : PMF ℕ) (ν : ℕ → PMF ℕ) (x : ℕ) (hμ : ∀ a ∈ μ.support, a ≤ 3)
    (hν : ∀ a, ∀ b ∈ (ν a).support, b ≤ a)
    (h : x ∈ (do let a ← μ; let b ← ν a; pure (a + b) : PMF ℕ).support) : x ≤ 6 := by
  supp_cases h with ⟨a, ha, b, hb, rfl⟩
  have := hμ a ha
  have := hν a b hb
  omega

-- A returned pair is split into its components, which are substituted.
example (μ : PMF ℕ) (y : ℕ) (n : ℕ) (h : (y, n) ∈ (μ.map fun a => (a, 1)).support) :
    n = 1 ∧ y ∈ μ.support := by
  supp_cases h
  exact ⟨rfl, ‹_›⟩

-- A uniform draw contributes no membership hypothesis.
example (x : Bool × Bool)
    (h : x ∈ (do
      let b ← Probability.PMF.uniformOfFintype Bool
      pure (b, !b) : PMF (Bool × Bool)).support) : x.1 ≠ x.2 := by
  supp_cases h with ⟨b, rfl⟩
  cases b <;> decide

-- A conditional splits into one goal per branch; a decided condition selects its branch.
example (c : Prop) [Decidable c] (μ ν : PMF ℕ) (x : ℕ) (hμ : ∀ a ∈ μ.support, a < 5)
    (hν : ∀ a ∈ ν.support, a < 3) (h : x ∈ (if c then μ else ν).support) : x < 5 := by
  supp_cases h with ⟨-, hx⟩ | ⟨-, hx⟩
  · exact hμ x hx
  · exact (hν x hx).trans (by decide)

example (c : Prop) [Decidable c] (hc : c) (μ ν : PMF ℕ) (x : ℕ)
    (h : x ∈ (if c then μ else ν).support) : x ∈ μ.support := by
  supp_cases h [hc]
  assumption

-- A decided dependent conditional selects its branch too, directly under `.support`.
example (c : Prop) [Decidable c] (hc : c) (μ : c → PMF ℕ) (ν : ¬c → PMF ℕ) (x : ℕ)
    (h : x ∈ (if hc' : c then μ hc' else ν hc').support) : x ∈ (μ hc).support := by
  supp_cases h [hc]
  assumption

example (c : Prop) [Decidable c] (hc : ¬c) (μ : c → PMF ℕ) (ν : ¬c → PMF ℕ) (x : ℕ)
    (h : x ∈ (if hc' : c then μ hc' else ν hc').support) : x ∈ (ν hc).support := by
  supp_cases h [hc]
  assumption

-- An undecided dependent conditional keeps the proof needed by its selected distribution.
example (c : Prop) [Decidable c] (μ : c → PMF ℕ) (ν : ¬c → PMF ℕ) (x : ℕ)
    (hμ : ∀ hc a, a ∈ (μ hc).support → a < 5)
    (hν : ∀ hc a, a ∈ (ν hc).support → a < 3)
    (h : x ∈ (if hc : c then (μ hc).map (· + 1) else ν hc).support) : x < 6 := by
  supp_cases h with ⟨hc, a, ha, rfl⟩ | ⟨hc, hx⟩
  · exact Nat.add_lt_add_right (hμ hc a ha) 1
  · exact (hν hc x hx).trans (by decide)

-- An impossible returned value closes the goal.
example (μ : PMF ℕ) (h : (0, 2) ∈ (μ.map fun a => (a, 1)).support) : False := by
  supp_cases h

-- An equation between applications of one constructor is inverted, and the goal is kept.
example (μ : PMF ℕ) (y : ℕ) (h : some y ∈ (μ.map some).support) : y ∈ μ.support := by
  supp_cases h
  assumption

example (μ : PMF ℕ) (y : ℕ) (h : Sum.inl y ∈ (μ.map (Sum.inl (β := Bool))).support) :
    y ∈ μ.support := by
  supp_cases h
  assumption

example (y : ℕ) (h : some y ∈ (PMF.pure (some 5)).support) : y = 5 := by
  supp_cases h
  rfl

-- A value returned in the middle of a sequence is substituted into the rest.
example (μ : PMF ℕ) (ν : ℕ → PMF ℕ) (x : ℕ) (hν : ∀ n, ∀ b ∈ (ν n).support, b ≤ n)
    (h : x ∈ (do let a ← μ; let b ← pure (a + 1); ν (2 * b) : PMF ℕ).support) :
    ∃ a ∈ μ.support, x ≤ 2 * (a + 1) := by
  supp_cases h with ⟨a, ha, hx⟩
  exact ⟨a, ha, hν _ x hx⟩

-- A membership the set cannot rewrite further is kept, under its own name.
example (μ : PMF ℕ) (ν : ℕ → PMF ℕ) (x : ℕ) (h : x ∈ (μ.bind ν).support) :
    ∃ a ∈ μ.support, x ∈ (ν a).support := by
  supp_cases h
  exact ⟨_, ‹_›, ‹_›⟩

/-! ### `OracleComp` and `ProbComp` -/

-- Possible results of a program with a uniform draw: the draw needs no hypothesis.
example (n x : ℕ)
    (h : x ∈ (do let k ← ProbComp.unifFin n; pure (k.val + 1) : ProbComp ℕ).support) :
    1 ≤ x := by
  supp_cases h
  omega

-- Sequencing two programs, as in the structured word-RAM semantics.
example (m₁ : ProbComp (ℕ × ℕ)) (m₂ : ℕ → ProbComp (ℕ × ℕ)) (z : ℕ × ℕ)
    (h₁ : ∀ z ∈ m₁.support, 1 ≤ z.2)
    (h : z ∈ (do
      let z₁ ← m₁
      let z₂ ← m₂ z₁.1
      pure (z₂.1, z₁.2 + z₂.2) : ProbComp (ℕ × ℕ)).support) : 1 ≤ z.2 := by
  supp_cases h with ⟨z₁, hz₁, z₂, -, rfl⟩
  have := h₁ z₁ hz₁
  simp only
  omega

-- A map over a query answered from a restricted set keeps that set's membership.
example {ι : Type} {spec : OracleSpec ι} (possible : (q : ι) → Set (spec q)) (q : ι)
    (f : spec q → ℕ) (x : ℕ)
    (h : x ∈ OracleComp.supportWith possible (f <$> OracleComp.query q)) :
    ∃ a ∈ possible q, f a = x := by
  supp_cases h with ⟨a, ha, rfl⟩
  exact ⟨a, ha, rfl⟩

-- Stateful normalization stops at an opaque subprogram and preserves its joint support witness.
example {State : Type} (oracle : Unit → StateT State PMF ℕ)
    (program : ProbOracleComp (fun _ : Unit => ℕ) ℕ) (initial final : State) (x : ℕ)
    (h : (x, final) ∈ (ProbOracleComp.runWith oracle
      (do let a ← program; pure (a + 1)) initial).support) :
    ∃ a, (a, final) ∈ (ProbOracleComp.runWith oracle program initial).support ∧ x = a + 1 := by
  supp_cases h [runWith_norm] with ⟨⟨a, next⟩, ha, rfl, rfl⟩
  exact ⟨a, ha, rfl⟩

-- The law of a closed program is inverted through its `PMF` normal form.
example (p : ProbComp ℕ) (x : ℕ) (hp : ∀ a ∈ (ProbComp.eval p).support, a < 4)
    (h : x ∈ (ProbComp.eval (do let a ← p; pure (2 * a))).support) : x < 8 := by
  supp_cases h with ⟨a, ha, rfl⟩
  have := hp a ha
  omega

-- Explicit heterogeneous bind and map have the same support decomposition.
example {α : Type u} {β : Type v} {γ : Type w} (p : ProbComp α)
    (next : α → ProbComp β) (f : β → γ) (x : γ)
    (h : x ∈ (ProbComp.eval
      (PFunctor.FreeM.bind p fun a => PFunctor.FreeM.map f (next a))).support) :
    ∃ a ∈ (ProbComp.eval p).support,
      ∃ b ∈ (ProbComp.eval (next a)).support, f b = x := by
  supp_cases h with ⟨a, ha, b, hb, hbx⟩
  exact ⟨a, ha, b, hb, hbx⟩

-- The oracle-program support normalizer also follows explicit heterogeneous bind and map.
example {ι : Type} {spec : OracleSpec ι} {α : Type u} {β : Type v} {γ : Type w}
    (possible : (q : ι) → Set (spec q)) (p : OracleComp spec α)
    (next : α → OracleComp spec β) (f : β → γ) (x : γ)
    (h : x ∈ OracleComp.supportWith possible
      (PFunctor.FreeM.bind p fun a => PFunctor.FreeM.map f (next a))) :
    ∃ a ∈ OracleComp.supportWith possible p,
      ∃ b ∈ OracleComp.supportWith possible (next a), f b = x := by
  supp_cases h with ⟨a, ha, b, hb, hbx⟩
  exact ⟨a, ha, b, hb, hbx⟩

private abbrev lowReplySpec : Unit → Type := fun _ => Bool

-- Ordinary bind sequences high-universe results while the underlying oracle replies stay low.
example (possible : (q : Unit) → Set (lowReplySpec q))
    (next : ULift.{u} Bool → OracleComp lowReplySpec (ULift.{u} Bool)) (x : ULift.{u} Bool)
    (h : x ∈ OracleComp.supportWith possible (do
      let reply ← PFunctor.FreeM.bind (OracleComp.query ()) fun answer =>
        pure (ULift.up answer)
      next reply)) :
    ∃ reply ∈ possible (),
      x ∈ OracleComp.supportWith possible (next (ULift.up reply)) := by
  supp_cases h with ⟨lifted, hlifted, hx⟩
  obtain ⟨reply, hreply, rfl⟩ := hlifted
  exact ⟨reply, hreply, hx⟩

-- A decided condition selects its branch even under `ProbComp.eval`, which does not split `if`.
example (p : ProbComp ℕ) (n x : ℕ) (hn : n = 3) (hp : ∀ a ∈ (ProbComp.eval p).support, a < 4)
    (h : x ∈ (ProbComp.eval (if n = 3 then (2 * ·) <$> p else pure 0)).support) : x < 8 := by
  supp_cases h [hn] with ⟨a, ha, rfl⟩
  have := hp a ha
  omega

-- The same holds for a dependent conditional.
example (p : ProbComp ℕ) (n x : ℕ) (hn : n = 3) (hp : ∀ a ∈ (ProbComp.eval p).support, a < 4)
    (h : x ∈ (ProbComp.eval (if _ : n = 3 then (2 * ·) <$> p else pure 0)).support) : x < 8 := by
  supp_cases h [hn] with ⟨a, ha, rfl⟩
  have := hp a ha
  omega

-- A named program is unfolded by passing its definition.
private def double (p : ProbComp ℕ) : ProbComp ℕ := (2 * ·) <$> p

example (p : ProbComp ℕ) (x : ℕ) (h : x ∈ (double p).support) : Even x := by
  supp_cases h [double]
  exact even_two_mul _

-- A distribution bound by a local `let` is unfolded the same way.
example (μ : PMF ℕ) (x : ℕ) : x ∈ (μ.map (2 * ·)).support → Even x := by
  let ν := μ.map (2 * ·)
  intro (h : x ∈ ν.support)
  supp_cases h [ν]
  exact even_two_mul _

/-! ### Semireducible type synonyms -/

private def NatAlias := ℕ
private noncomputable def aliasPure (n : ℕ) : PMF NatAlias := (PMF.pure n : PMF ℕ)
private def aliasProg (n : ℕ) : ProbComp NatAlias := (pure n : ProbComp ℕ)

-- Membership across a semireducible type synonym reduces both directly and with a pattern.
example (x : NatAlias) (n : ℕ) (h : x ∈ (PMF.pure n).support) : x = n := by
  supp_cases h
  rfl

example (x : NatAlias) (n : ℕ) (h : x ∈ (@PMF.pure NatAlias n).support) : x = n := by
  supp_cases h
  rfl

example (x : NatAlias) (p : PMF ℕ) (f : ℕ → PMF ℕ) (h : x ∈ (p.bind f).support) :
    ∃ a ∈ p.support, x ∈ (f a).support := by
  supp_cases h with ⟨a, ha, hx⟩
  exact ⟨a, ha, hx⟩

-- Unfolding a definition that changes the support's element type across a synonym re-normalizes.
example (x : NatAlias) (n : ℕ) (h : x ∈ (aliasPure n).support) : x = n := by
  supp_cases h [aliasPure]
  rfl

example (x : NatAlias) (n : ℕ) (h : x ∈ OracleComp.support (aliasProg n)) : x = n := by
  supp_cases h [aliasProg]
  rfl

-- Propositional rewrites inside a coerced element never leak temporary wrappers.
example (x y : NatAlias) (hxy : x = y) (p : PMF ℕ) (f : ℕ → PMF ℕ)
    (h : x ∈ (p.bind f).support) : ∃ a ∈ p.support, y ∈ (f a).support := by
  supp_cases h [hxy] with ⟨a, ha, hy⟩
  guard_hyp hy :ₛ @Membership.mem ℕ (Set ℕ) _ (f a).support y
  exact ⟨a, ha, hy⟩

example (x y : NatAlias) (hxy : x = y) (n : ℕ) (h : x ∈ (PMF.pure (n + 1)).support) :
    y = n + 1 := by
  supp_cases h [hxy] with h
  guard_hyp h :ₛ @Eq ℕ y (n + 1)
  exact h

-- User-written `id` applications are preserved rather than stripped.
example (x : NatAlias) (p : PMF ℕ) (f : ℕ → PMF ℕ) (h : id x ∈ (p.bind f).support) :
    ∃ a ∈ p.support, id x ∈ (f a).support := by
  supp_cases h with ⟨a, ha, hx⟩
  guard_hyp hx :ₛ @Membership.mem ℕ (Set ℕ) _ (f a).support (@id NatAlias x)
  exact ⟨a, ha, hx⟩

-- Pairs with semireducible components still split via `Prod.mk.injEq`.
example (a : NatAlias) (b n m : ℕ) (h : (a, b) ∈ (PMF.pure (n, m)).support) : a = n ∧ b = m := by
  supp_cases h with ⟨ha, hb⟩
  exact ⟨ha, hb⟩

-- Dependent hypotheses mentioning `h` do not prevent clearing temporary coercions.
example (x : NatAlias) (p : PMF ℕ) (f : ℕ → PMF ℕ) (h : x ∈ (p.bind f).support) (_hd : h = h) :
    ∃ a ∈ p.support, x ∈ (f a).support := by
  supp_cases h with ⟨a, ha, hx⟩
  exact ⟨a, ha, hx⟩

-- Non-constant set heads (post-simp `fvar` query support and beta-redexes) do not panic.
example {ι : Type} {spec : OracleSpec ι} (possible : (q : ι) → Set (spec q)) (q : ι)
    (x : spec q) (h : x ∈ OracleComp.supportWith possible (OracleComp.query q)) :
    x ∈ possible q := by
  supp_cases h
  exact h

example (x : ℕ) (h : x ∈ (fun m : PMF ℕ => m.support) (PMF.pure 0)) : x = 0 := by
  supp_cases h
  rfl

-- Unassigned metavariables in sibling goals are not modified by `supp_cases`.
example (x : NatAlias) (p : PMF ℕ) (f : ℕ → PMF ℕ)
    (h : ∀ z : ℕ, x ∈ (p.bind fun a => if id z = 0 then f a else f a).support) : True := by
  apply (fun (z : ℕ) (_ : z = 42)
      (hk : x ∈ (p.bind fun a => if id z = 0 then f a else f a).support → True) => hk (h z))
  swap
  · intro h'
    supp_cases h' with ⟨_, _, _⟩
    trivial
  · rfl

-- Function-valued synonyms strip over-applied coercions; non-standard `Membership` falls back.
private def FunAlias := ℕ → ℕ
example (f : FunAlias) (g : ℕ → ℕ) (h : f ∈ (PMF.pure g).support) : ∀ a, f a = g a := by
  supp_cases h [funext_iff]
  exact h
example (inst : Membership NatAlias (Set ℕ)) (x : NatAlias) (n : ℕ)
    (hinst : @Membership.mem NatAlias (Set ℕ) inst (PMF.pure n).support x ↔ x = n)
    (h : @Membership.mem NatAlias (Set ℕ) inst (PMF.pure n).support x) : x = n := by
  supp_cases h [hinst]
  rfl

/-! ### `supp_norm` on its own -/

example (μ : PMF ℕ) (ν : ℕ → PMF ℕ) (x : ℕ) :
    x ∈ (do let a ← μ; let b ← ν a; pure (a + b) : PMF ℕ).support ↔
      ∃ a ∈ μ.support, ∃ b ∈ (ν a).support, x = a + b := by
  simp only [supp_norm]

/-! ### Failures -/

/--
error: supp_cases: `h` does not state a membership in the support of a distribution or program:
  x < 3
-/
#guard_msgs in
example (x : ℕ) (h : x < 3) : x < 4 := by
  supp_cases h

/--
error: supp_cases: unknown hypothesis `nope`
-/
#guard_msgs in
example (μ : PMF ℕ) (x : ℕ) (h : x ∈ μ.support) : True := by
  supp_cases nope

-- The program is a definition that the simp set cannot see through.
/--
error: supp_cases: the simp set `supp_norm` does not apply to `h`. If the distribution is a definition or a local `let`, unfold it with `supp_cases h [foo]`.
  x ∈ OracleComp.support (double p)
`simp` made no progress
-/
#guard_msgs in
example (p : ProbComp ℕ) (x : ℕ) (h : x ∈ (double p).support) : Even x := by
  supp_cases h

-- Rewriting an argument without reducing the outer support fails before `rcases` runs.
private def idProg (p : ProbComp ℕ) : ProbComp ℕ := p

/--
error: supp_cases: `supp_norm` did not reduce the support membership `h` before applying `with`:
  x ∈ OracleComp.support (double p)
-/
#guard_msgs in
example (p : ProbComp ℕ) (x : ℕ) (h : x ∈ (double (idProg p)).support) : Even x := by
  supp_cases h [idProg] with ⟨a, ha⟩

/--
error: supp_cases: `supp_norm` did not reduce the support membership `h` before applying `with`:
  y ∈ OracleComp.support (double p)
-/
#guard_msgs in
example (p : ProbComp ℕ) (x y : NatAlias) (hxy : x = y) (h : x ∈ (double p).support) : True := by
  supp_cases h [hxy] with ⟨a, ha⟩

end CslibFrontierTests.SuppCases
