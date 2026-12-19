/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Interpolation

/-!
# Hirsch construction: `Terms`

Formalizes the `Terms` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `World`, `Full`, `Shape`, `Shape.depth`, `Term`, `freeStep`, and 6 further entries.

## Main results

* `full_free`, `Walk.good`, `Walk.mono`, `Walk.more`, `Walk.redirect`, `Walk.append`, and 3
  further entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Terms` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer

/-- `World` in the `Terms` stage of [OpenAI2026Hirsch]. -/
structure World (X : Type*) (n : ℕ) where
  /-- Field `layer` of `World`. -/
  layer : X → ℕ
  /-- Field `bound` of `World`. -/
  bound : ∀ x, layer x < n
  /-- Field `live` of `World`. -/
  live : X → Prop
  /-- Field `step` of `World`. -/
  step : X → Bool → X
  /-- Field `west` of `World`. -/
  west : ∀ x, live x → layer (step x false) + 1 = layer x
  /-- Field `east` of `World`. -/
  east : ∀ x, live x → layer (step x true) = layer x + 1
  /-- Field `rank` of `World`. -/
  rank : X → ℕ
  /-- Field `decrease` of `World`. -/
  decrease : ∀ x, live x → ∀ d, rank (step x d) < rank x

namespace World

variable {X : Type*} {n : ℕ} (w : World X n)

/-- Definition `Full` in the `Terms` stage of [OpenAI2026Hirsch]. -/
def Full : Prop :=
  (∀ j < n, ∃ x, w.layer x = j) ∧
  ∀ x y, w.layer x + 2 = w.layer y →
    ∃ z, w.live z ∧ w.step z false = x ∧ w.step z true = y

/-- Definition `Shape` in the `Terms` stage of [OpenAI2026Hirsch]. -/
inductive Shape where
  | tip
  | fork (west east : Shape)

/-- Definition `Shape.depth` in the `Terms` stage of [OpenAI2026Hirsch]. -/
def Shape.depth : Shape → ℕ
  | .tip => 0
  | .fork a b => max a.depth b.depth + 1

/-- Definition `Term` in the `Terms` stage of [OpenAI2026Hirsch]. -/
abbrev Term (n : ℕ) := Fin n × Shape

/-- Definition `freeStep` in the `Terms` stage of [OpenAI2026Hirsch]. -/
def freeStep : Term n → Bool → Term n
  | (i,.tip), _ => (i,.tip)
  | (i,.fork a _), false => (⟨i.val - 1, by omega⟩, a)
  | (i,.fork _ b), true => (⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩, b)

/-- Definition `free` in the `Terms` stage of [OpenAI2026Hirsch]. -/
def free (n : ℕ) : World (Term n) n where
  layer x := x.1.val
  bound x := x.1.isLt
  live x := x.2 ≠ .tip ∧ 0 < x.1.val ∧ x.1.val + 1 < n
  step := freeStep
  west := by rintro ⟨i, _ | ⟨a, b⟩⟩ hh <;> simp_all [freeStep]; omega
  east := by rintro ⟨i, _ | ⟨a, b⟩⟩ hh <;> simp_all [freeStep]; omega
  rank x := x.2.depth
  decrease := by rintro ⟨i, _ | ⟨a, b⟩⟩ hh (_ | _) <;> simp_all [freeStep, Shape.depth]

/-- Theorem `full_free` in the `Terms` stage of [OpenAI2026Hirsch]. -/
theorem full_free (n : ℕ) : (free n).Full := by
  refine ⟨fun j hj => ⟨(⟨j, hj⟩,.tip), rfl⟩, ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ hh
  change i.val + 2 = j.val at hh
  refine ⟨(⟨i.val + 1, by omega⟩,.fork a b), ?_, ?_, ?_⟩
  · simp [free]
    omega
  · simp [free, freeStep]
  · simp [free, freeStep, Fin.ext_iff]
    omega

/-- Definition `turn` in the `Terms` stage of [OpenAI2026Hirsch]. -/
def turn (d e : Bool) : ℕ := if d = e then 0 else 1

/-- Definition `Walk` in the `Terms` stage of [OpenAI2026Hirsch]. -/
inductive Walk (ok stop : X → Prop) : X → Bool → ℕ → Prop
  | done {x d k} (good : ok x) (last : stop x) : Walk ok stop x d k
  | go {x d e k m} (good : ok x) (live : w.live x) (budget : m + turn d e ≤ k)
      (tail : Walk ok stop (w.step x e) e m) : Walk ok stop x d k

/-- Definition `Escape` in the `Terms` stage of [OpenAI2026Hirsch]. -/
abbrev Escape (ok : X → Prop) := w.Walk ok (fun x => ¬w.live x)

variable {w} {ok stop ok' stop' : X → Prop} {x : X} {d : Bool} {k : ℕ}

/-- Theorem `Walk.good` in the `Terms` stage of [OpenAI2026Hirsch]. -/
theorem Walk.good (hw : w.Walk ok stop x d k) : ok x := by cases hw <;> assumption

/-- Theorem `Walk.mono` in the `Terms` stage of [OpenAI2026Hirsch]. -/
theorem Walk.mono (hw : w.Walk ok stop x d k) (ho : ∀ x, ok x → ok' x)
    (hs : ∀ x, stop x → stop' x) : w.Walk ok' stop' x d k := by
  induction hw with
  | done hg hl => exact .done (ho _ hg) (hs _ hl)
  | go hg hl hb _ ih => exact .go (ho _ hg) hl hb ih

/-- Theorem `Walk.more` in the `Terms` stage of [OpenAI2026Hirsch]. -/
theorem Walk.more (hw : w.Walk ok stop x d k) {m : ℕ} (hm : k ≤ m) : w.Walk ok stop x d m := by
  cases hw with
  | done hg hl => exact .done hg hl
  | go hg hl hb ht => exact .go hg hl (hb.trans hm) ht

/-- Theorem `Walk.redirect` in the `Terms` stage of [OpenAI2026Hirsch]. -/
theorem Walk.redirect (hw : w.Walk ok stop x d k) (e : Bool) : w.Walk ok stop x e (k + 1) := by
  cases hw with
  | done hg hl => exact .done hg hl
  | go hg hl hb ht =>
    refine .go hg hl ?_ ht
    unfold turn at *
    split <;> omega

/-- Theorem `Walk.append` in the `Terms` stage of [OpenAI2026Hirsch]. -/
theorem Walk.append (hw : w.Walk ok stop x d k) {m : ℕ}
    (hs : ∀ x, stop x → ∀ d, w.Walk ok stop' x d m) : w.Walk ok stop' x d (k + m) := by
  induction hw with
  | done _ hl => exact (hs _ hl _).more (by omega)
  | go hg hl hb _ ih => exact .go hg hl (by omega) ih

/-- Theorem `induct` in the `Terms` stage of [OpenAI2026Hirsch]. -/
theorem induct (w : World X n) (p : X → Prop)
    (step : ∀ x, (w.live x → ∀ d, p (w.step x d)) → p x) : ∀ x, p x := by
  intro x
  induction x using (measure w.rank).wf.induction with
  | h x ih => exact step x (fun hl d => ih _ (w.decrease x hl d))

/-- Definition `distance` in the `Terms` stage of [OpenAI2026Hirsch]. -/
def distance (n j : ℕ) (d : Bool) := if d then n - 1-j else j

/-- Definition `cost` in the `Terms` stage of [OpenAI2026Hirsch]. -/
def cost (n j : ℕ) (d : Bool) (k : ℕ) := k * n + distance n j d

/-- Theorem `distance_lt` in the `Terms` stage of [OpenAI2026Hirsch]. -/
theorem distance_lt (w : World X n) (x : X) (d : Bool) : distance n (w.layer x) d < n := by
  have := w.bound x
  unfold distance
  split <;> omega

/-- Theorem `cost_step` in the `Terms` stage of [OpenAI2026Hirsch]. -/
theorem cost_step (hl : w.live x) {e : Bool} {m : ℕ} (hb : m + turn d e ≤ k) :
    cost n (w.layer (w.step x e)) e m < cost n (w.layer x) d k := by
  unfold cost
  by_cases he : d = e
  · subst e
    have hm := Nat.mul_le_mul_right n (show m ≤ k by simpa [turn] using hb)
    have h₁ := w.west x hl
    have h₂ := w.east x hl
    have h₃ := w.bound (w.step x true)
    cases d <;> simp only [distance, Bool.false_eq_true, ↓reduceIte] <;> omega
  · have hm := Nat.mul_le_mul_right n (show m + 1 ≤ k by simpa [turn, he] using hb)
    rw [add_mul, one_mul] at hm
    have := w.distance_lt (w.step x e) e
    omega

end World
end Cslib.Polyhedra.Hirsch.Layer
