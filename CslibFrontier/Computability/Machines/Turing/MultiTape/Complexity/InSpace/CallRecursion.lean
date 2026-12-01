/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion

/-!
# Recursion with linear scratch space

A recursion in which the body works in space linear in what it reads: the frame in control, the
waiting frames and the shared state, and the logarithm of the length of the input. Then only the
frames that wait are charged along a chain of calls. The scratch space is charged once, with a
constant that depends on neither the depth nor the number of calls.

## Main definitions

* `Turing.MultiTapeTM.Calls`: the runs of a body, with the length of the saved frames.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.recWithCalls`: the value and the final state of a recursion
  with linear scratch space.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace CallStack

variable {α φ β σ : Type}

/-- `Calls body encF encS a W l c n r`: above the waiting frames `l`, control with the frame, the
returned value and the state `c` returns the value and the state `r`. The frames in control and
the states have length at most `W`, and the frames that wait above `l` have cost at most `n`. -/
inductive Calls (body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ)
    (encF : φ ↪ List Bool) (encS : σ ↪ List Bool) (a : α) (W : ℕ) :
    List φ → (φ × Option β) × σ → ℕ → β × σ → Prop
  /-- The body returns a value. -/
  | ret {l : List φ} {c : φ × Option β} {s s' : σ} {v : β} {n : ℕ} :
    body (((c, l), s), a) = (.inr v, s') → (encF c.1).length ≤ W → (encS s).length ≤ W →
    Calls body encF encS a W l (c, s) n (v, s')
  /-- The body calls `child`, and `saved` resumes with its value. -/
  | call {l : List φ} {c : φ × Option β} {s s' : σ} {saved child : φ} {n n₁ n₂ : ℕ}
      {r₁ r₂ : β × σ} :
    body (((c, l), s), a) = (.inl (saved, child), s') → (encF c.1).length ≤ W →
    (encS s).length ≤ W → Calls body encF encS a W (saved :: l) ((child, none), s') n₁ r₁ →
    Calls body encF encS a W l ((saved, some r₁.1), r₁.2) n₂ r₂ →
    (encF saved).length + 1 + n₁ ≤ n → n₂ ≤ n → Calls body encF encS a W l (c, s) n r₂

namespace Calls

variable {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
  {encF : φ ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool} {a : α} {W : ℕ}

theorem mono {l : List φ} {c : (φ × Option β) × σ} {n n' : ℕ} {r : β × σ}
    (h : Calls body encF encS a W l c n r) (hn : n ≤ n') : Calls body encF encS a W l c n' r := by
  cases h with
  | ret hb hf hs => exact .ret hb hf hs
  | call hb hf hs h₁ h₂ hn₁ hn₂ => exact .call hb hf hs h₁ h₂ (by omega) (by omega)

/-- A run depends on the frame in control only through the answer of the body. -/
theorem congr {l : List φ} {c c' : φ × Option β} {s : σ} {n : ℕ} {r : β × σ}
    (h : Calls body encF encS a W l (c, s) n r)
    (hb : body (((c', l), s), a) = body (((c, l), s), a)) (hc : (encF c'.1).length ≤ W) :
    Calls body encF encS a W l (c', s) n r := by
  cases h with
  | ret h _ hs => exact .ret (hb.trans h) hc hs
  | call h _ hs h₁ h₂ h₃ h₄ => exact .call (hb.trans h) hc hs h₁ h₂ h₃ h₄

private theorem runs {A : ℕ} {T : (((φ × Option β) × List φ) × σ) × α → ℕ} {b N : ℕ}
    (hT : ∀ q, T (q, a) = (encPair (encPair (encPair encF (encOption encB)) (encList encF))
      encS q).length + A) (hb : ∀ v : β, (encB v).length ≤ b) {l : List φ}
    {c : (φ × Option β) × σ} {n : ℕ} {r : β × σ} (h : Calls body encF encS a W l c n r)
    (hN : cost encF l + n ≤ N) :
    Runs body T encF a l c (n + (20 * W + 20 * b + 20 * N + A + 40)) r := by
  have hfit {l : List φ} {f : φ} {o : Option β} {s : σ} {n : ℕ} (hf : (encF f).length ≤ W)
      (hs : (encS s).length ≤ W) (hl : cost encF l + n ≤ N) :
      T ((((f, o), l), s), a) ≤ n + (20 * W + 20 * b + 20 * N + A + 40) + cost encF l := by
    have hl' := CallStack.length_encList_le encF l
    have ho : (encOption encB o).length ≤ b + 1 := by
      rcases o with _ | v
      · simp
      · simpa using hb v
    rw [hT]
    simp only [length_encPair]
    omega
  induction h with
  | @ret l c s s' v n hbody hf hs => exact .ret hbody (hfit (o := c.2) hf hs hN)
  | @call l c s s' saved child n n₁ n₂ r₁ r₂ hbody hf hs _ _ hn₁ hn₂ ih₁ ih₂ =>
    exact .call hbody (hfit (o := c.2) hf hs hN) (ih₁ (by rw [cost_cons]; omega)) (ih₂ (by omega))
      (by omega) (by omega)

end Calls

namespace ComputableInSpace

variable {encA : α ↪ List Bool} {encF : φ ↪ List Bool} {encB : β ↪ List Bool}
  {encS : σ ↪ List Bool}

/-- **Recursion with linear scratch space.** The body takes a frame, the value that a call has just
returned to it, if any, the waiting frames, the innermost first, the shared state and the input.
It is computable in space linear in all of these but the input, and logarithmic in the input. If
the returned values are short and, on an input `a`, the first frame runs with frames in control
and states of length at most `W a` and waiting frames of cost at most `B a`, then the value and the
final state are computable within space `O(S + W + B + log n)` on inputs of length `n`. -/
theorem recWithCalls {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
    {init : α → φ × σ} {f : α → β × σ} {S W B : α → ℕ} {b : ℕ}
    (hinit : ComputableInSpace init encA (encPair encF encS) S)
    (hbody : ComputableInSpace body
      (encPair (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encA)
      (encPair (encSum (encPair encF encF) encB) encS) fun p =>
        (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS p.1).length +
          Nat.log2 (encA p.2).length)
    (hb : ∀ v : β, (encB v).length ≤ b)
    (h : ∀ a, Calls body encF encS a (W a) [] (((init a).1, none), (init a).2) (B a) (f a)) :
    ComputableInSpace f encA (encPair encB encS)
      fun a => S a + W a + B a + Nat.log2 (encA a).length := by
  refine (recWithRuns hinit hbody fun a => (h a).runs (A := Nat.log2 (encA a).length) (fun _ =>
      rfl) hb
    (N := B a) (by simp)).weaken ⟨20 * b + 100, fun a => ?_⟩
  have h₁ : b ≤ b * (S a + W a + B a + Nat.log2 (encA a).length + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  dsimp only
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end ComputableInSpace

end Turing.MultiTapeTM
