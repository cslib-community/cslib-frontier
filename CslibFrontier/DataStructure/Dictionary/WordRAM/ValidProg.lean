/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold

/-!
# Generic `ValidMem` and `ValidProg` Combinators for `Memory.Prog`

This module defines the frontier-parametric memory well-formedness predicate `ValidMem` and the
memory-history admissibility wrapper `ValidProg` for `Memory.Prog` clients, together with generic
monadic (`pure`, `bind`, `seq`, `ite`, read-only bind), bounded-iteration (`iterate`, potential
and read-only inductions), indexed-fold (`forRangeFoldProg`), and bounded-while (`boundedWhile`)
combinators.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.ValidMem`: memory state well-formedness at word
  width `w` and frontier `≥ F`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.ValidProg`: predicate asserting that a
  `Memory.Prog` client produces a valid memory history from `s` whenever `ValidMem w F s` holds.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validMem_clientState`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.ValidProg.of_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.ValidProg.of_frontier_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_pure`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_bind`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.bind_of_readOnly`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_seq`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_ite`: monadic and read-only
  composition rules for `ValidProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_iterate`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_iterate_of_inv`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_iterate_potential`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_iterate_readOnly`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_boundedWhile`: bounded-loop and
  while-loop safety, admissibility, potential, and read-only induction rules for `ValidProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_forRangeFold_of_inv`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_forRangeFold_readOnly`: indexed-fold
  safety, admissibility, and invariant induction rules for `ValidProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory

/-- A memory state is well-formed at word size `w` and has frontier at least `F`. -/
@[expose] def ValidMem (w F : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ F ≤ s.frontier

/-- A `Memory.Prog` client produces a valid memory history from `s` whenever `ValidMem w F s`
holds. -/
@[expose] def ValidProg {α : Type} (w F : ℕ) (s : Memory.State) (p : Memory.Prog α) : Prop :=
  ValidMem w F s → (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)

theorem validMem_clientState {α : Type} {w F : ℕ} {s : Memory.State} {p : Memory.Prog α}
    (hm : ValidMem w F s) (hp : ValidProg w F s p) :
    ValidMem w F ((Memory.spec 0).clientState s p) :=
  ⟨wellFormed_clientState hm.1 (hp hm),
    hm.2.trans (Memory.frontier_le_clientState (w := 0) s p)⟩

/-- Monotonicity of `ValidProg` in the required minimum frontier `F`. -/
theorem ValidProg.of_le {α : Type} {w F₁ F₂ : ℕ} {s : Memory.State} {p : Memory.Prog α}
    (hle : F₁ ≤ F₂) (hp : ValidProg w F₁ s p) : ValidProg w F₂ s p :=
  fun hm => hp ⟨hm.1, hle.trans hm.2⟩

/-- Discharge a `ValidProg w F` proof to `ValidProg w 0` once `F ≤ s.frontier` is known. -/
theorem ValidProg.of_frontier_le {α : Type} {w F : ℕ} {s : Memory.State} {p : Memory.Prog α}
    (hf : F ≤ s.frontier) (hp : ValidProg w F s p) : ValidProg w 0 s p :=
  fun hm => hp ⟨hm.1, hf⟩

theorem validProg_pure {α : Type} {w F : ℕ} {s : Memory.State} (a : α) :
    ValidProg w F s (pure a) :=
  fun _ => trivial

theorem validProg_bind {α β : Type} {w F : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {q : α → Memory.Prog β}
    (hp : ValidProg w F s p)
    (hq : ValidProg w F ((Memory.spec 0).clientState s p)
      (q ((Memory.spec 0).clientResult s p))) :
    ValidProg w F s (p >>= q) :=
  fun hm => (validHistory_bind' w p q s).mpr ⟨hp hm, hq (validMem_clientState hm hp)⟩

/-- For a valid prefix that leaves the state unchanged and returns `r`, the continuation at `r`
determines the final state, result and validity. The bind cost adds the prefix cost. -/
theorem bind_of_readOnly {α : Type} {w F : ℕ} {s : Memory.State} {p : Memory.Prog α}
    {r : α} (hst : (Memory.spec 0).clientState s p = s)
    (hres : (Memory.spec 0).clientResult s p = r) (hvp : ValidProg w F s p) :
    ∀ (β : Type) (k : α → Memory.Prog β),
      (Memory.spec 0).clientState s (p >>= k) = (Memory.spec 0).clientState s (k r) ∧
      (Memory.spec 0).clientResult s (p >>= k) = (Memory.spec 0).clientResult s (k r) ∧
      memoryCost (p >>= k) s = memoryCost p s + memoryCost (k r) s ∧
      (ValidProg w F s (p >>= k) ↔ ValidProg w F s (k r)) := fun _ k => by
  refine ⟨by rw [StateTransitionSpec.clientState_bind, hst, hres],
    by rw [StateTransitionSpec.clientResult_bind, hst, hres],
    by rw [memoryCost_bind', hst, hres], fun h hm => ?_, fun h => validProg_bind hvp ?_⟩
  · have htail := ((validHistory_bind' w p k s).mp (h hm)).2
    rwa [hst, hres] at htail
  · rwa [hst, hres]

theorem validProg_seq {α β : Type} {w F : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {r : Memory.Prog β}
    (hp : ValidProg w F s p)
    (hr : ∀ s', ValidProg w F s' r) :
    ValidProg w F s (p >>= fun _ => r) :=
  validProg_bind hp (hr _)

theorem validProg_ite {α : Type} {w F : ℕ} {s : Memory.State} {c : Prop} [Decidable c]
    {p₁ p₂ : Memory.Prog α}
    (h₁ : c → ValidProg w F s p₁) (h₂ : ¬c → ValidProg w F s p₂) :
    ValidProg w F s (if c then p₁ else p₂) := by
  split_ifs with h
  · exact h₁ h
  · exact h₂ h

theorem validProg_iterate {δ σ : Type} {w F : ℕ}
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {d : δ} (n : ℕ) (a : σ) (s : Memory.State)
    (hbody : ∀ a' s', safe w (d, a') s' → ValidProg w F s' (body (d, a')))
    (hsafe : iterationSafe body safe w d n a s) :
    ValidProg w F s (iterate body d n a) := by
  induction n generalizing a s with
  | zero => exact validProg_pure a
  | succ n ih =>
    exact validProg_bind (hbody a s hsafe.1) (ih _ _ hsafe.2)

/-- Bounded iteration invariant induction for `ValidProg`: if each of the first `n` steps, from
any state satisfying the step-indexed invariant `inv k`, is safe and admissible and establishes
`inv (k + 1)`, then the loop is safe and admissible and ends in `inv n`. Frontier, frame and
read-only facts are carried by `inv`. -/
theorem validProg_iterate_of_inv {δ σ : Type} {w F : ℕ}
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop} {d : δ} {n : ℕ}
    (inv : ℕ → σ → Memory.State → Prop)
    (hstep : ∀ k < n, ∀ a s, inv k a s →
      safe w (d, a) s ∧ ValidProg w F s (body (d, a)) ∧
        inv (k + 1) ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))))
    {a : σ} {s : Memory.State} (h₀ : inv 0 a s) :
    iterationSafe body safe w d n a s ∧ ValidProg w F s (iterate body d n a) ∧
      inv n ((Memory.spec 0).clientResult s (iterate body d n a))
        ((Memory.spec 0).clientState s (iterate body d n a)) := by
  induction n generalizing inv a s with
  | zero => exact ⟨trivial, validProg_pure a, h₀⟩
  | succ n ih =>
    obtain ⟨hs, hv, h₁⟩ := hstep 0 n.succ_pos a s h₀
    obtain ⟨hs', hv', hn⟩ :=
      ih (fun k => inv (k + 1)) (fun k hk => hstep (k + 1) (Nat.succ_lt_succ hk)) h₁
    refine ⟨⟨hs, by rw [clientResult_width, clientState_width]; exact hs'⟩,
      validProg_bind hv hv', ?_⟩
    rw [iterate, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
    exact hn

/-- If a safe, valid step spends at most `B` plus the drop in potential and preserves
the invariant for the remaining steps, the whole iteration costs at most `B * n` plus the
total drop. Admissibility is conditional on initial `ValidMem`, as in `ValidProg`. -/
theorem validProg_iterate_potential {δ σ : Type} {w F B : ℕ}
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop} {d : δ}
    (inv : ℕ → σ → Memory.State → Prop) (pot : σ → Memory.State → ℕ)
    (hstep : ∀ r a s, inv (r + 1) a s →
      let p := body (d, a)
      let a' := (Memory.spec 0).clientResult s p
      let s' := (Memory.spec 0).clientState s p
      safe w (d, a) s ∧ ValidProg w F s p ∧
        memoryCost p s + pot a' s' ≤ B + pot a s ∧ inv r a' s')
    {n : ℕ} {a : σ} {s : Memory.State} (h₀ : inv n a s) :
    let p := iterate body d n a
    let a' := (Memory.spec 0).clientResult s p
    let s' := (Memory.spec 0).clientState s p
    iterationSafe body safe w d n a s ∧ ValidProg w F s p ∧
      memoryCost p s + pot a' s' ≤ B * n + pot a s ∧ inv 0 a' s' := by
  induction n generalizing a s with
  | zero => exact ⟨trivial, validProg_pure a, by simp [iterate, client_simps], h₀⟩
  | succ n ih =>
    obtain ⟨hs, hv, hc, hi⟩ := hstep n a s h₀
    obtain ⟨hs', hv', hc', hi'⟩ := ih hi
    refine ⟨⟨hs, by rw [clientResult_width, clientState_width]; exact hs'⟩,
      validProg_bind hv hv', ?_⟩
    rw [iterate, memoryCost_bind', StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientState_bind, Nat.mul_succ]
    exact ⟨by omega, hi'⟩

/-- A read-only loop whose `k`-th step, from `f k` at the fixed state `s`, is safe and admissible,
leaves `s` unchanged and returns `f (k + 1)`. -/
theorem validProg_iterate_readOnly {δ σ : Type} {w F : ℕ}
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop} {d : δ} {n : ℕ}
    {s : Memory.State} (f : ℕ → σ)
    (hstep : ∀ k < n, safe w (d, f k) s ∧ ValidProg w F s (body (d, f k)) ∧
      (Memory.spec 0).clientState s (body (d, f k)) = s ∧
      (Memory.spec 0).clientResult s (body (d, f k)) = f (k + 1)) :
    iterationSafe body safe w d n (f 0) s ∧ ValidProg w F s (iterate body d n (f 0)) ∧
      (Memory.spec 0).clientState s (iterate body d n (f 0)) = s ∧
      (Memory.spec 0).clientResult s (iterate body d n (f 0)) = f n :=
  validProg_iterate_of_inv (fun k a t => t = s ∧ a = f k)
    (fun k hk _ _ ⟨ht, ha⟩ => by subst ht ha; exact hstep k hk) ⟨rfl, rfl⟩

/-- Indexed fold invariant induction for `ValidProg`: if each step `k < n`, from any accumulator
and state satisfying `inv k a t`, is safe and admissible and establishes `inv (k + 1)` on the
step's result and state, then `forRangeFoldProg body env n init` is safe and admissible and ends
in `inv n`. -/
theorem validProg_forRangeFold_of_inv {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {safe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    {w F n : ℕ} {env : Env} {init : Acc} {s : Memory.State}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ a t, inv k a t →
      safe w ((env, k), a) t ∧
      ValidProg w F t (body ((env, k), a)) ∧
      inv (k + 1) ((Memory.spec 0).clientResult t (body ((env, k), a)))
        ((Memory.spec 0).clientState t (body ((env, k), a)))) :
    forRangeFoldSafe body safe w env n init s ∧
    ValidProg w F s (forRangeFoldProg body env n init) ∧
    inv n ((Memory.spec 0).clientResult s (forRangeFoldProg body env n init))
      ((Memory.spec 0).clientState s (forRangeFoldProg body env n init)) :=
  ⟨forRangeFoldSafe_of_inv inv h₀ fun k hk a t hi =>
      let ⟨hs, _, hi'⟩ := hstep k hk a t hi
      ⟨hs, hi'⟩,
    fun hvm => validHistory_forRangeFoldProg (fun k a t => ValidMem w F t ∧ inv k a t) ⟨hvm, h₀⟩
      fun k hk a t ⟨hvm_t, hi⟩ =>
        let ⟨_, hvp, hi'⟩ := hstep k hk a t hi
        ⟨hvp hvm_t, validMem_clientState hvm_t hvp, hi'⟩,
    forRangeFoldProg_inv inv h₀ fun k hk a t hi => (hstep k hk a t hi).2.2⟩

/-- Read-only indexed fold induction for `ValidProg`: if each step `k < n`, from `f k` at the fixed
state `s`, is safe and admissible, leaves `s` unchanged, and returns `f (k + 1)`, then
`forRangeFoldProg body env n (f 0)` is safe and admissible, preserves `s`, and returns `f n`. -/
theorem validProg_forRangeFold_readOnly {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {safe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    {w F n : ℕ} {env : Env} {s : Memory.State} (f : ℕ → Acc)
    (hstep : ∀ k < n,
      safe w ((env, k), f k) s ∧
      ValidProg w F s (body ((env, k), f k)) ∧
      (Memory.spec 0).clientState s (body ((env, k), f k)) = s ∧
      (Memory.spec 0).clientResult s (body ((env, k), f k)) = f (k + 1)) :
    forRangeFoldSafe body safe w env n (f 0) s ∧
    ValidProg w F s (forRangeFoldProg body env n (f 0)) ∧
    (Memory.spec 0).clientState s (forRangeFoldProg body env n (f 0)) = s ∧
    (Memory.spec 0).clientResult s (forRangeFoldProg body env n (f 0)) = f n := by
  obtain ⟨hs, hvp, hr, hst⟩ := validProg_forRangeFold_of_inv (body := body) (safe := safe)
    (w := w) (F := F) (n := n) (env := env) (init := f 0) (s := s)
    (fun k a t => a = f k ∧ t = s) ⟨rfl, rfl⟩ fun k hk _ _ ⟨ha, ht⟩ => by
      subst ha
      subst ht
      obtain ⟨hs, hvp, hst, hr⟩ := hstep k hk
      exact ⟨hs, hvp, hr, hst⟩
  exact ⟨hs, hvp, hst, hr⟩

theorem validProg_boundedWhile {δ σ : Type} {w F : ℕ}
    {guard : δ → σ → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {d : δ} (n : ℕ) (a : σ) (s : Memory.State)
    (hbody : ∀ a' s', safe w (d, a') s' → ValidProg w F s' (body (d, a')))
    (hsafe : whileSafe guard body safe w d n a s) :
    ValidProg w F s (boundedWhile guard body d n a) := by
  induction n generalizing a s with
  | zero => exact validProg_pure a
  | succ n ih =>
    unfold boundedWhile
    unfold whileSafe at hsafe
    split_ifs at hsafe ⊢ with hg
    · exact validProg_bind (hbody a s hsafe.1) (ih _ _ hsafe.2)
    · exact validProg_pure a

end Cslib.DataStructure.Dictionary.WordRAM.Succinct

end
