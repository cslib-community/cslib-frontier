/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Structure

/-!
# Verified indexed accumulator fold combinator (`forRangeFoldProg`)

This module provides a parameterized indexed monadic fold `forRangeFoldProg body env n init`
running `acc ← body ((env, k), acc)` for `k = 0, 1, …, n - 1` on the `Memory.Prog` monad, together
with its opaque step-safety domain `forRangeFoldSafe`, read-only state and cost lemmas
(`forRangeFoldProg_state`, `memoryCost_forRangeFoldProg_eq`, `memoryCost_forRangeFoldProg_le`),
forward safety induction (`forRangeFoldSafe_of_inv`), single-pass paired and standalone
`Memory.FramedTriple` induction rules (`forRangeFoldProg_framed`, `forRangeFoldProg_framed_triple`),
and uniform `Realizes .exact` (`work = 0`) certificate (`realizes_forRangeFoldProg`).

All constructions and specifications are original Word-RAM realization infrastructure over
`Memory.Prog`, `Memory.FramedTriple`, and `Realizes`.

## Main definitions

* `Cslib.WordRAM.Realization.forRangeFoldProg`: indexed monadic fold over `0, …, n - 1` carrying a
  typed accumulator `Acc`.
* `Cslib.WordRAM.Realization.forRangeFoldSafe`: step-by-step safety domain for `forRangeFoldProg`.

## Main results

* `Cslib.WordRAM.Realization.forRangeFoldProg_state`: memory preservation when `body` is read-only.
* `Cslib.WordRAM.Realization.forRangeFoldProg_inv`: total-interpreter invariant induction for
  `forRangeFoldProg` (without frontier or admissibility preconditions).
* `Cslib.WordRAM.Realization.memoryCost_forRangeFoldProg_eq`: exact total-interpreter memory cost
  when every step costs `c`.
* `Cslib.WordRAM.Realization.memoryCost_forRangeFoldProg_le`: total-interpreter cost bound under an
  invariant capping each step's memory cost by `c`.
* `Cslib.WordRAM.Realization.forRangeFoldSafe_of_inv`: forward `k < n` invariant induction for
  `forRangeFoldSafe`.
* `Cslib.WordRAM.Realization.forRangeFoldProg_framed`: single-pass paired safety and framed triple
  specification for `forRangeFoldProg` with uniform per-step cost `c` and modifies-region `S`.
* `Cslib.WordRAM.Realization.forRangeFoldProg_framed_triple`: standalone framed triple
  specification for `forRangeFoldProg` without a realization safety predicate.
* `Cslib.WordRAM.Realization.realizes_forRangeFoldProg`: uniform `Realizes .exact` (`work = 0`)
  certificate for `forRangeFoldProg` over `forRangeFoldSafe`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

/-! ## Indexed monadic fold (`forRangeFoldProg`) -/

private def forRangeFoldStep {Env Acc : Type} (body : (Env × ℕ) × Acc → Memory.Prog Acc)
    (x : Env × (ℕ × Acc)) : Memory.Prog (ℕ × Acc) := do
  let (env, (idx, acc)) := x
  let acc' ← body ((env, idx), acc)
  pure (idx + 1, acc')

/-- Execute `acc ← body ((env, k), acc)` sequentially for `k = 0, 1, …, n - 1`, starting from `init`
and returning the final accumulator. -/
def forRangeFoldProg {Env Acc : Type} (body : (Env × ℕ) × Acc → Memory.Prog Acc)
    (env : Env) (n : ℕ) (init : Acc) : Memory.Prog Acc := do
  let res ← iterate (forRangeFoldStep body) env n (0, init)
  pure res.2

/-- Step-by-step word-width safety domain for `forRangeFoldProg body env n init`: each reached step
`(k, acc)` for `k < n` satisfies `bodySafe w ((env, k), acc)`. Counter increments `k + 1 ≤ n` are
guaranteed to fit from the word-encoded input bound `n` inside `realizes_forRangeFoldProg`. -/
def forRangeFoldSafe {Env Acc : Type} (body : (Env × ℕ) × Acc → Memory.Prog Acc)
    (bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop)
    (w : ℕ) (env : Env) (n : ℕ) (init : Acc) (s : Memory.State) : Prop :=
  iterationSafe (forRangeFoldStep body)
    (fun w (e, (idx, acc)) t => bodySafe w ((e, idx), acc) t) w env n (0, init) s

/-- When `body` leaves memory unchanged, `forRangeFoldProg body` leaves memory unchanged in the
total interpreter. -/
theorem forRangeFoldProg_state {Env Acc : Type} {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {env : Env} (hro : ∀ k acc t, (Memory.spec 0).clientState t (body ((env, k), acc)) = t)
    (n : ℕ) (init : Acc) (s : Memory.State) :
    (Memory.spec 0).clientState s (forRangeFoldProg body env n init) = s := by
  unfold forRangeFoldProg
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact clientState_iterate_eq_of (forRangeFoldStep body) env
    (fun ⟨idx, acc⟩ t => by
      dsimp only [forRangeFoldStep]
      rw [StateTransitionSpec.clientState_bind, hro, StateTransitionSpec.clientState_pure])
    n (0, init) s

/-- Total-interpreter invariant induction for `forRangeFoldProg`: if `inv k acc t` holds at
`k = 0` and is preserved across each step `k < n`, then `inv n` holds on the final accumulator
and state without frontier or admissibility preconditions. -/
theorem forRangeFoldProg_inv {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc} {env : Env} {n : ℕ} {init : Acc} {s : Memory.State}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t →
      inv (k + 1) ((Memory.spec 0).clientResult t (body ((env, k), acc)))
        ((Memory.spec 0).clientState t (body ((env, k), acc)))) :
    inv n ((Memory.spec 0).clientResult s (forRangeFoldProg body env n init))
      ((Memory.spec 0).clientState s (forRangeFoldProg body env n init)) := by
  unfold forRangeFoldProg
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  obtain ⟨hsum, hinv⟩ := iterate_invariant_of (forRangeFoldStep body) env
    (fun rem (st : ℕ × Acc) t => st.1 + rem = n ∧ inv st.1 st.2 t)
    (fun rem ⟨idx, acc⟩ t ⟨hsum, hinv⟩ => by
      dsimp only [forRangeFoldStep]
      rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      exact ⟨by dsimp only; omega, hstep idx (by omega) acc t hinv⟩)
    (n := n) (a := (0, init)) (s := s) ⟨Nat.zero_add n, h₀⟩
  rw [Nat.add_zero] at hsum
  rwa [hsum] at hinv

/-- Exact memory cost of `forRangeFoldProg body env n init` when every step costs `c`. -/
theorem memoryCost_forRangeFoldProg_eq {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc} {env : Env} {c : ℕ}
    (hstep : ∀ k acc t, memoryCost (body ((env, k), acc)) t = c)
    (n : ℕ) (init : Acc) (s : Memory.State) :
    memoryCost (forRangeFoldProg body env n init) s = c * n := by
  unfold forRangeFoldProg
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact memoryCost_iterate_eq_of (forRangeFoldStep body) c env
    (fun ⟨idx, acc⟩ t => by
      dsimp only [forRangeFoldStep]
      rw [memoryCost_bind', memoryCost_pure, Nat.add_zero, hstep])
    n (0, init) s

/-- Total-interpreter memory cost bound for `forRangeFoldProg body`: at most `c * n` when an
invariant `inv k acc t` holds along the run and caps each step `k < n` by `c`. -/
theorem memoryCost_forRangeFoldProg_le {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc} {env : Env} {c : ℕ}
    {n : ℕ} {init : Acc} {s : Memory.State}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t →
      memoryCost (body ((env, k), acc)) t ≤ c ∧
        inv (k + 1) ((Memory.spec 0).clientResult t (body ((env, k), acc)))
          ((Memory.spec 0).clientState t (body ((env, k), acc)))) :
    memoryCost (forRangeFoldProg body env n init) s ≤ c * n := by
  unfold forRangeFoldProg
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  suffices ∀ rem idx acc t, idx + rem = n → inv idx acc t →
      memoryCost (iterate (forRangeFoldStep body) env rem (idx, acc)) t ≤ c * rem from
    this n 0 init s (Nat.zero_add n) h₀
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; simp [iterate]
  | succ rem ih =>
    intro idx acc t hsum hinv
    obtain ⟨hc, hinv'⟩ := hstep idx (by omega) acc t hinv
    rw [iterate, memoryCost_bind']
    dsimp only [forRangeFoldStep]
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure, Nat.mul_succ]
    have := ih (idx + 1) _ _ (by omega) hinv'
    omega

/-- Forward invariant induction for `forRangeFoldSafe`: given an invariant `inv k acc t` holding at
`k = 0` that implies `bodySafe w ((env, k), acc) t` and is preserved across each step `k < n`, the
full loop is step-safe. -/
theorem forRangeFoldSafe_of_inv {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    {w : ℕ} {env : Env} {n : ℕ} {init : Acc} {s : Memory.State}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t →
      bodySafe w ((env, k), acc) t ∧
        inv (k + 1) ((Memory.spec 0).clientResult t (body ((env, k), acc)))
          ((Memory.spec 0).clientState t (body ((env, k), acc)))) :
    forRangeFoldSafe body bodySafe w env n init s := by
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × Acc) t => st.1 + rem = n ∧ inv st.1 st.2 t)
    (fun rem ⟨idx, acc⟩ t ⟨hsum, hinv⟩ => ?_) ⟨Nat.zero_add n, h₀⟩
  obtain ⟨hbs, hinv'⟩ := hstep idx (by omega) acc t hinv
  refine ⟨hbs, ?_⟩
  dsimp only [forRangeFoldStep]
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact ⟨by dsimp only; omega, hinv'⟩

/-- Paired safety and framed triple specification for `forRangeFoldProg body env n init`: each step
`k < n` receives the invariant `inv k acc t` and cumulative frame `Memory.Modifies S s t`,
discharges `bodySafe w ((env, k), acc) t`, costs at most `c`, and establishes `inv (k + 1) acc' t'`;
the full loop establishes both `forRangeFoldSafe` and a framed triple of cost `c * n` with
modifies-region `S`. -/
theorem forRangeFoldProg_framed {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    {w c : ℕ} {S : Set ℕ} {env : Env} {n : ℕ} {init : Acc} {s : Memory.State}
    {Q : Acc → Memory.State → Prop}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t → Memory.Modifies S s t →
      bodySafe w ((env, k), acc) t ∧
        Memory.FramedTriple w t (body ((env, k), acc)) c S (inv (k + 1)))
    (hpost : ∀ acc t, inv n acc t → Memory.Modifies S s t → Q acc t) :
    forRangeFoldSafe body bodySafe w env n init s ∧
      Memory.FramedTriple w s (forRangeFoldProg body env n init) (c * n) S Q := by
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (s := s) (c := c) (S := S)
    (body := forRangeFoldStep body)
    (safe := fun w (e, (idx, acc)) t => bodySafe w ((e, idx), acc) t)
    (d := env) (n := n) (a₀ := (0, init)) (Q := fun st t => Q st.2 t)
    (fun k st t => st.1 = k ∧ inv k st.2 t) ⟨rfl, h₀⟩
    (fun k hk ⟨idx, acc⟩ t ⟨hidx, hinv⟩ hmod => by
      dsimp only at hidx hinv
      subst hidx
      obtain ⟨hbs, hs⟩ := hstep idx hk acc t hinv hmod
      refine ⟨hbs, ?_⟩
      dsimp only [forRangeFoldStep]
      framed_triple
      exact ⟨rfl, clientResult_width _ _ _ ▸ clientState_width _ _ _ ▸ hs.post⟩)
    fun _ t h hmod => hpost _ t h.2 hmod
  refine ⟨hsafe, ?_⟩
  unfold forRangeFoldProg
  framed_triple
  exact clientResult_width _ _ _ ▸ clientState_width _ _ _ ▸ hloop.post

/-- Standalone framed triple specification for `forRangeFoldProg body env n init` without a
realization safety predicate, for loops whose realization is proved separately via
`forRangeFoldSafe_of_inv`. -/
theorem forRangeFoldProg_framed_triple {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {w c : ℕ} {S : Set ℕ} {env : Env} {n : ℕ} {init : Acc} {s : Memory.State}
    {Q : Acc → Memory.State → Prop}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t → Memory.Modifies S s t →
      Memory.FramedTriple w t (body ((env, k), acc)) c S (inv (k + 1)))
    (hpost : ∀ acc t, inv n acc t → Memory.Modifies S s t → Q acc t) :
    Memory.FramedTriple w s (forRangeFoldProg body env n init) (c * n) S Q :=
  (forRangeFoldProg_framed (bodySafe := fun _ _ _ => True) inv h₀
    (fun k hk acc t hi hm => ⟨trivial, hstep k hk acc t hi hm⟩) hpost).2

private theorem realizes_forRangeFoldStep {Env Acc : Type} {kE kA : ℕ}
    (eE : Env ↪ (Fin kE → ℕ)) (eA : Acc ↪ (Fin kA → ℕ))
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    (hbody : Realizes .exact body (appendWords (appendWords eE wordWords) eA) eA
      bodySafe (fun _ _ => 0)) :
    Realizes .exact (forRangeFoldStep body)
      (appendWords eE (appendWords wordWords eA)) (appendWords wordWords eA)
      (fun w (e, (idx, acc)) t => bodySafe w ((e, idx), acc) t ∧ Fits w (idx + 1))
      (fun _ _ => 0) := by
  let eIn := appendWords eE (appendWords wordWords eA)
  let eAfter := appendWords eIn eA
  let ixCur : Fin (kE + (1 + kA)) := Fin.natAdd kE (Fin.castAdd kA 0)
  let ixCur' : Fin ((kE + (1 + kA)) + kA) := Fin.castAdd kA ixCur
  have : NeZero ((kE + (1 + kA)) + kA) := ⟨by omega⟩
  let ixBody : Fin ((kE + 1) + kA) → Fin (kE + (1 + kA)) :=
    Fin.addCases
      (Fin.addCases (fun j => Fin.castAdd (1 + kA) j)
        (fun j => Fin.natAdd kE (Fin.castAdd kA j)))
      (fun j => Fin.natAdd kE (Fin.natAdd 1 j))
  have hBody := hbody.reindex (fun (e, (idx, acc)) => ((e, idx), acc)) eIn ixBody fun _ =>
    Fin.addCases
      (Fin.addCases (fun j => by simp [ixBody, eIn, appendWords_castAdd])
        (fun j => by simp [ixBody, eIn, appendWords_natAdd, appendWords_castAdd]))
      (fun j => by simp [ixBody, eIn, appendWords_natAdd])
  let bound (v : Fin ((kE + (1 + kA)) + kA) → ℕ) : ℕ :=
    max (v ixCur' + 1) (Finset.univ.sup' Finset.univ_nonempty v)
  have hAdv : Realizes .exact
      (fun ((_, (idx, _)), acc') => pure (idx + 1, acc'))
      eAfter (appendWords wordWords eA)
      (fun w ((_, (idx, _)), _) _ => Fits w (idx + 1)) (fun _ _ => 0) := by
    refine (Realizes.pure₀ (B := .exact) eAfter (appendWords wordWords eA)
      (fun ((_, (idx, _)), acc') => (idx + 1, acc'))
      (Fin.addCases (fun _ v => v ixCur' + 1) (fun j v => v (Fin.natAdd _ j)))
      (P := fun _ => True) (bound := bound) (need := fun w v => Fits w (v ixCur' + 1))
      (fun _ => Fin.addCases
        (fun _ => by
          simp [ixCur', ixCur, eAfter, eIn, wordWords, appendWords_castAdd, appendWords_natAdd])
        (fun j => by simp [eAfter, appendWords_natAdd]))
      (fun i => by
        refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
        · rw [Fin.addCases_left]
          exact .add (.proj ixCur' fun _ _ => le_trans (Nat.le_succ _) (le_max_left _ _))
            (.const 1 fun _ _ => le_trans (Nat.le_add_left _ _) (le_max_left _ _))
            fun _ _ => le_max_left _ _
        · rw [Fin.addCases_right]
          exact .proj (Fin.natAdd _ j) fun v _ =>
            le_trans (Finset.le_sup' v (Finset.mem_univ _)) (le_max_right _ _))
      (fun _ _ hw _ hfit =>
        max_lt_iff.mpr ⟨hfit, (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => hw j⟩)
      ).consequence_valid ?_
    rintro w ⟨⟨e, ⟨idx, acc⟩⟩, acc'⟩ _ _ _ _ hfit
    exact ⟨trivial, by
      simpa [ixCur', ixCur, eAfter, eIn, wordWords, appendWords_castAdd, appendWords_natAdd]
        using hfit⟩
  exact (hBody.bind₀ hAdv).consequence_valid fun _ _ _ _ _ _ h => h

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `forRangeFoldProg body` over its
`forRangeFoldSafe` domain. -/
theorem realizes_forRangeFoldProg {Env Acc : Type} [WordEncoding Env] [WordEncoding Acc]
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    (hbody : Realizes .exact body WordEncoding.encode WordEncoding.encode bodySafe (fun _ _ => 0))
    (hquery : ∀ x t, 1 ≤ memoryCost (body x) t) :
    Realizes .exact (fun ((env, n), init) => forRangeFoldProg body env n init)
      WordEncoding.encode WordEncoding.encode
      (fun w ((env, n), init) s => forRangeFoldSafe body bodySafe w env n init s)
      (fun _ _ => 0) := by
  let eE := WordEncoding.encode (α := Env)
  let eA := WordEncoding.encode (α := Acc)
  let eState := appendWords wordWords eA
  let eIn := appendWords (appendWords eE wordWords) eA
  let eWithZero := appendWords eIn wordWords
  have : NeZero (((WordEncoding.width Env + 1) + WordEncoding.width Acc) + 1 +
      (1 + WordEncoding.width Acc)) := ⟨by omega⟩
  have hZero : Realizes .exact (fun _ : (Env × ℕ) × Acc => pure (0 : ℕ)) eIn wordWords
      (fun _ _ _ => True) (fun _ _ => 0) :=
    (Realizes.pure₀ (B := .exact) eIn wordWords (fun _ => 0) (fun _ _ => 0) (P := fun _ => True)
      (bound := fun _ => 0) (need := fun _ _ => True) (fun _ _ => rfl)
      (fun _ => .const 0 fun _ _ => le_rfl) (fun w _ _ _ _ => fits_zero w)).consequence_valid
      fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  have hloop := Realizes.iterate₀ eE eState (realizes_forRangeFoldStep eE eA hbody) fun x s => by
    dsimp only [forRangeFoldStep]
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    exact hquery _ s
  let ixLoop : Fin ((WordEncoding.width Env + (1 + WordEncoding.width Acc)) + 1) →
      Fin (((WordEncoding.width Env + 1) + WordEncoding.width Acc) + 1) :=
    Fin.addCases
      (Fin.addCases
        (fun j => Fin.castAdd 1 (Fin.castAdd (WordEncoding.width Acc) (Fin.castAdd 1 j)))
        (Fin.addCases
          (fun j => Fin.natAdd ((WordEncoding.width Env + 1) + WordEncoding.width Acc) j)
          (fun j => Fin.castAdd 1 (Fin.natAdd (WordEncoding.width Env + 1) j))))
      (fun j => Fin.castAdd 1 (Fin.castAdd (WordEncoding.width Acc)
        (Fin.natAdd (WordEncoding.width Env) j)))
  have hLoop := hloop.reindex (fun (((e, n), init), z) => ((e, (z, init)), n)) eWithZero ixLoop
    fun _ => Fin.addCases
      (Fin.addCases
        (fun j => by simp [appendWords, ixLoop, eWithZero, eIn])
        (Fin.addCases
          (fun j => by simp [appendWords, ixLoop, eWithZero, eState])
          (fun j => by simp [appendWords, ixLoop, eWithZero, eIn, eState])))
      (fun j => by simp [appendWords, ixLoop, eWithZero, eIn])
  have hProj := (RealizesBounded.pure₀_sup (B := .exact) (appendWords eWithZero eState) eA
    (fun (_, res) => res.2) (fun j v => v (Fin.natAdd _ (Fin.natAdd 1 j)))
    (fun _ j => by simp [eState, appendWords_natAdd])
    (fun j => .proj _ fun v _ => Finset.le_sup' v (Finset.mem_univ _))).toRealizes
  have hComb := (hZero.bind₀ (hLoop.bind₀ hProj)).congr fun _ => rfl
  refine hComb.consequence_valid fun w ((env, n), init) s hwords _ _ hsafe => ⟨trivial, ?_, trivial⟩
  have hfit : Fits w n := by
    simpa [WordEncoding.encode, eIn, appendWords_castAdd, appendWords_natAdd, wordWords] using
      hwords (Fin.castAdd (WordEncoding.width Acc) (Fin.natAdd (WordEncoding.width Env) 0))
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × Acc) t => st.1 + rem = n ∧
      iterationSafe (forRangeFoldStep body)
        (fun w (e, (idx, acc)) t => bodySafe w ((e, idx), acc) t) w env rem st t)
    (fun rem ⟨idx, acc⟩ t ⟨hsum, hbs, hnext⟩ =>
      ⟨⟨hbs, by fits⟩, by
        simp only [forRangeFoldStep, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure]
        dsimp only at hsum
        omega, hnext⟩)
    ⟨Nat.zero_add n, hsafe⟩

end Cslib.WordRAM.Realization
