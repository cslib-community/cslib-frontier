/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.Realize

/-!
# Parameterized read-only array folds, linear membership scans, and exponentiation

This module provides reusable read-only `Memory.Prog` scan and exponentiation primitives:

1. `arrayFoldProg`: a parameterized read-only left fold over a contiguous memory slice
   `[base, base + len)`, pairing a region-empty `Memory.FramedTriple` specification
   (`arrayFoldProg_framed`, plus pure-step `List.foldl` specialization
   `arrayFoldProg_pure_framed`) and total-interpreter cost/result laws
   (`memoryCost_arrayFoldProg_le`, `arrayFoldProg_pure_result`,
   `arrayFoldProg_pure_result_holdsList`) with a uniform `Realizes .exact` (`work = 0`)
   certificate (`realizes_arrayFoldProg`) discharged from a pure accumulator invariant on the
   unchanged memory state.
2. `arrayContainsProg`: linear membership scan over `[base, base + len)`, returning `1` iff
   `target` occurs in the slice and `0` otherwise, instantiated directly from `arrayFoldProg`.
3. `arrayMaxProg`: linear maximum scan over `[base, base + len)`, returning the maximum word (or
   `0` on an empty slice), instantiated directly from `arrayFoldProg`.
4. `powProg`: bounded-word repeated-multiplication exponentiation computing `base ^ exp` in `exp`
   read-only steps, with both `RealizesBounded .exact` and `Realizes .exact` certificates.

All constructions and specifications are original Word-RAM realization infrastructure over
`Memory.Prog` and `Memory.FramedTriple`.

## Main definitions

* `Cslib.WordRAM.Realization.arrayFoldProg`: parameterized read-only array-fold loop combinator.
* `Cslib.WordRAM.Realization.arrayContainsProg`: linear membership scan over `[base, base + len)`.
* `Cslib.WordRAM.Realization.arrayMaxProg`: linear maximum scan over `[base, base + len)`.
* `Cslib.WordRAM.Realization.powProg`: bounded-word exponentiation `base ^ exp`.

## Main results

* `Cslib.WordRAM.Realization.arrayFoldProg_state`,
  `Cslib.WordRAM.Realization.memoryCost_arrayFoldProg_le`,
  `Cslib.WordRAM.Realization.arrayFoldProg_framed`,
  `Cslib.WordRAM.Realization.arrayFoldProg_pure_framed`,
  `Cslib.WordRAM.Realization.arrayFoldProg_pure_result`,
  `Cslib.WordRAM.Realization.arrayFoldProg_pure_result_holdsList`,
  `Cslib.WordRAM.Realization.realizes_arrayFoldProg`: specifications and realization certificate
  for `arrayFoldProg`.
* `Cslib.WordRAM.Realization.arrayContainsProg_state`,
  `Cslib.WordRAM.Realization.arrayContainsProg_result`,
  `Cslib.WordRAM.Realization.arrayContainsProg_holdsList`,
  `Cslib.WordRAM.Realization.realizes_arrayContainsProg`: specifications and realization
  certificate for `arrayContainsProg`.
* `Cslib.WordRAM.Realization.arrayMaxProg_state`,
  `Cslib.WordRAM.Realization.memoryCost_arrayMaxProg_le`,
  `Cslib.WordRAM.Realization.arrayMaxProg_framed`,
  `Cslib.WordRAM.Realization.arrayMaxProg_spec`,
  `Cslib.WordRAM.Realization.realizes_arrayMaxProg`: specifications and realization certificate
  for `arrayMaxProg`.
* `Cslib.WordRAM.Realization.powProg_state`, `Cslib.WordRAM.Realization.powProg_result`,
  `Cslib.WordRAM.Realization.powProg_spec`, `Cslib.WordRAM.Realization.realizesBounded_powProg`,
  `Cslib.WordRAM.Realization.realizes_powProg`: specifications and realization certificates for
  `powProg`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

/-! ## Parameterized read-only array fold (`arrayFoldProg`) -/

private def arrayFoldStep {Env Acc : Type}
    (step : (Env × Acc) × ℕ → Memory.Prog Acc) (x : Env × (ℕ × Acc)) : Memory.Prog (ℕ × Acc) := do
  let (env, (cur, acc)) := x
  let v ← Memory.read cur
  let acc' ← step ((env, acc), v)
  pure (cur + 1, acc')

/-- Read-only left fold over the `len` consecutive words `[base, base + len)`, starting from
accumulator `init` and updating it at each word via `step ((env, acc), v)`. -/
def arrayFoldProg {Env Acc : Type}
    (step : (Env × Acc) × ℕ → Memory.Prog Acc) (env : Env) (base len : ℕ) (init : Acc) :
    Memory.Prog Acc := do
  let res ← iterate (arrayFoldStep step) env len (base, init)
  pure res.2

/-- When `step` leaves memory unchanged, `arrayFoldProg step` leaves memory unchanged in the total
interpreter. -/
theorem arrayFoldProg_state {Env Acc : Type} {step : (Env × Acc) × ℕ → Memory.Prog Acc}
    (hro : ∀ x t, (Memory.spec 0).clientState t (step x) = t)
    (env : Env) (base len : ℕ) (init : Acc) (s : Memory.State) :
    (Memory.spec 0).clientState s (arrayFoldProg step env base len init) = s := by
  unfold arrayFoldProg
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact clientState_iterate_eq_of (arrayFoldStep step) env
    (fun a t => by
      dsimp only [arrayFoldStep]
      rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hro,
        StateTransitionSpec.clientState_pure])
    len (base, init) s

/-- Total-interpreter memory cost bound for `arrayFoldProg step`: at most `(c + 1) * len` when
each step costs at most `c`. -/
theorem memoryCost_arrayFoldProg_le {Env Acc : Type}
    {step : (Env × Acc) × ℕ → Memory.Prog Acc} {c : ℕ}
    (hstep : ∀ x t, memoryCost (step x) t ≤ c)
    (env : Env) (base len : ℕ) (init : Acc) (s : Memory.State) :
    memoryCost (arrayFoldProg step env base len init) s ≤ (c + 1) * len := by
  unfold arrayFoldProg
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact memoryCost_iterate_le_of (arrayFoldStep step) (c + 1) env (fun x t => by
    dsimp only [arrayFoldStep]
    simp only [memoryCost_bind', memoryCost_read, memoryCost_pure, Nat.add_zero]
    exact Nat.add_comm 1 c ▸ Nat.add_le_add_left (hstep _ _) 1) len (base, init) s

/-- Framed triple specification for `arrayFoldProg` with an arbitrary read-only step `step` of
memory cost at most `c`. Total memory cost is at most `(c + 1) * len` with empty frame `∅`. -/
theorem arrayFoldProg_framed {Env Acc : Type} {step : (Env × Acc) × ℕ → Memory.Prog Acc}
    {w c : ℕ} {env : Env} {base len : ℕ} {init : Acc} {s : Memory.State}
    (inv : ℕ → Acc → Prop) (hbound : base + len ≤ s.frontier) (h₀ : inv 0 init)
    (hstep : ∀ k < len, ∀ acc, inv k acc →
      Memory.FramedTriple w s (step ((env, acc), s.mem (base + k))) c ∅ fun acc' t =>
        inv (k + 1) acc' ∧ t = s) :
    Memory.FramedTriple w s (arrayFoldProg step env base len init) ((c + 1) * len) ∅
      fun r t => inv len r ∧ t = s := by
  obtain ⟨-, hloop⟩ := Memory.FramedTriple.iterate (w := w) (s := s) (c := c + 1) (S := ∅)
    (body := arrayFoldStep step) (safe := fun _ _ _ => True) (d := env) (n := len)
    (a₀ := (base, init)) (Q := fun st t => inv len st.2 ∧ t = s)
    (fun k st t => st.1 = base + k ∧ inv k st.2 ∧ t = s) ⟨rfl, h₀, rfl⟩
    (fun k hk ⟨cur, acc⟩ t ⟨hcur, hinv, ht⟩ _ => by
      dsimp only at hcur hinv
      subst ht hcur
      refine ⟨trivial, ?_⟩
      have hs := hstep k hk acc hinv
      dsimp only [arrayFoldStep]
      framed_triple
      exact ⟨by omega, (framedTriple_iff_realization.mp hs).2.2.2⟩)
    fun _ _ ⟨_, hinv, ht⟩ _ => ⟨hinv, ht⟩
  unfold arrayFoldProg
  framed_triple
  exact (framedTriple_iff_realization.mp hloop).2.2.2

/-- Framed triple specification for `arrayFoldProg` with a pure step `f : Env → Acc → ℕ → Acc`:
costs at most `len`, preserves `s` exactly, and returns the `List.foldl` over the `len` words
starting at `base`. -/
theorem arrayFoldProg_pure_framed {Env Acc : Type} {f : Env → Acc → ℕ → Acc}
    {w : ℕ} {env : Env} {base len : ℕ} {init : Acc} {s : Memory.State}
    (hbound : base + len ≤ s.frontier) :
    Memory.FramedTriple w s
      (arrayFoldProg (fun ((e, a), v) => pure (f e a v)) env base len init) len ∅
      fun r t =>
        r = (List.ofFn fun i : Fin len => s.mem (base + i.val)).foldl (f env) init ∧ t = s := by
  have h := arrayFoldProg_framed (w := w) (c := 0)
    (step := fun ((e, a), v) => pure (f e a v)) (env := env) (base := base) (len := len)
    (init := init) (s := s)
    (fun k acc => acc = (List.ofFn fun i : Fin k => s.mem (base + i.val)).foldl (f env) init)
    hbound rfl fun k _ acc hacc => Memory.FramedTriple.pure ⟨by
      rw [hacc, List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rfl, rfl⟩
  simpa only [Nat.zero_add, Nat.one_mul] using h

/-- In the total memory interpreter, a pure-step `arrayFoldProg` evaluates to the `List.foldl`
over the `len` consecutive words starting at `base`, with no frontier precondition. -/
theorem arrayFoldProg_pure_result {Env Acc : Type} {f : Env → Acc → ℕ → Acc}
    (env : Env) (base len : ℕ) (init : Acc) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (arrayFoldProg (fun ((e, a), v) => pure (f e a v)) env base len init) =
      (List.ofFn fun i : Fin len => s.mem (base + i.val)).foldl (f env) init := by
  unfold arrayFoldProg
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have h := iterate_invariant_of
    (arrayFoldStep fun ((e, a), v) => pure (f e a v)) env
    (fun j st t => t = s ∧ j ≤ len ∧ st.1 = base + (len - j) ∧
      st.2 = (List.ofFn fun i : Fin (len - j) => s.mem (base + i.val)).foldl (f env) init)
    (fun j ⟨cur, acc⟩ t ⟨ht, hj, hcur, hacc⟩ => by
      subst t
      dsimp only at hcur hacc
      subst hcur
      have hsub : len - j = (len - (j + 1)) + 1 := by omega
      refine ⟨rfl, by omega, by change base + (len - (j + 1)) + 1 = base + (len - j); omega, ?_⟩
      change f env acc (s.mem (base + (len - (j + 1)))) = _
      rw [hsub, List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil, hacc]
      rfl)
    (n := len) (a := (base, init)) (s := s) ⟨rfl, le_rfl, by simp, by simp⟩
  simpa only [Nat.sub_zero] using h.2.2.2

private theorem ofFn_mem_eq_of_holdsList {base len : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (hxs : Block.HoldsList base xs mem) (hlen : xs.length = len) :
    (List.ofFn fun i : Fin len => mem (base + i.val)) = xs := by
  refine List.ext_getElem (by simp [hlen]) fun i _ h₂ => ?_
  simpa [Block.read] using hxs ⟨i, h₂⟩

/-- In the total memory interpreter, a pure-step `arrayFoldProg` over a `Block.HoldsList` slice
evaluates to `xs.foldl (f env) init`, with no frontier precondition. -/
theorem arrayFoldProg_pure_result_holdsList {Env Acc : Type} {f : Env → Acc → ℕ → Acc}
    {env : Env} {base len : ℕ} {init : Acc} {xs : List ℕ} {s : Memory.State}
    (hxs : Block.HoldsList base xs s.mem) (hlen : xs.length = len) :
    (Memory.spec 0).clientResult s
        (arrayFoldProg (fun ((e, a), v) => pure (f e a v)) env base len init) =
      xs.foldl (f env) init := by
  rw [arrayFoldProg_pure_result (f := f), ofFn_mem_eq_of_holdsList hxs hlen]

private theorem arrayFoldStep_iterationSafe {Env Acc : Type}
    {step : (Env × Acc) × ℕ → Memory.Prog Acc}
    {stepSafe : ℕ → (Env × Acc) × ℕ → Memory.State → Prop}
    {w : ℕ} {env : Env} {base len : ℕ} {init : Acc} {s : Memory.State}
    (hfit : Fits w (base + len))
    (inv : ℕ → Acc → Prop) (h₀ : inv 0 init)
    (hstep : ∀ k < len, ∀ acc, inv k acc →
      stepSafe w ((env, acc), s.mem (base + k)) s ∧
      (Memory.spec 0).clientState s (step ((env, acc), s.mem (base + k))) = s ∧
      inv (k + 1) ((Memory.spec 0).clientResult s (step ((env, acc), s.mem (base + k))))) :
    iterationSafe (arrayFoldStep step)
      (fun w (e, (cur, acc)) t => stepSafe w ((e, acc), t.mem cur) t ∧ Fits w (cur + 1))
      w env len (base, init) s := by
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × Acc) t =>
      rem ≤ len ∧ st.1 = base + (len - rem) ∧ t = s ∧ inv (len - rem) st.2)
    (fun rem ⟨cur, acc⟩ t ⟨hrem, hcur, ht, hinv⟩ => ?_)
    ⟨le_rfl, by simp, rfl, by simpa using h₀⟩
  subst t
  dsimp only at hcur hinv
  subst hcur
  obtain ⟨hsafe, hst, hinv'⟩ := hstep (len - (rem + 1)) (by omega) acc hinv
  have hsub : len - (rem + 1) + 1 = len - rem := by omega
  refine ⟨⟨hsafe, by fits⟩, ?_⟩
  dsimp only [arrayFoldStep]
  rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst,
    StateTransitionSpec.clientResult_pure, clientState_bind_read,
    StateTransitionSpec.clientState_bind, hst, StateTransitionSpec.clientState_pure]
  exact ⟨by omega, by dsimp only; omega, rfl, hsub ▸ hinv'⟩

private theorem realizes_arrayFoldStep {Env Acc : Type} {kE kA : ℕ}
    (eE : Env ↪ (Fin kE → ℕ)) (eA : Acc ↪ (Fin kA → ℕ))
    {step : (Env × Acc) × ℕ → Memory.Prog Acc}
    {stepSafe : ℕ → (Env × Acc) × ℕ → Memory.State → Prop}
    (hstep : Realizes .exact step (appendWords (appendWords eE eA) wordWords) eA
      stepSafe (fun _ _ => 0)) :
    Realizes .exact (arrayFoldStep step)
      (appendWords eE (appendWords wordWords eA)) (appendWords wordWords eA)
      (fun w (e, (cur, acc)) t => stepSafe w ((e, acc), t.mem cur) t ∧ Fits w (cur + 1))
      (fun _ _ => 0) := by
  let eIn := appendWords eE (appendWords wordWords eA)
  let eAfterRead := appendWords eIn wordWords
  let eAfterStep := appendWords eAfterRead eA
  let ixCur : Fin (kE + (1 + kA)) := Fin.natAdd kE (Fin.castAdd kA 0)
  let ixCur' : Fin (((kE + (1 + kA)) + 1) + kA) := Fin.castAdd kA (Fin.castAdd 1 ixCur)
  have : NeZero (((kE + (1 + kA)) + 1) + kA) := ⟨by omega⟩
  have hRead : Realizes .exact (fun x : Env × (ℕ × Acc) => Memory.read x.2.1) eIn wordWords
      (fun _ _ _ => True) (fun _ _ => 0) :=
    (Realizes.read (B := .exact) eIn ixCur).congr fun ⟨_, _, _⟩ => by
      simp [eIn, ixCur, appendWords_natAdd, appendWords_castAdd, wordWords]
  let ixStep : Fin ((kE + kA) + 1) → Fin ((kE + (1 + kA)) + 1) :=
    Fin.addCases (Fin.addCases (fun j => Fin.castAdd 1 (Fin.castAdd (1 + kA) j))
      (fun j => Fin.castAdd 1 (Fin.natAdd kE (Fin.natAdd 1 j)))) (Fin.natAdd (kE + (1 + kA)))
  have hStep := hstep.reindex (fun ((e, (_, acc)), v) => ((e, acc), v)) eAfterRead ixStep fun _ =>
    Fin.addCases (Fin.addCases (fun j => by simp [ixStep, eAfterRead, eIn, appendWords_castAdd])
      (fun j => by simp [ixStep, eAfterRead, eIn, appendWords_castAdd, appendWords_natAdd]))
      (fun j => by simp [ixStep, eAfterRead, appendWords_natAdd])
  let bound (v : Fin (((kE + (1 + kA)) + 1) + kA) → ℕ) : ℕ :=
    max (v ixCur' + 1) (Finset.univ.sup' Finset.univ_nonempty v)
  have hAdv : Realizes .exact
      (fun x : ((Env × (ℕ × Acc)) × ℕ) × Acc => pure (x.1.1.2.1 + 1, x.2))
      eAfterStep (appendWords wordWords eA)
      (fun w (((_, (cur, _)), _), _) _ => Fits w (cur + 1)) (fun _ _ => 0) := by
    refine (Realizes.pure₀ (B := .exact) eAfterStep (appendWords wordWords eA)
      (fun (((_, (cur, _)), _), acc') => (cur + 1, acc'))
      (Fin.addCases (fun _ v => v ixCur' + 1) (fun j v => v (Fin.natAdd _ j)))
      (P := fun _ => True) (bound := bound) (need := fun w v => Fits w (v ixCur' + 1))
      (fun _ => Fin.addCases
        (fun _ => by
          simp [ixCur', ixCur, eAfterStep, eAfterRead, eIn, wordWords, appendWords_castAdd,
            appendWords_natAdd])
        (fun j => by simp [eAfterStep, appendWords_natAdd]))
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
    rintro w ⟨⟨⟨e, ⟨cur, acc⟩⟩, v⟩, acc'⟩ _ _ _ _ hfit
    exact ⟨trivial, by
      simpa [ixCur', ixCur, eAfterStep, eAfterRead, eIn, wordWords, appendWords_castAdd,
        appendWords_natAdd] using hfit⟩
  refine (hRead.bind₀ (hStep.bind₀ hAdv)).consequence_valid ?_
  rintro w ⟨e, ⟨cur, acc⟩⟩ s _ _ _ ⟨hsafe, hfit⟩
  exact ⟨trivial, hsafe, hfit⟩

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `arrayFoldProg step`, discharging loop
safety from a pure accumulator invariant on the unchanged memory state `s`. -/
theorem realizes_arrayFoldProg {Env Acc : Type} [WordEncoding Env] [WordEncoding Acc]
    {step : (Env × Acc) × ℕ → Memory.Prog Acc}
    {stepSafe : ℕ → (Env × Acc) × ℕ → Memory.State → Prop}
    {pre : ℕ → ((Env × ℕ) × ℕ) × Acc → Memory.State → Prop}
    (hstep : Realizes .exact step WordEncoding.encode WordEncoding.encode
      stepSafe (fun _ _ => 0))
    (hinv : ∀ w env base len init s, Memory.WellFormed w s →
      pre w (((env, base), len), init) s →
      Fits w (base + len) ∧
      ∃ inv : ℕ → Acc → Prop, inv 0 init ∧
        ∀ k < len, ∀ acc, inv k acc →
          stepSafe w ((env, acc), s.mem (base + k)) s ∧
          (Memory.spec 0).clientState s (step ((env, acc), s.mem (base + k))) = s ∧
          inv (k + 1) ((Memory.spec 0).clientResult s
            (step ((env, acc), s.mem (base + k))))) :
    Realizes .exact
      (fun (((env, base), len), init) => arrayFoldProg step env base len init)
      WordEncoding.encode WordEncoding.encode pre (fun _ _ => 0) := by
  let eE := WordEncoding.encode (α := Env)
  let eA := WordEncoding.encode (α := Acc)
  let eState := appendWords wordWords eA
  let eIn := appendWords (appendWords (appendWords eE wordWords) wordWords) eA
  have : NeZero ((((WordEncoding.width Env + 1) + 1) + WordEncoding.width Acc) +
      (1 + WordEncoding.width Acc)) := ⟨by omega⟩
  have hloop := Realizes.iterate₀ eE eState
    (realizes_arrayFoldStep eE eA hstep) fun ⟨_, (_, _)⟩ _ => one_le_memoryCost_liftBind _ _ _
  let ixLoop : Fin ((WordEncoding.width Env + (1 + WordEncoding.width Acc)) + 1) →
      Fin (((WordEncoding.width Env + 1) + 1) + WordEncoding.width Acc) :=
    Fin.addCases
      (Fin.addCases (fun j => Fin.castAdd _ (Fin.castAdd 1 (Fin.castAdd 1 j)))
        (Fin.addCases (fun j => Fin.castAdd _ (Fin.castAdd 1 (Fin.natAdd _ j))) (Fin.natAdd _)))
      (fun j => Fin.castAdd _ (Fin.natAdd _ j))
  have hLoop := hloop.reindex (fun (((e, base), len), init) => ((e, (base, init)), len))
    eIn ixLoop fun _ => Fin.addCases
      (Fin.addCases
        (fun j => by simp [appendWords, ixLoop, eIn])
        (Fin.addCases
          (fun j => by simp [appendWords, ixLoop, eIn, eState])
          (fun j => by simp [appendWords, ixLoop, eIn, eState])))
      (fun j => by simp [appendWords, ixLoop, eIn])
  have hProj := (RealizesBounded.pure₀_sup (B := .exact) (appendWords eIn eState) eA
    (fun (_, res) => res.2) (fun j v => v (Fin.natAdd _ (Fin.natAdd 1 j)))
    (fun _ j => by simp [eState, appendWords_natAdd])
    (fun j => .proj _ fun v _ => Finset.le_sup' v (Finset.mem_univ _))).toRealizes
  refine (hLoop.bind₀ hProj).consequence_valid ?_
  rintro w ⟨⟨⟨env, base⟩, len⟩, init⟩ s _ hwf _ hpre
  obtain ⟨hfit, inv, h₀, hst⟩ := hinv w env base len init s hwf hpre
  exact ⟨arrayFoldStep_iterationSafe hfit inv h₀ hst, trivial⟩

/-! ## Linear membership scan (`arrayContainsProg`) -/

private def containsStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  pure (if x.2 = x.1.1 then 1 else x.1.2)

/-- Linear membership scan over `[base, base + len)`: returns `1` iff `target` occurs in the
slice, and `0` otherwise. -/
def arrayContainsProg (target base len : ℕ) : Memory.Prog ℕ :=
  arrayFoldProg containsStep target base len 0

/-- `arrayContainsProg` is read-only and leaves memory unchanged. -/
theorem arrayContainsProg_state (target base len : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (arrayContainsProg target base len) = s :=
  arrayFoldProg_state (fun _ _ => rfl) target base len 0 s

private theorem foldl_contains_eq (target : ℕ) (xs : List ℕ) (init : ℕ)
    (hinit : init = 0 ∨ init = 1) :
    xs.foldl (fun found v => if v = target then 1 else found) init =
      if init = 1 ∨ target ∈ xs then 1 else 0 := by
  induction xs generalizing init with
  | nil => rcases hinit with rfl | rfl <;> simp
  | cons u rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ (by split_ifs <;> simp [hinit])]
    by_cases hu : u = target
    · subst hu
      simp
    · rcases hinit with rfl | rfl <;> simp [hu, Ne.symm hu]

/-- In the total memory interpreter, `arrayContainsProg` over a `Block.HoldsList` slice returns
`1` iff `target ∈ xs`, with no frontier precondition. -/
theorem arrayContainsProg_result {target base len : ℕ} {xs : List ℕ} {s : Memory.State}
    (hxs : Block.HoldsList base xs s.mem) (hlen : xs.length = len) :
    (Memory.spec 0).clientResult s (arrayContainsProg target base len) =
      if target ∈ xs then 1 else 0 := by
  change (Memory.spec 0).clientResult s
      (arrayFoldProg (fun ((t, found), v) => pure (if v = t then 1 else found)) target base len 0) =
    _
  rw [arrayFoldProg_pure_result_holdsList (f := fun t found v => if v = t then 1 else found)
    hxs hlen, foldl_contains_eq target xs 0 (.inl rfl)]
  simp only [Nat.zero_ne_one, false_or]

/-- Framed triple specification for `arrayContainsProg` on a `Block.HoldsList` slice: read-only
(`S = ∅`), costs at most `len`, and returns `1` iff `target ∈ xs`. -/
theorem arrayContainsProg_holdsList {w target base len : ℕ} {xs : List ℕ} {s : Memory.State}
    (hbound : base + len ≤ s.frontier) (hxs : Block.HoldsList base xs s.mem)
    (hlen : xs.length = len) :
    Memory.FramedTriple w s (arrayContainsProg target base len) len ∅ fun r t =>
      r = (if target ∈ xs then 1 else 0) ∧ t = s := by
  refine (arrayFoldProg_pure_framed (w := w)
    (f := fun t found v => if v = t then 1 else found)
    (env := target) (base := base) (len := len) (init := 0) hbound).mono le_rfl ?_
  rintro r t ⟨rfl, rfl⟩
  rw [ofFn_mem_eq_of_holdsList hxs hlen]
  exact ⟨by simpa using foldl_contains_eq target xs 0 (.inl rfl), rfl⟩

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `arrayContainsProg`. -/
theorem realizes_arrayContainsProg :
    Realizes .exact (fun ((target, base), len) => arrayContainsProg target base len)
      WordEncoding.encode WordEncoding.encode
      (fun w ((_, base), len) _ => Fits w 1 ∧ Fits w (base + len)) (fun _ _ => 0) := by
  have hstep : Realizes .exact containsStep WordEncoding.encode WordEncoding.encode
      (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
    unfold containsStep
    realize
    exact h
  have hfold := realizes_arrayFoldProg (Env := ℕ) (Acc := ℕ)
    (pre := fun w (((_, base), len), _) _ => Fits w 1 ∧ Fits w (base + len)) hstep
    fun w _ base len init _ _ ⟨h1, hfit⟩ =>
      ⟨hfit, fun _ _ => True, trivial, fun _ _ _ _ => ⟨h1, rfl, trivial⟩⟩
  unfold arrayContainsProg
  realize [hfold]
  · exact h.1
  · exact h.2

/-! ## Linear maximum scan (`arrayMaxProg`) -/

private def maxStep (x : (Unit × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((_, a), v) := x
  pure (if a ≤ v then v else a)

/-- Linear maximum scan over `[base, base + len)`: returns the maximum of the `len` consecutive
words starting at `base` (or `0` when `len = 0`). -/
def arrayMaxProg (base len : ℕ) : Memory.Prog ℕ :=
  arrayFoldProg maxStep () base len 0

/-- `arrayMaxProg` is read-only and leaves memory unchanged. -/
theorem arrayMaxProg_state (base len : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (arrayMaxProg base len) = s :=
  arrayFoldProg_state (fun _ _ => rfl) () base len 0 s

/-- Total-interpreter memory cost bound for `arrayMaxProg`: at most `len` reads. -/
theorem memoryCost_arrayMaxProg_le (base len : ℕ) (s : Memory.State) :
    memoryCost (arrayMaxProg base len) s ≤ len := by
  simpa only [arrayMaxProg, Nat.zero_add, Nat.one_mul] using
    memoryCost_arrayFoldProg_le (c := 0) (step := maxStep) (fun _ _ => le_rfl) () base len 0 s

/-- Framed triple specification for `arrayMaxProg`: read-only (`S = ∅`), costs at most `len`, and
returns the left fold of `max` over `[base, base + len)`. -/
theorem arrayMaxProg_framed {w base len : ℕ} {s : Memory.State} (hbound : base + len ≤ s.frontier) :
    Memory.FramedTriple w s (arrayMaxProg base len) len ∅ fun r t =>
      r = (List.ofFn fun i : Fin len => s.mem (base + i.val)).foldl max 0 ∧ t = s := by
  have hmax : (fun a v : ℕ => if a ≤ v then v else a) = max :=
    funext fun a => funext fun v => (Nat.max_def (n := a) (m := v)).symm
  refine (arrayFoldProg_pure_framed (w := w) (f := fun (_ : Unit) a v => if a ≤ v then v else a)
    (env := ()) (base := base) (len := len) (init := 0) (s := s) hbound).mono le_rfl ?_
  rintro r t ⟨rfl, rfl⟩
  exact ⟨by rw [hmax], rfl⟩

/-- In the total memory interpreter, `arrayMaxProg base len` returns an upper bound of the `len`
words starting at `base` that lies below every common upper bound `B` of those words. -/
theorem arrayMaxProg_spec {base len B : ℕ} {s : Memory.State}
    (hB : ∀ i < len, s.mem (base + i) ≤ B) :
    let m := (Memory.spec 0).clientResult s (arrayMaxProg base len)
    m ≤ B ∧ ∀ i < len, s.mem (base + i) ≤ m := by
  have hfold : (Memory.spec 0).clientResult s (arrayMaxProg base len) =
      (List.ofFn fun i : Fin len => s.mem (base + i.val)).foldl max 0 := by
    rw [arrayMaxProg, show maxStep = fun ((_, a), v) => pure (max a v) from
      funext fun ((_, a), v) => by simp [maxStep, Nat.max_def]]
    exact arrayFoldProg_pure_result (f := fun _ => max) () base len 0 s
  refine ⟨hfold ▸ List.foldl_max_le (Nat.zero_le B) fun x hx => ?_, fun i hi => ?_⟩
  · rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
    exact hB j.val j.isLt
  · exact hfold ▸ List.mem_le_foldl_max (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩)

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `arrayMaxProg`. -/
theorem realizes_arrayMaxProg :
    Realizes .exact (fun (base, len) => arrayMaxProg base len)
      WordEncoding.encode WordEncoding.encode
      (fun w (base, len) _ => Fits w (base + len)) (fun _ _ => 0) := by
  have hstep : Realizes .exact maxStep WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
    unfold maxStep
    realize
  have hfold := realizes_arrayFoldProg (Env := Unit) (Acc := ℕ)
    (pre := fun w (((_, base), len), _) _ => Fits w (base + len)) hstep
    fun _ _ _ _ _ _ _ hfit =>
      ⟨hfit, fun _ _ => True, trivial, fun _ _ _ _ => ⟨trivial, rfl, trivial⟩⟩
  unfold arrayMaxProg
  realize [hfold]
  exact h

/-! ## Bounded-word exponentiation (`powProg`) -/

private def powStep (env : ℕ × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  pure (env.2 * env.1)

/-- Compute `base ^ exp` by `exp` steps of repeated multiplication, issuing one dummy read at
address `0` per step so loop control is memory-paid (`work = 0`). -/
def powProg (base exp : ℕ) : Memory.Prog ℕ :=
  iterate powStep base exp 1

/-- `powProg` is read-only and leaves memory unchanged. -/
theorem powProg_state (base exp : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (powProg base exp) = s :=
  clientState_iterate_eq_of powStep base (fun _ _ => rfl) exp 1 s

/-- In the total memory interpreter, `powProg base exp` evaluates to `base ^ exp`. -/
theorem powProg_result (base exp : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (powProg base exp) = base ^ exp := by
  have h := iterate_invariant_of powStep base
    (fun j acc _ => acc * base ^ j = base ^ exp)
    (fun _ _ _ h => by
      rw [← h, pow_succ', ← Nat.mul_assoc]
      rfl)
    (n := exp) (a := 1) (s := s) (Nat.one_mul _)
  simpa only [powProg, Nat.pow_zero, Nat.mul_one] using h

/-- Framed triple specification for `powProg`: read-only (`S = ∅`), costs at most `exp`, returns
`base ^ exp`, and leaves `s` unchanged whenever `0 < s.frontier`. -/
theorem powProg_spec {w base exp : ℕ} {s : Memory.State} (hs : 0 < s.frontier) :
    Memory.FramedTriple w s (powProg base exp) exp ∅ fun r t => r = base ^ exp ∧ t = s :=
  Memory.FramedTriple.of_readOnly
    (validHistory_iterate_inv (fun t => 0 < t.frontier) powStep base
      (fun _ t ht => validHistory_read_bind ht (validHistory_pure w t _)) exp 1 hs)
    (powProg_state base exp s) (powProg_result base exp s)
    (by simpa only [powProg, Nat.one_mul] using
      memoryCost_iterate_le_of powStep 1 base (fun _ _ => le_rfl) exp 1 s)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `powProg`. -/
theorem realizesBounded_powProg :
    RealizesBounded .exact (fun (base, exp) => powProg base exp)
      WordEncoding.encode WordEncoding.encode
      (fun w (base, exp) _ => Fits w 1 ∧ Fits w (base ^ exp)) (fun _ _ => 0) := by
  unfold powProg
  realize
  · exact h.1
  · rcases d with ⟨base, exp⟩
    obtain ⟨h1, hpow⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun j acc _ => j ≤ exp ∧ acc = base ^ (exp - j))
      (fun j acc _ ⟨hj_le, hacc⟩ => ?_)
      ⟨le_rfl, by simp only [Nat.sub_self, Nat.pow_zero]⟩
    dsimp only [powStep]
    have hexp_step : exp - j = (exp - (j + 1)) + 1 := by omega
    have hprod : acc * base = base ^ (exp - j) := by rw [hacc, hexp_step, Nat.pow_succ]
    have hfit_next : Fits w (acc * base) := by
      rw [hprod]
      rcases Nat.eq_zero_or_pos base with rfl | hb_pos
      · rw [zero_pow (by omega)]
        exact fits_zero w
      · exact hpow.of_le (Nat.pow_le_pow_right hb_pos (Nat.sub_le _ _))
    exact ⟨hfit_next, Nat.le_of_succ_le hj_le, hprod⟩

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `powProg`. -/
theorem realizes_powProg :
    Realizes .exact (fun (base, exp) => powProg base exp)
      WordEncoding.encode WordEncoding.encode
      (fun w (base, exp) _ => Fits w 1 ∧ Fits w (base ^ exp)) (fun _ _ => 0) :=
  realizesBounded_powProg.toRealizes

end Cslib.WordRAM.Realization
