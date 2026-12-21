/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Marginal

/-!
# Typed stateful computations representing word computations

A typed game and its word-level counterpart keep the same random-oracle caches, one over typed
keys and values and one over their encodings as words. `RandomOracle.Represents rep f x' x` says
that the typed stateful computation `x'` has the law of the word computation `x` once its final
state is read through `rep` and its result through `f`. The relation is closed under `pure`,
`bind` and post-composition, and one lazy `memoize` call on a component cache represents the word
call at the key's image when the word sampler is the image of the typed one
(`RandomOracle.represents_zoomMemoize`). Bit strings are read as words by `List.ofFn`
(`BitString.ofFnEmb`), under which a uniform bit string is a uniform word
(`BitString.uniformList_eq_map_ofFn`).

## Main definitions

* `Cslib.RandomOracle.Represents`: a typed stateful computation represents a word computation
  under a state map and a reply map.
* `Cslib.BitString.ofFnEmb`: bit strings as words.

## Main results

* `Cslib.RandomOracle.Represents.pure`, `Cslib.RandomOracle.Represents.bind`,
  `Cslib.RandomOracle.Represents.map_left`, `Cslib.RandomOracle.Represents.map_right`,
  `Cslib.RandomOracle.Represents.congr_fun`: closure of the relation.
* `Cslib.RandomOracle.represents_zoomMemoize`: one lazy random-oracle call on related caches.
* `Cslib.BitString.uniformList_eq_map_ofFn`: uniform words are uniform bit strings read as words.
-/

public section

namespace Cslib

namespace BitString

/-- Bit strings as words, by `List.ofFn`. -/
@[expose] def ofFnEmb (k : ℕ) : BitString k ↪ List Bool := ⟨List.ofFn, List.ofFn_injective⟩

@[simp]
theorem ofFnEmb_apply (k : ℕ) (b : BitString k) : ofFnEmb k b = List.ofFn b := rfl

/-- Uniform words are uniform bit strings read as words. -/
theorem uniformList_eq_map_ofFn (k : ℕ) :
    uniformList k = (ProbComp.eval (ProbComp.uniform (BitString k))).map List.ofFn := by
  rw [ProbComp.eval_uniform]
  rfl

end BitString

namespace RandomOracle

open Probability

variable {σ σ' α α' β β' : Type}

/-- The typed stateful computation `x'` represents the word computation `x` under the state map
`rep` and the reply map `f`: from every typed state, mapping the result and the final state of
`x'` gives the run of `x` from the represented state. -/
@[expose] def Represents (rep : σ' → σ) (f : α' → α) (x' : StateT σ' ProbComp α')
    (x : StateT σ ProbComp α) : Prop :=
  ∀ s, (ProbComp.eval (x'.run s)).map (fun p => (f p.1, rep p.2)) = ProbComp.eval (x.run (rep s))

theorem Represents.pure {rep : σ' → σ} {f : α' → α} (a : α') :
    Represents rep f (pure a) (pure (f a)) := by
  intro s
  simp [ProbComp.eval_pure]

theorem Represents.bind {rep : σ' → σ} {f : α' → α} {g : β' → β}
    {x' : StateT σ' ProbComp α'} {x : StateT σ ProbComp α}
    {k' : α' → StateT σ' ProbComp β'} {k : α → StateT σ ProbComp β}
    (hx : Represents rep f x' x) (hk : ∀ a, Represents rep g (k' a) (k (f a))) :
    Represents rep g (x' >>= k') (x >>= k) := by
  intro s
  rw [StateT.run_bind, StateT.run_bind, ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind,
    ← hx s, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun p => hk p.1 p.2)

theorem Represents.map_left {rep : σ' → σ} {f : α' → α} {g : β' → α'}
    {x' : StateT σ' ProbComp β'} {x : StateT σ ProbComp α}
    (h : Represents rep (fun b => f (g b)) x' x) : Represents rep f (g <$> x') x := by
  intro s
  rw [StateT.run_map, ProbComp.eval_map, PMF.map_comp, ← h s]
  rfl

theorem Represents.map_right {rep : σ' → σ} {f : α' → α} {g : α → β}
    {x' : StateT σ' ProbComp α'} {x : StateT σ ProbComp α}
    (h : Represents rep f x' x) : Represents rep (fun a => g (f a)) x' (g <$> x) := by
  intro s
  rw [StateT.run_map, ProbComp.eval_map, ← h s, PMF.map_comp]
  rfl

theorem Represents.congr_fun {rep : σ' → σ} {f g : α' → α}
    {x' : StateT σ' ProbComp α'} {x : StateT σ ProbComp α}
    (h : Represents rep f x' x) (hfg : ∀ a, f a = g a) : Represents rep g x' x := by
  have : f = g := funext hfg
  exact this ▸ h

/-- One lazy random-oracle call on related caches: a typed `memoize` call on a component cache
represents the word call at the key's image, when the word sampler is the image of the typed
one. -/
theorem represents_zoomMemoize {Key Key' V V' : Type} [instKey : BEq Key] [LawfulBEq Key]
    [instKey' : BEq Key'] [LawfulBEq Key'] (rep : σ' → σ) (get' : σ' → List (Key × V))
    (set' : σ' → List (Key × V) → σ') (get : σ → List (Key' × V'))
    (set : σ → List (Key' × V') → σ) (keyMap : Key ↪ Key') (valueMap : V → V')
    (hget : ∀ s, get (rep s) = (get' s).map fun e => (keyMap e.1, valueMap e.2))
    (hset : ∀ s c, rep (set' s c) = set (rep s) (c.map fun e => (keyMap e.1, valueMap e.2)))
    (d' : ProbComp V) (d : ProbComp V') (hd : (ProbComp.eval d').map valueMap = ProbComp.eval d)
    (key : Key) :
    Represents rep valueMap (zoomStateT get' set' (memoize (fun _ => d') key))
      (zoomStateT get set (memoize (fun _ => d) (keyMap key))) := by
  intro s
  change (ProbComp.eval (zoomStateT get' set' (memoize (fun _ => d') key) s)).map _ =
    ProbComp.eval (zoomStateT get set (memoize (fun _ => d) (keyMap key)) (rep s))
  rw [eval_zoomStateT_memoize, eval_zoomStateT_memoize,
    hget, ← memoize_map (m := PMF) keyMap valueMap (fun _ => ProbComp.eval d')
      (fun _ => ProbComp.eval d) (fun _ => by rw [PMF.monad_map_eq_map, hd]) key (get' s),
    PMF.monad_map_eq_map]
  exact (PMF.map_map_eq_map _ fun _ => rfl).trans
    (PMF.map_map_eq_map _ fun ⟨_, c⟩ => Prod.ext rfl (hset s c).symm).symm

end RandomOracle

end Cslib
