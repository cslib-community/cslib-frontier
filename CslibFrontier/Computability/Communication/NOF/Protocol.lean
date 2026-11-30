/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.ViewProtocol
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Logic.Function.Basic

/-!
# Number-on-forehead protocols

In the *number-on-forehead* (NOF) model of multiparty communication, introduced by Chandra, Furst
and Lipton [ChandraFurstLipton1983], players indexed by `ι` jointly hold an input `x : ∀ i, X i`,
and player `i` sees every part of the input except their own part `x i`, which is written on their
forehead [Jukna, Section 5.4, p. 140][Jukna2012]. What player `i` sees is
`NOF.view i x : NOF.View X i`, the input restricted to the other players. The players write bits
on a shared blackboard.

A deterministic NOF protocol (`NOF.Protocol`) specializes `Cslib.Communication.ViewProtocol` to the
view family `NOF.View X` and observation map `NOF.view`. Since the bit at a node of player `i` is a
function of `NOF.view i x`, it cannot depend on `x i` (`NOF.view_update_self`). Tree depth, leaf
count, and protocol combinators (`ViewProtocol.depth`, `ViewProtocol.sendBits`,
`ViewProtocol.sendEach`, `ViewProtocol.bind`, `ViewProtocol.runAll`) are inherited directly from
`ViewProtocol`. A protocol *solves* a relation `R` on a set `A` of inputs when its output on every
input of `A` is related to it (`NOF.Protocol.Solves`); the communication complexity of `R` on `A`
is the least depth of a protocol solving it, or `⊤` if there is none (`NOF.Protocol.ecomplexity`),
and the communication complexity of computing `f` is that of the relation `f x = z` on all inputs
(`NOF.Protocol.ecomplexityFun`).

When player `i`'s input is determined by `n` bits that another player `j ≠ i` sees, every Boolean
function has a protocol with `n + 1` bits: `j` writes those bits, after which `i` knows the whole
input and announces the value (`NOF.Protocol.ecomplexityFun_le_succ`).

## Main definitions

* `Cslib.Communication.NOF.View`, `Cslib.Communication.NOF.view`: what a player sees.
* `Cslib.Communication.NOF.Protocol`: deterministic NOF protocols (`ViewProtocol (View X) Z`),
  with execution `Cslib.Communication.NOF.Protocol.run`.
* `Cslib.Communication.NOF.Protocol.Solves`, `Cslib.Communication.NOF.Protocol.ecomplexity`,
  `Cslib.Communication.NOF.Protocol.ecomplexityFun`: solving relations and communication
  complexity.

## Main results

* `Cslib.Communication.NOF.view_update_self`: a player does not see their own input.
* `Cslib.Communication.NOF.Protocol.ecomplexity_le_iff`,
  `Cslib.Communication.NOF.Protocol.le_ecomplexity_iff`: upper and lower bounds on communication
  complexity, and `Cslib.Communication.NOF.Protocol.ecomplexityFun_le_iff`,
  `Cslib.Communication.NOF.Protocol.le_ecomplexityFun_iff` for functions.
* `Cslib.Communication.NOF.Protocol.ecomplexityFun_le_succ`: the trivial protocol.

## References

* [A. K. Chandra, M. L. Furst and R. J. Lipton, *Multi-party protocols*][ChandraFurstLipton1983]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

@[expose] public section

namespace Cslib.Communication.NOF

universe u v w w'

variable {ι : Type u} {X : ι → Type v} {Z : Type w} {Z' : Type w'}

/-- What player `i` sees: the parts of the input held on the other players' foreheads. -/
abbrev View (X : ι → Type v) (i : ι) : Type (max u v) :=
  ∀ j : {j // j ≠ i}, X j

/-- The part of the input `x` that player `i` sees. -/
def view (i : ι) (x : ∀ j, X j) : View X i :=
  fun j => x j

@[simp] theorem view_apply (i : ι) (x : ∀ j, X j) (j : {j // j ≠ i}) : view i x j = x j :=
  rfl

/-- **A player does not see their own input**: changing `x i` does not change what player `i`
sees. -/
theorem view_update_self [DecidableEq ι] (i : ι) (x : ∀ j, X j) (a : X i) :
    view i (Function.update x i a) = view i x :=
  funext fun j => Function.update_of_ne j.property a x

/-- A deterministic number-on-forehead protocol with output in `Z`: a `ViewProtocol` over the
forehead views `NOF.View X`. -/
abbrev Protocol (X : ι → Type v) (Z : Type w) : Type (max u v w) :=
  ViewProtocol (View X) Z

namespace Protocol

/-- The output of the protocol on the input `x`. -/
def run (p : Protocol X Z) (x : ∀ i, X i) : Z :=
  ViewProtocol.run view p x

@[simp] theorem run_output (z : Z) (x : ∀ i, X i) :
    Protocol.run (ViewProtocol.output z) x = z :=
  rfl

@[simp] theorem run_speak (i : ι) (send : View X i → Bool) (p₀ p₁ : Protocol X Z)
    (x : ∀ i, X i) :
    Protocol.run (ViewProtocol.speak i send p₀ p₁) x =
      cond (send (view i x)) (p₁.run x) (p₀.run x) :=
  rfl

@[simp] theorem run_sendBits (i : ι) (n : ℕ) (msg : View X i → BitString n)
    (cont : BitString n → Protocol X Z) (x : ∀ i, X i) :
    Protocol.run (ViewProtocol.sendBits i n msg cont) x = (cont (msg (view i x))).run x :=
  ViewProtocol.run_sendBits view i n msg cont x

@[simp] theorem run_sendEach (m : ℕ) (who : Fin m → ι) (bit : ∀ t, View X (who t) → Bool)
    (cont : BitString m → Protocol X Z) (x : ∀ i, X i) :
    Protocol.run (ViewProtocol.sendEach m who bit cont) x =
      (cont fun t => bit t (view (who t) x)).run x :=
  ViewProtocol.run_sendEach view m who bit cont x

@[simp] theorem run_bind (p : Protocol X Z) (q : Z → Protocol X Z') (x : ∀ i, X i) :
    Protocol.run (p.bind q) x = (q (p.run x)).run x :=
  ViewProtocol.run_bind view p q x

@[simp] theorem run_runAll {k : ℕ} (ps : Fin k → Protocol X Z) (g : (Fin k → Z) → Z')
    (x : ∀ i, X i) :
    Protocol.run (ViewProtocol.runAll ps g) x = g fun t => (ps t).run x :=
  ViewProtocol.run_runAll view ps g x

/-! ### Solving relations and communication complexity -/

/-- A protocol solves the relation `R` on the set `A` of inputs when its output on every input of
`A` is related to it. -/
def Solves (p : Protocol X Z) (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) : Prop :=
  ViewProtocol.Solves view p R A

variable {p : Protocol X Z} {R R' : (∀ i, X i) → Z → Prop} {A A' : Set (∀ i, X i)}

theorem Solves.mono (h : p.Solves R A) (hA : A' ⊆ A) : p.Solves R A' :=
  ViewProtocol.Solves.mono h hA

theorem Solves.of_imp (h : p.Solves R A) (hR : ∀ x z, R x z → R' x z) : p.Solves R' A :=
  ViewProtocol.Solves.of_imp h hR

/-- The communication complexity of `R` on `A`: the least depth of a protocol solving it, or `⊤`
if there is none. -/
noncomputable def ecomplexity (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) : ℕ∞ :=
  ViewProtocol.ecomplexity view R A

theorem ecomplexity_le_depth (hp : p.Solves R A) : ecomplexity R A ≤ p.depth :=
  ViewProtocol.ecomplexity_le_depth hp

theorem ecomplexity_ne_top_iff : ecomplexity R A ≠ ⊤ ↔ ∃ p : Protocol X Z, p.Solves R A :=
  ViewProtocol.ecomplexity_ne_top_iff

/-- When some protocol solves `R`, the least depth is attained. -/
theorem exists_solves_depth_eq_ecomplexity (h : ∃ p : Protocol X Z, p.Solves R A) :
    ∃ p : Protocol X Z, p.Solves R A ∧ (p.depth : ℕ∞) = ecomplexity R A :=
  ViewProtocol.exists_solves_depth_eq_ecomplexity h

/-- Upper bounds on communication complexity: `R` has communication complexity at most `k` on `A`
exactly when some protocol of depth at most `k` solves it. -/
theorem ecomplexity_le_iff {k : ℕ} :
    ecomplexity R A ≤ k ↔ ∃ p : Protocol X Z, p.Solves R A ∧ p.depth ≤ k :=
  ViewProtocol.ecomplexity_le_iff

/-- Lower bounds on communication complexity are lower bounds on the depth of every protocol
solving the relation, including when there is none. -/
theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity R A ↔ ∀ p : Protocol X Z, p.Solves R A → k ≤ p.depth :=
  ViewProtocol.le_ecomplexity_iff

/-- Solving a relation on a larger set is harder. -/
theorem ecomplexity_mono (hA : A' ⊆ A) : ecomplexity R A' ≤ ecomplexity R A :=
  ViewProtocol.ecomplexity_mono hA

/-- The communication complexity of computing `f` on all inputs: `ecomplexity` of the relation
`f x = z` on all inputs. -/
noncomputable def ecomplexityFun (f : (∀ i, X i) → Z) : ℕ∞ :=
  ViewProtocol.ecomplexityFun view f

variable {f : (∀ i, X i) → Z}

/-- A protocol solves the relation `f x = z` on all inputs when it computes `f`. -/
theorem solves_univ_iff : p.Solves (fun x z => f x = z) Set.univ ↔ p.run = f :=
  ViewProtocol.solves_univ_iff

theorem ecomplexityFun_le_depth (hp : p.run = f) : ecomplexityFun f ≤ p.depth :=
  ViewProtocol.ecomplexityFun_le_depth hp

/-- Computing `f` has communication complexity at most `k` exactly when some protocol of depth at
most `k` computes `f`. -/
theorem ecomplexityFun_le_iff {k : ℕ} :
    ecomplexityFun f ≤ k ↔ ∃ p : Protocol X Z, p.run = f ∧ p.depth ≤ k :=
  ViewProtocol.ecomplexityFun_le_iff

/-- Lower bounds on the communication complexity of `f` are lower bounds on the depth of every
protocol computing `f`, including when there is none. -/
theorem le_ecomplexityFun_iff {k : ℕ∞} :
    k ≤ ecomplexityFun f ↔ ∀ p : Protocol X Z, p.run = f → k ≤ p.depth :=
  ViewProtocol.le_ecomplexityFun_iff

/-- **The trivial protocol.** If player `i`'s input is recovered by `decode` from `n` bits
`encode` that player `j ≠ i` computes from what they see, then every Boolean function has a
protocol with `n + 1` bits: player `j` writes the `n` bits, after which player `i` knows the whole
input and announces the value. -/
theorem ecomplexityFun_le_succ {i j : ι} (hij : i ≠ j) {n : ℕ}
    (encode : View X j → BitString n) (decode : BitString n → X i)
    (hdecode : ∀ x : ∀ k, X k, decode (encode (view j x)) = x i) (f : (∀ k, X k) → Bool) :
    ecomplexityFun f ≤ n + 1 := by
  classical
  -- After reading `m`, player `i` evaluates `f` with its own part replaced by `decode m`.
  let answer (m : BitString n) (v : View X i) : Bool :=
    f fun k => if h : k = i then h ▸ decode m else v ⟨k, h⟩
  have hanswer (x : ∀ k, X k) : answer (encode (view j x)) (view i x) = f x :=
    congrArg f (funext fun k => by
      by_cases h : k = i
      · subst h
        simp [hdecode]
      · simp [h])
  rw [show (n : ℕ∞) + 1 = ((n + 1 : ℕ) : ℕ∞) by push_cast; rfl, ecomplexityFun_le_iff]
  refine ⟨ViewProtocol.sendBits j n encode fun m =>
      .speak i (answer m) (.output false) (.output true),
    funext fun x => ?_, ViewProtocol.depth_sendBits_le fun _ => by simp⟩
  simp only [run_sendBits, run_speak, run_output, hanswer]
  cases f x <;> rfl

end Protocol

end Cslib.Communication.NOF
