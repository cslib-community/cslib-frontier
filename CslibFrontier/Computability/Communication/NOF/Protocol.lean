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

Deterministic and public-coin NOF protocols (`NOF.Protocol`, `NOF.PublicCoin`) specialize
`Cslib.Communication.ViewProtocol` to the view family `NOF.View X` and observation map `NOF.view`.
Since the bit at a node of player `i` is a function of `NOF.view i x`, it cannot depend on `x i`
(`NOF.view_update_self`). The domain-fixed execution, leaf, solving, distributional, and
complexity shorthands (`NOF.Protocol.run`, `NOF.Protocol.leaf`, `NOF.Protocol.Solves`,
`NOF.Protocol.ecomplexity`, `NOF.Protocol.ecomplexityFun`, `NOF.Protocol.distributionalError`,
`NOF.Protocol.distributionalComplexity`, `NOF.PublicCoin.Solves`, `NOF.PublicCoin.ecomplexity`,
`NOF.PublicCoin.ecomplexityFun`) are reducible abbreviations of the corresponding `ViewProtocol`
operations at `NOF.view`, so all `ViewProtocol` equations, combinators, star-lemma bounds, Yao
minimax theorems, and amplification bounds apply directly without wrapper re-exports.

When player `i`'s input is determined by `n` bits that another player `j ≠ i` sees, every Boolean
function has a protocol with `n + 1` bits: `j` writes those bits, after which `i` knows the whole
input and announces the value (`NOF.Protocol.ecomplexityFun_le_succ`).

## Main definitions

* `Cslib.Communication.NOF.View`, `Cslib.Communication.NOF.view`: what a player sees.
* `Cslib.Communication.NOF.Protocol`, `Cslib.Communication.NOF.PublicCoin`: deterministic and
  public-coin NOF protocols (`ViewProtocol (View X) Z`, `ViewProtocol.PublicCoin (View X) Z`),
  with reducible `NOF.view`-specialized shorthands `Protocol.{run, leaf, Solves, ecomplexity,
  ecomplexityFun, distributionalError, distributionalComplexity}` and `PublicCoin.{Solves,
  ecomplexity, ecomplexityFun}`.

## Main results

* `Cslib.Communication.NOF.view_update_self`: a player does not see their own input.
* `Cslib.Communication.NOF.Protocol.ecomplexityFun_le_succ`: the trivial protocol.
* `Cslib.Communication.NOF.PublicCoin.ecomplexityFun_comap_le`: restriction monotonicity along
  per-player input maps.

## References

* [A. K. Chandra, M. L. Furst and R. J. Lipton, *Multi-party protocols*][ChandraFurstLipton1983]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Communication.NOF

open Probability

universe u v w

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-- What player `i` sees: the parts of the input held on the other players' foreheads. -/
abbrev View (X : ι → Type v) (i : ι) : Type (max u v) :=
  ∀ j : {j // j ≠ i}, X j

/-- The part of the input `x` that player `i` sees. -/
@[expose] def view (i : ι) (x : ∀ j, X j) : View X i :=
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

/-- A public-coin number-on-forehead protocol: a distribution over deterministic NOF protocols. -/
abbrev PublicCoin (X : ι → Type v) (Z : Type w) : Type (max u v w) :=
  ViewProtocol.PublicCoin (View X) Z

namespace Protocol

/-- The output of the protocol on the input `x`. -/
abbrev run (p : Protocol X Z) (x : ∀ i, X i) : Z :=
  ViewProtocol.run view p x

/-- The leaf a protocol reaches on the input `x`, numbered left-to-right. -/
abbrev leaf (p : Protocol X Z) (x : ∀ i, X i) : Fin p.leafCount :=
  ViewProtocol.leaf view p x

/-- A protocol solves the relation `R` on the set `A` of inputs when its output on every input of
`A` is related to it. -/
abbrev Solves (p : Protocol X Z) (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) : Prop :=
  ViewProtocol.Solves view p R A

/-- Deterministic NOF communication complexity of `R` on `A`. -/
noncomputable abbrev ecomplexity (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) : ℕ∞ :=
  ViewProtocol.ecomplexity view R A

/-- Deterministic NOF communication complexity of computing `f` on all inputs. -/
noncomputable abbrev ecomplexityFun (f : (∀ i, X i) → Z) : ℕ∞ :=
  ViewProtocol.ecomplexityFun view f

/-- Distributional error of a deterministic NOF protocol against `R` under `ν`. -/
noncomputable abbrev distributionalError (p : Protocol X Z) (ν : PMF (∀ i, X i))
    (R : (∀ i, X i) → Z → Prop) : ℝ :=
  ViewProtocol.distributionalError view p ν R

/-- Distributional NOF communication complexity of `R` under `ν` with error `ε`. -/
noncomputable abbrev distributionalComplexity (ε : ℝ) (R : (∀ i, X i) → Z → Prop)
    (ν : PMF (∀ i, X i)) : ℕ∞ :=
  ViewProtocol.distributionalComplexity view ε R ν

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
  rw [show (n : ℕ∞) + 1 = ((n + 1 : ℕ) : ℕ∞) by push_cast; rfl, ViewProtocol.ecomplexityFun_le_iff]
  refine ⟨ViewProtocol.sendBits j n encode fun m =>
      .speak i (answer m) (.output false) (.output true),
    funext fun x => ?_, ViewProtocol.depth_sendBits_le fun _ => by simp⟩
  simp only [ViewProtocol.run_sendBits, ViewProtocol.run_speak, ViewProtocol.run_output, hanswer]
  cases f x <;> rfl

end Protocol

namespace PublicCoin

/-- A public-coin NOF protocol solves `R` on `A` with error at most `ε`. -/
abbrev Solves (μ : PublicCoin X Z) (ε : ℝ) (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) :
    Prop :=
  ViewProtocol.PublicCoin.Solves view μ ε R A

/-- Public-coin NOF communication complexity of `R` on `A` with error `ε`. -/
noncomputable abbrev ecomplexity (ε : ℝ) (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) : ℕ∞ :=
  ViewProtocol.PublicCoin.ecomplexity view ε R A

/-- Public-coin NOF communication complexity of computing `f` with error `ε`. -/
noncomputable abbrev ecomplexityFun (ε : ℝ) (f : (∀ i, X i) → Z) : ℕ∞ :=
  ViewProtocol.PublicCoin.ecomplexityFun view ε f

/-- **Restriction monotonicity for public-coin NOF complexity**: pulling a function back along
per-player input maps `emb : ∀ i, Y i → X i` does not increase its public-coin NOF complexity. -/
theorem ecomplexityFun_comap_le {Y : ι → Type*} (ε : ℝ) (f : (∀ i, X i) → Z)
    (emb : ∀ i, Y i → X i) :
    ecomplexityFun ε (fun y => f (fun i => emb i (y i))) ≤ ecomplexityFun ε f :=
  ViewProtocol.PublicCoin.ecomplexity_reindex_le (view := view (X := X)) (view' := view (X := Y))
    (ε := ε) (R := fun x z => f x = z) id (fun i (v : View Y i) j => emb j.val (v j))
    (fun (y : ∀ i, Y i) i => emb i (y i)) (fun _ _ => rfl) (Set.mapsTo_univ _ Set.univ)

end PublicCoin

end Cslib.Communication.NOF
