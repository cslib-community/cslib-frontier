/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.AttackResources
public import CslibFrontier.Crypto.Protocols.UC.ComputationalConcrete

/-!
# Machine-polymorphic concrete UC security and composition with cost transformers

Extends `UC.Computational` (`CslibFrontier/Crypto/Protocols/UC/Computational.lean`) and
`UC.ComputationalConcrete` (`CslibFrontier/Crypto/Protocols/UC/ComputationalConcrete.lean`) with a
machine-model-polymorphic concrete UC security layer parameterized by an abstract budget type `Res`
and explicit resource cost transformers `Φ : ℕ → Res₁ → Res₂`:

1. **Concrete UC composition core (`ConcreteProfile`, `ConcreteWitness`, `ConcreteEmulates`):**
   reflexivity, contravariant/covariant monotonicity, transitivity with composed cost transformer
   `fun κ r => Φ₂ κ (Φ₁ κ r)` and additive error `fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)`,
   black-box dummy-adversary lifting (`ConcreteWitness.of_dummy`, `ConcreteEmulates.of_dummy`),
   single-child UC composition (`concreteOneChildWitness`, `concreteOneChild_of_emulates`),
   multi-hop concrete hybrid chains (`iterCost`, `ConcreteWitness.hybrid`), and bidirectional
   bridges to `Game.IndistinguishableWithin` and `Game.IndistinguishableWithin.of_reduction`.
2. **Polynomial cost-transformer closure and concrete-to-asymptotic recovery (`PreservesPoly`,
   `ConcreteWitness.toWitness`, `ConcreteEmulates.toEmulatesOn`):** collapses concrete UC security
   into asymptotic `UC.Computational.Witness` / `UC.Computational.EmulatesOn` along any abstract
   polynomial schedule family `IsPoly : (ℕ → Res) → Prop`, with automatic negligibility
   preservation across transitivity (`negligible_trans_error`) and `m`-hop hybrid chains
   (`negligible_hybrid_error`).
3. **Concrete instantiations:**
   * `WithinAuxLen` (`ConcreteProfile.ofAuxLen`, `ConcreteWitness.toWitness_auxLen`,
     `ConcreteEmulates.toEmulatesOn_auxLen`);
   * componentwise `Game.AttackResources` (`ConcreteProfile.ofAttackResources`,
     `ConcreteWitness.toWitness_attackResources`, `ConcreteEmulates.toEmulatesOn_attackResources`).

Finite-control multi-tape Turing-machine runtime budgets (`RuntimeBudget`, `WithinRuntime`) and
their `< 1` sharpness witness live in `CslibFrontier/Crypto/Protocols/UC/RuntimeConcrete.lean`.

## Model and scope

Original library infrastructure (no cited theorem) in this library's static-corruption,
fixed-party, single-session, pull-based UC word model (`#6043`, `#11047`); no equivalence to
interactive Turing machine UC (`[Canetti2020]`) is claimed. Because the core definitions do not fix
a machine model, callers supplying time-based `tester` predicates for computational security must
bound description size (`#5285`), for example through `Game.AttackResources` or finite-control
budgets in `RuntimeConcrete.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.SampledTest`,
  `Cslib.Crypto.Protocols.UC.Computational.sampledGame`: sampled UC distinguisher bundle and `Game`
  adapter.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates`: machine-polymorphic concrete UC
  profiles, designated witnesses, and emulation with explicit cost transformers.
* `Cslib.Crypto.Protocols.UC.Computational.iterCost`,
  `Cslib.Crypto.Protocols.UC.Computational.PreservesPoly`: iterated cost transformers and
  polynomial-schedule preservation.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile.ofAuxLen`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile.ofAttackResources`: `WithinAuxLen` and
  `Game.AttackResources` profile constructors.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.trans`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.trans`: concrete UC transitivity
  composing cost transformers and error surfaces.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_dummy`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.of_dummy`: concrete black-box
  dummy-adversary lift with explicit adversary-absorption cost transformer.
* `Cslib.Crypto.Protocols.UC.Computational.concreteOneChildWitness`,
  `Cslib.Crypto.Protocols.UC.Computational.concreteOneChild_of_emulates`: concrete single-child UC
  composition with explicit parent-and-adversary absorption cost transformer.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.hybrid`: concrete `m`-hop hybrid
  composition along iterated cost transformers.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_game_reduction`: concrete reduction
  transfer from `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.toWitness`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.toEmulatesOn`: abstract
  concrete-to-asymptotic recovery, with `WithinAuxLen` and `Game.AttackResources` specializations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for UC emulation and
  composition.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11: concrete security and resource-mapping reductions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Machine-polymorphic concrete UC core -/

/-- Concrete sampled UC distinguisher bundle pairing a static corruption set `corrupted`,
interactive environment `env`, and auxiliary-input sampler `draw`. -/
structure SampledTest (n : ℕ) (I O Q R : Type) : Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive UC environment `Z`. -/
  env : Environment n I O Q R
  /-- Auxiliary-input sampler `draw`. -/
  draw : Sampler

/-- `Game` view of sampled UC execution `sampled (exec X A test.corrupted test.env) test.draw`. -/
@[expose] noncomputable def sampledGame {n : ℕ} {I O NQ NR Q R : Type}
    (X : Protocol n I O NQ NR) (A : ExecAdversary n I O NQ NR Q R)
    (test : SampledTest n I O Q R) (κ : ℕ) : Game :=
  sampled (exec X A test.corrupted test.env) test.draw κ

/-- Machine-model-polymorphic concrete UC profile indexed by an abstract resource type `Res`.
`adversary` restricts eligible adversary/simulator families; `tester κ r A C Z draw` specifies
when `(C, Z, draw)` is admitted at security parameter `κ` and concrete resource budget `r` when
interacting with `A`. -/
structure ConcreteProfile (n : ℕ) (I O NQ NR Q R : Type) (Res : Type*) where
  /-- Admission condition on adversary/simulator families at this endpoint. -/
  adversary : ExecAdversary n I O NQ NR Q R → Prop
  /-- Resource-indexed admission condition on `(A, C, Z, draw)` at `(κ, r)`. -/
  tester : ℕ → Res → ExecAdversary n I O NQ NR Q R → Finset (Fin n) →
    Environment n I O Q R → Sampler → Prop

section Core

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ N₃ R₃ Q R : Type} {Res₁ Res₂ Res₃ : Type*}

/-- Concrete designated simulation witness from real protocol `X` (with adversary `A`) to ideal
protocol `F` (with simulator `S`), carrying resource cost transformer `Φ : ℕ → Res₁ → Res₂` and
concrete distinguishing error `ε : ℕ → Res₁ → ℝ≥0`. -/
structure ConcreteWitness
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O N₂ R₂ Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂)
    (A : ExecAdversary n I O N₁ R₁ Q R) (S : ExecAdversary n I O N₂ R₂ Q R)
    (Φ : ℕ → Res₁ → Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop where
  /-- The simulator is admitted by the ideal profile. -/
  eligible : t.adversary S
  /-- Every source test admitted at `(κ, r)` is carried to `(κ, Φ κ r)` at the ideal profile. -/
  carry : ∀ κ r C Z draw,
    p.tester κ r A C Z draw → t.tester κ (Φ κ r) S C Z draw
  /-- Every source test admitted at `(κ, r)` has sampled distinguishing advantage `≤ ε κ r`. -/
  bound : ∀ κ r C Z draw, p.tester κ r A C Z draw →
    Game.advantage (sampled (exec X A C Z) draw κ) (sampled (exec F S C Z) draw κ) ≤ ε κ r

/-- Concrete UC emulation with uniform cost transformer `Φ` and error surface `ε`: every adversary
admitted by `p` has a designated simulator witnessing `ConcreteWitness p t X F A S Φ ε`.
To track adversary-budget-dependent simulator overhead `Ψ : AdvRes → AdvRes'`, parameterize `p`
and `t` by the adversary budget family. -/
@[expose] def ConcreteEmulates
    (p : ConcreteProfile n I O N₁ R₁ Q R Res₁)
    (t : ConcreteProfile n I O N₂ R₂ Q R Res₂)
    (X : Protocol n I O N₁ R₁) (F : Protocol n I O N₂ R₂)
    (Φ : ℕ → Res₁ → Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop :=
  ∀ A, p.adversary A → ∃ S, ConcreteWitness p t X F A S Φ ε

namespace ConcreteWitness

/-- Every eligible adversary concretely emulates itself with identity cost and zero error. -/
theorem refl {p : ConcreteProfile n I O N₁ R₁ Q R Res₁} {X : Protocol n I O N₁ R₁}
    {A : ExecAdversary n I O N₁ R₁ Q R} (hA : p.adversary A) :
    ConcreteWitness p p X X A A (fun _ r => r) (fun _ _ => 0) :=
  ⟨hA, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ => by simp⟩

/-- Contravariant/covariant monotonicity in profiles, resource maps, cost transformers, and
concrete error bounds. -/
theorem mono {Res₁' Res₂' : Type*}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {p' : ConcreteProfile n I O N₁ R₁ Q R Res₁'}
    {t' : ConcreteProfile n I O N₂ R₂ Q R Res₂'}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : ConcreteWitness p t X F A S Φ ε)
    (mapIn : ℕ → Res₁' → Res₁) (Φ' : ℕ → Res₁' → Res₂') (ε' : ℕ → Res₁' → ℝ≥0)
    (htA : t.adversary S → t'.adversary S)
    (hpT : ∀ κ r C Z draw, p'.tester κ r A C Z draw → p.tester κ (mapIn κ r) A C Z draw)
    (htT : ∀ κ r C Z draw, p'.tester κ r A C Z draw →
      t.tester κ (Φ κ (mapIn κ r)) S C Z draw → t'.tester κ (Φ' κ r) S C Z draw)
    (hε : ∀ κ r, ε κ (mapIn κ r) ≤ ε' κ r) :
    ConcreteWitness p' t' X F A S Φ' ε' :=
  ⟨htA w.eligible,
    fun κ r C Z draw h => htT κ r C Z draw h (w.carry κ (mapIn κ r) C Z draw (hpT κ r C Z draw h)),
    fun κ r C Z draw h =>
      (w.bound κ (mapIn κ r) C Z draw (hpT κ r C Z draw h)).trans (hε κ r)⟩

/-- **Concrete UC transitivity:** chain two concrete witnesses through the same middle profile and
adversary, composing their cost transformers (`fun κ r => Φ₂ κ (Φ₁ κ r)`) and adding their errors
(`fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)`). -/
theorem trans {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {u : ConcreteProfile n I O N₃ R₃ Q R Res₃}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂} {G : Protocol n I O N₃ R₃}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {T : ExecAdversary n I O N₃ R₃ Q R}
    {Φ₁ : ℕ → Res₁ → Res₂} {Φ₂ : ℕ → Res₂ → Res₃}
    {ε₁ : ℕ → Res₁ → ℝ≥0} {ε₂ : ℕ → Res₂ → ℝ≥0}
    (first : ConcreteWitness p t X F A S Φ₁ ε₁)
    (second : ConcreteWitness t u F G S T Φ₂ ε₂) :
    ConcreteWitness p u X G A T (fun κ r => Φ₂ κ (Φ₁ κ r)) (fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)) :=
  ⟨second.eligible,
    fun κ r C Z draw h => second.carry κ (Φ₁ κ r) C Z draw (first.carry κ r C Z draw h),
    fun κ r C Z draw h =>
      (Game.advantage_triangle _ _ _).trans
        (add_le_add (first.bound κ r C Z draw h)
          (second.bound κ (Φ₁ κ r) C Z draw (first.carry κ r C Z draw h)))⟩

/-- Identical pointwise output laws for all `(C, Z, κ, z)` yield a zero-error `ConcreteWitness`. -/
theorem of_eval_eq {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂}
    (hsim : t.adversary S)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw → t.tester κ (Φ κ r) S C Z draw)
    (heq : ∀ C Z κ z, (exec X A C Z κ z).eval = (exec F S C Z κ z).eval) :
    ConcreteWitness p t X F A S Φ (fun _ _ => 0) :=
  ⟨hsim, hcarry, fun κ _ C Z draw _ => by
    have hs : sampled (exec X A C Z) draw κ = sampled (exec F S C Z) draw κ := by
      unfold sampled
      congr 1
      funext z
      exact heq C Z κ z
    rw [hs, Game.advantage_self]⟩

/-- Export the advantage bound of a `ConcreteWitness` as `Game.IndistinguishableWithin`. -/
theorem to_game_indistinguishableWithin {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : ConcreteWitness p t X F A S Φ ε) :
    Game.IndistinguishableWithin (sampledGame X A) (sampledGame F S)
      (fun κ r test => p.tester κ r A test.corrupted test.env test.draw) ε :=
  fun κ r test h => w.bound κ r test.corrupted test.env test.draw h

/-- Construct a `ConcreteWitness` from a `Game.IndistinguishableWithin` bound on `sampledGame`. -/
theorem of_game_indistinguishableWithin {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (hsim : t.adversary S)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw → t.tester κ (Φ κ r) S C Z draw)
    (hgame : Game.IndistinguishableWithin (sampledGame X A) (sampledGame F S)
      (fun κ r test => p.tester κ r A test.corrupted test.env test.draw) ε) :
    ConcreteWitness p t X F A S Φ ε :=
  ⟨hsim, hcarry, fun κ r C Z draw h => hgame κ r ⟨C, Z, draw⟩ h⟩

/-- **Concrete game-reduction transfer into UC:** transfer any `Game.IndistinguishableWithin`
bound on `(source1, source2)` across a resource-mapping reduction `reduce` with multiplicative
`loss` and additive `err` directly into a `ConcreteWitness`. -/
theorem of_game_reduction {SourceAdversary SourceResource : Type*}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {source1 source2 : SourceAdversary → ℕ → Game}
    {SourceWithin : ℕ → SourceResource → SourceAdversary → Prop}
    {εSrc : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.IndistinguishableWithin source1 source2 SourceWithin εSrc)
    (Φ : ℕ → Res₁ → Res₂)
    (reduce : SampledTest n I O Q R → SourceAdversary)
    (mapRes : ℕ → Res₁ → SourceResource)
    (loss err : ℕ → Res₁ → ℝ≥0)
    (hsim : t.adversary S)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw → t.tester κ (Φ κ r) S C Z draw)
    (hwithin : ∀ κ r test, p.tester κ r A test.corrupted test.env test.draw →
      SourceWithin κ (mapRes κ r) (reduce test))
    (hbound : ∀ κ r test, p.tester κ r A test.corrupted test.env test.draw →
      Game.advantage (sampledGame X A test κ) (sampledGame F S test κ) ≤
        loss κ r * Game.advantage (source1 (reduce test) κ) (source2 (reduce test) κ) +
          err κ r) :
    ConcreteWitness p t X F A S Φ (fun κ r => loss κ r * εSrc κ (mapRes κ r) + err κ r) :=
  of_game_indistinguishableWithin hsim hcarry
    (hsource.of_reduction reduce mapRes loss err hwithin hbound)

/-- Refute a concrete `ConcreteWitness` bound from a single admitted test `(C, Z, draw)` whose
distinguishing advantage strictly exceeds `ε κ r`. -/
theorem not_of_lt {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (κ : ℕ) (r : Res₁) (C : Finset (Fin n)) (Z : Environment n I O Q R) (draw : Sampler)
    (ht : p.tester κ r A C Z draw)
    (hlt : ε κ r < Game.advantage (sampled (exec X A C Z) draw κ) (sampled (exec F S C Z) draw κ)) :
    ¬ ConcreteWitness p t X F A S Φ ε :=
  fun w => not_le_of_gt hlt (w.bound κ r C Z draw ht)

/-- **Concrete black-box dummy-adversary lift:** lift a designated concrete dummy-adversary witness
`(D, Φ_D, ε_D)` to any adversary `A` via `compSim D A` using an explicit adversary-absorption cost
transformer `Φ_absorb` and outer carry transformer `Φ_out`, yielding concrete error
`fun κ r => ε_D κ (Φ_absorb κ r)`. -/
theorem of_dummy {ResDum₁ ResDum₂ : Type*}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {pDum : ConcreteProfile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₁}
    {tDum : ConcreteProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {A : ExecAdversary n I O N₁ R₁ Q R}
    {Φ_D : ℕ → ResDum₁ → ResDum₂} {ε_D : ℕ → ResDum₁ → ℝ≥0}
    (child : ConcreteWitness pDum tDum X F (dummyAdversary n _ _) D Φ_D ε_D)
    (Φ_absorb : ℕ → Res₁ → ResDum₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : t.adversary (compSim D A))
    (habsorb : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pDum.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C (absorbAdversary C A Z) draw)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      tDum.tester κ (Φ_D κ (Φ_absorb κ r)) D C (absorbAdversary C A Z) draw →
      t.tester κ (Φ_out κ r) (compSim D A) C Z draw) :
    ConcreteWitness p t X F A (compSim D A) Φ_out (fun κ r => ε_D κ (Φ_absorb κ r)) := by
  refine ⟨hsim, fun κ r C Z draw h =>
      hcarry κ r C Z draw h (child.carry κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)),
    fun κ r C Z draw h => ?_⟩
  have hL : sampled (exec X A C Z) draw κ =
      sampled (exec X (dummyAdversary n _ _) C (absorbAdversary C A Z)) draw κ := by
    unfold sampled
    congr 1
    funext z
    rw [exec_eq_exec_dummy]
  have hR : sampled (exec F (compSim D A) C Z) draw κ =
      sampled (exec F D C (absorbAdversary C A Z)) draw κ := by
    unfold sampled
    congr 1
    funext z
    rw [exec_compSim]
  rw [hL, hR]
  exact child.bound κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)

end ConcreteWitness

namespace ConcreteEmulates

/-- Reflexivity of `ConcreteEmulates` with identity cost transformer and zero error. -/
theorem refl (p : ConcreteProfile n I O N₁ R₁ Q R Res₁) (X : Protocol n I O N₁ R₁) :
    ConcreteEmulates p p X X (fun _ r => r) (fun _ _ => 0) :=
  fun _ hA => ⟨_, ConcreteWitness.refl hA⟩

/-- Monotonicity of `ConcreteEmulates`: contravariant on source adversaries/tests and covariant on
target adversaries/tests and error surface. -/
theorem mono {Res₁' Res₂' : Type*}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {p' : ConcreteProfile n I O N₁ R₁ Q R Res₁'}
    {t' : ConcreteProfile n I O N₂ R₂ Q R Res₂'}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (h : ConcreteEmulates p t X F Φ ε)
    (mapIn : ℕ → Res₁' → Res₁) (Φ' : ℕ → Res₁' → Res₂') (ε' : ℕ → Res₁' → ℝ≥0)
    (hpA : ∀ A, p'.adversary A → p.adversary A)
    (htA : ∀ S, t.adversary S → t'.adversary S)
    (hpT : ∀ A, p'.adversary A → ∀ κ r C Z draw,
      p'.tester κ r A C Z draw → p.tester κ (mapIn κ r) A C Z draw)
    (htT : ∀ A S, p'.adversary A → t.adversary S → ∀ κ r C Z draw,
      p'.tester κ r A C Z draw → t.tester κ (Φ κ (mapIn κ r)) S C Z draw →
      t'.tester κ (Φ' κ r) S C Z draw)
    (hε : ∀ κ r, ε κ (mapIn κ r) ≤ ε' κ r) :
    ConcreteEmulates p' t' X F Φ' ε' := fun A hA =>
  let ⟨S, w⟩ := h A (hpA A hA)
  ⟨S, w.mono mapIn Φ' ε' (htA S) (hpT A hA) (htT A S hA w.eligible) hε⟩

/-- **Transitivity of `ConcreteEmulates`:** composes cost transformers and adds concrete errors. -/
theorem trans {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {u : ConcreteProfile n I O N₃ R₃ Q R Res₃}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂} {G : Protocol n I O N₃ R₃}
    {Φ₁ : ℕ → Res₁ → Res₂} {Φ₂ : ℕ → Res₂ → Res₃}
    {ε₁ : ℕ → Res₁ → ℝ≥0} {ε₂ : ℕ → Res₂ → ℝ≥0}
    (first : ConcreteEmulates p t X F Φ₁ ε₁)
    (second : ConcreteEmulates t u F G Φ₂ ε₂) :
    ConcreteEmulates p u X G (fun κ r => Φ₂ κ (Φ₁ κ r)) (fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)) := by
  intro A hA
  obtain ⟨S, w₁⟩ := first A hA
  obtain ⟨T, w₂⟩ := second S w₁.eligible
  exact ⟨T, w₁.trans w₂⟩

/-- Lift a dummy-adversary `ConcreteEmulates` statement to arbitrary adversaries in `p` via
`compSim`. -/
theorem of_dummy {ResDum₁ ResDum₂ : Type*}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {pDum : ConcreteProfile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₁}
    {tDum : ConcreteProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ_D : ℕ → ResDum₁ → ResDum₂} {ε_D : ℕ → ResDum₁ → ℝ≥0}
    (hchild : ConcreteEmulates pDum tDum X F Φ_D ε_D)
    (hdummy : pDum.adversary (dummyAdversary n _ _))
    (Φ_absorb : ℕ → Res₁ → ResDum₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : ∀ D, ConcreteWitness pDum tDum X F (dummyAdversary n _ _) D Φ_D ε_D →
      ∀ A, p.adversary A → t.adversary (compSim D A))
    (habsorb : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pDum.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C (absorbAdversary C A Z) draw)
    (hcarry : ∀ D, ConcreteWitness pDum tDum X F (dummyAdversary n _ _) D Φ_D ε_D →
      ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      tDum.tester κ (Φ_D κ (Φ_absorb κ r)) D C (absorbAdversary C A Z) draw →
      t.tester κ (Φ_out κ r) (compSim D A) C Z draw) :
    ConcreteEmulates p t X F Φ_out (fun κ r => ε_D κ (Φ_absorb κ r)) := by
  obtain ⟨D, wD⟩ := hchild _ hdummy
  intro A hA
  exact ⟨compSim D A,
    wD.of_dummy Φ_absorb Φ_out (hsim D wD A hA) (habsorb A hA) (hcarry D wD A hA)⟩

end ConcreteEmulates

/-! ### 2. Concrete single-child UC composition and multi-hop hybrids -/

section OneChild

variable {I O N B J K XQ XR FQ FR Q R : Type} {Res₁ Res₂ ResChild₁ ResChild₂ : Type*}

/-- **Concrete single-child UC composition (designated witness):** lifts a concrete child witness
`(D, Φ_child, ε_child)` for `X` emulating `F` under `dummyAdversary` through hybrid parent `P` and
outer adversary `A`, with outer-to-inner absorption cost transformer `Φ_absorb` and outer carry
transformer `Φ_out`, achieving concrete error `fun κ r => ε_child κ (Φ_absorb κ r)`. -/
theorem concreteOneChildWitness
    (P : HybridProtocol n I O N B J K)
    (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)
    (D : ExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    {p : ConcreteProfile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R Res₁}
    {t : ConcreteProfile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R Res₂}
    {px : ConcreteProfile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResChild₁}
    {pf : ConcreteProfile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResChild₂}
    {Φ_child : ℕ → ResChild₁ → ResChild₂} {ε_child : ℕ → ResChild₁ → ℝ≥0}
    (child : ConcreteWitness px pf X F (dummyAdversary n _ _) D Φ_child ε_child)
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (Φ_absorb : ℕ → Res₁ → ResChild₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : t.adversary (compSim (hybridSim D) A))
    (habsorb : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C (innerTester P C A Z) draw)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pf.tester κ (Φ_child κ (Φ_absorb κ r)) D C (innerTester P C A Z) draw →
      t.tester κ (Φ_out κ r) (compSim (hybridSim D) A) C Z draw) :
    ConcreteWitness p t (compose P X) (compose P F) A (compSim (hybridSim D) A)
      Φ_out (fun κ r => ε_child κ (Φ_absorb κ r)) := by
  refine ⟨hsim, fun κ r C Z draw h =>
      hcarry κ r C Z draw h (child.carry κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)),
    fun κ r C Z draw h => ?_⟩
  rw [real_endpoint P X A C Z draw κ, ideal_endpoint P F D A C Z draw κ]
  exact child.bound κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)

/-- **Concrete single-child UC composition (`ConcreteEmulates`):** lifts child `ConcreteEmulates`
through hybrid parent `P` to `compose P X` emulating `compose P F`. -/
theorem concreteOneChild_of_emulates
    (P : HybridProtocol n I O N B J K)
    (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)
    {p : ConcreteProfile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R Res₁}
    {t : ConcreteProfile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R Res₂}
    {px : ConcreteProfile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResChild₁}
    {pf : ConcreteProfile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResChild₂}
    {Φ_child : ℕ → ResChild₁ → ResChild₂} {ε_child : ℕ → ResChild₁ → ℝ≥0}
    (child : ConcreteEmulates px pf X F Φ_child ε_child)
    (hdummy : px.adversary (dummyAdversary n _ _))
    (Φ_absorb : ℕ → Res₁ → ResChild₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : ∀ S, ConcreteWitness px pf X F (dummyAdversary n _ _) S Φ_child ε_child →
      ∀ A, p.adversary A → t.adversary (compSim (hybridSim S) A))
    (habsorb : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C (innerTester P C A Z) draw)
    (hcarry : ∀ S, ConcreteWitness px pf X F (dummyAdversary n _ _) S Φ_child ε_child →
      ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pf.tester κ (Φ_child κ (Φ_absorb κ r)) S C (innerTester P C A Z) draw →
      t.tester κ (Φ_out κ r) (compSim (hybridSim S) A) C Z draw) :
    ConcreteEmulates p t (compose P X) (compose P F) Φ_out
      (fun κ r => ε_child κ (Φ_absorb κ r)) := by
  obtain ⟨S, wS⟩ := child _ hdummy
  intro A hA
  exact ⟨compSim (hybridSim S) A,
    concreteOneChildWitness P X F S wS A Φ_absorb Φ_out (hsim S wS A hA) (habsorb A hA)
      (hcarry S wS A hA)⟩

end OneChild

/-- Iterate a step-indexed cost transformer `Φ : ℕ → ℕ → Res → Res` across `m` hops:
`iterCost Φ 0 κ r = r` and `iterCost Φ (i + 1) κ r = Φ i κ (iterCost Φ i κ r)`. -/
@[expose] def iterCost {Res : Type*} (Φ : ℕ → ℕ → Res → Res) : ℕ → ℕ → Res → Res
  | 0, _, r => r
  | i + 1, κ, r => Φ i κ (iterCost Φ i κ r)

/-- **Concrete `m`-hop UC hybrid chain:** composing `m` consecutive `ConcreteWitness` steps
`(hyb i, sim i) → (hyb (i + 1), sim (i + 1))` with step cost transformers `Φ i` and step errors
`δ i` produces a `ConcreteWitness` from `0` to `m` with accumulated cost transformer
`iterCost Φ m` and concrete error `∑ i ∈ Finset.range m, δ i κ (iterCost Φ i κ r)`. -/
theorem ConcreteWitness.hybrid {Res : Type*}
    {prof : ℕ → ConcreteProfile n I O N₁ R₁ Q R Res}
    {hyb : ℕ → Protocol n I O N₁ R₁}
    {sim : ℕ → ExecAdversary n I O N₁ R₁ Q R}
    {Φ : ℕ → ℕ → Res → Res} {δ : ℕ → ℕ → Res → ℝ≥0}
    (hinit : (prof 0).adversary (sim 0))
    (m : ℕ)
    (hstep : ∀ i < m, ConcreteWitness (prof i) (prof (i + 1))
      (hyb i) (hyb (i + 1)) (sim i) (sim (i + 1)) (Φ i) (δ i)) :
    ConcreteWitness (prof 0) (prof m) (hyb 0) (hyb m) (sim 0) (sim m)
      (iterCost Φ m) (fun κ r => ∑ i ∈ Finset.range m, δ i κ (iterCost Φ i κ r)) := by
  induction m with
  | zero =>
    simpa only [iterCost, Finset.range_zero, Finset.sum_empty] using
      ConcreteWitness.refl (X := hyb 0) hinit
  | succ m ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep m (Nat.lt_succ_self m)
    simpa only [iterCost, Finset.sum_range_succ] using hprev.trans hlast

end Core

/-! ### 3. Polynomial cost-transformer closure and concrete-to-asymptotic bridges -/

section AsymptoticBridge

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type} {Res₁ Res₂ Res₃ : Type*}

/-- A cost transformer `Φ : ℕ → Res₁ → Res₂` preserves polynomial resource schedules from
`IsPoly₁` to `IsPoly₂`. -/
@[expose] def PreservesPoly (IsPoly₁ : (ℕ → Res₁) → Prop) (IsPoly₂ : (ℕ → Res₂) → Prop)
    (Φ : ℕ → Res₁ → Res₂) : Prop :=
  ∀ r, IsPoly₁ r → IsPoly₂ (fun κ => Φ κ (r κ))

/-- The identity cost transformer preserves every schedule class. -/
theorem PreservesPoly.id (IsPoly : (ℕ → Res₁) → Prop) :
    PreservesPoly IsPoly IsPoly (fun _ r => r) :=
  fun _ hr => hr

/-- Composition of polynomial-preserving cost transformers preserves polynomial schedules. -/
theorem PreservesPoly.comp {IsPoly₁ : (ℕ → Res₁) → Prop} {IsPoly₂ : (ℕ → Res₂) → Prop}
    {IsPoly₃ : (ℕ → Res₃) → Prop} {Φ₁ : ℕ → Res₁ → Res₂} {Φ₂ : ℕ → Res₂ → Res₃}
    (h₁ : PreservesPoly IsPoly₁ IsPoly₂ Φ₁) (h₂ : PreservesPoly IsPoly₂ IsPoly₃ Φ₂) :
    PreservesPoly IsPoly₁ IsPoly₃ (fun κ r => Φ₂ κ (Φ₁ κ r)) :=
  fun r hr => h₂ _ (h₁ r hr)

/-- Negligibility is preserved by the composed transitivity error `ε₁ κ r + ε₂ κ (Φ₁ κ r)`
whenever `Φ₁` preserves polynomial schedules. -/
theorem negligible_trans_error {IsPoly₁ : (ℕ → Res₁) → Prop} {IsPoly₂ : (ℕ → Res₂) → Prop}
    {Φ₁ : ℕ → Res₁ → Res₂} {ε₁ : ℕ → Res₁ → ℝ≥0} {ε₂ : ℕ → Res₂ → ℝ≥0}
    (hΦ : PreservesPoly IsPoly₁ IsPoly₂ Φ₁)
    (hε₁ : ∀ r, IsPoly₁ r → Negligible (fun κ => ε₁ κ (r κ)))
    (hε₂ : ∀ r, IsPoly₂ r → Negligible (fun κ => ε₂ κ (r κ))) :
    ∀ r, IsPoly₁ r → Negligible (fun κ => ε₁ κ (r κ) + ε₂ κ (Φ₁ κ (r κ))) :=
  fun r hr => (hε₁ r hr).add (hε₂ (fun κ => Φ₁ κ (r κ)) (hΦ r hr))

/-- Iterated polynomial-preserving cost transformers preserve polynomial schedules. -/
theorem preservesPoly_iterCost {IsPoly : (ℕ → Res₁) → Prop} {Φ : ℕ → ℕ → Res₁ → Res₁}
    (m : ℕ) (hΦ : ∀ i < m, PreservesPoly IsPoly IsPoly (Φ i)) :
    PreservesPoly IsPoly IsPoly (iterCost Φ m) := by
  induction m with
  | zero => exact PreservesPoly.id IsPoly
  | succ m ih =>
    exact (ih (fun i hi => hΦ i (Nat.lt_succ_of_lt hi))).comp (hΦ m (Nat.lt_succ_self m))

/-- Negligibility is preserved by the accumulated `m`-hop hybrid error whenever each hop's cost
transformer preserves `IsPoly` and each hop's error is negligible along `IsPoly`. -/
theorem negligible_hybrid_error {IsPoly : (ℕ → Res₁) → Prop}
    {Φ : ℕ → ℕ → Res₁ → Res₁} {δ : ℕ → ℕ → Res₁ → ℝ≥0} (m : ℕ)
    (hΦ : ∀ i < m, PreservesPoly IsPoly IsPoly (Φ i))
    (hδ : ∀ i < m, ∀ r, IsPoly r → Negligible (fun κ => δ i κ (r κ))) :
    ∀ r, IsPoly r → Negligible (fun κ => ∑ i ∈ Finset.range m, δ i κ (iterCost Φ i κ (r κ))) := by
  induction m with
  | zero =>
    intro _ _
    simpa only [Finset.range_zero, Finset.sum_empty] using negligible_zero
  | succ m ih =>
    intro r hr
    have hprev := ih (fun i hi => hΦ i (Nat.lt_succ_of_lt hi))
      (fun i hi => hδ i (Nat.lt_succ_of_lt hi)) r hr
    have hiter : IsPoly (fun κ => iterCost Φ m κ (r κ)) :=
      preservesPoly_iterCost m (fun i hi => hΦ i (Nat.lt_succ_of_lt hi)) r hr
    have hlast := hδ m (Nat.lt_succ_self m) _ hiter
    exact (hprev.add hlast).congr fun κ => (Finset.sum_range_succ _ m).symm

/-- **Abstract concrete-to-asymptotic witness bridge:** lifts any `ConcreteWitness` to an
asymptotic `UC.Computational.Witness` once every asymptotically admitted `(C, Z, draw)` eventually
admits a concrete schedule in `IsPoly` and `ε` is negligible along every schedule in `IsPoly`. -/
theorem ConcreteWitness.toWitness
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {pAsym : Profile n I O N₁ R₁ Q R} {tAsym : Profile n I O N₂ R₂ Q R}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (IsPoly : (ℕ → Res₁) → Prop)
    (w : ConcreteWitness p t X F A S Φ ε)
    (hsim : t.adversary S → tAsym.Eligible control S)
    (hcarry : ∀ C Z, pAsym.Tests party control A C Z →
      (∃ κ r draw, t.tester κ r S C Z draw) → tAsym.Tests party control S C Z)
    (hsched : ∀ C Z, pAsym.Tests party control A C Z →
      ∀ draw, IsPPTOn encUnary encBits draw →
        ∃ r : ℕ → Res₁, IsPoly r ∧ ∀ᶠ κ in Filter.atTop, p.tester κ (r κ) A C Z draw)
    (hneg : ∀ r : ℕ → Res₁, IsPoly r → Negligible (fun κ => ε κ (r κ))) :
    Witness party control pAsym tAsym X F A S := by
  refine ⟨hsim w.eligible, fun C Z hz => ?_, fun C Z hz => ?_⟩
  · have hnil : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
      (ComputableInPolyTime.const []).isPPTOn
    obtain ⟨r, _, hEv⟩ := hsched C Z hz _ hnil
    obtain ⟨κ, hκ⟩ := hEv.exists
    exact hcarry C Z hz ⟨κ, Φ κ (r κ), _, w.carry κ (r κ) C Z _ hκ⟩
  · exact Game.IndistinguishableWithin.indistinguishable
      (Within := fun κ r draw => p.tester κ r A C Z draw) (ε := ε) IsPoly
      (fun κ r draw h => w.bound κ r C Z draw h) (hsched C Z hz) hneg

/-- **Abstract concrete-to-asymptotic emulation bridge:** lifts `ConcreteEmulates` to asymptotic
`UC.Computational.EmulatesOn`. -/
theorem ConcreteEmulates.toEmulatesOn
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {pAsym : Profile n I O N₁ R₁ Q R} {tAsym : Profile n I O N₂ R₂ Q R}
    {p : ConcreteProfile n I O N₁ R₁ Q R Res₁}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (IsPoly : (ℕ → Res₁) → Prop)
    (h : ConcreteEmulates p t X F Φ ε)
    (hpA : ∀ A, pAsym.Eligible control A → p.adversary A)
    (htA : ∀ S, t.adversary S → tAsym.Eligible control S)
    (hcarry : ∀ A S, pAsym.Eligible control A → t.adversary S →
      ∀ C Z, pAsym.Tests party control A C Z →
        (∃ κ r draw, t.tester κ r S C Z draw) → tAsym.Tests party control S C Z)
    (hsched : ∀ A, pAsym.Eligible control A → ∀ C Z, pAsym.Tests party control A C Z →
      ∀ draw, IsPPTOn encUnary encBits draw →
        ∃ r : ℕ → Res₁, IsPoly r ∧ ∀ᶠ κ in Filter.atTop, p.tester κ (r κ) A C Z draw)
    (hneg : ∀ r : ℕ → Res₁, IsPoly r → Negligible (fun κ => ε κ (r κ))) :
    EmulatesOn party control pAsym tAsym X F := fun A hA =>
  let ⟨S, w⟩ := h A (hpA A hA)
  ⟨S, w.toWitness IsPoly (htA S) (hcarry A S hA w.eligible) (hsched A hA) hneg⟩

end AsymptoticBridge

/-! ### 4. Specializations: `WithinAuxLen` and componentwise `Game.AttackResources` -/

section AuxLenAndAttackResources

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ NQ NR Q R : Type} {Res₂ : Type*}

/-- Lift a `UC.Computational.Profile` into a `WithinAuxLen`-indexed `ConcreteProfile`. -/
@[expose] def ConcreteProfile.ofAuxLen
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O NQ NR Q R) : ConcreteProfile n I O NQ NR Q R ℕ where
  adversary := p.Eligible control
  tester κ len A C Z draw := p.Tests party control A C Z ∧ WithinAuxLen κ len draw

/-- Concrete-to-asymptotic recovery for `WithinAuxLen`-indexed `ConcreteWitness`. -/
theorem ConcreteWitness.toWitness_auxLen
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (w : ConcreteWitness (ConcreteProfile.ofAuxLen party control p)
      (ConcreteProfile.ofAuxLen party control t) X F A S Φ ε)
    (hneg : ∀ L : ℕ → ℕ, PolynomiallyBounded L → Negligible (fun κ => ε κ (L κ))) :
    Witness party control p t X F A S :=
  w.toWitness PolynomiallyBounded id (fun _ _ _ ⟨_, _, _, ht⟩ => ht.1)
    (fun _ _ hz _ hdraw =>
      let ⟨L, hL, hlen⟩ := withinAuxLen_of_isPPTOn hdraw
      ⟨L, hL, Filter.Eventually.of_forall fun κ => ⟨hz, hlen κ⟩⟩)
    hneg

/-- Concrete-to-asymptotic recovery for `WithinAuxLen`-indexed `ConcreteEmulates`. -/
theorem ConcreteEmulates.toEmulatesOn_auxLen
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h : ConcreteEmulates (ConcreteProfile.ofAuxLen party control p)
      (ConcreteProfile.ofAuxLen party control t) X F Φ ε)
    (hneg : ∀ L : ℕ → ℕ, PolynomiallyBounded L → Negligible (fun κ => ε κ (L κ))) :
    EmulatesOn party control p t X F :=
  fun A hA => let ⟨S, w⟩ := h A hA; ⟨S, w.toWitness_auxLen hneg⟩

/-- Lift a `UC.Computational.Profile` into a componentwise `Game.AttackResources`-indexed
`ConcreteProfile` backed by a caller-supplied execution certificate `Certifies`. A test `(C, Z,
draw)` is admitted at `(κ, budget)` when it is asymptotically admitted and has a certified exact
`used : Game.AttackResources` with `used.Fits budget`. -/
@[expose] def ConcreteProfile.ofAttackResources
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O NQ NR Q R)
    (Certifies : ℕ → Game.AttackResources → ExecAdversary n I O NQ NR Q R → Finset (Fin n) →
      Environment n I O Q R → Sampler → Prop) :
    ConcreteProfile n I O NQ NR Q R Game.AttackResources where
  adversary := p.Eligible control
  tester κ budget A C Z draw :=
    p.Tests party control A C Z ∧
      ∃ used : Game.AttackResources, Certifies κ used A C Z draw ∧ used.Fits budget

/-- Concrete-to-asymptotic recovery for `Game.AttackResources`-indexed `ConcreteWitness`, reusing
`Game.AttackResources.IsPolynomial` componentwise. -/
theorem ConcreteWitness.toWitness_attackResources
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {pAsym : Profile n I O N₁ R₁ Q R} {tAsym : Profile n I O N₂ R₂ Q R}
    {p : ConcreteProfile n I O N₁ R₁ Q R Game.AttackResources}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → Game.AttackResources → Res₂} {ε : ℕ → Game.AttackResources → ℝ≥0}
    (w : ConcreteWitness p t X F A S Φ ε)
    (hsim : t.adversary S → tAsym.Eligible control S)
    (hcarry : ∀ C Z, pAsym.Tests party control A C Z →
      (∃ κ r draw, t.tester κ r S C Z draw) → tAsym.Tests party control S C Z)
    (hsched : ∀ C Z, pAsym.Tests party control A C Z →
      ∀ draw, IsPPTOn encUnary encBits draw →
        ∃ r : ℕ → Game.AttackResources,
          Game.AttackResources.IsPolynomial r ∧
          ∀ κ, p.tester κ (r κ) A C Z draw)
    (hneg : ∀ r : ℕ → Game.AttackResources, Game.AttackResources.IsPolynomial r →
      Negligible (fun κ => ε κ (r κ))) :
    Witness party control pAsym tAsym X F A S :=
  w.toWitness Game.AttackResources.IsPolynomial hsim hcarry
    (fun C Z hz draw hdraw =>
      let ⟨r, hr, hw⟩ := hsched C Z hz draw hdraw
      ⟨r, hr, Filter.Eventually.of_forall hw⟩)
    hneg

/-- Concrete-to-asymptotic recovery for `Game.AttackResources`-indexed `ConcreteEmulates`. -/
theorem ConcreteEmulates.toEmulatesOn_attackResources
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {pAsym : Profile n I O N₁ R₁ Q R} {tAsym : Profile n I O N₂ R₂ Q R}
    {p : ConcreteProfile n I O N₁ R₁ Q R Game.AttackResources}
    {t : ConcreteProfile n I O N₂ R₂ Q R Res₂}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → Game.AttackResources → Res₂} {ε : ℕ → Game.AttackResources → ℝ≥0}
    (h : ConcreteEmulates p t X F Φ ε)
    (hpA : ∀ A, pAsym.Eligible control A → p.adversary A)
    (htA : ∀ S, t.adversary S → tAsym.Eligible control S)
    (hcarry : ∀ A S, pAsym.Eligible control A → t.adversary S →
      ∀ C Z, pAsym.Tests party control A C Z →
        (∃ κ r draw, t.tester κ r S C Z draw) → tAsym.Tests party control S C Z)
    (hsched : ∀ A, pAsym.Eligible control A → ∀ C Z, pAsym.Tests party control A C Z →
      ∀ draw, IsPPTOn encUnary encBits draw →
        ∃ r : ℕ → Game.AttackResources,
          Game.AttackResources.IsPolynomial r ∧
          ∀ κ, p.tester κ (r κ) A C Z draw)
    (hneg : ∀ r : ℕ → Game.AttackResources, Game.AttackResources.IsPolynomial r →
      Negligible (fun κ => ε κ (r κ))) :
    EmulatesOn party control pAsym tAsym X F :=
  fun A hA =>
    let ⟨S, w⟩ := h A (hpA A hA)
    ⟨S, w.toWitness_attackResources (htA S) (hcarry A S hA w.eligible) (hsched A hA) hneg⟩

end AuxLenAndAttackResources

end Cslib.Crypto.Protocols.UC.Computational
