/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Composition
public import CslibFrontier.Crypto.Protocols.MPC.OT1N
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# $\mathrm{OT}_1^2$-Hybrid and Group-OT-Hybrid GMW Composition Bridge

Composes the $\mathrm{OT}_1^4$-hybrid Goldreich–Micali–Wigderson (GMW) Boolean-circuit protocols in
`CslibFrontier.Crypto.Protocols.MPC.Composition` (`gmwOT14Protocol`, `gmwOT14RandomizedProtocol`)
with the 3-call $\mathrm{OT}_1^4$-from-$\mathrm{OT}_1^2$ reduction `bcrOT1NProtocol 2 Bool`
(`CslibFrontier.Crypto.Protocols.MPC.OT1N`, motivated by [BrassardCrepeauRobert1987]) and a
1-call domain-embedding OT reduction (`mappedOT`, `bitOTOfGroupOT`) (relates to #1212):

1. **Domain-embedding OT reduction** (`mappedOT`, `mappedOTSim`, `evalWith_mappedOT`,
   `perfectSemiHonestPrivate_mappedOT`, `bitToGroup`, `groupToBit`, `bitOTOfGroupOT`,
   `bitOTOfGroupOTSim`, `perfectSemiHonestPrivate_bitOTOfGroupOT`): reduces `otFunctionality M` to
   one call to `otSpec G` along any split injection `enc : M → G` with left inverse `dec : G → M`,
   specializing to `Bool ↪ G` via `false ↦ 0`, `true ↦ g` whenever `g ≠ 0`.
2. **$\mathrm{OT}_1^2$-hybrid and group-OT-hybrid GMW** (`gmwOT12Protocol`,
   `gmwOT12RandomizedProtocol`, `gmwGroupOTProtocol`, `gmwGroupOTRandomizedProtocol`): exact
   perfect semi-honest privacy in `otWorld Bool` and `otWorld G` for deterministic circuits
   (all static coalitions `I`) and randomized circuits (all proper static coalitions
   `I ≠ Finset.univ`), together with exact OT round counts (`oracleRounds_gmwOT12Schedule`,
   `oracleRounds_gmwGroupOTSchedule`).

## Scope and modeling boundaries

Following `CslibFrontier.Crypto.Protocols.MPC.Composition`, these results establish exact `PMF`
distributional equality with unrestricted `ProbComp` simulators (no `IsPPTOn` efficiency
certificates), and the randomized-circuit theorems use the proper-coalition quantifier
`I ≠ Finset.univ` (`PerfectSemiHonestPrivateProper`). Plain-model DDH-OT and Rabin-OT compositions
build on top of this bridge in follow-up modules.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.mappedOT`, `Cslib.Crypto.Protocols.MPC.mappedOTSim`,
  `Cslib.Crypto.Protocols.MPC.bitToGroup`, `Cslib.Crypto.Protocols.MPC.groupToBit`,
  `Cslib.Crypto.Protocols.MPC.bitOTOfGroupOT`, `Cslib.Crypto.Protocols.MPC.bitOTOfGroupOTSim`,
  `Cslib.Crypto.Protocols.MPC.encodedBitOTRoundAns`,
  `Cslib.Crypto.Protocols.MPC.encodedBitOTOfGroupOT`,
  `Cslib.Crypto.Protocols.MPC.encodedBitOTOfGroupOTSim`
* `Cslib.Crypto.Protocols.MPC.gmwOT12Schedule`,
  `Cslib.Crypto.Protocols.MPC.gmwGroupOTSchedule`
* `Cslib.Crypto.Protocols.MPC.gmwOT12Protocol`, `Cslib.Crypto.Protocols.MPC.gmwOT12Sim`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12RandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12RandomizedSim`,
  `Cslib.Crypto.Protocols.MPC.gmwGroupOTProtocol`, `Cslib.Crypto.Protocols.MPC.gmwGroupOTSim`,
  `Cslib.Crypto.Protocols.MPC.gmwGroupOTRandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwGroupOTRandomizedSim`

## Main results

* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_mappedOT`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_bitOTOfGroupOT`,
  `Cslib.Crypto.Protocols.MPC.evalWith_encodedBitOTOfGroupOT`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_encodedBitOTOfGroupOT`
* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_gmwOT12`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivateProper_gmwOT12Randomized`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_gmwGroupOT`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivateProper_gmwGroupOTRandomized`

## References

* [G. Brassard, C. Crépeau, and J.-M. Robert, *All-or-nothing disclosure of
  secrets*][BrassardCrepeauRobert1987], CRYPTO '86, LNCS 263, 1987 (motivating the linear-masking
  $\mathrm{OT}_1^4$-from-$\mathrm{OT}_1^2$ reduction).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004, Sections 7.3 and 7.5 (for the $\mathrm{OT}_1^4$-hybrid GMW
  composition in `CslibFrontier.Crypto.Protocols.MPC.Composition`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits

/-! ### Domain-Embedding Oblivious Transfer Reduction -/

/-- Domain-embedding reduction realizing `otFunctionality M` from one call to `otSpec G`, with zero
coins and zero extra messages. -/
@[expose] def mappedOT {M G : Type} (enc : M → G) (dec : G → M) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule 1 G) (OTIn M) (fun _ => Unit) (OTOut M) where
  sampleCoins _ := pure ()
  steps := seqOTSteps 1
    (fun _ s => Fin.cases (motive := fun s => OTIn M s × Unit → OTIn G s)
      (fun ⟨(m₀, m₁), _⟩ => (enc m₀, enc m₁)) (fun _ ⟨b, _⟩ => b) s)
    (fun s => Fin.cases (motive := fun s => OTIn M s × Unit → (Fin 1 → OTOut G s) → OTOut M s)
      (fun _ _ => ()) (fun _ _ ans => dec (ans 0)) s)

/-- Uniform all-coalition simulator for `mappedOT enc dec`. -/
@[expose] def mappedOTSim {M G : Type} (enc : M → G) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn M) (fun _ => Unit) (OTOut M) I :=
  fun xI yI => pure fun i =>
    ⟨xI i, (), seqOTReceived 1 i.val fun _ =>
      Fin.cases (motive := fun j => OTOut M j → OTOut G j) (fun _ => ()) (fun _ y => enc y)
        i.val (yI i)⟩

private theorem otOutputs_mappedOTQuery {M G : Type} (enc : M → G)
    (x : (i : Fin 2) → OTIn M i) (i : Fin 2) :
    otOutputs (fun s => Fin.cases (motive := fun s => OTIn M s × Unit → OTIn G s)
        (fun ⟨(m₀, m₁), _⟩ => (enc m₀, enc m₁)) (fun _ ⟨b, _⟩ => b) s (x s, ())) i =
      Fin.cases (motive := fun j => OTOut M j → OTOut G j) (fun _ => ()) (fun _ y => enc y)
        i (otOutputs x i) := by
  fin_cases i
  · rfl
  · let b : Bool := x 1
    change (if b then enc (x 0).2 else enc (x 0).1) = enc (if b then (x 0).2 else (x 0).1)
    cases b <;> rfl

/-- Exact full-execution law of `mappedOT enc dec` in `otWorld G`. -/
theorem evalWith_mappedOT {M G : Type} (enc : M → G) (dec : G → M)
    (hinv : Function.LeftInverse dec enc) (x : (i : Fin 2) → OTIn M i) :
    (mappedOT enc dec).evalWith (otWorld G) x =
      PMF.pure
        (fun i => ⟨x i, (), seqOTReceived 1 i fun _ =>
            Fin.cases (motive := fun j => OTOut M j → OTOut G j) (fun _ => ()) (fun _ y => enc y)
              i (otOutputs x i)⟩,
          otOutputs x) := by
  rw [Protocol.evalWith_eq, mappedOT, ProbComp.eval_pi_pure, PMF.pure_bind, evalWith_seqOTSteps,
    PMF.pure_map]
  congr 1
  refine Prod.ext ?_ ?_
  · funext i
    simp only [PartyView.mk.injEq, true_and]
    congr 1
    funext j
    fin_cases j
    exact otOutputs_mappedOTQuery enc x i
  · funext i
    dsimp only [Protocol.outputOfView]
    rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · change dec (otOutputs _ 1) = otOutputs x 1
      rw [otOutputs_mappedOTQuery enc x 1]
      exact hinv (otOutputs x 1)

/-- Perfect semi-honest privacy of `mappedOT enc dec` for any split injection `enc : M → G` with
left inverse `dec : G → M`. -/
theorem perfectSemiHonestPrivate_mappedOT {M G : Type} (enc : M → G) (dec : G → M)
    (hinv : Function.LeftInverse dec enc) :
    PerfectSemiHonestPrivate (mappedOT enc dec) (otWorld G) (otFunctionality M)
      (mappedOTSim enc) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, evalWith_mappedOT enc dec hinv x]
  simp only [otFunctionality, Functionality.ofDeterministic, mappedOTSim, ProbComp.eval_pure,
    PMF.pure_bind, PMF.pure_map, Prod.map]
  rfl

/-- Embed a Boolean bit into a type with `0` by `false ↦ 0` and `true ↦ g`. -/
@[expose] def bitToGroup {G : Type*} [Zero G] (g : G) (b : Bool) : G :=
  if b then g else 0

/-- Decode a group element back to a Boolean bit by testing equality with `g`. -/
@[expose] def groupToBit {G : Type*} [DecidableEq G] (g : G) (y : G) : Bool :=
  decide (y = g)

/-- Whenever `g ≠ 0`, `groupToBit g` is a left inverse of `bitToGroup g`. -/
theorem groupToBit_leftInverse {G : Type*} [Zero G] [DecidableEq G] {g : G} (hg : g ≠ 0) :
    Function.LeftInverse (groupToBit g) (bitToGroup g) := by
  intro b
  cases b <;> simp [bitToGroup, groupToBit, hg.symm]

/-- 1-out-of-2 bit OT realized from a single call to `otSpec G` via `bitToGroup g` and
`groupToBit g`. -/
@[expose] def bitOTOfGroupOT {G : Type} [Zero G] [DecidableEq G] (g : G) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit) (OTOut Bool) :=
  mappedOT (bitToGroup g) (groupToBit g)

/-- All-coalition simulator for `bitOTOfGroupOT g`. -/
@[expose] def bitOTOfGroupOTSim {G : Type} [Zero G] (g : G) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit) (OTOut Bool) I :=
  mappedOTSim (bitToGroup g) I

/-- Whenever `g ≠ 0`, `bitOTOfGroupOT g` perfectly computes `otWorld Bool ()` in `otWorld G`. -/
theorem perfectSemiHonestPrivate_bitOTOfGroupOT {G : Type} [Zero G] [DecidableEq G] {g : G}
    (hg : g ≠ 0) :
    PerfectSemiHonestPrivate (bitOTOfGroupOT g) (otWorld G) (otWorld Bool ())
      (bitOTOfGroupOTSim g) :=
  perfectSemiHonestPrivate_mappedOT (bitToGroup g) (groupToBit g) (groupToBit_leftInverse hg)

/-- Per-round `otSpec G` answer of party `i` corresponding to ideal `OTOut M i` value `y`. -/
@[expose] def encodedBitOTRoundAns {G M : Type} [Zero G] (g : G) {B : ℕ} (enc : M → BitString B)
    (i : Fin 2) (y : OTOut M i) (j : Fin B) : OTOut G i :=
  Fin.cases (motive := fun i => OTOut M i → OTOut G i)
    (fun _ => ()) (fun _ m => (bitToGroup g (enc m j) : G)) i y

/-- Realize `otFunctionality M` from `B` sequential calls to `otSpec G` via a split bit encoding
`(enc, dec)`. -/
def encodedBitOTOfGroupOT {G M : Type} [Zero G] [DecidableEq G] (g : G) (B : ℕ)
    (enc : M → BitString B) (dec : BitString B → M) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule B G) (OTIn M) (fun _ => Unit) (OTOut M) where
  sampleCoins _ := pure ()
  steps := seqOTSteps B
    (fun j s => Fin.cases (motive := fun s => OTIn M s × Unit → OTIn G s)
      (fun ⟨(m₀, m₁), _⟩ => (bitToGroup g (enc m₀ j), bitToGroup g (enc m₁ j)))
      (fun _ ⟨b, _⟩ => b) s)
    (fun s => Fin.cases (motive := fun s => OTIn M s × Unit → (Fin B → OTOut G s) → OTOut M s)
      (fun _ _ => ()) (fun _ _ ans => dec fun j => groupToBit g (ans j)) s)

/-- Exact all-coalition simulator for `encodedBitOTOfGroupOT`. -/
def encodedBitOTOfGroupOTSim {G M : Type} [Zero G] (g : G) (B : ℕ)
    (enc : M → BitString B) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule B G) (OTIn M) (fun _ => Unit) (OTOut M) I :=
  fun xI yI => pure fun i =>
    ⟨xI i, (), seqOTReceived B i.val (encodedBitOTRoundAns g enc i.val (yI i))⟩

private theorem evalWith_encodedBitOTOfGroupOT_of_roundTrip {G M : Type} [Zero G] [DecidableEq G]
    (g : G) (B : ℕ) (enc : M → BitString B) (dec : BitString B → M)
    (hround : ∀ m, dec (fun j => groupToBit g (bitToGroup g (enc m j))) = m)
    (x : (i : Fin 2) → OTIn M i) :
    (encodedBitOTOfGroupOT g B enc dec).evalWith (otWorld G) x =
      PMF.pure (fun i => ⟨x i, (), seqOTReceived B i
        (encodedBitOTRoundAns g enc i (otOutputs x i))⟩, otOutputs x) := by
  have hq : ∀ i j, otOutputs (fun s =>
      Fin.cases (motive := fun s => OTIn M s × Unit → OTIn G s)
        (fun ⟨(m₀, m₁), _⟩ => (bitToGroup g (enc m₀ j), bitToGroup g (enc m₁ j)))
        (fun _ ⟨b, _⟩ => b) s (x s, ())) i =
      encodedBitOTRoundAns g enc i (otOutputs x i) j := fun i j => by
    fin_cases i
    · rfl
    · let b : Bool := x 1
      change (if b then bitToGroup g (enc (x 0).2 j) else bitToGroup g (enc (x 0).1 j)) =
        bitToGroup g (enc (if b then (x 0).2 else (x 0).1) j)
      cases b <;> rfl
  rw [Protocol.evalWith_eq, encodedBitOTOfGroupOT, ProbComp.eval_pi_pure, PMF.pure_bind,
    evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [PartyView.mk.injEq, true_and]
    congr 1
    funext j
    exact hq i j
  · dsimp only [Protocol.outputOfView]
    rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · change dec (fun j => groupToBit g (otOutputs _ 1)) = otOutputs x 1
      simp only [hq 1]
      exact hround (otOutputs x 1)

/-- Exact execution law of `encodedBitOTOfGroupOT` in `otWorld G`. -/
theorem evalWith_encodedBitOTOfGroupOT {G M : Type} [Zero G] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (B : ℕ) (enc : M → BitString B) (dec : BitString B → M) (hinv : Function.LeftInverse dec enc)
    (x : (i : Fin 2) → OTIn M i) :
    (encodedBitOTOfGroupOT g B enc dec).evalWith (otWorld G) x =
      PMF.pure (fun i => ⟨x i, (), seqOTReceived B i
        (encodedBitOTRoundAns g enc i (otOutputs x i))⟩, otOutputs x) :=
  evalWith_encodedBitOTOfGroupOT_of_roundTrip g B enc dec
    (fun m => by simp only [groupToBit_leftInverse hg _]; exact hinv m) x

/-- Exact zero-error semi-honest privacy of `encodedBitOTOfGroupOT` in `otWorld G`. -/
theorem perfectSemiHonestPrivate_encodedBitOTOfGroupOT {G M : Type} [Zero G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (B : ℕ) (enc : M → BitString B) (dec : BitString B → M)
    (hinv : Function.LeftInverse dec enc) :
    PerfectSemiHonestPrivate (encodedBitOTOfGroupOT g B enc dec) (otWorld G)
      (otFunctionality M) (encodedBitOTOfGroupOTSim g B enc) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, evalWith_encodedBitOTOfGroupOT hg B enc dec hinv x]
  simp only [otFunctionality, Functionality.ofDeterministic, encodedBitOTOfGroupOTSim,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map]
  rfl

/-- Exact zero-error semi-honest privacy of `encodedBitOTOfGroupOT` for any subsingleton message
type `M` (requiring neither `g ≠ 0` nor `Function.LeftInverse dec enc`). -/
theorem perfectSemiHonestPrivate_encodedBitOTOfGroupOT_of_subsingleton {G M : Type} [Zero G]
    [DecidableEq G] [Subsingleton M] (g : G) (B : ℕ) (enc : M → BitString B)
    (dec : BitString B → M) :
    PerfectSemiHonestPrivate (encodedBitOTOfGroupOT g B enc dec) (otWorld G)
      (otFunctionality M) (encodedBitOTOfGroupOTSim g B enc) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint,
    evalWith_encodedBitOTOfGroupOT_of_roundTrip g B enc dec (fun m => Subsingleton.elim _ m) x]
  simp only [otFunctionality, Functionality.ofDeterministic, encodedBitOTOfGroupOTSim,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map]
  rfl

/-! ### $\mathrm{OT}_1^2$-Hybrid and Group-OT-Hybrid GMW -/

/-- Schedule of `gmwOT12Protocol m n k C` in the `otSpec Bool`-hybrid model. -/
abbrev gmwOT12Schedule (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) : Schedule m (otSpec Bool) :=
  Schedule.compose (fun _ => seqBatchOTSchedule 3 Bool)
    (Schedule.compose (fun _ => twoPartyMulSchedule)
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)))

/-- Schedule of `gmwGroupOTProtocol g m n k C` in the `otSpec G`-hybrid model. -/
abbrev gmwGroupOTSchedule (G : Type) (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) : Schedule m (otSpec G) :=
  Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (gmwOT12Schedule m n k C)

private theorem oracleRounds_pairsSchedule {m : ℕ} (L : List (OrderedPair m)) :
    (pairsSchedule L).oracleRounds = L.length := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [pairsSchedule, pairRound, Schedule.oracleRounds, ih]

/-- `gmwOT12Schedule` makes `3 * (orderedPairs m).length` calls to `otSpec Bool` per oracle round
of `gmwCircuitSchedule m n k C`. -/
@[simp] theorem oracleRounds_gmwOT12Schedule (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    (gmwOT12Schedule m n k C).oracleRounds =
      3 * (orderedPairs m).length * (gmwCircuitSchedule m n k C).oracleRounds := by
  rw [gmwOT12Schedule,
    Schedule.oracleRounds_compose_const _ _ 3 (fun _ => oracleRounds_seqBatchOTSchedule 3 Bool),
    Schedule.oracleRounds_compose_const _ _ 1 (fun _ => rfl), one_mul,
    Schedule.oracleRounds_compose_const _ _ (orderedPairs m).length
      (fun _ => oracleRounds_pairsSchedule _),
    mul_assoc]

/-- `gmwGroupOTSchedule` makes the same number of `otSpec G` calls as `gmwOT12Schedule`. -/
@[simp] theorem oracleRounds_gmwGroupOTSchedule (G : Type) (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    (gmwGroupOTSchedule G m n k C).oracleRounds = (gmwOT12Schedule m n k C).oracleRounds := by
  simpa only [gmwGroupOTSchedule, one_mul] using
    Schedule.oracleRounds_compose_const (gmwOT12Schedule m n k C)
      (fun _ => seqBatchOTSchedule 1 G) 1 fun _ => oracleRounds_seqBatchOTSchedule 1 G

/-- Deterministic `m`-party $\mathrm{OT}_1^2$-hybrid GMW protocol obtained by replacing each
`ot14Spec` call of `gmwOT14Protocol` with `bcrOT1NProtocol 2 Bool`. -/
@[expose] noncomputable def gmwOT12Protocol (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwOT14Protocol m n k C).compose (fun _ => bcrOT1NProtocol 2 Bool)

/-- Composed coalition simulator for `gmwOT12Protocol m n k C`. -/
@[expose] noncomputable def gmwOT12Sim (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT14Protocol m n k C) (gmwOT14Sim m n k C I) (fun _ => bcrOT1NSim 2 Bool)

/-- Perfect semi-honest privacy of `gmwOT12Protocol` in `otWorld Bool` against every static
coalition `I` (unrestricted `ProbComp` simulator). -/
theorem perfectSemiHonestPrivate_gmwOT12 (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    PerfectSemiHonestPrivate (gmwOT12Protocol m n k C) (otWorld Bool)
      (Functionality.ofDeterministic (circuitFunctionality m n k C)) (gmwOT12Sim m n k C) :=
  (perfectSemiHonestPrivate_gmwOT14 m n k C).compose fun _ =>
    perfectSemiHonestPrivate_bcrOT1N 2 Bool

/-- Randomized `m`-party $\mathrm{OT}_1^2$-hybrid GMW protocol obtained by replacing each
`ot14Spec` call of `gmwOT14RandomizedProtocol` with `bcrOT1NProtocol 2 Bool`. -/
@[expose] noncomputable def gmwOT12RandomizedProtocol (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwOT14RandomizedProtocol m coins n k C).compose (fun _ => bcrOT1NProtocol 2 Bool)

/-- Composed coalition simulator for `gmwOT12RandomizedProtocol m coins n k C`. -/
@[expose] noncomputable def gmwOT12RandomizedSim (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT14RandomizedProtocol m coins n k C)
    (gmwOT14RandomizedSim m coins n k C I) (fun _ => bcrOT1NSim 2 Bool)

/-- Perfect semi-honest privacy of `gmwOT12RandomizedProtocol` in `otWorld Bool` against every
proper static coalition `I ≠ Finset.univ` (unrestricted `ProbComp` simulator). -/
theorem perfectSemiHonestPrivateProper_gmwOT12Randomized (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    PerfectSemiHonestPrivateProper (gmwOT12RandomizedProtocol m coins n k C) (otWorld Bool)
      (randomizedCircuitFunctionality m coins n k C) (gmwOT12RandomizedSim m coins n k C) :=
  PerfectSemiHonestPrivateProper.compose
    (perfectSemiHonestPrivateProper_gmwOT14Randomized m coins n k C) fun _ =>
      perfectSemiHonestPrivate_bcrOT1N 2 Bool

/-- Deterministic `m`-party group-OT-hybrid GMW protocol over `G` with distinguished element `g`. -/
@[expose] noncomputable def gmwGroupOTProtocol {G : Type} [Zero G] [DecidableEq G] (g : G)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwOT12Protocol m n k C).compose (fun _ => bitOTOfGroupOT g)

/-- Composed coalition simulator for `gmwGroupOTProtocol g m n k C`. -/
@[expose] noncomputable def gmwGroupOTSim {G : Type} [Zero G] (g : G) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT12Protocol m n k C) (gmwOT12Sim m n k C I)
    (fun _ => bitOTOfGroupOTSim (G := G) g)

/-- Whenever `g ≠ 0`, `gmwGroupOTProtocol` is perfectly private in `otWorld G` against every static
coalition `I` (unrestricted `ProbComp` simulator). -/
theorem perfectSemiHonestPrivate_gmwGroupOT {G : Type} [Zero G] [DecidableEq G] {g : G}
    (hg : g ≠ 0) (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) :
    PerfectSemiHonestPrivate (gmwGroupOTProtocol g m n k C) (otWorld G)
      (Functionality.ofDeterministic (circuitFunctionality m n k C)) (gmwGroupOTSim g m n k C) :=
  (perfectSemiHonestPrivate_gmwOT12 m n k C).compose
    (fun _ => perfectSemiHonestPrivate_bitOTOfGroupOT hg)

/-- Randomized `m`-party group-OT-hybrid GMW protocol over `G` with distinguished element `g`. -/
@[expose] noncomputable def gmwGroupOTRandomizedProtocol {G : Type} [Zero G] [DecidableEq G]
    (g : G) (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwOT12RandomizedProtocol m coins n k C).compose (fun _ => bitOTOfGroupOT g)

/-- Composed coalition simulator for `gmwGroupOTRandomizedProtocol g m coins n k C`. -/
@[expose] noncomputable def gmwGroupOTRandomizedSim {G : Type} [Zero G] (g : G) (m coins n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT12RandomizedProtocol m coins n k C)
    (gmwOT12RandomizedSim m coins n k C I) (fun _ => bitOTOfGroupOTSim (G := G) g)

/-- Whenever `g ≠ 0`, `gmwGroupOTRandomizedProtocol` is perfectly private in `otWorld G` against
every proper static coalition `I ≠ Finset.univ` (unrestricted `ProbComp` simulator). -/
theorem perfectSemiHonestPrivateProper_gmwGroupOTRandomized {G : Type} [Zero G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    PerfectSemiHonestPrivateProper (gmwGroupOTRandomizedProtocol g m coins n k C) (otWorld G)
      (randomizedCircuitFunctionality m coins n k C) (gmwGroupOTRandomizedSim g m coins n k C) :=
  PerfectSemiHonestPrivateProper.compose
    (perfectSemiHonestPrivateProper_gmwOT12Randomized m coins n k C)
    (fun _ => perfectSemiHonestPrivate_bitOTOfGroupOT hg)

end Cslib.Crypto.Protocols.MPC
