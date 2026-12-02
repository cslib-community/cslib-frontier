/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Composition
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Native zero-link choice on the original adversary tape

Only the key and encrypted-link prefix enters the artifact machine. Its encoded public output and
the remaining raw tape are the two arguments of the adversary's native choice machine.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

/-- Number of key and encryption bits preceding the adversary's choice bits. -/
def ModLeveledPrimitiveParameters.zeroLinkPrefix (m : ModLeveledPrimitiveParameters) : ℕ :=
  m.depth * m.keyCoins + m.depth * m.capacity * m.encCoins

/-- Compact input of the zero-link artifact traversal. -/
def ModLeveledGameParameters.zeroChoiceJob (p : ModLeveledGameParameters)
    (pk tape : List Bool) : ModLeveledChoiceJob :=
  ⟨p.primitive, pk, tape.take p.primitive.zeroLinkPrefix⟩

/-- Generated key rows in a compact zero-link job. -/
def ModLeveledChoiceJob.zeroKeys (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool) : List (List Bool × List Bool) :=
  (BitString.listRows j.primitive.depth j.primitive.keyCoins
    (j.seed.take (j.primitive.depth * j.primitive.keyCoins))).map (evalK j.primitive.n)

/-- The native zero-link traversal returns the parameter and structured public artifact. -/
def ModLeveledChoiceJob.zeroArtifact (j : ModLeveledChoiceJob)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) :
    ℕ × List (List Bool) × List (List (List Bool)) :=
  let m := j.primitive
  let keys := j.zeroKeys evalK
  (m.n, j.pk :: keys.map Prod.fst, Scheme.encryptKeyLinksCoins evalE m.n m.encCoins m.capacity
    true ((j.pk, (keys.headD ([], [])).2) :: keys)
    ((j.seed.drop (m.depth * m.keyCoins)).take (m.depth * m.capacity * m.encCoins)))

/-- Inputs to the external choice callback after running the compact job. -/
def ModLeveledGameParameters.zeroChoiceArg (p : ModLeveledGameParameters)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (pk tape : List Bool) : (ℕ × List Bool) × List Bool :=
  let a := (p.zeroChoiceJob pk tape).zeroArtifact evalK evalE
  ((a.1, encPublicKey a.2), tape.drop p.primitive.zeroLinkPrefix)

/-- The cut through the primitive prefix preserves the original replay on all raw tapes. -/
theorem ModLeveledGameParameters.zeroLinkChooseCoins_eq (p : ModLeveledGameParameters)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (pk tape : List Bool) :
    zeroLinkChooseCoins evalK evalE evalCh p.primitive.n p.primitive.depth p.primitive.capacity
      p.primitive.keyCoins p.primitive.encCoins pk tape =
      evalCh (p.zeroChoiceArg evalK evalE pk tape).1 (p.zeroChoiceArg evalK evalE pk tape).2 := by
  simp [zeroLinkChooseCoins, zeroChoiceArg, zeroChoiceJob, ModLeveledChoiceJob.zeroArtifact,
    ModLeveledChoiceJob.zeroKeys, ModLeveledPrimitiveParameters.zeroLinkPrefix, List.drop_take,
    List.drop_drop, List.take_take]

/-- Preparing the compact job uses a fixed polynomial in the primitive metadata and a linear
pass over the entire framed external input. Both native clocks are charged on their actual
arguments, separately for time and workspace. -/
theorem ModLeveledGameParameters.exists_zeroChoice_comp :
    ∃ d : ℕ, ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
      (TA SA : ModLeveledChoiceJob → ℕ) (TC SC : (ℕ × List Bool) × List Bool → ℕ),
      ComputableInO (fun j => j.zeroArtifact evalK evalE) encModLeveledChoiceJob
        (encProd encUnary encPublicKey) TA SA →
      ComputableInO (fun x => evalCh x.1 x.2) (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBool) TC SC →
      let cost := fun x : ModLeveledGameParameters × List Bool × List Bool =>
        (encModLeveledChoiceReplay x).length +
          ((encModLeveledPrimitiveParameters x.1.primitive).length + 1) ^ d
      let job := fun x : ModLeveledGameParameters × List Bool × List Bool =>
        x.1.zeroChoiceJob x.2.1 x.2.2
      let arg := fun x : ModLeveledGameParameters × List Bool × List Bool =>
        x.1.zeroChoiceArg evalK evalE x.2.1 x.2.2
      ComputableInO (fun x => zeroLinkChooseCoins evalK evalE evalCh x.1.primitive.n
        x.1.primitive.depth x.1.primitive.capacity x.1.primitive.keyCoins x.1.primitive.encCoins
        x.2.1 x.2.2) encModLeveledChoiceReplay (Encryption.encChoiceOut encBool)
        (fun x => cost x + TA (job x) + TC (arg x)) (fun x => cost x + SA (job x) + SC (arg x)) := by
  have hcut : ComputableInPolyTime ModLeveledPrimitiveParameters.zeroLinkPrefix
      encModLeveledPrimitiveParameters encUnary := by
    unfold ModLeveledPrimitiveParameters.zeroLinkPrefix
    fun_prop
  obtain ⟨d, e, hcut⟩ := hcut.exists_degree
  refine ⟨d, fun evalK evalE evalCh TA SA TC SC ha hc => ?_⟩
  have hm := ComputableInO.fst encModLeveledGameParameters (encProd encBits encBits)
  have hp := encModLeveledGameParameters_primitive_inO.comp_linear hm
  have hs := ComputableInO.snd encModLeveledGameParameters (encProd encBits encBits)
  have ht := hs.snd'
  have harg := ht.prod (hcut.inO.comp hp)
  have htake := (ComputableInO.of_linear ComputableInDegree.bitsTake).comp_linear harg
  have hdrop := (ComputableInO.of_linear ComputableInDegree.bitsDrop).comp_linear harg
  have hj := encModLeveledChoiceJob_mk_inO hp hs.fst' htake
  have hencoded := ha.of_enc_eq (encC := encProd encUnary encBits)
    (g := fun j => ((j.zeroArtifact evalK evalE).1, encPublicKey (j.zeroArtifact evalK evalE).2))
    (fun _ => rfl)
  have h := hc.comp ((hencoded.comp hj).prod hdrop)
  simp_rw [ModLeveledGameParameters.zeroLinkChooseCoins_eq]
  exact h.mono 16 (fun x => by dsimp only [Function.comp_apply, zeroChoiceJob,
    zeroChoiceArg, encModLeveledChoiceReplay]; omega) (fun x => by
    dsimp only [Function.comp_apply, zeroChoiceJob, zeroChoiceArg, encModLeveledChoiceReplay]; omega)

end Cslib.Crypto.Homomorphic.Leveled
