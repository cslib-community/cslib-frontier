/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Parameters carried by modular game replay

The preparer supplies the primitive parameters, adversary tape allocations and the offset of
the challenge. The primitive traversals can then receive just their own parameters and seeds.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

/-- The parameters used by key generation, encrypted links and modular selectors. -/
structure ModLeveledPrimitiveParameters where
  /-- Security parameter supplied to the component algorithms. -/
  n : ℕ
  /-- Width of each of the three original modular selectors. -/
  indexCoins : ℕ
  /-- Number of links in the chain. -/
  depth : ℕ
  /-- Capacity reserved for each secret key. -/
  capacity : ℕ
  /-- Bits allocated to one key generation. -/
  keyCoins : ℕ
  /-- Bits allocated to one bit encryption. -/
  encCoins : ℕ

/-- Six unary fields in declaration order, each framed except the final encryption width. -/
enc_structure encModLeveledPrimitiveParameters : ModLeveledPrimitiveParameters where
  n : encUnary, indexCoins : encUnary, depth : encUnary, capacity : encUnary,
  keyCoins : encUnary, encCoins : encUnary

/-- A choice subcomputation after removing the adversary suffix. -/
structure ModLeveledChoiceJob where
  /-- Parameters read by the modular selector and the primitive algorithms. -/
  primitive : ModLeveledPrimitiveParameters
  /-- The base game's target public key. -/
  pk : List Bool
  /-- Primitive seed slice for this branch. -/
  seed : List Bool

/-- Framed primitive parameters and public key, followed by the raw seed slice. -/
enc_structure encModLeveledChoiceJob : ModLeveledChoiceJob where
  primitive : encModLeveledPrimitiveParameters, pk : encBits, seed : encBits

/-- Runtime metadata retained by the sampler. The preparer also computes the padded
choice length so the replay can cut the challenge and guessing suffix in a linear pass. -/
structure ModLeveledGameParameters where
  /-- Parameters passed to the primitive traversals. -/
  primitive : ModLeveledPrimitiveParameters
  /-- Bits allocated to the adversary's choice. -/
  chooseCoins : ℕ
  /-- Bits allocated to the adversary's guess. -/
  guessCoins : ℕ
  /-- Total padded choice block following the target key. -/
  choiceBudget : ℕ

/-- Framed primitive parameters and unary choice and guess widths, followed by the unary
padded choice length. -/
enc_structure encModLeveledGameParameters : ModLeveledGameParameters where
  primitive : encModLeveledPrimitiveParameters, chooseCoins : encUnary, guessCoins : encUnary,
  choiceBudget : encUnary

/-- Populate the game metadata from the component allocations. -/
@[expose] def ModLeveledGameParameters.prepare (p : ModLeveledPrimitiveParameters)
    (chooseCoins guessCoins : ℕ) : ModLeveledGameParameters :=
  ⟨p, chooseCoins, guessCoins,
    modLeveledChooseCoinBudget p.indexCoins p.depth p.capacity p.keyCoins p.encCoins chooseCoins⟩

end Cslib.Crypto.Homomorphic.Leveled
