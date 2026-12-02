/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ChoiceTime
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ZeroChoiceTime

/-!
# Supported resource bounds for the original modular choice

The link branch reads complete key seeds on the actual padded choice tape. The selector and
key serializer are bounded in terms of primitive sizes before fixing the adversary.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

/-- Security parameter, primitive widths, selector and output lengths. -/
@[expose] def ModLeveledPrimitiveParameters.resourceSize (m : ModLeveledPrimitiveParameters)
    (K L : ℕ) : ℕ :=
  m.n + m.depth + m.capacity + m.indexCoins + m.keyCoins + m.encCoins + K + L + 1

/-- Bound the entire native primitive metadata without any adversary tape or saved state. -/
theorem ModLeveledPrimitiveParameters.length_le_resourceSize (m : ModLeveledPrimitiveParameters)
    (K L : ℕ) : (encModLeveledPrimitiveParameters m).length ≤ 8 * m.resourceSize K L := by
  simp only [resourceSize, encModLeveledPrimitiveParameters_apply,
    encModLeveledPrimitiveParametersFields, length_encPair, encUnary_apply, List.length_replicate]
  omega

namespace ModLeveledGameParameters

/-- Three raw bit blocks and primitive metadata have size bounded by the primitive parameters. -/
theorem length_selectorInput_le (x : ChoiceInput) (K L : ℕ) :
    (encModLeveledSelectorInput (selectorInput x)).length ≤
      32 * x.1.primitive.resourceSize K L := by
  have h := x.1.primitive.length_le_resourceSize K L
  simp only [selectorInput, encModLeveledSelectorInput, length_encProd, encBits_apply,
    List.length_take, List.length_drop]
  dsimp only [ModLeveledPrimitiveParameters.resourceSize] at *
  omega

/-- The linear raw-game overhead includes the paid unary allocations as well as the tape. -/
theorem length_replay_le (m : ModLeveledPrimitiveParameters) (qCh qGu K L : ℕ)
    (tape : List Bool) (htape : tape.length = modLeveledGameCoinBudget m.indexCoins m.depth
      m.capacity m.keyCoins m.encCoins qCh qGu) :
    (encModLeveledReplay (prepare m qCh qGu, tape)).length ≤
      64 * (m.resourceSize K L + tape.length) := by
  have hm := m.length_le_resourceSize K L
  simp only [encModLeveledReplay, length_encProd, encModLeveledGameParameters_apply,
    encModLeveledGameParametersFields, prepare, encUnary_apply, encBits_apply,
    List.length_replicate]
  unfold modLeveledGameCoinBudget leveledGuessCoinBudget modLeveledChooseCoinBudget at htape
  unfold modLeveledChooseCoinBudget
  dsimp only [ModLeveledPrimitiveParameters.resourceSize] at hm ⊢
  omega

/-- A supported positive-depth link receives a full seed for every native key callback.
The size presented to the polynomial overhead depends only on the displayed primitive sizes. -/
theorem linkJob_bounds_of_allocated
    (x : ChoiceInput) (K L : ℕ) (evalK : ℕ → List Bool → List Bool × List Bool)
    (H : ℕ × List Bool → ℕ) (R : ℕ)
    (hD : 0 < x.1.primitive.depth) (hpk : (ChoiceInput.targetKey x).length ≤ K)
    (hlen : 3 * x.1.primitive.indexCoins + x.1.primitive.depth * x.1.primitive.keyCoins ≤
      (ChoiceInput.tape x).length)
    (hkey : ∀ seed : List Bool, seed.length = x.1.primitive.keyCoins →
      (evalK x.1.primitive.n seed).1.length ≤ K ∧
      (evalK x.1.primitive.n seed).2.length ≤ x.1.primitive.capacity ∧
      H (x.1.primitive.n, seed) ≤ R) :
    let j := linkJob x
    let s := x.1.primitive.resourceSize K L
    j.linkSeeds.length = x.1.primitive.depth ∧
      listMax (fun w => H (x.1.primitive.n, w)) j.linkSeeds ≤ R ∧
      (encModLeveledChoiceJob j).length +
        listMax (fun w => (encProd encBits encBits (evalK x.1.primitive.n w)).length)
          j.linkSeeds ≤ 32 * (s+1)^2 := by
  let m := x.1.primitive
  let j := linkJob x
  let s := m.resourceSize K L
  have hseed : j.seed.length = 2*m.indexCoins + m.depth*m.keyCoins := by
    dsimp only [j, linkJob, m, ChoiceInput.tape, Function.comp_apply]
    simp only [List.length_take, List.length_drop]
    change 3 * x.1.primitive.indexCoins + x.1.primitive.depth * x.1.primitive.keyCoins ≤
      x.2.2.length at hlen
    omega
  have hw (w) (hw : w ∈ j.linkSeeds) : w.length = m.keyCoins :=
    ModLeveledChoiceJob.length_of_mem_linkSeeds hD hseed.ge hw
  have hf (w) (hw' : w ∈ j.linkSeeds) := hkey w (hw w hw')
  refine ⟨j.length_linkSeeds hD, listMax_le (fun w h => (hf w h).2.2), ?_⟩
  have hK : listMax (fun w => (encProd encBits encBits (evalK m.n w)).length) j.linkSeeds ≤
      2*K+1+m.capacity := by
    apply listMax_le
    intro w h
    obtain ⟨h₁,h₂,_⟩ := hf w h
    simp only [length_encProd, encBits_apply, m]
    omega
  have hm := m.length_le_resourceSize K L
  have hmul : m.depth*m.keyCoins ≤ (s+1)*(s+1) := by
    apply Nat.mul_le_mul <;> dsimp only [s, ModLeveledPrimitiveParameters.resourceSize] <;> omega
  change (encModLeveledChoiceJob j).length + _ ≤ 32*(s+1)^2
  simp only [encModLeveledChoiceJob_apply, encModLeveledChoiceJobFields, length_encPair,
    encBits_apply]
  change 2*(encModLeveledPrimitiveParameters m).length + 1 + (2*x.2.1.length + 1 + j.seed.length)
    + _ ≤ _
  rw [hseed, pow_two]
  have hs : s+1 ≤ (s+1)*(s+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [length_encProd, encBits_apply] at hK
  dsimp only [j, m, s, ModLeveledPrimitiveParameters.resourceSize, ChoiceInput.targetKey,
    ChoiceInput.tape, Function.comp_apply] at *
  omega

/-- Branchwise native costs of the original choice. With `time = false` each key or encryption
routine contributes its peak workspace, independently of the number of rows. -/
@[expose] noncomputable def choiceCost (P Q R : ℕ → ℕ) (time : Bool)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (K : ℕ × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (A : (ℕ × List Bool) × List Bool → ℕ) (x : ChoiceInput) : ℕ :=
  let lk := fun j : ModLeveledChoiceJob =>
    let w := listMax (fun t => (encProd encBits encBits (evalK j.primitive.n t)).length) j.linkSeeds
    Q ((encModLeveledChoiceJob j).length + w) +
      (if time then j.linkSeeds.length + 1 else 1) * listMax (fun t => K (j.primitive.n, t))
        j.linkSeeds
  let z := fun a : ChoiceInput =>
    let (_, pk, tape) := a
    let j := a.1.zeroChoiceJob pk tape
    let keys := j.zeroKeys evalK
    let overhead := (encModLeveledChoiceReplay a).length + R (j.zeroSize evalK evalE)
    let arg := a.1.zeroChoiceArg evalK evalE pk tape
    overhead + (if time then (j.primitive.depth + 1) * j.zeroKeyMax K +
      (j.primitive.depth + 1) * (j.zeroWidth keys + 1) * j.zeroLinkMax keys E + A arg
      else max (j.zeroKeyMax K) (max (j.zeroLinkMax keys E) (A arg)))
  (encModLeveledChoiceReplay x).length + P (encModLeveledSelectorInput (selectorInput x)).length +
    choiceBranchCost lk z x

/-- Raw modular choice has a native realization using only the original three callback clocks.
The polynomial overheads for selector, link branch and zero branch are fixed beforehand. -/
theorem exists_choiceCost :
    ∃ P Q R : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧ PolynomiallyBounded Q ∧ Monotone Q ∧
      PolynomiallyBounded R ∧ Monotone R ∧
    ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ),
    ComputableInO (fun a => evalK a.1 a.2) (encProd encUnary encBits) (encProd encBits encBits)
      TK SK →
    ComputableInO (fun a => evalE a.1 a.2) encBitEncryptionSeed encBits TE SE →
    ComputableInO (fun a => evalCh a.1 a.2) (encProd (encProd encUnary encBits) encBits)
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInO (fun x : ChoiceInput => x.1.choose evalK evalE evalCh x.2.1 x.2.2)
      encModLeveledChoiceReplay (Encryption.encChoiceOut encBool)
      (choiceCost P Q R true evalK evalE TK TE TC)
      (choiceCost P Q R false evalK evalE SK SE SC) := by
  obtain ⟨P, hP, hmP, hbranch⟩ := exists_choose_dispatch_bound
  obtain ⟨Q, hQ, hmQ, hlink⟩ := ModLeveledChoiceJob.exists_link_time_bound
  obtain ⟨R, hR, hmR, hzero⟩ := exists_zeroLinkChoose_time_bound
  refine ⟨P, Q, R, hP, hmP, hQ, hmQ, hR, hmR, ?_⟩
  intro evalK evalE evalCh TK SK TE SE TC SC hk he hc
  have h := hbranch evalK evalE evalCh _ _ _ _ (hlink evalK TK SK hk)
    (hzero evalK evalE evalCh TK SK TE SE TC SC hk he hc)
  apply h.mono_le <;> intro x <;>
    simp only [choiceCost, choiceBranchCost, Bool.false_eq_true, ite_true, ite_false,
      one_mul, Nat.add_assoc] <;>
    split_ifs <;> simp_all

/-- The original tagged choice dispatches to a link only with positive depth and capacity. -/
theorem positive_of_selectorTag {x : ChoiceInput}
    (hx : (selectorTag (selectorInput x)).1 = false) :
    0 < x.1.primitive.depth ∧ 0 < x.1.primitive.capacity := by
  by_contra h
  simp [selectorTag, selectorInput, h] at hx

end ModLeveledGameParameters

end Cslib.Crypto.Homomorphic.Leveled
