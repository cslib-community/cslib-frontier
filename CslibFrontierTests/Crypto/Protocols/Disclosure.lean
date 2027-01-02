/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (executable and boundary checks)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Disclosure.Choice
public import CslibFrontier.Crypto.Protocols.Disclosure.UC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd
meta import CslibFrontier.Crypto.Protocols.Disclosure.Choice

/-!
# A choice of masks after seeing a bit of side information

A uniform pair of bits supplies both masks. The client sees a bit, publicly
chooses a mask and privately chooses a message bit. Disclosing parity preserves
perfect privacy. Revealing the first mask instead preserves both marginal source
laws but changes the optimal multiplicative factor from one to two.

We translate the count into a UC realization criterion for all wirings.
The last example checks the manual's UC family composition rule against
the existing proof of receiver-output AND from bit oblivious transfer.
-/

public section

namespace CslibFrontierTests.Crypto.Disclosure

open Cslib.Crypto Cslib.Crypto.Disclosure Cslib.Probability
open scoped NNReal

/-- Return a single bit of the source as public side information. -/
abbrev showBit := round (fun _ : Unit => ()) (fun _ (r : Bool) => r)

/-- Hide the client's message bit with the supplied mask. -/
abbrev mask := round (fun _ : Bool => ()) (fun x (r : Bool) => x ^^ r)

/-- After seeing the side information the client chooses either of two masks. -/
abbrev chooseBit := offer fun i : Bool =>
  mask.supply (fun r : Bool × Bool => if i then r.1 else r.2)

/-- The caller sees the parity of the mask pair. -/
@[expose] def parity (r : Bool × Bool) := (r.1 ^^ r.2, r)

/-- The caller sees the first mask instead. -/
@[expose] def project (r : Bool × Bool) := (r.1, r)

-- Four seeds. This also checks that compiled code erases the noncomputable
-- simulation fields when the sequence contains choices and resource maps.
/-- info: (4, 8) -/
#guard_msgs in
#eval ((showBit.seq chooseBit).factorCount parity, (showBit.seq chooseBit).factorCount project)

-- Both associations of a longer interaction must compile too.
/-- info: (8, 8) -/
#guard_msgs in
#eval (((showBit.seq showBit).seq chooseBit).factorCount
         (fun r : Bool × Bool => ((r.1 ^^ r.2, r.1), r)),
       (showBit.seq (showBit.seq chooseBit)).factorCount
         (fun r : Bool × Bool => (r.1 ^^ r.2, r.1, r)))

example : (showBit.seq chooseBit).Private ((PMF.uniformOfFintype _).map parity) 0 := by
  rw [private_iff_count]
  decide +kernel

-- Allowing the public branch to depend on the reply buys no power at error zero.
example : ∀ i : Bool, (showBit.seq
    (mask.supply (fun r : Bool × Bool => if i then r.1 else r.2))).Private
      ((PMF.uniformOfFintype _).map parity) 0 := by
  rw [← private_seq_offer_iff, private_iff_count]
  decide +kernel

example : ¬ (showBit.seq chooseBit).Private ((PMF.uniformOfFintype _).map project) 0 := by
  rw [private_iff_count]
  decide +kernel

-- One unit of mass on each of four replies certifies total variation at most 2/4.
example : (showBit.seq chooseBit).Private ((PMF.uniformOfFintype _).map project)
    (2 / (Fintype.card (Bool × Bool) : ℝ≥0)) :=
  private_of_counts project (fun _ _ => 1) 2 (by decide +kernel) (by decide +kernel)

-- Each branch has a one-bit reply. No challenge can recover both bits.
example (p : PMF (Bool × Bool)) : ¬ Nonempty (chooseBit.Probe p) := by
  rintro ⟨q⟩
  let a := q.draw.support_nonempty.choose
  have hi : Function.Injective (chooseBit.view (q.ask a)) :=
    Function.LeftInverse.injective (q.recover a)
  have hc := Fintype.card_le_of_injective _ hi
  simp at hc

/-- Return both masked copies of the same private message. -/
abbrev both := round (fun _ : Bool => ())
  (fun x (r : Bool × Bool) => (x ^^ r.1, x ^^ r.2))

-- Equal joint laws imply equal laws under either public projection.
private theorem oneRefinesBoth : chooseBit.Refines both := by
  intro μ ν h
  rw [compatible_iff] at h ⊢
  rintro ⟨i, x⟩ ⟨j, y⟩ v e
  have he : i = j := congrArg Prod.fst e
  subst j
  have eq : μ.map (both.view x) = ν.map (both.view y) := PMF.ext fun w => h x y w rfl
  let pick (r : Bool × Bool) := if i then r.1 else r.2
  have m := congrArg (PMF.map pick) eq
  rw [PMF.map_comp, PMF.map_comp] at m
  cases i <;> exact congrArg (fun p : PMF Bool => p v) m

example {X R V H : Type} (P : Disclosure X R V H) (π : PMF (R × Bool × Bool)) :
    (P.seq both).Private π 0 → (P.seq chooseBit).Private π 0 :=
  oneRefinesBoth.private_after

-- The first mask b equals the parity of the next two masks z and z XOR b.
-- Returning both reveals b. Either one on its own is independent of b.
example : ¬ both.Refines chooseBit := by
  let wire (r : Bool × Bool) := (r.1, r.2, r.2 ^^ r.1)
  let π := (PMF.uniformOfFintype _).map wire
  have yes : (mask.seq chooseBit).Private π 0 := by
    rw [private_iff_count]
    decide +kernel
  have no : ¬ (mask.seq both).Private π 0 := by
    rw [private_iff_count]
    decide +kernel
  exact fun h => no (h.private_after yes)

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.ReceiverAnd

-- Decide the existence of a legal ideal reply law for repeated adaptive
-- requests. One request takes a whole plan and returns both replies.
example (wire : Bool × Bool → Bool × Bool × Bool) :
    let P := showBit.seq chooseBit
    let draw := wire <$> ProbComp.uniform (Bool × Bool)
    (∃ (s : P.Strategy) (g : Unit × (Bool → Bool × Bool) → ProbComp (Bool × Bool)),
      (∀ x, (g x).eval = P.ideal s x) ∧
        Realizes (fresh (fun x => P.view x <$> draw)).toProtocol (fresh g)) ↔
      P.factorCount wire ≤ 4 := by
  dsimp only
  rw [← private_iff_realizes, ProbComp.eval_map, ProbComp.eval_uniform, private_iff_count]
  rfl

-- Keep the same simulator across a family of OT implementations even after
-- plugging them into the existing receiver-output AND protocol.
example {W NQ NR : Type} [Nonempty W]
    {π : W → Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    (hπ : UniformEmulates π (fun _ => (fot Bool).toProtocol)) :
    UniformEmulates (fun i => compose inOT (π i)) (fun _ => functionality.toProtocol) :=
  (hπ.compose (fun _ => inOT) (fun _ => inOT_polyBounded)).trans
    ((uniformEmulates_const _ _).mpr realizes_receiverAnd)

end CslibFrontierTests.Crypto.Disclosure
