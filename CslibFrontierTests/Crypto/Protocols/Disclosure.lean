/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (executable and boundary checks)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Disclosure.Choice
meta import CslibFrontier.Crypto.Protocols.Disclosure.Choice

/-!
# A choice of masks after seeing a bit of side information

A uniform pair of bits supplies both masks. The client sees a bit, publicly
chooses a mask and privately chooses a message bit. Disclosing parity preserves
perfect privacy. Revealing the first mask instead preserves both marginal source
laws but changes the optimal multiplicative factor from one to two.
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

end CslibFrontierTests.Crypto.Disclosure
