/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ListOption
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Streaming a fold over a word that is read, not stored

A left fold over the bits of a word `word a` keeps only its state when the word is a logspace
function of the input: the machine stores a binary position and the state, and recomputes the bit
at that position in every round. The word may be much longer than the budget, for example a field
of the input or the binary digits of a number in it.

The step of the fold is a function of the state, the bit and the input, in the context form of
`Turing.MultiTapeTM.ComputableInSpace.loopWith`: it is charged for the state, and may compute
anything from the read-only input within the budget.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.foldlBitsWith`: a left fold over the bits of a logspace
  view of the input, within a budget that covers the states of the fold and the logarithm of the
  length of the input.
* `Turing.MultiTapeTM.ComputableInSpace.natModWith`: the residue of a logspace-computable number
  modulo a positive modulus, within a budget for the modulus: the number itself is never stored.
* `Turing.MultiTapeTM.foldl_modBitStep_bits`: the fold behind it ends with the residue.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace

/-- One round of the streamed fold: stop past the end of the word, otherwise advance the position
and the state. -/
private def bitFoldStep {α σ : Type} (bit : (ℕ × σ) × α → Option Bool)
    (next : (ℕ × σ) × α → σ) (q : (ℕ × σ) × α) : Option (ℕ × σ) :=
  if (bit q).isSome then some (q.1.1 + 1, next q) else none

/-- A position within a word of polynomial length has logarithmic binary length. -/
private theorem length_encNat_le_of_le_poly {j m n C d : ℕ} (hj : j ≤ m)
    (h : m ≤ C * (n + 1) ^ d) :
    (encNat j).length ≤ Nat.size C + d * (Nat.log2 n + 1) + 1 := by
  apply length_encNat_le_of_lt_two_pow
  have hn : (n + 1) ^ d ≤ 2 ^ (d * (Nat.log2 n + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self d
  calc j ≤ C * (n + 1) ^ d := hj.trans h
    _ ≤ 2 ^ Nat.size C * 2 ^ (d * (Nat.log2 n + 1)) :=
        Nat.mul_le_mul (Nat.lt_size_self C).le hn
    _ = 2 ^ (Nat.size C + d * (Nat.log2 n + 1)) := (pow_add ..).symm
    _ < 2 ^ (Nat.size C + d * (Nat.log2 n + 1) + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)

/-- **A left fold over the bits of a logspace view of the input.** Let `word` be computable in
logarithmic space, and let the step take the state, the next bit and the input within the length of
the state plus a budget `S` that covers the logarithm of the length of the input. If the states of
the fold over every prefix of the word fit the budget, then the fold is computable within `S`:
the word is never stored. -/
theorem ComputableInSpace.foldlBitsWith {α σ : Type} {encA : α ↪ List Bool}
    {encS : σ ↪ List Bool} {word : α → List Bool} {init : α → σ} {step : (σ × Bool) × α → σ}
    {S : α → ℕ} (hword : ComputableInLogSpace word encA encBits)
    (hinit : ComputableInSpace init encA encS S)
    (hstep : ComputableInSpace step (encProd (encProd encS encBool) encA) encS
      fun q => (encS q.1.1).length + S q.2)
    (hlog : (fun a => Nat.log2 (encA a).length) ≼ S)
    (hsize : ∃ c, ∀ a, ∀ j ≤ (word a).length,
      (encS (((word a).take j).foldl (fun s b => step ((s, b), a)) (init a))).length ≤
        c * (S a + 1)) :
    ComputableInSpace (fun a => (word a).foldl (fun s b => step ((s, b), a)) (init a)) encA encS
      S := by
  let encR := encProd encNat encS
  let T (q : (ℕ × σ) × α) := (encR q.1).length + (S q.2 + Nat.log2 (encA q.2).length)
  let bit (q : (ℕ × σ) × α) : Option Bool := (word q.2)[q.1.1]?
  let next (q : (ℕ × σ) × α) : σ := step ((q.1.2, (bit q).getD false), q.2)
  have hcov : CoversContext encR encA T := .of_le fun q => by dsimp only [T]; omega
  have hidx : ComputableInSpace (fun q : (ℕ × σ) × α => q.1.1) (encProd encR encA) encNat T :=
    (budget_registers hcov).fst'
  have hbitL : ComputableInLogSpace bit (encProd encR encA) (encSilentOption encBool) :=
    computableInLogSpace_bitsGetElem?.comp' (.pair (hword.comp' (.snd encR encA))
      ((ComputableInLogSpace.fst encNat encS).comp' (.fst encR encA)))
  have hbit : ComputableInSpace bit (encProd encR encA) (encSilentOption encBool) T :=
    (hbitL.inSpace_context ⟨2, fun _ => (length_encOption_encBool_le _).trans (by omega)⟩).mono_le
      fun q => by dsimp only [T]; omega
  have hnext : ComputableInSpace next (encProd encR encA) encS T :=
    (hstep.comp_logSpace_context (encR := encR) (encA := encA)
      (f := fun q : (ℕ × σ) × α => ((q.1.2, (bit q).getD false), q.2))
      (S := fun a => S a + Nat.log2 (encA a).length)
      (.pair (.pair ((ComputableInLogSpace.snd encNat encS).comp' (.fst encR encA))
        ((ComputableInLogSpace.optionGetD false).comp' hbitL)) (.snd encR encA))
      (.of_le fun q => by enc_len [encR])
      fun _ => by omega)
  have hbody : ComputableInSpace (bitFoldStep bit next) (encProd encR encA)
      (encSilentOption encR) T :=
    budget_ite (budget_optionIsSome hbit)
      (budget_optionSome (budget_prod (budget_natSucc hidx) hnext)) (budget_const none)
  obtain ⟨c, hc⟩ := hsize
  obtain ⟨cl, hcl⟩ := hlog
  obtain ⟨C, d, hlen⟩ := hword.polyBounded_length.exists_le
  let fold (a : α) (j : ℕ) : σ :=
    ((word a).take j).foldl (fun s b => step ((s, b), a)) (init a)
  have hloop := loopWith (step := bitFoldStep bit next)
    (B := fun a => 2 * (Nat.size C + d * (Nat.log2 (encA a).length + 1) + 1) + 1 +
      c * (S a + 1) + (S a + Nat.log2 (encA a).length))
    (fun a j => (j, fold a j)) (fun a => (word a).length)
    (budget_prod (budget_const 0) hinit) hbody (fun _ => rfl)
    (fun a j hj => by
      simp only [bitFoldStep, bit, next, fold, List.getElem?_eq_getElem hj, Option.isSome_some,
        ↓reduceIte, Option.getD_some, List.take_succ_eq_append_getElem hj, List.foldl_append,
        List.foldl_cons, List.foldl_nil])
    (fun a => by simp [bitFoldStep, bit])
    (fun a j hj => by
      have h₁ := length_encNat_le_of_le_poly hj (hlen a)
      have h₂ := hc a j hj
      dsimp only [T, encR, fold] at h₂ ⊢
      rw [length_encProd]
      dsimp only at h₁ ⊢
      omega)
  refine (hloop.snd'.of_enc_eq fun a => by simp [fold]).weaken
    ⟨(2 * d + 2) * cl + c + 2 * Nat.size C + 2 * d + 7, fun a => ?_⟩
  have h := hcl a
  dsimp only at h ⊢
  nlinarith [Nat.zero_le (S a), Nat.zero_le (d * cl * S a), Nat.zero_le (cl * S a)]

/-- One bit of a number read from its least significant end, towards its residue modulo `p`: the
state holds the residue of the current power of two and the residue of the bits read so far. -/
@[expose]
def modBitStep (p : ℕ) (s : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (2 * s.1 % p, (s.2 + if b then s.1 else 0) % p)

/-- Both residues of the streamed reduction stay below a positive modulus. -/
theorem foldl_modBitStep_lt {p : ℕ} (hp : 0 < p) (l : List Bool) {s : ℕ × ℕ} (h₁ : s.1 < p)
    (h₂ : s.2 < p) :
    (l.foldl (modBitStep p) s).1 < p ∧ (l.foldl (modBitStep p) s).2 < p := by
  induction l generalizing s with
  | nil => exact ⟨h₁, h₂⟩
  | cons b l ih => exact ih (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)

/-- Reading the binary digits of `x` from a state `(u, v)` adds `u * x` to the second residue. -/
theorem foldl_modBitStep_bits_modEq (p x : ℕ) (s : ℕ × ℕ) :
    (x.bits.foldl (modBitStep p) s).2 ≡ s.2 + s.1 * x [MOD p] := by
  have h₁ : s.2 % p ≡ s.2 [MOD p] := Nat.mod_modEq _ _
  have h₂ : 2 * s.1 % p ≡ 2 * s.1 [MOD p] := Nat.mod_modEq _ _
  rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Nat.ModEq]
    · rw [Nat.bit0_bits m hm.ne', List.foldl_cons]
      refine (foldl_modBitStep_bits_modEq p m _).trans ?_
      simp only [modBitStep, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact (h₁.add (h₂.mul_right m)).trans (by rw [show 2 * s.1 * m = s.1 * (2 * m) by ring])
  · rw [Nat.bit1_bits m, List.foldl_cons]
    refine (foldl_modBitStep_bits_modEq p m _).trans ?_
    simp only [modBitStep, ↓reduceIte]
    exact ((Nat.mod_modEq _ _).add (h₂.mul_right m)).trans
      (by rw [show s.2 + s.1 + 2 * s.1 * m = s.2 + s.1 * (2 * m + 1) by ring])
termination_by x

/-- The streamed reduction of the binary digits of `x` ends with the residue of `x`. -/
theorem foldl_modBitStep_bits {p : ℕ} (hp : 0 < p) (x : ℕ) :
    (x.bits.foldl (modBitStep p) (1 % p, 0)).2 = x % p := by
  have h := foldl_modBitStep_bits_modEq p x (1 % p, 0)
  have hlt := (foldl_modBitStep_lt hp x.bits (s := (1 % p, 0)) (Nat.mod_lt _ hp) hp).2
  rw [← Nat.mod_eq_of_lt hlt]
  exact h.trans (by simpa using (Nat.mod_modEq 1 p).mul_right x)

/-- **The residue of a number that is read, not stored.** If `x` is computable in logarithmic
space and a positive modulus `p` within a budget `S` that covers the logarithm of the length of the
input, then `x % p` is computable within `S`: the machine reads the binary digits of `x` one at a
time and keeps two residues. -/
theorem ComputableInSpace.natModWith {α : Type} {encA : α ↪ List Bool} {x p : α → ℕ} {S : α → ℕ}
    (hx : ComputableInLogSpace x encA encNat) (hp : ComputableInSpace p encA encNat S)
    (hlog : (fun a => Nat.log2 (encA a).length) ≼ S) (hpos : ∀ a, 0 < p a) :
    ComputableInSpace (fun a => x a % p a) encA encNat S := by
  let encS := encProd encNat encNat
  let T (q : ((ℕ × ℕ) × Bool) × α) := (encS q.1.1).length + S q.2
  obtain ⟨cl, hcl⟩ := hlog
  obtain ⟨c, hc⟩ := hp.length_le
  have hcov : CoversContext (encProd encS encBool) encA T := ⟨cl + 3, fun q => by
    have h := hcl q.2
    have hb : (encBool q.1.2).length ≤ 1 := by cases q.1.2 <;> simp
    dsimp only [T] at h ⊢
    rw [length_encProd]
    nlinarith [Nat.zero_le (cl * (encS q.1.1).length)]⟩
  have hreg : ComputableInSpace (fun q : ((ℕ × ℕ) × Bool) × α => q.1)
      (encProd (encProd encS encBool) encA) (encProd encS encBool) T := budget_registers hcov
  have hpq : ComputableInSpace (fun q : ((ℕ × ℕ) × Bool) × α => p q.2)
      (encProd (encProd encS encBool) encA) encNat T :=
    budget_ofInput hp hcov (.of_le fun q => Nat.le_add_left _ _)
  have hstep : ComputableInSpace (fun q : ((ℕ × ℕ) × Bool) × α => modBitStep (p q.2) q.1.1 q.1.2)
      (encProd (encProd encS encBool) encA) encS T := by
    space [modBitStep]
  have hfold := foldlBitsWith (word := fun a => (x a).bits) (init := fun a => (1 % p a, 0))
    (step := fun q => modBitStep (p q.2) q.1.1 q.1.2) (hx.congr fun _ => rfl)
    (budget_prod (budget_natMod (budget_const 1) hp) (budget_const 0)) hstep ⟨cl, hcl⟩
    ⟨3 * c + 1, fun a j _ => by
      have hlt := foldl_modBitStep_lt (hpos a) ((x a).bits.take j) (s := (1 % p a, 0))
        (Nat.mod_lt _ (hpos a)) (hpos a)
      have h₁ := length_encNat_mono hlt.1.le
      have h₂ := length_encNat_mono hlt.2.le
      have h := hc a
      dsimp only [encS] at h ⊢
      rw [length_encProd]
      nlinarith⟩
  exact hfold.snd'.of_enc_eq fun a => congrArg encNat (foldl_modBitStep_bits (hpos a) (x a)).symm

end Turing.MultiTapeTM
