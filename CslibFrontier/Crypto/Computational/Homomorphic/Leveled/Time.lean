/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape
public import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Quantitative execution of the complete modular leveled game

The primitive traversals operate on their own bounded key and encryption slices. Large
adversary tapes and saved states are retained outside these traversals and charged linearly.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.computableInO_publicKeyGameCoins`: the actual adaptive
  choose/encrypt/guess replay retains its three callback clocks and linear tape overhead.
-/

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

-- This local calculation applies the existing parameterized map to the actual independent
-- key rows. Its preparation witness is fixed before the key evaluator and its resource clocks.
private theorem keyRows_time_bound
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {rows : α → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hrows : ComputableInPolyTime rows input (encList encBits)) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evaluate : ℕ → List Bool → List Bool × List Bool) (T S : ℕ × List Bool → ℕ),
      ComputableInO (fun p => evaluate p.1 p.2)
        (encProd encUnary encBits) (encProd encBits encBits) T S →
      ∀ R Q L : α → ℕ,
      (∀ a, ∀ row ∈ rows a, T (n a, row) ≤ R a) →
      (∀ a, ∀ row ∈ rows a, S (n a, row) ≤ Q a) →
      (∀ a, ∀ row ∈ rows a,
        (encProd encBits encBits (evaluate (n a) row)).length ≤ L a) →
      ComputableInO (fun a =>
        (rows a).map (evaluate (n a)))
        input (encList (encProd encBits encBits))
        (fun a => P (input a).length + ((rows a).length + 1) * (R a + (rows a).length * (L a + 1)))
        (fun a => P (input a).length + Q a + (rows a).length * (L a + 1)) := by
  have hp : ComputableInPolyTime (fun a => (n a, rows a)) input
      (encProd encUnary (encList encBits)) := hn.prod hrows
  obtain ⟨t, s, ht, hs, k, State, hfinite, machine, hmachine⟩ := hp
  let B := fun size => size + t size + s size + 1
  have hB : PolynomiallyBounded B := by dsimp only [B]; fun_prop
  have hprepare : ComputableInO (fun a => (n a, rows a)) input
      (encProd encUnary (encList encBits)) (fun a => B (input a).length)
      (fun a => B (input a).length) := by
    refine ComputableInO.of_bounds ⟨k, State, hfinite, machine, hmachine⟩ 1 ?_ ?_ ?_
    · intro a; dsimp only [B]; omega
    · intro a; dsimp only [B]; omega
    · intro a
      have h := (hmachine a).length_output_le
      change (encProd encUnary (encList encBits) (n a, rows a)).length ≤
        t (input a).length at h
      dsimp only [B]
      omega
  have hparSize (a : α) : (encUnary (n a)).length ≤ B (input a).length := by
    have := (hmachine a).length_output_le
    simp only [length_encProd] at this
    dsimp only [B]
    omega
  have hrowsSize (a : α) : (encList encBits (rows a)).length ≤ B (input a).length := by
    have := (hmachine a).length_output_le
    simp only [length_encProd] at this
    dsimp only [B]
    omega
  have hnum (a : α) : (rows a).length ≤ B (input a).length := by
    exact (length_le_length_encList encBits (rows a)).trans (hrowsSize a)
  refine ⟨fun size => 40 * (B size + 1) ^ 2, by fun_prop, ?_⟩
  intro evaluate T S hevaluate R Q L htime hspace hlength
  have hmap := ComputableInO.mapWith (par := n) (list := rows)
    hevaluate hprepare.fst' hprepare.snd'
  have htimeMax (a : α) : listMax (fun row => T (n a, row)) (rows a) ≤ R a :=
    listMax_le (htime a)
  have hspaceMax (a : α) : listMax (fun row => S (n a, row)) (rows a) ≤ Q a :=
    listMax_le (hspace a)
  have hout (a : α) :
      (encList (encProd encBits encBits) ((rows a).map (evaluate (n a)))).length ≤
        (rows a).length * (2 * L a + 1) + 1 := by
    have h := length_encList_le (encProd encBits encBits)
      ((rows a).map (evaluate (n a))) (b := L a) (by
        intro value hvalue
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hvalue
        exact hlength a row hrow)
    rw [List.length_map] at h
    exact h.trans (Nat.le_succ _)
  apply hmap.mono 2
  · intro a
    have hM : (input a).length ≤ B (input a).length := by dsimp only [B]; omega
    have := hparSize a
    have := hrowsSize a
    have := hnum a
    have := htimeMax a
    have := hout a
    nlinarith
  · intro a
    have hM : (input a).length ≤ B (input a).length := by dsimp only [B]; omega
    have := hparSize a
    have := hrowsSize a
    have := hspaceMax a
    have := hout a
    nlinarith


-- The predecessor receives its raw cut even if the tape ends there. The before/after rows
-- retain their original independent padding on every tape.
private def linkKeySeeds (before after width : ℕ) (tape : List Bool) : List (List Bool) :=
  let rest := tape.drop (before * width)
  BitString.listRows before width (tape.take (before * width)) ++
    rest.take width :: BitString.listRows after width (rest.drop width)

/-- Native fixed-coordinate choice with one key evaluator per participating seed. The two
polynomials for preparing seeds and constructing the saved context precede the key evaluator. -/
private theorem linkChoice_time_bound
    {α : Type} {input : α ↪ List Bool} {n before after width cut : α → ℕ}
    {pk tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hb : ComputableInPolyTime before input encUnary)
    (ha : ComputableInPolyTime after input encUnary)
    (hw : ComputableInPolyTime width input encUnary)
    (hc : ComputableInPolyTime cut input encUnary)
    (hpk : ComputableInPolyTime pk input encBits) (ht : ComputableInPolyTime tape input encBits) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧ ∃ d : ℕ,
      ∀ (evalK : ℕ → List Bool → List Bool × List Bool) (T S : ℕ × List Bool → ℕ),
      ComputableInO (fun p => evalK p.1 p.2) (encProd encUnary encBits)
        (encProd encBits encBits) T S →
      let seeds := fun a => linkKeySeeds (before a) (after a) (width a) (tape a)
      let keys := fun a => (seeds a).map (evalK (n a))
      let L := fun a => listMax (fun w => (encProd encBits encBits (evalK (n a) w)).length)
        (seeds a)
      let post := fun a => ((encProd input (encList (encProd encBits encBits)) (a, keys a)).length +
        1) ^ d
      let N := fun a => (seeds a).length
      ComputableInO (fun a => Scheme.chooseLinkAtCoins evalK (n a) (width a)
        (before a) (after a) (cut a) (pk a) (tape a)) input (Encryption.encChoiceOut encBool)
        (fun a => (input a).length + (P (input a).length + (N a + 1) *
          (listMax (fun w => T (n a, w)) (seeds a) + N a * (L a + 1))) + post a)
        (fun a => (input a).length + (P (input a).length +
          listMax (fun w => S (n a, w)) (seeds a) + N a * (L a + 1)) + post a) := by
  let seeds := fun a => linkKeySeeds (before a) (after a) (width a) (tape a)
  have hseeds : ComputableInPolyTime seeds input (encList encBits) := by
    dsimp only [seeds, linkKeySeeds]
    fun_prop
  obtain ⟨P, hP, hmap⟩ := keyRows_time_bound hn hseeds
  let encK := encProd encBits encBits
  let encA := encProd input (encList encK)
  let front := fun p : α × List (List Bool × List Bool) => p.2.take (before p.1)
  let mid := fun p : α × List (List Bool × List Bool) => (p.2.drop (before p.1)).headD ([], [])
  let back := fun p : α × List (List Bool × List Bool) => (p.2.drop (before p.1)).tail
  let save := fun p => if cut p.1 < (mid p).2.length then
      (((mid p).2.getD (cut p.1) false, false),
        Scheme.activeLinkState (front p) (mid p) (pk p.1) (back p) (cut p.1))
    else Scheme.rejectLinkChoice
  have hmid : ComputableInPolyTime mid encA encK := by dsimp only [mid, encA]; fun_prop
  have hfront : ComputableInPolyTime front encA (encList encK) := by
    dsimp only [front, encA]; fun_prop
  have hback : ComputableInPolyTime back encA (encList encK) := by
    dsimp only [back, encA]; fun_prop
  have hstate : ComputableInPolyTime (fun p =>
      (true, front p, mid p, pk p.1, back p, cut p.1)) encA Scheme.encLinkState := by
    dsimp only [Scheme.encLinkState, encA, encK] at *
    fun_prop
  have hsave : ComputableInPolyTime save encA (Encryption.encChoiceOut encBool) := by
    unfold save
    apply ComputableInPolyTime.ite_decide
    · dsimp only [encA, encK] at *; polytime
    · refine ComputableInPolyTime.prod ?_ (hstate.of_enc_eq (fun _ => rfl))
      dsimp only [encA, encK] at *
      fun_prop
    · exact .const _
  obtain ⟨d, _, hsave⟩ := hsave.exists_degree
  refine ⟨P, hP, d, ?_⟩
  intro evalK T S hk
  let L := fun a => listMax (fun w => (encK (evalK (n a) w)).length) (seeds a)
  have hkeys := hmap evalK T S hk (fun a => listMax (fun w => T (n a, w)) (seeds a))
    (fun a => listMax (fun w => S (n a, w)) (seeds a)) L
    (fun a _ h => le_listMax (f := fun w => T (n a, w)) h)
    (fun a _ h => le_listMax (f := fun w => S (n a, w)) h)
    (fun a _ h => le_listMax (f := fun w => (encK (evalK (n a) w)).length) h)
  have hpair := (ComputableInO.of_eq (f := id) (encIn := input) (fun _ => rfl)).prod hkeys
  refine (hsave.inO.comp hpair).of_enc_eq fun a => ?_
  let first := (BitString.listRows (before a) (width a)
    ((tape a).take (before a * width a))).map (evalK (n a))
  let rest := (tape a).drop (before a * width a)
  let tail := (BitString.listRows (after a) (width a) (rest.drop (width a))).map (evalK (n a))
  have hlen : first.length = before a := by simp [first]
  simp only [Function.comp_apply, id_eq, save, front, mid, back, seeds, linkKeySeeds,
    List.map_append, List.map_cons, Scheme.chooseLinkAtCoins]
  have htaken : (first ++ evalK (n a) (rest.take (width a)) :: tail).take (before a) = first := by
    rw [← hlen]
    simp
  have hdropped : (first ++ evalK (n a) (rest.take (width a)) :: tail).drop (before a) =
      evalK (n a) (rest.take (width a)) :: tail := by
    rw [← hlen]
    simp
  dsimp only [first, tail, rest] at htaken hdropped
  simp only [htaken, hdropped, List.headD_cons, List.tail_cons]

-- The outer traversal receives only primitive keys and its encryption slice. In particular,
-- neither an adversary coin tape nor an adversary saved state is part of its captured parameter.
private theorem keyLinks_time_bound
    {α : Type} {input : α ↪ List Bool} {n width capacity : α → ℕ}
    (zero : Bool) {keys : α → List (List Bool × List Bool)} {tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hkeys : ComputableInPolyTime keys input (encList (encProd encBits encBits)))
    (htape : ComputableInPolyTime tape input encBits) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (T S : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInO (fun p => evaluate p.1 p.2)
        (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits T S →
      ∀ R Q L W : α → ℕ,
      (∀ a, ∀ adjacent ∈ (keys a).zip (keys a).tail, adjacent.1.2.length ≤ W a) →
      (∀ a, ∀ adjacent ∈ (keys a).zip (keys a).tail,
        ∀ bit ∈ (if zero then List.replicate adjacent.1.2.length false else adjacent.1.2),
        ∀ seed : List Bool, seed.length = width a → T ((n a, adjacent.2.1, bit), seed) ≤ R a) →
      (∀ a, ∀ adjacent ∈ (keys a).zip (keys a).tail,
        ∀ bit ∈ (if zero then List.replicate adjacent.1.2.length false else adjacent.1.2),
        ∀ seed : List Bool, seed.length = width a → S ((n a, adjacent.2.1, bit), seed) ≤ Q a) →
      (∀ a, ∀ adjacent ∈ (keys a).zip (keys a).tail,
        ∀ bit ∈ (if zero then List.replicate adjacent.1.2.length false else adjacent.1.2),
        ∀ seed : List Bool, seed.length = width a →
          (evaluate (n a, adjacent.2.1, bit) seed).length ≤ L a) →
      ComputableInO (fun a => Scheme.encryptKeyLinksCoins evaluate (n a) (width a)
        (capacity a) zero (keys a) (tape a)) input (encList (encList encBits))
        (fun a => P (input a).length * (L a + 1) +
          (((keys a).zip (keys a).tail).length + 1) * (W a + 1) * R a)
        (fun a => P (input a).length * (L a + 1) + Q a) := by
  let Key := List Bool × List Bool
  let Row := (Key × Key) × List Bool
  let Job := (ℕ × ℕ) × Row
  let encK := encProd encBits encBits
  let encP := encProd encUnary encUnary
  let encR := encProd (encProd encK encK) encBits
  let encJ := encProd encP encR
  let bits := fun p : Job =>
    if zero then List.replicate p.2.1.1.2.length false else p.2.1.1.2
  let seed := fun p : Job => p.2.2.take ((bits p).length * p.1.2)
  have hbits : ComputableInPolyTime bits encJ encBits := by
    dsimp only [bits, Job, Row, Key, encJ, encP, encR, encK]
    cases zero <;> fun_prop
  have hseed : ComputableInPolyTime seed encJ encBits := by
    dsimp only [seed, Job, Row, Key, encJ, encP, encR, encK]
    fun_prop
  obtain ⟨P₀, hP₀, hbit⟩ := Scheme.exists_encryptBitsCoins_time_bound_of_length
    (n := fun p : Job => p.1.1) (encCoins := fun p : Job => p.1.2)
    (pk := fun p : Job => p.2.1.2.1)
    (by dsimp only [Job, Row, Key, encJ, encP, encR, encK]; fun_prop)
    (by dsimp only [Job, Row, Key, encJ, encP, encR, encK]; fun_prop)
    (by dsimp only [Job, Row, Key, encJ, encP, encR, encK]; fun_prop) hbits hseed
  obtain ⟨c, d, hP₀bound⟩ := polynomiallyBounded_iff_le.mp hP₀
  let adjacent := fun a => (keys a).zip (keys a).tail
  let rows := fun a => (adjacent a).zip
    (BitString.listRows (adjacent a).length (capacity a * width a) (tape a))
  let par := fun a => (n a, width a)
  have hadjacent : ComputableInPolyTime adjacent input (encList (encProd encK encK)) :=
    (ComputableInPolyTime.zip encK encK).comp
      (hkeys.prod
        ((ListEncoding.tail (enc₁ := encK) (enc := encList encK)).computableInPolyTime.comp hkeys))
  have hrows : ComputableInPolyTime rows input (encList encR) := by
    exact (ComputableInPolyTime.zip (encProd encK encK) encBits).comp
      (hadjacent.prod (by fun_prop))
  have hp : ComputableInPolyTime (fun a => (par a, rows a)) input
      (encProd encP (encList encR)) := (hn.prod hwidth).prod hrows
  obtain ⟨t, s, ht, hs, k, State, hfinite, machine, hmachine⟩ := hp
  let B := fun size => size + t size + s size + 1
  have hB : PolynomiallyBounded B := by dsimp only [B]; fun_prop
  have hprepare : ComputableInO (fun a => (par a, rows a)) input
      (encProd encP (encList encR)) (fun a => B (input a).length)
      (fun a => B (input a).length) := by
    refine ComputableInO.of_bounds ⟨k, State, hfinite, machine, hmachine⟩ 1 ?_ ?_ ?_
    · intro a; dsimp only [B]; omega
    · intro a; dsimp only [B]; omega
    · intro a
      have h := (hmachine a).length_output_le
      change (encProd encP (encList encR) (par a, rows a)).length ≤ t (input a).length at h
      dsimp only [B]
      omega
  have hparSize (a : α) : (encP (par a)).length ≤ B (input a).length := by
    have := (hmachine a).length_output_le
    simp only [length_encProd] at this
    dsimp only [B]
    omega
  have hrowsSize (a : α) : (encList encR (rows a)).length ≤ B (input a).length := by
    have := (hmachine a).length_output_le
    simp only [length_encProd] at this
    dsimp only [B]
    omega
  have hcount (a : α) : (rows a).length = (adjacent a).length := by simp [rows]
  have hnum (a : α) : (rows a).length ≤ B (input a).length :=
    (length_le_length_encList encR (rows a)).trans (hrowsSize a)
  let X := fun size => 3 * B size + 2
  let A := fun size => c * (X size + 1) ^ d
  let O := fun size => B size * (4 * X size + 3) + 1
  let F := fun size => 2 * B size + O size + A size + (X size + 1) ^ 2 + 1
  have hX : PolynomiallyBounded X := by dsimp only [X]; fun_prop
  have hA : PolynomiallyBounded A := by dsimp only [A]; fun_prop
  have hO : PolynomiallyBounded O := by dsimp only [O]; fun_prop
  have hF : PolynomiallyBounded F := by dsimp only [F]; fun_prop
  have hrowSize (a : α) (row : Row) (hrow : row ∈ rows a) :
      (encJ (par a, row)).length ≤ X (input a).length := by
    have := length_le_encList_of_mem encR hrow
    have := hparSize a
    have := hrowsSize a
    simp only [encJ, length_encProd]
    dsimp only [X]
    omega
  have hbitsSize (p : Job) : (bits p).length ≤ (encJ p).length := by
    cases zero <;> simp only [bits, Bool.false_eq_true, ↓reduceIte, List.length_replicate,
      encJ, encP, encR, encK, length_encProd, encBits, Function.Embedding.refl_apply] <;> omega
  refine ⟨fun size => 10 * (B size + 1) * F size, by fun_prop, ?_⟩
  intro evaluate T S hevaluate R Q L W hwidthBound htime hspace hlength
  let bitRows := fun p : Job => (bits p).zip
    (BitString.listRows (bits p).length p.1.2 (seed p))
  let maxT := fun p : Job => listMax (fun row => T ((p.1.1, p.2.1.2.1, row.1), row.2))
    (bitRows p)
  let maxS := fun p : Job => listMax (fun row => S ((p.1.1, p.2.1.2.1, row.1), row.2))
    (bitRows p)
  let maxL := fun p : Job => listMax (fun row =>
    (evaluate (p.1.1, p.2.1.2.1, row.1) row.2).length) (bitRows p)
  have hstep := hbit evaluate T S hevaluate maxT maxS maxL
    (fun p _ h => le_listMax (f := fun row => T ((p.1.1, p.2.1.2.1, row.1), row.2)) h)
    (fun p _ h => le_listMax (f := fun row => S ((p.1.1, p.2.1.2.1, row.1), row.2)) h)
    (fun p _ h => le_listMax (f := fun row =>
      (evaluate (p.1.1, p.2.1.2.1, row.1) row.2).length) h)
  have hmax (a : α) (row : Row) (hrow : row ∈ rows a) :
      maxT (par a, row) ≤ R a ∧ maxS (par a, row) ≤ Q a ∧ maxL (par a, row) ≤ L a := by
    have hadj := (List.of_mem_zip hrow).1
    have hbounds (r : Bool × List Bool) (hr : r ∈ bitRows (par a, row)) :
        r.1 ∈ bits (par a, row) ∧ r.2.length = width a := by
      obtain ⟨hbit, hseed⟩ := List.of_mem_zip hr
      exact ⟨hbit, BitString.length_of_mem_listRows hseed⟩
    refine ⟨listMax_le (fun r hr => ?_), listMax_le (fun r hr => ?_),
      listMax_le (fun r hr => ?_)⟩
    · exact htime a row.1 hadj r.1 (hbounds r hr).1 r.2 (hbounds r hr).2
    · exact hspace a row.1 hadj r.1 (hbounds r hr).1 r.2 (hbounds r hr).2
    · exact hlength a row.1 hadj r.1 (hbounds r hr).1 r.2 (hbounds r hr).2
  have hwidthRow (a : α) (row : Row) (hrow : row ∈ rows a) :
      (bits (par a, row)).length ≤ W a := by
    have := hwidthBound a row.1 (List.of_mem_zip hrow).1
    cases zero <;> simpa [bits] using this
  have hprepRow (a : α) (row : Row) (hrow : row ∈ rows a) :
      P₀ (encJ (par a, row)).length ≤ A (input a).length := by
    apply (hP₀bound _).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hrowSize a row hrow; omega) d)
  let out := fun p : Job => Scheme.encryptBitsCoins evaluate p.1.1 p.1.2 p.2.1.2.1
    (bits p) (seed p)
  have houtRow (a : α) (row : Row) (hrow : row ∈ rows a) :
      (encList encBits (out (par a, row))).length ≤
        X (input a).length * (2 * L a + 1) + 1 := by
    have hlen : ∀ ciphertext ∈ out (par a, row), ciphertext.length ≤ L a := by
      intro ciphertext hct
      change ciphertext ∈ List.zipWith _ _ _ at hct
      rw [← List.map_uncurry_zip_eq_zipWith] at hct
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hct
      exact (le_listMax (f := fun r =>
        (evaluate ((par a).1, row.1.2.1, r.1) r.2).length) hr).trans (hmax a row hrow).2.2
    have hlenOut : (out (par a, row)).length = (bits (par a, row)).length := by
      simp [out, Scheme.encryptBitsCoins]
    have := length_encList_le encBits (out (par a, row)) hlen
    rw [hlenOut] at this
    have hb := (hbitsSize (par a, row)).trans (hrowSize a row hrow)
    nlinarith
  have hmap := ComputableInO.mapWith (par := par) (list := rows) hstep
    hprepare.fst' hprepare.snd'
  have hout (a : α) : (encList (encList encBits)
      ((rows a).map (fun row => out (par a, row)))).length ≤
        B (input a).length * (2 * (X (input a).length * (2 * L a + 1) + 1) + 1) + 1 := by
    have hb := length_encList_le (encList encBits)
      ((rows a).map (fun row => out (par a, row))) (b :=
        X (input a).length * (2 * L a + 1) + 1) (by
          intro value hvalue
          obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hvalue
          exact houtRow a row hrow)
    rw [List.length_map] at hb
    have := Nat.mul_le_mul_right
      (2 * (X (input a).length * (2 * L a + 1) + 1) + 1) (hnum a)
    omega
  have htimeMax (a : α) : listMax
      (fun row => P₀ (encJ (par a, row)).length + ((bits (par a, row)).length + 1) *
        (maxT (par a, row) + (bits (par a, row)).length * (maxL (par a, row) + 1)))
      (rows a) ≤ A (input a).length + (W a + 1) * R a +
        (X (input a).length + 1) ^ 2 * (L a + 1) := by
    apply listMax_le
    intro row hrow
    have hb := (hbitsSize (par a, row)).trans (hrowSize a row hrow)
    have hw := hwidthRow a row hrow
    have hm := hmax a row hrow
    have hp := hprepRow a row hrow
    have htr := Nat.mul_le_mul (Nat.add_le_add_right hw 1) hm.1
    have hl := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hb 1) hb)
      (Nat.add_le_add_right hm.2.2 1)
    nlinarith
  have hspaceMax (a : α) : listMax
      (fun row => P₀ (encJ (par a, row)).length + maxS (par a, row) +
        (bits (par a, row)).length * (maxL (par a, row) + 1))
      (rows a) ≤ A (input a).length + Q a + X (input a).length * (L a + 1) := by
    apply listMax_le
    intro row hrow
    have hb := (hbitsSize (par a, row)).trans (hrowSize a row hrow)
    have hm := hmax a row hrow
    have hp := hprepRow a row hrow
    have := Nat.mul_le_mul hb (Nat.add_le_add_right hm.2.2 1)
    omega
  have hout' (a : α) : (encList (encList encBits)
      ((rows a).map (fun row => out (par a, row)))).length ≤ O (input a).length * (L a + 1) := by
    have := hout a
    dsimp only [O]
    nlinarith
  refine (hmap.mono 1 (fun a => ?_) (fun a => ?_)).of_enc_eq fun a => ?_
  · have hM : (input a).length ≤ B (input a).length := by dsimp only [B]; omega
    have hp := hparSize a
    have hr := hrowsSize a
    have ho := hout' a
    dsimp only [out] at ho
    have hm := htimeMax a
    have hc := hnum a
    have hFdef : F (input a).length = 2 * B (input a).length + O (input a).length +
        A (input a).length + (X (input a).length + 1) ^ 2 + 1 := rfl
    have hcore : (encP (par a)).length + (encList encR (rows a)).length +
        (encList (encList encBits) ((rows a).map (fun row => out (par a, row)))).length +
        listMax (fun row => P₀ (encJ (par a, row)).length + ((bits (par a, row)).length + 1) *
          (maxT (par a, row) + (bits (par a, row)).length * (maxL (par a, row) + 1)))
          (rows a) ≤ F (input a).length * (L a + 1) + (W a + 1) * R a := by
      dsimp only [out]
      nlinarith
    have hmul := Nat.mul_le_mul_left ((rows a).length + 1) hcore
    have hiter := Nat.mul_le_mul_right (F (input a).length * (L a + 1))
      (Nat.add_le_add_right hc 1)
    have hFpos : 1 ≤ F (input a).length := by omega
    have hbase := Nat.mul_le_mul (Nat.le_refl (B (input a).length + 1)) hFpos
    have hbase' := Nat.mul_le_mul_right (L a + 1) hbase
    dsimp only [out] at hmul
    rw [← hcount]
    nlinarith
  · have hM : (input a).length ≤ B (input a).length := by dsimp only [B]; omega
    have hp := hparSize a
    have hr := hrowsSize a
    have ho := hout' a
    dsimp only [out] at ho
    have hm := hspaceMax a
    have hFdef : F (input a).length = 2 * B (input a).length + O (input a).length +
        A (input a).length + (X (input a).length + 1) ^ 2 + 1 := rfl
    have hbase := Nat.mul_le_mul_right (F (input a).length * (L a + 1))
      (Nat.le_add_left 1 (B (input a).length))
    have hFmul := congrArg (fun value => value * (L a + 1)) hFdef
    have hx : X (input a).length ≤ (X (input a).length + 1) ^ 2 := by nlinarith
    have hxm := Nat.mul_le_mul_right (L a + 1) hx
    dsimp only [Function.comp_apply]
    nlinarith
  · congr 1
    exact List.map_uncurry_zip_eq_zipWith.symm

/-- The actual adaptive game uses a fixed number of linear cuts and projections. Time retains
the clocks at the actual correlated callback arguments. Workspace uses `ComputableInO`'s charged
convention, including encoded callback outputs. The certificate is total on raw tapes; supported
component budgets additionally need the allocated lengths and original component laws. -/
public theorem computableInO_publicKeyGameCoins
    (evaluateChoose : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evaluateGuess : (ℕ × List Bool × List Bool) → List Bool → Bool)
    (TC SC : (ℕ × List Bool) × List Bool → ℕ)
    (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
    (hchoose : ComputableInO (fun p => evaluateChoose p.1 p.2)
      (encProd (encProd encUnary encBits) encBits)
      (encProd (encProd encBool encBool) encBits) TC SC)
    (hencrypt : ComputableInO (fun p => evaluateEncrypt p.1 p.2)
      (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits TE SE)
    (hguess : ComputableInO (fun p => evaluateGuess p.1 p.2)
      (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBool TG SG)
    (bit : Bool) :
    let input := encProd (encProd encUnary encPublicKey)
      (encProd encUnary (encProd encUnary encBits))
    let chooseArg := fun p => ((p.1.1, encPublicKey p.1.2), p.2.2.2.take p.2.1)
    let choice := fun p => evaluateChoose (chooseArg p).1 (chooseArg p).2
    let encryptArg := fun p => ((p.1.1, p.1.2.1.getD 0 [],
      if bit then (choice p).1.2 else (choice p).1.1), (p.2.2.2.drop p.2.1).take p.2.2.1)
    let ciphertext := fun p => evaluateEncrypt (encryptArg p).1 (encryptArg p).2
    let guessArg := fun p => ((p.1.1, (choice p).2, false :: ciphertext p),
      (p.2.2.2.drop p.2.1).drop p.2.2.1)
    ComputableInO (fun p => publicKeyGameCoins evaluateChoose evaluateEncrypt evaluateGuess
      bit p.2.1 p.2.2.1 p.1 p.2.2.2) input encBool
      (fun p => (input p).length + TC (chooseArg p) + TE (encryptArg p) + TG (guessArg p))
      (fun p => (input p).length + SC (chooseArg p) + SE (encryptArg p) + SG (guessArg p)) := by
  let encA := encProd encUnary encPublicKey
  let encB := encProd encUnary (encProd encUnary encBits)
  let input := encProd encA encB
  let encC := encProd (encProd encBool encBool) encBits
  have hleft := ComputableInO.fst encA encB
  have hright := ComputableInO.snd encA encB
  have hid := ComputableInO.of_eq (encIn := input) (f := id) (fun _ => rfl)
  have htake := ComputableInO.of_linear ComputableInDegree.bitsTake
  have hdrop := ComputableInO.of_linear ComputableInDegree.bitsDrop
  have hpub : ComputableInO encPublicKey encPublicKey encBits
      (fun a => (encPublicKey a).length) (fun a => (encPublicKey a).length) :=
    .of_eq (fun _ => rfl)
  have hchooseArg := (hleft.fst'.prod (hpub.comp_linear hleft.snd')).prod
    (htake.comp_linear (hright.snd'.snd'.prod hright.fst'))
  have hchooseArg' : ComputableInO
      (fun p => ((p.1.1, encPublicKey p.1.2), p.2.2.2.take p.2.1)) input
      (encProd (encProd encUnary encBits) encBits)
      (fun p => (input p).length) (fun p => (input p).length) := by
    apply hchooseArg.mono 4 <;> intro p <;> dsimp only [input] <;> omega
  have hchosen := hchoose.comp hchooseArg'
  have hretained := hid.prod hchosen
  have hbase := ComputableInO.fst input encC
  have hc := ComputableInO.snd input encC
  have hpk := (ComputableInO.of_linear
    (ListEncoding.headD (enc₁ := encBits) (enc := encList encBits) [])).comp_linear
      hbase.fst'.snd'.fst'
  have hmessage : ComputableInO
      (fun p => if bit then p.2.1.2 else p.2.1.1) (encProd input encC) encBool
      (fun p => (encProd input encC p).length)
      (fun p => (encProd input encC p).length) := by
    cases bit
    · exact hc.fst'.fst'
    · exact hc.fst'.snd'
  have herest := hdrop.comp_linear (hbase.snd'.snd'.snd'.prod hbase.snd'.fst')
  have heseed := htake.comp_linear (herest.prod hbase.snd'.snd'.fst')
  have hearg := (hbase.fst'.fst'.prod (hpk.prod hmessage)).prod heseed
  have hearg' : ComputableInO
      (fun p => ((p.1.1.1, p.1.1.2.1.getD 0 [], if bit then p.2.1.2 else p.2.1.1),
        (p.1.2.2.2.drop p.1.2.1).take p.1.2.2.1))
      (encProd input encC) (encProd (encProd encUnary (encProd encBits encBool)) encBits)
      (fun p => (encProd input encC p).length)
      (fun p => (encProd input encC p).length) := by
    apply (hearg.of_enc_eq
      (fun _ => by simp only [Function.comp_apply, List.headD_eq_getD])).mono 6 <;>
      intro p <;> omega
  have hencrypted := hencrypt.comp (hearg'.comp_linear hretained)
  have hjoint := hretained.prod hencrypted
  have hsaved := ComputableInO.fst (encProd input encC) encBits
  have hct := ComputableInO.snd (encProd input encC) encBits
  have htag : ComputableInO (fun p => false :: p.2)
      (encProd (encProd input encC) encBits) encBits
      (fun p => (encProd (encProd input encC) encBits p).length)
      (fun p => (encProd (encProd input encC) encBits p).length) := by
    exact ((ComputableInO.constZero (encMid := encBits) [false]).append hct (fun _ => rfl)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  have hgrest := hdrop.comp_linear
    (hsaved.fst'.snd'.snd'.snd'.prod hsaved.fst'.snd'.fst')
  have hgseed := hdrop.comp_linear (hgrest.prod hsaved.fst'.snd'.snd'.fst')
  have hgarg := (hsaved.fst'.fst'.fst'.prod (hsaved.snd'.snd'.prod htag)).prod hgseed
  have hgarg' : ComputableInO
      (fun p => ((p.1.1.1.1, p.1.2.2, false :: p.2),
        (p.1.1.2.2.2.drop p.1.1.2.1).drop p.1.1.2.2.1))
      (encProd (encProd input encC) encBits)
      (encProd (encProd encUnary (encProd encBits encBits)) encBits)
      (fun p => (encProd (encProd input encC) encBits p).length)
      (fun p => (encProd (encProd input encC) encBits p).length) := by
    apply hgarg.mono 6 <;> intro p <;> omega
  have hfinish := hguess.comp (hgarg'.comp_linear hjoint)
  apply hfinish.mono 4 <;> intro p <;>
    dsimp only [Function.comp_apply, id_eq, publicKeyGameCoins, input, encA, encB] <;> omega

private theorem spliceBits_time_bound
    {α : Type} {input : α ↪ List Bool} {n width before : α → ℕ}
    {pk after challenge tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hbefore : ComputableInPolyTime before input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hafter : ComputableInPolyTime after input encBits)
    (hchallenge : ComputableInPolyTime challenge input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (T S : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInO (fun p => evaluate p.1 p.2)
        (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits T S →
      ∀ R Q L : α → ℕ,
      (∀ a, ∀ bit ∈ List.replicate (before a) false ++ after a,
        ∀ seed : List Bool, seed.length = width a → T ((n a, pk a, bit), seed) ≤ R a) →
      (∀ a, ∀ bit ∈ List.replicate (before a) false ++ after a,
        ∀ seed : List Bool, seed.length = width a → S ((n a, pk a, bit), seed) ≤ Q a) →
      (∀ a, ∀ bit ∈ List.replicate (before a) false ++ after a,
        ∀ seed : List Bool, seed.length = width a →
          (evaluate (n a, pk a, bit) seed).length ≤ L a) →
      ComputableInO (fun a => Scheme.spliceEncryptedBitCoins evaluate (n a) (width a)
        (pk a) (before a) (after a) (challenge a) (tape a)) input (encList encBits)
        (fun a => P (input a).length + (before a + (after a).length + 2) *
          (R a + (before a + (after a).length) * (L a + 1)))
        (fun a => P (input a).length + Q a + (before a + (after a).length) * (L a + 1)) := by
  obtain ⟨PF, hPF, hfront⟩ := Scheme.exists_encryptBitsCoins_time_bound_of_length hn hwidth hpk
    (bits := fun a => List.replicate (before a) false)
    (tape := fun a => (tape a).take (before a * width a)) (by fun_prop) (by fun_prop)
  obtain ⟨PB, hPB, hback⟩ := Scheme.exists_encryptBitsCoins_time_bound_of_length hn hwidth hpk
    hafter (tape := fun a => (tape a).drop (before a * width a)) (by fun_prop)
  have hc : ComputableInPolyTime (fun a => [challenge a]) input (encList encBits) := by fun_prop
  obtain ⟨TC, SC, hTC, hSC, hc⟩ := hc.exists_computableInO
  obtain ⟨cT, dT, hcT⟩ := hTC.exists_le
  obtain ⟨cS, dS, hcS⟩ := hSC.exists_le
  let PC := fun size => cT * (size + 1) ^ dT + cS * (size + 1) ^ dS
  have hPC : PolynomiallyBounded PC := by dsimp only [PC]; fun_prop
  have hc' : ComputableInO (fun a => [challenge a]) input (encList encBits)
      (fun a => PC (input a).length) (fun a => PC (input a).length) := by
    apply hc.mono_le <;> intro a <;> dsimp only [PC] <;> have := hcT a <;> have := hcS a <;> omega
  refine ⟨fun size => PF size + PB size + PC size, by fun_prop, ?_⟩
  intro evaluate T S hevaluate R Q L htime hspace hlength
  have hfront' := hfront evaluate T S hevaluate R Q L
    (fun a row hrow => htime a row.1 (List.mem_append_left _ (List.of_mem_zip hrow).1)
      row.2 (BitString.length_of_mem_listRows (List.of_mem_zip hrow).2))
    (fun a row hrow => hspace a row.1 (List.mem_append_left _ (List.of_mem_zip hrow).1)
      row.2 (BitString.length_of_mem_listRows (List.of_mem_zip hrow).2))
    (fun a row hrow => hlength a row.1 (List.mem_append_left _ (List.of_mem_zip hrow).1)
      row.2 (BitString.length_of_mem_listRows (List.of_mem_zip hrow).2))
  have hback' := hback evaluate T S hevaluate R Q L
    (fun a row hrow => htime a row.1 (List.mem_append_right _ (List.of_mem_zip hrow).1)
      row.2 (BitString.length_of_mem_listRows (List.of_mem_zip hrow).2))
    (fun a row hrow => hspace a row.1 (List.mem_append_right _ (List.of_mem_zip hrow).1)
      row.2 (BitString.length_of_mem_listRows (List.of_mem_zip hrow).2))
    (fun a row hrow => hlength a row.1 (List.mem_append_right _ (List.of_mem_zip hrow).1)
      row.2 (BitString.length_of_mem_listRows (List.of_mem_zip hrow).2))
  have hmiddle := hc'.append hback' (encOut := encList encBits) (g := fun a => challenge a ::
    Scheme.encryptBitsCoins evaluate (n a) (width a) (pk a) (after a)
      ((tape a).drop (before a * width a))) (fun a => by simp)
  have hsplice := hfront'.append hmiddle (encOut := encList encBits) (g := fun a =>
    Scheme.spliceEncryptedBitCoins evaluate (n a) (width a) (pk a) (before a) (after a)
      (challenge a) (tape a)) (fun a => by simp [Scheme.spliceEncryptedBitCoins, encList_append])
  apply hsplice.mono 2
  · intro a
    have hf := Nat.mul_le_mul (show before a + 1 ≤ before a + (after a).length + 2 by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul_right (L a + 1)
        (Nat.le_add_right (before a) (after a).length)) (R a))
    have hb := Nat.mul_le_mul (show (after a).length + 1 ≤ before a + (after a).length + 2 by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul_right (L a + 1)
        (Nat.le_add_left (after a).length (before a))) (R a))
    simp only [List.length_replicate]
    omega
  · intro a
    simp only [List.length_replicate]
    nlinarith

/-- The native active splice retains the callback clocks on the keys of its surrounding links,
the supplied challenge and all participating ciphertexts. Its preparation polynomial only
examines the primitive splice input, allowing the caller to hold the adversary tape separately. -/
public theorem exists_spliceEncryptedKeyLinkCoins_time_bound
    {α : Type} {input : α ↪ List Bool} {n width capacity cut : α → ℕ}
    {before after : α → List (List Bool × List Bool)}
    {predecessor next : α → List Bool × List Bool} {challenge tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hcut : ComputableInPolyTime cut input encUnary)
    (hbefore : ComputableInPolyTime before input (encList (encProd encBits encBits)))
    (hafter : ComputableInPolyTime after input (encList (encProd encBits encBits)))
    (hpredecessor : ComputableInPolyTime predecessor input (encProd encBits encBits))
    (hnext : ComputableInPolyTime next input (encProd encBits encBits))
    (hchallenge : ComputableInPolyTime challenge input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (T S : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInO (fun p => evaluate p.1 p.2)
        (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits T S →
      ∀ R Q L W : α → ℕ,
      (∀ a, ∀ key ∈ before a ++ predecessor a :: next a :: after a, key.2.length ≤ W a) →
      (∀ a, ∀ key ∈ before a ++ predecessor a :: next a :: after a, ∀ bit,
        ∀ seed : List Bool, seed.length = width a → T ((n a, key.1, bit), seed) ≤ R a) →
      (∀ a, ∀ key ∈ before a ++ predecessor a :: next a :: after a, ∀ bit,
        ∀ seed : List Bool, seed.length = width a → S ((n a, key.1, bit), seed) ≤ Q a) →
      (∀ a, ∀ key ∈ before a ++ predecessor a :: next a :: after a, ∀ bit,
        ∀ seed : List Bool, seed.length = width a →
          (evaluate (n a, key.1, bit) seed).length ≤ L a) →
      ComputableInO (fun a => Scheme.spliceEncryptedKeyLinkCoins evaluate (n a) (width a)
        (capacity a) (before a) (predecessor a) (next a) (after a) (cut a) (challenge a) (tape a))
        input (encList (encList encBits))
        (fun a => P (input a).length * (L a + 1) +
          (((before a).length + (after a).length + 2) * (W a + 1) +
            (cut a + ((predecessor a).2.drop (cut a + 1)).length + 2)) * R a)
        (fun a => P (input a).length * (L a + 1) + Q a) := by
  let remaining := fun a => (tape a).drop ((before a).length * (capacity a * width a))
  let suffix := fun a => (predecessor a).2.drop (cut a + 1)
  let middleTape := fun a => ((remaining a).take ((capacity a - 1) * width a)).take
    ((cut a + (suffix a).length) * width a)
  obtain ⟨PF, hPF, hfront⟩ := keyLinks_time_bound false hn hwidth hcapacity
    (keys := fun a => before a ++ [predecessor a])
    (tape := fun a => (tape a).take ((before a).length * (capacity a * width a)))
    (by fun_prop) (by fun_prop)
  obtain ⟨PB, hPB, hback⟩ := keyLinks_time_bound true hn hwidth hcapacity
    (keys := fun a => next a :: after a)
    (tape := fun a => (remaining a).drop ((capacity a - 1) * width a))
    (by fun_prop) (by fun_prop)
  obtain ⟨PM, hPM, hmiddle⟩ := spliceBits_time_bound hn hwidth hcut
    (pk := fun a => (next a).1) (after := suffix) (tape := middleTape)
    (by fun_prop) (by fun_prop) hchallenge (by fun_prop)
  have hcount : ComputableInPolyTime (fun a => cut a + (suffix a).length) input encUnary := by
    fun_prop
  obtain ⟨U, V, hU, hV, hcount⟩ := hcount
  have hcountBound (a : α) : cut a + (suffix a).length ≤ U (input a).length := by
    have := hcount.length_le a
    simpa using this
  refine ⟨fun size => PF size + PB size + PM size + (U size + 2) * U size + 1,
    by fun_prop, ?_⟩
  intro evaluate T S hevaluate R Q L W hwidthBound htime hspace hlength
  have hfrontKey (a : α) (key : List Bool × List Bool)
      (hkey : key ∈ before a ++ [predecessor a]) :
      key ∈ before a ++ predecessor a :: next a :: after a := by
    rcases List.mem_append.mp hkey with hkey | hkey
    · exact List.mem_append_left _ hkey
    · rw [List.mem_singleton.mp hkey]
      simp
  have hbackKey (a : α) (key : List Bool × List Bool)
      (hkey : key ∈ next a :: after a) :
      key ∈ before a ++ predecessor a :: next a :: after a :=
    List.mem_append_right _ (List.mem_cons_of_mem _ hkey)
  have hfront' := hfront evaluate T S hevaluate R Q L W
    (fun a pair hpair => hwidthBound a pair.1 (hfrontKey a pair.1 (List.of_mem_zip hpair).1))
    (fun a pair hpair bit _ seed hseed => htime a pair.2
      (hfrontKey a pair.2 (List.mem_of_mem_tail (List.of_mem_zip hpair).2)) bit seed hseed)
    (fun a pair hpair bit _ seed hseed => hspace a pair.2
      (hfrontKey a pair.2 (List.mem_of_mem_tail (List.of_mem_zip hpair).2)) bit seed hseed)
    (fun a pair hpair bit _ seed hseed => hlength a pair.2
      (hfrontKey a pair.2 (List.mem_of_mem_tail (List.of_mem_zip hpair).2)) bit seed hseed)
  have hback' := hback evaluate T S hevaluate R Q L W
    (fun a pair hpair => hwidthBound a pair.1 (hbackKey a pair.1 (List.of_mem_zip hpair).1))
    (fun a pair hpair bit _ seed hseed => htime a pair.2
      (hbackKey a pair.2 (List.mem_of_mem_tail (List.of_mem_zip hpair).2)) bit seed hseed)
    (fun a pair hpair bit _ seed hseed => hspace a pair.2
      (hbackKey a pair.2 (List.mem_of_mem_tail (List.of_mem_zip hpair).2)) bit seed hseed)
    (fun a pair hpair bit _ seed hseed => hlength a pair.2
      (hbackKey a pair.2 (List.mem_of_mem_tail (List.of_mem_zip hpair).2)) bit seed hseed)
  have hmiddle' := hmiddle evaluate T S hevaluate R Q L
    (fun a bit _ seed hseed => htime a (next a) (by simp) bit seed hseed)
    (fun a bit _ seed hseed => hspace a (next a) (by simp) bit seed hseed)
    (fun a bit _ seed hseed => hlength a (next a) (by simp) bit seed hseed)
  have hsingleton : ComputableInO (fun value : List (List Bool) => [value])
      (encList encBits) (encList (encList encBits))
      (fun value => (encList encBits value).length)
      (fun value => (encList encBits value).length) :=
    .of_linear (.of_delimit (fun _ => by simp))
  have hmiddleList := hsingleton.comp_linear hmiddle'
  have hlast := hmiddleList.append hback' (encOut := encList (encList encBits))
    (g := fun a => Scheme.spliceEncryptedBitCoins evaluate (n a) (width a) (next a).1
      (cut a) (suffix a) (challenge a) (middleTape a) ::
      Scheme.encryptKeyLinksCoins evaluate (n a) (width a) (capacity a) true (next a :: after a)
        ((remaining a).drop ((capacity a - 1) * width a))) (fun _ => by simp)
  have hresult := hfront'.append hlast (encOut := encList (encList encBits))
    (g := fun a => Scheme.spliceEncryptedKeyLinkCoins evaluate (n a) (width a) (capacity a)
      (before a) (predecessor a) (next a) (after a) (cut a) (challenge a) (tape a))
    (fun _ => by simp [Scheme.spliceEncryptedKeyLinkCoins, remaining, suffix, middleTape])
  have hfrontCount (a : α) :
      ((before a ++ [predecessor a]).zip (before a ++ [predecessor a]).tail).length =
        (before a).length := by simp
  have hbackCount (a : α) : ((next a :: after a).zip (next a :: after a).tail).length =
      (after a).length := by simp
  apply hresult.mono 3
  · intro a
    have hm := hcountBound a
    have hmul := Nat.mul_le_mul (Nat.add_le_add_right hm 2) hm
    have hmul' := Nat.mul_le_mul_right (L a + 1) hmul
    simp only [hfrontCount, hbackCount]
    change _ ≤ 3 * ((_ + _ + _ + (U (input a).length + 2) * U (input a).length + 1) *
      (L a + 1) + (((before a).length + (after a).length + 2) * (W a + 1) +
        (cut a + (suffix a).length + 2)) * R a + 1)
    apply Nat.le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
    nlinarith only [hmul', Nat.zero_le (PM (input a).length * L a)]
  · intro a
    have hm := hcountBound a
    have hm' : cut a + (suffix a).length ≤ (U (input a).length + 2) * U (input a).length := by
      nlinarith
    have hmul := Nat.mul_le_mul_right (L a + 1) hm'
    dsimp only [Function.comp_apply]
    nlinarith

/-- Generate the zero-link public artifact on a primitive-only payload. The bound keeps the
serialized generated keys, ciphertext lengths and clock of each participating component explicit.
The three preparation polynomials precede the native component evaluators. -/
public theorem exists_zeroLinkArtifact_time_bound
    {α : Type} {input : α ↪ List Bool} {n depth capacity keyCoins encCoins : α → ℕ}
    {challengePk tape : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hcapacity : ComputableInPolyTime capacity input encUnary)
    (hkeyCoins : ComputableInPolyTime keyCoins input encUnary)
    (hencCoins : ComputableInPolyTime encCoins input encUnary)
    (hpk : ComputableInPolyTime challengePk input encBits)
    (htape : ComputableInPolyTime tape input encBits) :
    ∃ PK PL PP : ℕ → ℕ, PolynomiallyBounded PK ∧ PolynomiallyBounded PL ∧
      PolynomiallyBounded PP ∧
      ∀ (evaluateKey : ℕ → List Bool → List Bool × List Bool)
        (evaluateEncrypt : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInO (fun p => evaluateKey p.1 p.2)
        (encProd encUnary encBits) (encProd encBits encBits) TK SK →
      ComputableInO (fun p => evaluateEncrypt p.1 p.2)
        (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits TE SE →
      ∀ (RK QK K : α → ℕ) (RE QE L W : α → List (List Bool × List Bool) → ℕ),
      (∀ a, ∀ row ∈ BitString.listRows (depth a) (keyCoins a)
        ((tape a).take (depth a * keyCoins a)), TK (n a, row) ≤ RK a) →
      (∀ a, ∀ row ∈ BitString.listRows (depth a) (keyCoins a)
        ((tape a).take (depth a * keyCoins a)), SK (n a, row) ≤ QK a) →
      (∀ a, ∀ row ∈ BitString.listRows (depth a) (keyCoins a)
        ((tape a).take (depth a * keyCoins a)),
        (encProd encBits encBits (evaluateKey (n a) row)).length ≤ K a) →
      (∀ a rest, ∀ pair ∈
        ((challengePk a, (rest.headD ([], [])).2) :: rest).zip rest,
        pair.1.2.length ≤ W a rest) →
      (∀ a rest, ∀ pair ∈
        ((challengePk a, (rest.headD ([], [])).2) :: rest).zip rest,
        ∀ bit ∈ List.replicate pair.1.2.length false,
        ∀ seed : List Bool, seed.length = encCoins a →
          TE ((n a, pair.2.1, bit), seed) ≤ RE a rest) →
      (∀ a rest, ∀ pair ∈
        ((challengePk a, (rest.headD ([], [])).2) :: rest).zip rest,
        ∀ bit ∈ List.replicate pair.1.2.length false,
        ∀ seed : List Bool, seed.length = encCoins a →
          SE ((n a, pair.2.1, bit), seed) ≤ QE a rest) →
      (∀ a rest, ∀ pair ∈
        ((challengePk a, (rest.headD ([], [])).2) :: rest).zip rest,
        ∀ bit ∈ List.replicate pair.1.2.length false,
        ∀ seed : List Bool, seed.length = encCoins a →
          (evaluateEncrypt (n a, pair.2.1, bit) seed).length ≤ L a rest) →
      let rest := fun a => (BitString.listRows (depth a) (keyCoins a)
        ((tape a).take (depth a * keyCoins a))).map (evaluateKey (n a))
      let size := fun a => (encProd input (encList (encProd encBits encBits)) (a, rest a)).length
      ComputableInO (fun a => (n a, challengePk a :: (rest a).map Prod.fst,
        Scheme.encryptKeyLinksCoins evaluateEncrypt (n a) (encCoins a) (capacity a) true
          ((challengePk a, ((rest a).headD ([], [])).2) :: rest a)
          (((tape a).drop (depth a * keyCoins a)).take (depth a * capacity a * encCoins a))))
        input (encProd encUnary encPublicKey)
        (fun a => (input a).length + PK (input a).length +
          (depth a + 1) * (RK a + depth a * (K a + 1)) +
          (2 * PP (size a) + PL (size a) * (L a (rest a) + 1) +
            (depth a + 1) * (W a (rest a) + 1) * RE a (rest a)))
        (fun a => (input a).length + PK (input a).length + QK a + depth a * (K a + 1) +
          (2 * PP (size a) + PL (size a) * (L a (rest a) + 1) + QE a (rest a))) := by
  let encK := encProd encBits encBits
  let encR := encProd input (encList encK)
  obtain ⟨PK, hPK, hkeys⟩ := keyRows_time_bound hn
    (rows := fun a => BitString.listRows (depth a) (keyCoins a)
      ((tape a).take (depth a * keyCoins a))) (by fun_prop)
  have hn' : ComputableInPolyTime (fun p : α × List (List Bool × List Bool) => n p.1)
      encR encUnary := by fun_prop
  have hcoins' : ComputableInPolyTime (fun p : α × List (List Bool × List Bool) => encCoins p.1)
      encR encUnary := by fun_prop
  have hcapacity' : ComputableInPolyTime
      (fun p : α × List (List Bool × List Bool) => capacity p.1) encR encUnary := by fun_prop
  obtain ⟨PL, hPL, hlinks⟩ := keyLinks_time_bound true hn' hcoins' hcapacity'
    (keys := fun p : α × List (List Bool × List Bool) =>
      (challengePk p.1, (p.2.headD ([], [])).2) :: p.2)
    (tape := fun p : α × List (List Bool × List Bool) =>
      ((tape p.1).drop (depth p.1 * keyCoins p.1)).take
        (depth p.1 * capacity p.1 * encCoins p.1)) (by fun_prop) (by fun_prop)
  have hpublic : ComputableInPolyTime
      (fun p : α × List (List Bool × List Bool) => (n p.1, challengePk p.1 :: p.2.map Prod.fst))
      encR (encProd encUnary (encList encBits)) := by fun_prop
  obtain ⟨TP, SP, hTP, hSP, hpublic⟩ := hpublic.exists_computableInO
  obtain ⟨cT, dT, hcT⟩ := hTP.exists_le
  obtain ⟨cS, dS, hcS⟩ := hSP.exists_le
  let PP := fun size => cT * (size + 1) ^ dT + cS * (size + 1) ^ dS
  have hPP : PolynomiallyBounded PP := by dsimp only [PP]; fun_prop
  have hpublic' : ComputableInO
      (fun p : α × List (List Bool × List Bool) => (n p.1, challengePk p.1 :: p.2.map Prod.fst))
      encR (encProd encUnary (encList encBits))
      (fun p => PP (encR p).length) (fun p => PP (encR p).length) := by
    apply hpublic.mono_le <;> intro p <;> dsimp only [PP] <;>
      have := hcT p <;> have := hcS p <;> omega
  refine ⟨PK, PL, PP, hPK, hPL, hPP, ?_⟩
  intro evaluateKey evaluateEncrypt TK SK TE SE hevaluateKey hevaluateEncrypt
    RK QK K RE QE L W hktime hkspace hklength hwidth hetime hespace helength
  have hkeys' := hkeys evaluateKey TK SK hevaluateKey RK QK K hktime hkspace hklength
  simp only [BitString.length_listRows] at hkeys'
  have hfirst := (ComputableInO.of_eq (encIn := input) (f := id) (fun _ => rfl)).prod hkeys'
  have hlinks' := hlinks evaluateEncrypt TE SE hevaluateEncrypt
    (fun p => RE p.1 p.2) (fun p => QE p.1 p.2) (fun p => L p.1 p.2) (fun p => W p.1 p.2)
    (fun p => hwidth p.1 p.2) (fun p => hetime p.1 p.2)
    (fun p => hespace p.1 p.2) (fun p => helength p.1 p.2)
  have hsecond := hpublic'.fst'.prod (hpublic'.snd'.prod hlinks')
  have hresult := hsecond.comp hfirst
  refine (hresult.mono 1 (fun a => ?_) (fun a => ?_)).of_enc_eq (fun _ => rfl)
  all_goals dsimp only [Function.comp_apply, id_eq, encR, encK]
  · simp only [List.tail_cons, List.length_zip, List.length_cons, List.length_map,
      BitString.length_listRows, Nat.min_eq_right (Nat.le_succ _)]
    omega
  · omega

end Cslib.Crypto.Homomorphic.Leveled
