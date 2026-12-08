/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.BGN
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The Boneh–Goh–Nissim scheme: checked instances

An ordinary `module` client of `CslibFrontier.Crypto.Computational.BGN`, with `G = GT = ZMod n`
and multiplication as the pairing.

* `toy15` (`n = 15`, `q₁ = 3`, `q₂ = 5`, `g = 1`): decryption is checked by `decide` on every
  message below `5` and every randomness; a product, a wrapped product and a 2-DNF formula with
  four variables are evaluated and decrypted.
* `toy21` (`n = 21`, `q₁ = 3`, `q₂ = 7`, `g = 2`, second generator `2 • g`): the same checks with
  a generator and an exponent other than `1`.
* Hypotheses are probed. Messages of at least `q₂` wrap around (`8 ↦ 3` mod `5`), and a
  3-clause all-true formula on `toy9` (`q₂ = 3`) wraps to `0` (`φ.length = q₂` boundary). With a
  generator of order `3` every message decrypts to `0` (`lowOrder15`), and with the zero pairing
  every product does (`zeroPairing15`), so the order hypotheses of `decrypt_enc` and
  `decryptT_encT` cannot be dropped (`toy15` satisfies both injectivity hypotheses). The factor
  `q₂` does not remove the blinding term, so it is not a decryption key.
* Coprimality of the two factors is not needed for correctness: `toy9` has `q₁ = q₂ = 3` and
  decrypts every message.
-/

public section

namespace CslibFrontierTests.Crypto.BGN

open Cslib.Crypto.BGN

/-! ### `n = 15` -/

/-- `n = 15 = 3 * 5` with `g = 1`, so `h = 5`, `gT = 1` and `hT = 5`. -/
def toy15 : Params 15 (ZMod 15) (ZMod 15) where
  q₁ := 3
  q₂ := 5
  mul_eq := rfl
  g := 1
  a := 1
  pair := LinearMap.mul (ZMod 15) (ZMod 15)

example : toy15.h = 5 ∧ toy15.gT = 1 ∧ toy15.hT = 5 := by decide

/-- Every message below `5` is recovered, for every randomness. -/
example : ∀ (m : Fin 5) (r : ZMod 15),
    (toy15.decrypt (toy15.enc m.val r)).map Fin.val = some m.val := by
  decide

/-- The sum of encryptions of `2` and `1` decrypts to `3`. -/
example : (toy15.decrypt (toy15.enc 2 7 + toy15.enc 1 11)).map Fin.val = some 3 := by decide

/-- The product of encryptions of `2` and `2` decrypts to `4`, and the product of encryptions of
`2` and `3` to `6 % 5 = 1`: products wrap around too. -/
example :
    (toy15.decryptT (toy15.mul (toy15.enc 2 7) (toy15.enc 2 13) 4)).map Fin.val = some 4 ∧
      (toy15.decryptT (toy15.mul (toy15.enc 2 7) (toy15.enc 3 11) 4)).map Fin.val = some 1 := by
  decide

/-- The formula `(x₀ ∧ x₁) ∨ (x₂ ∧ ¬x₃) ∨ (¬x₀ ∧ x₃)`. -/
def formula : List (Clause (Fin 4)) :=
  [⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨2, true⟩, ⟨3, false⟩⟩, ⟨⟨0, false⟩, ⟨3, true⟩⟩]

/-- An assignment satisfying the first two clauses. -/
def twoClauses : Fin 4 → Bool := ![true, true, true, false]

/-- An assignment satisfying no clause. -/
def noClause : Fin 4 → Bool := ![false, true, false, false]

/-- Randomness of the four input ciphertexts. -/
def inputRand : Fin 4 → ZMod 15 := ![3, 14, 8, 6]

example : satisfiedCount formula twoClauses = 2 ∧ satisfiedCount formula noClause = 0 := by
  decide

/-- Evaluating `formula` on encrypted bits and decrypting counts the satisfied clauses: `2` for
`twoClauses` and `0`, so the formula is false, for `noClause`. -/
example :
    (toy15.decryptT (toy15.evalDNF formula
        (fun i => toy15.enc ((twoClauses i).toNat : ZMod 15) (inputRand i)) 9)).map Fin.val =
        some 2 ∧
      (toy15.decryptT (toy15.evalDNF formula
        (fun i => toy15.enc ((noClause i).toNat : ZMod 15) (inputRand i)) 9)).map Fin.val =
        some 0 := by
  decide

/-- Non-vacuity of the generator order hypotheses on `toy15`. -/
theorem toy15_g_injective : Function.Injective fun x : ZMod 15 => x • toy15.g := by decide

theorem toy15_gT_injective : Function.Injective fun x : ZMod 15 => x • toy15.gT := by decide

/-- A message of at least `q₂ = 5` wraps around modulo `q₂`: `8 ↦ 3`. -/
example : (toy15.decrypt (toy15.enc 8 7)).map Fin.val = some 3 := by decide

/-- The factor `q₂ = 5` is not a decryption key: multiplying by it does not remove the blinding
term, while `q₁ = 3` does. -/
example :
    (5 : ZMod 15) • toy15.enc 1 1 ≠ (5 : ZMod 15) • toy15.enc 1 0 ∧
      (3 : ZMod 15) • toy15.enc 1 1 = (3 : ZMod 15) • toy15.enc 1 0 := by
  decide

/-! ### The order hypotheses are needed -/

/-- `toy15` with the generator `5`, of order `3`: then `q₁ • g = 0`. -/
def lowOrder15 : Params 15 (ZMod 15) (ZMod 15) :=
  { toy15 with g := 5 }

/-- With a generator of order `3`, the hypothesis of `decrypt_enc` fails and every message
decrypts to `0`. -/
example :
    ¬ Function.Injective (fun x : ZMod 15 => x • lowOrder15.g) ∧
      ∀ (m : Fin 5) (r : ZMod 15),
        (lowOrder15.decrypt (lowOrder15.enc m.val r)).map Fin.val = some 0 := by
  decide

/-- `toy15` with the zero pairing. -/
def zeroPairing15 : Params 15 (ZMod 15) (ZMod 15) :=
  { toy15 with pair := 0 }

/-- With the zero pairing, source decryption still works, the hypothesis of `decryptT_encT`
fails, and the product of encryptions of `1` and `1` decrypts to `0`. -/
example :
    (zeroPairing15.decrypt (zeroPairing15.enc 1 7)).map Fin.val = some 1 ∧
      ¬ Function.Injective (fun x : ZMod 15 => x • zeroPairing15.gT) ∧
      (zeroPairing15.decryptT
        (zeroPairing15.mul (zeroPairing15.enc 1 7) (zeroPairing15.enc 1 2) 4)).map Fin.val =
        some 0 := by
  decide

/-! ### `n = 21` with a generator and an exponent other than `1` -/

/-- `n = 21 = 3 * 7` with `g = 2` and second generator `2 • g`, so `h = 7`, `gT = 4` and
`hT = 14`. -/
def toy21 : Params 21 (ZMod 21) (ZMod 21) where
  q₁ := 3
  q₂ := 7
  mul_eq := rfl
  g := 2
  a := 2
  pair := LinearMap.mul (ZMod 21) (ZMod 21)

example : toy21.h = 7 ∧ toy21.gT = 4 ∧ toy21.hT = 14 := by decide

example : ∀ (m : Fin 7) (r : ZMod 21),
    (toy21.decrypt (toy21.enc m.val r)).map Fin.val = some m.val := by
  decide

/-- `2 * 3 = 6` is below `q₂ = 7` and is recovered; `3 * 5 = 15` wraps to `1`. -/
example :
    (toy21.decryptT (toy21.mul (toy21.enc 2 19) (toy21.enc 3 5) 11)).map Fin.val = some 6 ∧
      (toy21.decryptT (toy21.mul (toy21.enc 3 19) (toy21.enc 5 5) 11)).map Fin.val = some 1 := by
  decide

/-- The explicit randomness of `pair_enc_enc`, with the term from `a * q₂ = 14`, on concrete
values. -/
example :
    toy21.pair (toy21.enc 2 19) (toy21.enc 3 5) =
      toy21.encT 6 (2 * 5 + 19 * 3 + 2 * 7 * 19 * 5) := by
  decide

/-! ### Coprime factors are not needed for correctness -/

/-- `n = 9 = 3 * 3`: the two factors are equal. -/
def toy9 : Params 9 (ZMod 9) (ZMod 9) where
  q₁ := 3
  q₂ := 3
  mul_eq := rfl
  g := 1
  a := 1
  pair := LinearMap.mul (ZMod 9) (ZMod 9)

/-- Three-clause 2-DNF formula matching `toy9.q₂ = 3`. -/
private def formula3 : List (Clause (Fin 3)) :=
  [⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨0, true⟩, ⟨2, true⟩⟩, ⟨⟨1, true⟩, ⟨2, true⟩⟩]

/-- All-true assignment for `formula3`. -/
private def allTrue3 : Fin 3 → Bool := ![true, true, true]

/-- Decryption and the homomorphic product are correct although `gcd q₁ q₂ = 3`; however, when
`φ.length = toy9.q₂ = 3` and all three clauses hold, `decryptT` wraps `3 % 3` to `0`. -/
example :
    (∀ (m : Fin 3) (r : ZMod 9), (toy9.decrypt (toy9.enc m.val r)).map Fin.val = some m.val) ∧
      (toy9.decryptT (toy9.mul (toy9.enc 2 4) (toy9.enc 1 7) 5)).map Fin.val = some 2 ∧
      formula3.length = toy9.q₂ ∧
      (∀ c ∈ formula3, c.holds allTrue3 = true) ∧
      (toy9.decryptT (toy9.evalDNF formula3
        (fun i => toy9.enc ((allTrue3 i).toNat : ZMod 9) 4) 5)).map Fin.val = some 0 := by
  decide

end CslibFrontierTests.Crypto.BGN
