/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates
public import CslibFrontier.Crypto.Primitives.Garbling.WRK17.AuthBit
import CslibFrontier.Computability.Circuit.Program

/-!
# WRK '17 Authenticated Garbling Protocol

Authenticated garbling and evaluation over `Cslib.Circuits.Circuit HalfGates.signature n m`
(arbitrary `n`-input, `m`-output XOR/AND circuits) following Wang, Ranellucci, and Katz
[WangRanellucciKatz2017].

Wire labels and authenticated masks are indexed by `Cslib.Circuits.Wire n C.size`. Honest
preprocessing (`Preproc.Valid`) assigns each wire a Free-XOR zero-label `L0` and authenticated
mask `wireMask`, enforces Free-XOR linearity at XOR gates, and supplies authenticated product
masks `andProd` at AND gates. Each AND gate row `(g, α, β)` encrypts the authenticated share
`andRowAuthBit` of `((α ⊕ λ_u) ∧ (β ⊕ λ_v)) ⊕ λ_w` together with `L_{w, sA} + keyA` under a
tweakable hash pad `H g α β L_u L_v` (`garbleTable`, `garble`).

Evaluator `B` checks Garbler `A`'s input and output mask openings, evaluates every gate in
topological order via `IsLocal` iteration (`evalWires`, `evalAllWires`, `eval`), and aborts
(`none`) if any IT-MAC verification check fails. The unverified deterministic trace (`trace`)
agrees with `evalAllWires` whenever all AND-gate IT-MAC checks pass (`evalAllWires_eq_some_iff`).

## Main definitions

* `Cslib.Crypto.Garbling.WRK17.Row`: encrypted/decrypted AND-gate garbled row `(bit, mac, label)`.
* `Cslib.Crypto.Garbling.WRK17.WireState`: active wire state `(maskedBit, label)`.
* `Cslib.Crypto.Garbling.WRK17.Preproc`, `.Valid`, `.rekeyB`, `.andRowAuthBit`, `.mkHonest`:
  authenticated preprocessing material and its validity invariant.
* `Cslib.Crypto.Garbling.WRK17.Garbled`, `.garbleTable`, `.garble`, `.inputLabels`: authenticated
  garbled circuit and active input labels.
* `Cslib.Crypto.Garbling.WRK17.evalAndGate`, `.gateEval`, `.gateDet`, `.gateMacOk`: single-gate
  evaluation and IT-MAC verification.
* `Cslib.Crypto.Garbling.WRK17.trace`, `.evalWires`, `.evalAllWires`, `.eval`: unverified trace
  and full WRK '17 evaluator with abort.

## Main results

* `Cslib.Crypto.Garbling.WRK17.Row.xor_involutive`: row masking is an involution in char `2`.
* `Cslib.Crypto.Garbling.WRK17.Preproc.rekeyB_valid`, `.andRowAuthBit_valid`,
  `.andRowAuthBit_secret`, `.andRowAuthBit_rekeyB`, `.mkHonest_valid`: preprocessing invariants.
* `Cslib.Crypto.Garbling.WRK17.trace_input`, `Cslib.Crypto.Garbling.WRK17.trace_gate`,
  `Cslib.Crypto.Garbling.WRK17.isLocal_evalStepOpt`: wire-level equations for `trace` and
  locality of verified evaluation on `Circuit HalfGates.signature n m`.
* `Cslib.Crypto.Garbling.WRK17.evalAllWires_eq_some_iff`: exact characterization of non-aborting
  gate evaluation in terms of `trace` and `gateMacOk`.

## References

* [X. Wang, S. Ranellucci, J. Katz, *Authenticated Garbling and Efficient Maliciously Secure
  Two-Party Computation*][WangRanellucciKatz2017]
* [V. Kolesnikov, T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008]
-/

@[expose] public section

namespace Cslib.Crypto.Garbling.WRK17

open Cslib.Circuits

/-! ### Garbled Rows, Wire States, and Hash Oracle -/

/-- One garbled-table row `(bit, mac, label)` carrying an encrypted share bit, IT-MAC tag, and
masked wire label. -/
@[ext]
structure Row (F : Type*) where
  /-- Masked/encrypted share bit `sA`. -/
  bit : Bool
  /-- Masked/encrypted IT-MAC tag `macA`. -/
  mac : F
  /-- Masked/encrypted output wire label payload. -/
  label : F
  deriving DecidableEq

/-- Componentwise XOR masking/unmasking of a garbled row under `pad`. -/
def Row.xor {F : Type*} [Add F] (pad row : Row F) : Row F where
  bit := row.bit ^^ pad.bit
  mac := row.mac + pad.mac
  label := row.label + pad.label

/-- In characteristic `2`, masking by `pad` is an involution on `Row F`. -/
theorem Row.xor_involutive {F : Type*} [Ring F] [CharP F 2] (pad row : Row F) :
    pad.xor (pad.xor row) = row := by
  ext
  · simp [Row.xor]
  · simp [Row.xor, add_assoc, CharTwo.add_self_eq_zero]
  · simp [Row.xor, add_assoc, CharTwo.add_self_eq_zero]

/-- Active wire state `(maskedBit, label)` held by Evaluator `B` during circuit evaluation. -/
@[ext]
structure WireState (F : Type*) where
  /-- Masked wire bit `z_w = v_w ⊕ λ_w`. -/
  maskedBit : Bool
  /-- Active Free-XOR wire label `L_{w, z_w}`. -/
  label : F
  deriving DecidableEq

/-- Seed data `(rA, rB, macA, keyA)` for initializing a wire mask in `Preproc.mkHonest`. -/
@[ext]
structure MaskSeed (F : Type*) where
  /-- Garbler `A`'s mask share. -/
  rA : Bool
  /-- Evaluator `B`'s mask share. -/
  rB : Bool
  /-- Garbler `A`'s IT-MAC tag. -/
  macA : F
  /-- Garbler `A`'s local MAC key. -/
  keyA : F
  deriving DecidableEq

/-- Seed data `(rA, macA, keyA)` for initializing an AND-product mask in `Preproc.mkHonest`. -/
@[ext]
structure AndSeed (F : Type*) where
  /-- Garbler `A`'s share of the product mask. -/
  rA : Bool
  /-- Garbler `A`'s IT-MAC tag. -/
  macA : F
  /-- Garbler `A`'s local MAC key. -/
  keyA : F
  deriving DecidableEq

/-- Tweakable hash oracle `H g α β Lu Lv : Row F` masking row `(α, β)` of gate `g`. -/
abbrev Hash (s : ℕ) (F : Type*) := Fin s → Bool → Bool → F → F → Row F

/-! ### WRK '17 Preprocessing and Authenticated AND-Gate Rows -/

/-- WRK '17 preprocessing material for a circuit with `n` inputs and `s` gates: global MAC keys
`(ΔA, ΔB)`, Free-XOR zero-labels `L0`, authenticated wire masks `wireMask`, and authenticated
AND-triple product masks `andProd`. -/
structure Preproc (n s : ℕ) (F : Type*) where
  /-- Garbler `A`'s global MAC key and Free-XOR offset `ΔA`. -/
  ΔA : F
  /-- Evaluator `B`'s global MAC key `ΔB`. -/
  ΔB : F
  /-- Free-XOR zero-label `L_{w, 0}` for each wire `w`. -/
  L0 : Wire n s → F
  /-- Authenticated wire mask `[λ_w]` for each wire `w`. -/
  wireMask : Wire n s → AuthBit F
  /-- Authenticated product mask `[λ_u ∧ λ_v]` for each AND gate `g`. -/
  andProd : Fin s → AuthBit F

namespace Preproc

/-- Validity invariant of WRK '17 preprocessing `P` for an XOR/AND circuit `C`. -/
structure Valid {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (P : Preproc n C.size F) : Prop where
  /-- Every wire mask is a valid authenticated bit under `(ΔA, ΔB)`. -/
  wireMask_valid : ∀ w : Wire n C.size, (P.wireMask w).Valid P.ΔA P.ΔB
  /-- Every XOR gate obeys Free-XOR zero-label linearity. -/
  xor_L0 : ∀ g : Fin C.size, HalfGates.op C g = .xor →
    P.L0 (.gate g) = P.L0 (HalfGates.left C g) + P.L0 (HalfGates.right C g)
  /-- Every XOR gate obeys authenticated wire-mask linearity. -/
  xor_wireMask : ∀ g : Fin C.size, HalfGates.op C g = .xor →
    P.wireMask (.gate g) =
      (P.wireMask (HalfGates.left C g)).xor (P.wireMask (HalfGates.right C g))
  /-- Every AND gate has a valid authenticated product mask. -/
  andProd_valid : ∀ g : Fin C.size, HalfGates.op C g = .and →
    (P.andProd g).Valid P.ΔA P.ΔB
  /-- Every AND gate's product mask authenticates `λ_u ∧ λ_v`. -/
  andProd_secret : ∀ g : Fin C.size, HalfGates.op C g = .and →
    (P.andProd g).secret =
      ((P.wireMask (HalfGates.left C g)).secret && (P.wireMask (HalfGates.right C g)).secret)

/-- Re-key Evaluator `B`'s global key to `ΔB'`, leaving Garbler `A`'s view and `(rB, macB)`
unchanged. -/
def rekeyB {n s : ℕ} {F : Type*} [Add F] [Zero F]
    (P : Preproc n s F) (ΔB' : F) : Preproc n s F where
  ΔA := P.ΔA
  ΔB := ΔB'
  L0 := P.L0
  wireMask w := (P.wireMask w).rekeyB ΔB'
  andProd g := (P.andProd g).rekeyB ΔB'

/-- Re-keying valid preprocessing `P` to any `ΔB'` preserves `Valid C`. -/
theorem rekeyB_valid {n m : ℕ} {F : Type*} [Ring F] [CharP F 2]
    {C : Circuit HalfGates.signature n m} {P : Preproc n C.size F}
    (hP : P.Valid C) (ΔB' : F) : (P.rekeyB ΔB').Valid C where
  wireMask_valid w := AuthBit.rekeyB_valid (hP.wireMask_valid w) ΔB'
  xor_L0 g hxor := hP.xor_L0 g hxor
  xor_wireMask g hxor := by
    simp only [rekeyB, hP.xor_wireMask g hxor, AuthBit.rekeyB_xor]
  andProd_valid g hand := AuthBit.rekeyB_valid (hP.andProd_valid g hand) ΔB'
  andProd_secret g hand := hP.andProd_secret g hand

/-- Authenticated bit for the AND-gate row bit
`s_{α, β} = (α ∧ β) ⊕ (α ∧ λ_v) ⊕ (β ∧ λ_u) ⊕ λ_uv ⊕ λ_w`. -/
def andRowAuthBit {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (P : Preproc n C.size F) (g : Fin C.size)
    (α β : Bool) : AuthBit F :=
  let u := HalfGates.left C g
  let v := HalfGates.right C g
  let w : Wire n C.size := .gate g
  ((((P.wireMask v).scale α).xor ((P.wireMask u).scale β)).xor
    ((P.andProd g).xor (P.wireMask w))).xorConst P.ΔB (α && β)

theorem andRowAuthBit_valid {n m : ℕ} {F : Type*} [Ring F] [CharP F 2]
    {C : Circuit HalfGates.signature n m} {P : Preproc n C.size F}
    (hP : P.Valid C) {g : Fin C.size} (hand : HalfGates.op C g = .and) (α β : Bool) :
    (P.andRowAuthBit C g α β).Valid P.ΔA P.ΔB :=
  AuthBit.xorConst_valid (α && β)
    (AuthBit.xor_valid
      (AuthBit.xor_valid
        (AuthBit.scale_valid α (hP.wireMask_valid _))
        (AuthBit.scale_valid β (hP.wireMask_valid _)))
      (AuthBit.xor_valid (hP.andProd_valid g hand) (hP.wireMask_valid _)))

theorem andRowAuthBit_secret {n m : ℕ} {F : Type*} [Add F] [Zero F]
    {C : Circuit HalfGates.signature n m} {P : Preproc n C.size F}
    (hP : P.Valid C) {g : Fin C.size} (hand : HalfGates.op C g = .and) (α β : Bool) :
    (P.andRowAuthBit C g α β).secret =
      (((α ^^ (P.wireMask (HalfGates.left C g)).secret) &&
        (β ^^ (P.wireMask (HalfGates.right C g)).secret)) ^^
        (P.wireMask (.gate g)).secret) := by
  simp only [andRowAuthBit, AuthBit.secret_xorConst, AuthBit.secret_xor, AuthBit.secret_scale,
    hP.andProd_secret g hand]
  generalize (P.wireMask (HalfGates.left C g)).secret = lu
  generalize (P.wireMask (HalfGates.right C g)).secret = lv
  generalize (P.wireMask (.gate g)).secret = lw
  cases α <;> cases β <;> cases lu <;> cases lv <;> cases lw <;> rfl

theorem andRowAuthBit_rekeyB {n m : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (C : Circuit HalfGates.signature n m) (P : Preproc n C.size F) (g : Fin C.size)
    (α β : Bool) (ΔB' : F) :
    (P.rekeyB ΔB').andRowAuthBit C g α β = (P.andRowAuthBit C g α β).rekeyB ΔB' := by
  simp only [andRowAuthBit, rekeyB, AuthBit.rekeyB_xorConst, AuthBit.rekeyB_xor,
    AuthBit.rekeyB_scale]

/-- One local propagation round for Free-XOR zero-labels in `mkHonest`. -/
def mkHonestL0Step {n m : ℕ} {F : Type*} [Add F]
    (C : Circuit HalfGates.signature n m) (baseL0 : Wire n C.size → F)
    (prev : Wire n C.size → F) : Wire n C.size → F :=
  Wire.elim (fun i => baseL0 (.input i)) fun g =>
    if HalfGates.op C g = .xor then
      prev (HalfGates.left C g) + prev (HalfGates.right C g)
    else
      baseL0 (.gate g)

/-- One local propagation round for authenticated wire masks in `mkHonest`. -/
def mkHonestMaskStep {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (ΔA ΔB : F)
    (baseMask : Wire n C.size → MaskSeed F)
    (prev : Wire n C.size → AuthBit F) : Wire n C.size → AuthBit F :=
  Wire.elim
    (fun i =>
      let m := baseMask (.input i)
      AuthBit.mkValid ΔA ΔB m.rA m.rB m.macA m.keyA)
    fun g =>
      if HalfGates.op C g = .xor then
        (prev (HalfGates.left C g)).xor (prev (HalfGates.right C g))
      else
        let m := baseMask (.gate g)
        AuthBit.mkValid ΔA ΔB m.rA m.rB m.macA m.keyA

private theorem isLocal_mkHonestL0Step {n m : ℕ} {F : Type*} [Add F]
    (C : Circuit HalfGates.signature n m) (baseL0 : Wire n C.size → F) :
    IsLocal (mkHonestL0Step C baseL0) := by
  intro A B w h
  cases w with
  | input i => rfl
  | gate g =>
    simp only [mkHonestL0Step, Wire.elim_gate]
    split_ifs
    · rw [h _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_left_lt C g),
        h _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_right_lt C g)]
    · rfl

private theorem isLocal_mkHonestMaskStep {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (ΔA ΔB : F)
    (baseMask : Wire n C.size → MaskSeed F) :
    IsLocal (mkHonestMaskStep C ΔA ΔB baseMask) := by
  intro A B w h
  cases w with
  | input i => rfl
  | gate g =>
    simp only [mkHonestMaskStep, Wire.elim_gate]
    split_ifs
    · rw [h _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_left_lt C g),
        h _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_right_lt C g)]
    · rfl

/-- Honest preprocessing constructor for any XOR/AND circuit `C`. -/
def mkHonest {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (ΔA ΔB : F)
    (baseL0 : Wire n C.size → F)
    (baseMask : Wire n C.size → MaskSeed F)
    (baseAnd : Fin C.size → AndSeed F) : Preproc n C.size F :=
  let L0 := (mkHonestL0Step C baseL0)^[n + C.size] baseL0
  let wireMask := (mkHonestMaskStep C ΔA ΔB baseMask)^[n + C.size] fun w =>
    let s := baseMask w
    AuthBit.mkValid ΔA ΔB s.rA s.rB s.macA s.keyA
  let andProd g :=
    let a := baseAnd g
    AuthBit.mkValid ΔA ΔB a.rA
      (a.rA ^^ ((wireMask (HalfGates.left C g)).secret &&
        (wireMask (HalfGates.right C g)).secret))
      a.macA a.keyA
  { ΔA, ΔB, L0, wireMask, andProd }

/-- `mkHonest` always yields valid WRK '17 preprocessing for any circuit `C`. -/
theorem mkHonest_valid {n m : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (C : Circuit HalfGates.signature n m) (ΔA ΔB : F)
    (baseL0 : Wire n C.size → F)
    (baseMask : Wire n C.size → MaskSeed F)
    (baseAnd : Fin C.size → AndSeed F) :
    (mkHonest C ΔA ΔB baseL0 baseMask baseAnd).Valid C := by
  set P := mkHonest C ΔA ΔB baseL0 baseMask baseAnd
  have hL0Fix : mkHonestL0Step C baseL0 P.L0 = P.L0 :=
    (isLocal_mkHonestL0Step C baseL0).isFixed_iterate baseL0
  have hMaskFix : mkHonestMaskStep C ΔA ΔB baseMask P.wireMask = P.wireMask :=
    (isLocal_mkHonestMaskStep C ΔA ΔB baseMask).isFixed_iterate _
  have hMaskValid : ∀ w : Wire n C.size, (P.wireMask w).Valid ΔA ΔB := by
    refine C.program.wire_induction (fun i => ?_) (fun g ih => ?_)
    · rw [← congrFun hMaskFix (.input i)]
      exact AuthBit.mkValid_valid ΔA ΔB _ _ _ _
    · rw [← congrFun hMaskFix (.gate g)]
      simp only [mkHonestMaskStep, Wire.elim_gate]
      split_ifs
      · exact AuthBit.xor_valid (ih 0) (ih 1)
      · exact AuthBit.mkValid_valid ΔA ΔB _ _ _ _
  refine ⟨hMaskValid, fun g hxor => ?_, fun g hxor => ?_, fun g _ => ?_, fun g _ => ?_⟩
  · have h := congrFun hL0Fix (.gate g)
    simpa [mkHonestL0Step, Wire.elim_gate, hxor] using h.symm
  · have h := congrFun hMaskFix (.gate g)
    simpa [mkHonestMaskStep, Wire.elim_gate, hxor] using h.symm
  · exact AuthBit.mkValid_valid ΔA ΔB _ _ _ _
  · simp [P, mkHonest, AuthBit.secret_mkValid]

end Preproc

/-! ### Garbling, Single-Gate Evaluation, and Full Evaluator -/

/-- Honest plaintext garbled row for an AND gate:
`(sA, macA, L_{w, 0} + (if sA then ΔA else 0) + keyA)`. -/
def honestAndPlain {F : Type*} [Add F] [Zero F]
    (L0w ΔA : F) (rowBit : AuthBit F) : Row F where
  bit := rowBit.rA
  mac := rowBit.macA
  label := label L0w ΔA rowBit.rA + rowBit.keyA

/-- Honest WRK '17 encrypted garbled table. -/
def garbleTable {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F) (P : Preproc n C.size F) :
    Fin C.size → Bool → Bool → Row F :=
  fun g α β =>
    let pad := H g α β (label (P.L0 (HalfGates.left C g)) P.ΔA α)
      (label (P.L0 (HalfGates.right C g)) P.ΔA β)
    pad.xor (honestAndPlain (P.L0 (.gate g)) P.ΔA (P.andRowAuthBit C g α β))

/-- A WRK '17 authenticated garbled circuit message sent from Garbler `A` to Evaluator `B`. -/
structure Garbled (n m s : ℕ) (F : Type*) where
  /-- Claimed openings `(λA_i, macA_i)` of Garbler `A`'s input wire mask shares. -/
  inOpen : Fin n → Opening F
  /-- Encrypted garbled rows indexed by `(g, α, β)`. -/
  table : Fin s → Bool → Bool → Row F
  /-- Claimed openings `(λA_o, macA_o)` of Garbler `A`'s output wire mask shares. -/
  outOpen : Fin m → Opening F

/-- Honest WRK '17 garbling of circuit `C` (independent of input `x`). -/
def garble {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F) (P : Preproc n C.size F) :
    Garbled n m C.size F where
  inOpen i := (P.wireMask (.input i)).openA
  table := garbleTable C H P
  outOpen o := (P.wireMask (C.outputs o)).openA

/-- Honest active input wire labels `L_{i, x_i ⊕ λ_i}` for input `x`. -/
def inputLabels {n s : ℕ} {F : Type*} [Add F] [Zero F]
    (P : Preproc n s F) (x : Fin n → Bool) : Fin n → F :=
  fun i => label (P.L0 (.input i)) P.ΔA (x i ^^ (P.wireMask (.input i)).secret)

/-- Evaluator `B`'s single-AND-gate decryption and IT-MAC verification. -/
def evalAndGate {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (ΔB : F) (rowBit : AuthBit F) (pad ct : Row F) : Option (WireState F) :=
  let dec := pad.xor ct
  if (⟨dec.bit, dec.mac⟩ : Opening F).verifies rowBit ΔB then
    some ⟨dec.bit ^^ rowBit.rB, dec.label + rowBit.macB⟩
  else
    none

/-- Evaluate a single gate `g` of `C` given active input wire states `wu, wv`. -/
def gateEval {n m : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F) (P : Preproc n C.size F)
    (table : Fin C.size → Bool → Bool → Row F)
    (g : Fin C.size) (wu wv : WireState F) : Option (WireState F) :=
  if HalfGates.op C g = .xor then
    some ⟨wu.maskedBit ^^ wv.maskedBit, wu.label + wv.label⟩
  else
    let rowBit := P.andRowAuthBit C g wu.maskedBit wv.maskedBit
    evalAndGate P.ΔB rowBit
      (H g wu.maskedBit wv.maskedBit wu.label wv.label)
      (table g wu.maskedBit wv.maskedBit)

/-- Unverified single-gate step computing `(z_w, L_w)` without the `ΔB`-dependent MAC check. -/
def gateDet {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F) (P : Preproc n C.size F)
    (table : Fin C.size → Bool → Bool → Row F)
    (g : Fin C.size) (wu wv : WireState F) : WireState F :=
  if HalfGates.op C g = .xor then
    ⟨wu.maskedBit ^^ wv.maskedBit, wu.label + wv.label⟩
  else
    let rowBit := P.andRowAuthBit C g wu.maskedBit wv.maskedBit
    let dec := (H g wu.maskedBit wv.maskedBit wu.label wv.label).xor
      (table g wu.maskedBit wv.maskedBit)
    ⟨dec.bit ^^ rowBit.rB, dec.label + rowBit.macB⟩

/-- Gate-level IT-MAC verification check (`true` for XOR gates; MAC check for AND gates). -/
def gateMacOk {n m : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F) (P : Preproc n C.size F)
    (table : Fin C.size → Bool → Bool → Row F)
    (g : Fin C.size) (wu wv : WireState F) : Bool :=
  if HalfGates.op C g = .xor then
    true
  else
    let rowBit := P.andRowAuthBit C g wu.maskedBit wv.maskedBit
    let dec := (H g wu.maskedBit wv.maskedBit wu.label wv.label).xor
      (table g wu.maskedBit wv.maskedBit)
    decide ((⟨dec.bit, dec.mac⟩ : Opening F).verifies rowBit P.ΔB)

private theorem gateEval_eq_ite {n m : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F) (P : Preproc n C.size F)
    (table : Fin C.size → Bool → Bool → Row F)
    (g : Fin C.size) (wu wv : WireState F) :
    gateEval C H P table g wu wv =
      if gateMacOk C H P table g wu wv then
        some (gateDet C H P table g wu wv)
      else none := by
  unfold gateEval gateMacOk gateDet
  by_cases h : HalfGates.op C g = .xor
  · simp [h]
  · simp only [h, ↓reduceIte, evalAndGate, decide_eq_true_eq]

/-- Initial masked input wire state `(z_i, L_i)` computed by Evaluator `B`. -/
def initWire {n m s : ℕ} {F : Type*}
    (P : Preproc n s F) (G : Garbled n m s F)
    (inLabels : Fin n → F) (x : Fin n → Bool) (i : Fin n) : WireState F where
  maskedBit := x i ^^ ((G.inOpen i).bit ^^ (P.wireMask (.input i)).rB)
  label := inLabels i

/-- One unverified evaluation round over all wires of `C`. -/
def traceStep {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool)
    (wires : Wire n C.size → WireState F) : Wire n C.size → WireState F :=
  Wire.elim (initWire P G inLabels x) fun g =>
    gateDet C H P G.table g (wires (HalfGates.left C g)) (wires (HalfGates.right C g))

/-- Unverified evaluation is a local labelling round on `C`. -/
private theorem isLocal_traceStep {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool) :
    IsLocal (traceStep C H P G inLabels x) := by
  intro A B w h
  cases w with
  | input i => rfl
  | gate g =>
    simp only [traceStep, Wire.elim_gate]
    rw [h _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_left_lt C g),
      h _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_right_lt C g)]

/-- Deterministic unverified wire trace `(z_w, L_w)` on all wires of `C`. -/
def trace {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool) : Wire n C.size → WireState F :=
  (traceStep C H P G inLabels x)^[n + C.size] fun _ => ⟨false, 0⟩

@[simp]
theorem trace_input {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool) (i : Fin n) :
    trace C H P G inLabels x (.input i) = initWire P G inLabels x i :=
  (congrFun ((isLocal_traceStep C H P G inLabels x).isFixed_iterate _) (.input i)).symm

theorem trace_gate {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool) (g : Fin C.size) :
    trace C H P G inLabels x (.gate g) =
      gateDet C H P G.table g
        (trace C H P G inLabels x (HalfGates.left C g))
        (trace C H P G inLabels x (HalfGates.right C g)) :=
  (congrFun ((isLocal_traceStep C H P G inLabels x).isFixed_iterate _) (.gate g)).symm

/-- One verified evaluation round returning `Option (WireState F)` per wire. -/
def evalStepOpt {n m : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool)
    (wires : Wire n C.size → Option (WireState F)) : Wire n C.size → Option (WireState F) :=
  Wire.elim (fun i => some (initWire P G inLabels x i)) fun g =>
    (wires (HalfGates.left C g)).bind fun wu =>
      (wires (HalfGates.right C g)).bind fun wv =>
        gateEval C H P G.table g wu wv

/-- Verified evaluation is a local labelling round on `C`. -/
theorem isLocal_evalStepOpt {n m : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool) :
    IsLocal (evalStepOpt C H P G inLabels x) := by
  intro A B w h
  cases w with
  | input i => rfl
  | gate g =>
    simp only [evalStepOpt, Wire.elim_gate]
    rw [h _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_left_lt C g),
      h _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_right_lt C g)]

/-- Per-wire verified evaluation computed by `n + C.size` local rounds. -/
def evalWires {n m : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool) : Wire n C.size → Option (WireState F) :=
  (evalStepOpt C H P G inLabels x)^[n + C.size] fun _ => none

/-- Whole-circuit verified wire evaluation: returns `some wires` iff every gate's IT-MAC check
succeeds, and `none` otherwise. -/
def evalAllWires {n m : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool) : Option (Wire n C.size → WireState F) :=
  let ws := evalWires C H P G inLabels x
  if h : ∀ w : Wire n C.size, (ws w).isSome then
    some fun w => (ws w).get (h w)
  else
    none

/-- Full WRK '17 evaluator with input/gate/output IT-MAC verification and abort (`none`). -/
def eval {n m : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool) : Option (Fin m → Bool) :=
  if (∀ i : Fin n, (G.inOpen i).verifies (P.wireMask (.input i)) P.ΔB) ∧
     (∀ o : Fin m, (G.outOpen o).verifies (P.wireMask (C.outputs o)) P.ΔB) then
    (evalAllWires C H P G inLabels x).map fun wires o =>
      (wires (C.outputs o)).maskedBit ^^
        ((G.outOpen o).bit ^^ (P.wireMask (C.outputs o)).rB)
  else
    none

/-- Exact characterization of `evalAllWires` returning `some wires`: every AND gate passes its
IT-MAC check along `trace`, and `wires = trace`. -/
theorem evalAllWires_eq_some_iff {n m : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc n C.size F) (G : Garbled n m C.size F)
    (inLabels : Fin n → F) (x : Fin n → Bool) (wires : Wire n C.size → WireState F) :
    evalAllWires C H P G inLabels x = some wires ↔
      (∀ g : Fin C.size, HalfGates.op C g = .and →
        gateMacOk C H P G.table g
          (trace C H P G inLabels x (HalfGates.left C g))
          (trace C H P G inLabels x (HalfGates.right C g)) = true) ∧
      wires = trace C H P G inLabels x := by
  have hfix : evalStepOpt C H P G inLabels x (evalWires C H P G inLabels x) =
      evalWires C H P G inLabels x :=
    (isLocal_evalStepOpt C H P G inLabels x).isFixed_iterate (fun _ => none)
  constructor
  · intro h
    unfold evalAllWires at h
    dsimp only at h
    split_ifs at h with hsome
    injection h with hwires
    have hwireEq : ∀ w : Wire n C.size,
        evalWires C H P G inLabels x w = some (trace C H P G inLabels x w) := by
      refine C.program.wire_induction (fun i => ?_) (fun g ih => ?_)
      · rw [← congrFun hfix (.input i), trace_input]
        rfl
      · have hgate := (congrFun hfix (.gate g)).symm
        have hL : evalWires C H P G inLabels x (HalfGates.left C g) =
            some (trace C H P G inLabels x (HalfGates.left C g)) := ih 0
        have hR : evalWires C H P G inLabels x (HalfGates.right C g) =
            some (trace C H P G inLabels x (HalfGates.right C g)) := ih 1
        simp only [evalStepOpt, Wire.elim_gate, hL, hR, Option.bind_some, gateEval_eq_ite] at hgate
        split_ifs at hgate with hok
        · rw [hgate, trace_gate]
        · have hne := hsome (.gate g)
          rw [hgate] at hne
          cases hne
    refine ⟨fun g _ => ?_, funext fun w => ?_⟩
    · have hgate := (congrFun hfix (.gate g)).symm
      simp only [evalStepOpt, Wire.elim_gate, hwireEq, Option.bind_some, gateEval_eq_ite] at hgate
      split_ifs at hgate with hok
      exact hok
    · rw [← hwires]
      simp [hwireEq w]
  · rintro ⟨hok, rfl⟩
    have htrFix : evalStepOpt C H P G inLabels x (fun w => some (trace C H P G inLabels x w)) =
        fun w => some (trace C H P G inLabels x w) := by
      funext w
      cases w with
      | input i => simp [evalStepOpt, trace_input]
      | gate g =>
        simp only [evalStepOpt, Wire.elim_gate, Option.bind_some, gateEval_eq_ite, trace_gate]
        have hg : gateMacOk C H P G.table g
            (trace C H P G inLabels x (HalfGates.left C g))
            (trace C H P G inLabels x (HalfGates.right C g)) = true := by
          cases hop : HalfGates.op C g with
          | xor => simp [gateMacOk, hop]
          | and => exact hok g hop
        rw [hg]
        rfl
    have hew : evalWires C H P G inLabels x = fun w => some (trace C H P G inLabels x w) :=
      (isLocal_evalStepOpt C H P G inLabels x).iterate_eq_of_isFixed _ htrFix
    simp [evalAllWires, hew]

end Cslib.Crypto.Garbling.WRK17
