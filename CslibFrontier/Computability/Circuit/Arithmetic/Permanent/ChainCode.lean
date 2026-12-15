/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.LaplaceCheck
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Tactic.PolyTime

/-!
# Shared raw circuit-chain operations for verifying the 0/1 permanent

Both the division-free integer PIT permanent verification
(`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification`) and the unrestricted
`VP ℤ` modular PIT permanent verification
(`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted`) verify a
chain of candidate integer permanent circuits `C 0, …, C m` using raw Laplace check codes and then
extract a bit of `ZeroOnePermanent A` via modular evaluation (`intModularOutputs`) on the
row-major 0/1 table inputs of `A`.

This module factors the common raw chain validation, Laplace query construction, row-major 0/1
matrix evaluation modulo any `p ≥ 2 ^ (m * m + 1)`, polynomial-time computability proofs, and
standard decoders/complement helpers so neither verification path duplicates raw-code plumbing.

All results are original library infrastructure; no cited theorem is formalized here.

## Main definitions

* `Cslib.Circuits.Arithmetic.ChainCode.IntArithCode`: raw integer arithmetic circuit codes.
* `Cslib.Circuits.Arithmetic.ChainCode.tablePoint`,
  `Cslib.Circuits.Arithmetic.ChainCode.tableInputs`: row-major 0/1 evaluation point (`ℤ`) and
  modular input list (`ℕ`) for a Boolean matrix `A`.
* `Cslib.Circuits.Arithmetic.ChainCode.chainCircuit`,
  `Cslib.Circuits.Arithmetic.ChainCode.chainValid`,
  `Cslib.Circuits.Arithmetic.ChainCode.validatedChainCircuit`: decoding and validating a raw
  chain of candidate permanent circuits `0, …, m`.
* `Cslib.Circuits.Arithmetic.ChainCode.laplaceQueryCode`,
  `Cslib.Circuits.Arithmetic.ChainCode.laplaceQuery`: raw Laplace check code and corresponding
  bundled arithmetic circuit at index `k`.
* `Cslib.Circuits.Arithmetic.ChainCode.chainBit`: extracted bit `i` of the modularly evaluated top
  circuit.
* `Cslib.Circuits.Arithmetic.ChainCode.decoderIntCode`,
  `Cslib.Circuits.Arithmetic.ChainCode.decoderBoolTableNat`: canonical polynomial-time decoders
  for raw integer circuit codes and `(BoolTable × ℕ)` inputs.

## Main results

* `Cslib.Circuits.Arithmetic.ChainCode.zeroOnePermanent_lt_two_pow`:
  `ZeroOnePermanent A < 2 ^ (m * m + 1)`.
* `Cslib.Circuits.Arithmetic.ChainCode.intModularOutputs_tableInputs_eq_of_map_eq`: modular
  evaluation at `tableInputs A` modulo `p ≥ 2 ^ (m * m + 1)` recovers `[ZeroOnePermanent A]`
  whenever the formal polynomial modulo `p` agrees with `(genericMatrix ℤ m).permanent` modulo
  `p`.
* `Cslib.Circuits.Arithmetic.ChainCode.laplaceQuery_eq_laplaceCheck`: on a valid chain, every
  `laplaceQuery` equals the typed `laplaceCheck` circuit.
* `Cslib.Circuits.Arithmetic.ChainCode.chainBit_eq_testBit_of_map_eq`: `chainBit p` equals
  `(ZeroOnePermanent A).testBit i` under modular agreement with the generic permanent.
* `Cslib.Circuits.Arithmetic.ChainCode.computableInPolyTime_tableInputs`,
  `Cslib.Circuits.Arithmetic.ChainCode.computableInPolyTime_chainValid`,
  `Cslib.Circuits.Arithmetic.ChainCode.computableInPolyTime_laplaceQuery`,
  `Cslib.Circuits.Arithmetic.ChainCode.computableInPolyTime_chainBit`,
  `Cslib.Circuits.Arithmetic.ChainCode.computableInPolyTime_tableMod`: uniform polynomial-time
  computability (`polytime`) of the shared chain verifier steps.
* `Cslib.Circuits.Arithmetic.ChainCode.bitGraph_zeroOnePermanent_mem_coNP_of_false_mem_NP`: `coNP`
  membership of `bitGraph encBoolTable ZeroOnePermanent` from a `false`-bit `NP` verifier.
-/

public section

namespace Cslib.Circuits.Arithmetic.ChainCode

open Cslib.Complexity MvPolynomial Turing.MultiTapeTM ComputableInPolyTime

/-- Raw code type of integer arithmetic circuits (`List (ArithOp ℤ × List ℕ) × List ℕ`). -/
abbrev IntArithCode : Type := List (ArithOp ℤ × List ℕ) × List ℕ

/-! ### Row-major 0/1 inputs and modular permanent recovery -/

/-- Row-major integer entry `0` or `1` at flattened index `i` of Boolean table `A`. -/
@[expose] def tablePoint (A : List (List Bool)) (i : ℕ) : ℤ :=
  (((A.getD (i / A.length) []).getD (i % A.length) false).toNat : ℤ)

/-- Flattened row-major `0`/`1` modular input list of length `A.length * A.length` for `A`. -/
@[expose] def tableInputs (A : List (List Bool)) : List ℕ :=
  (List.range (A.length * A.length)).map fun i =>
    ((A.getD (i / A.length) []).getD (i % A.length) false).toNat

/-- The row-major 0/1 entries of `A` evaluate the generic `m × m` permanent polynomial at
`(ZeroOnePermanent A : ℤ)`. -/
theorem eval_tablePoint_permanent (A : List (List Bool)) :
    MvPolynomial.eval (fun p : Fin (A.length * A.length) => tablePoint A p.val)
      (genericMatrix ℤ A.length).permanent = (ZeroOnePermanent A : ℤ) := by
  let φ := Nat.castRingHom ℤ
  rw [← map_permanent_genericMatrix φ A.length, MvPolynomial.eval_map]
  have heval :
      MvPolynomial.eval₂ φ (fun p : Fin (A.length * A.length) => tablePoint A p.val)
          (genericMatrix ℕ A.length).permanent =
        φ (MvPolynomial.eval
          (fun p : Fin (A.length * A.length) =>
            ((A.getD (p.val / A.length) []).getD (p.val % A.length) false).toNat)
          (genericMatrix ℕ A.length).permanent) := by
    rw [← MvPolynomial.eval₂_id, MvPolynomial.hom_eval₂]
    rfl
  rw [heval]
  change _ = φ (ZeroOnePermanent A)
  congr 1
  simp only [genericMatrix, ZeroOnePermanent, Matrix.permanent, boolTableMatrix_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.of_apply, MvPolynomial.eval_X, finProdFinEquiv_apply_val]
  have hm : 0 < A.length := Fin.pos i
  have hdiv : (i.val + A.length * (σ i).val) / A.length = (σ i).val := by
    rw [Nat.add_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have hmod : (i.val + A.length * (σ i).val) % A.length = i.val := by
    rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  simp [hdiv, hmod]

/-- Upper bound `ZeroOnePermanent A < 2 ^ (A.length * A.length + 1)`. -/
theorem zeroOnePermanent_lt_two_pow (A : List (List Bool)) :
    ZeroOnePermanent A < 2 ^ (A.length * A.length + 1) := by
  calc ZeroOnePermanent A ≤ A.length.factorial := by
        rw [ZeroOnePermanent, Matrix.permanent]
        calc ∑ σ : Equiv.Perm (Fin A.length), ∏ i, boolTableMatrix A (σ i) i
            ≤ ∑ _σ : Equiv.Perm (Fin A.length), (1 : ℕ) := Finset.sum_le_sum fun σ _ =>
              Finset.prod_le_one (fun i _ => by
                simp only [boolTableMatrix_apply]
                cases (A[(σ i).val]'((σ i).isLt)).getD i.val false <;> decide)
          _ = Fintype.card (Equiv.Perm (Fin A.length)) := by simp
          _ = A.length.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    _ ≤ A.length ^ A.length := Nat.factorial_le_pow A.length
    _ < 2 ^ (A.length * A.length + 1) := by
      calc A.length ^ A.length ≤ (2 ^ A.length) ^ A.length :=
            Nat.pow_le_pow_left (Nat.lt_pow_self (by omega)).le _
        _ = 2 ^ (A.length * A.length) := by rw [← pow_mul]
        _ < 2 ^ (A.length * A.length + 1) :=
            Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)

private theorem tableInputs_eq_ofFn {p : ℕ} (hp : 2 ≤ p) (A : List (List Bool)) :
    tableInputs A =
      List.ofFn fun i : Fin (A.length * A.length) =>
        ((tablePoint A i.val : ℤ) : ZMod p).val := by
  have : NeZero p := ⟨by omega⟩
  refine List.ext_getElem (by simp [tableInputs]) fun i hi1 hi2 => ?_
  simp only [tableInputs, List.getElem_map, List.getElem_range, List.getElem_ofFn, tablePoint]
  have : Fact (1 < p) := ⟨by omega⟩
  cases h : (A.getD (i / A.length) []).getD (i % A.length) false
  · simp
  · simp [ZMod.val_one]

/-- Evaluating `C.code` modulo `p ≥ 2 ^ (A.length * A.length + 1)` on `tableInputs A` recovers
`[ZeroOnePermanent A]` whenever `C` matches the generic permanent polynomial modulo `p`. -/
theorem intModularOutputs_tableInputs_eq_of_map_eq (A : List (List Bool))
    (C : Circuit (arithSignature ℤ) (A.length * A.length) 1) {p : ℕ}
    (hp : 2 ^ (A.length * A.length + 1) ≤ p)
    (hC : MvPolynomial.map (Int.castRingHom (ZMod p)) (C.polynomial 0) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (genericMatrix ℤ A.length).permanent) :
    intModularOutputs p (tableInputs A) C.code = [ZeroOnePermanent A] := by
  have h2le : 2 ≤ p := by
    have hpow : 2 ≤ 2 ^ (A.length * A.length + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 1 (A.length * A.length))
    omega
  have : NeZero p := ⟨by omega⟩
  rw [tableInputs_eq_ofFn h2le A, intModularOutputs_code, List.ofFn_succ, List.ofFn_zero]
  congr 1
  have hev :
      ((C.eval (arithInterpretation ℤ) (fun i => tablePoint A i.val) 0 : ℤ) : ZMod p) =
        ((ZeroOnePermanent A : ℕ) : ZMod p) := by
    rw [intCast_eval_eq_eval_map C _, hC, MvPolynomial.eval_map]
    have hhom :
        ((MvPolynomial.eval (fun i => tablePoint A i.val)
            (genericMatrix ℤ A.length).permanent : ℤ) : ZMod p) =
          MvPolynomial.eval₂ (Int.castRingHom (ZMod p))
            (fun i => ((tablePoint A i.val : ℤ) : ZMod p))
            (genericMatrix ℤ A.length).permanent := by
      change (Int.castRingHom (ZMod p))
        (MvPolynomial.eval₂ (RingHom.id ℤ) (fun i => tablePoint A i.val)
          (genericMatrix ℤ A.length).permanent) = _
      rw [MvPolynomial.hom_eval₂]
      rfl
    rw [← hhom, eval_tablePoint_permanent, Int.cast_natCast]
  rw [hev]
  exact ZMod.val_natCast_of_lt ((zeroOnePermanent_lt_two_pow A).trans_le hp)

/-! ### Raw permanent chains and Laplace queries -/

/-- Decodes entry `k` of `codes` as an integer arithmetic circuit on `k * k` inputs. -/
@[expose] def chainCircuit (codes : List IntArithCode) (k : ℕ) :
    Option (Circuit (arithSignature ℤ) (k * k) 1) :=
  Circuit.ofCode (σ := arithSignature ℤ) (k * k) 1 (codes.getD k ([], []))

/-- Boolean check that every index `0, …, m` of `codes` decodes to a valid `k * k`-input integer
arithmetic circuit. -/
@[expose] def chainValid (m : ℕ) (codes : List IntArithCode) : Bool :=
  (List.range (m + 1)).all fun k => (chainCircuit codes k).isSome

/-- `chainValid m codes = true` iff every index `k < m + 1` decodes successfully. -/
theorem chainValid_eq_true_iff {m : ℕ} {codes : List IntArithCode} :
    chainValid m codes = true ↔ ∀ k < m + 1, (chainCircuit codes k).isSome = true := by
  simp [chainValid, List.all_eq_true]

/-- Extracts the typed `k`-th circuit of a validated chain `codes`. -/
@[expose] def validatedChainCircuit {m : ℕ} (codes : List IntArithCode)
    (hvalid : chainValid m codes = true) (k : Fin (m + 1)) :
    Circuit (arithSignature ℤ) (k.val * k.val) 1 :=
  (chainCircuit codes k.val).get ((chainValid_eq_true_iff.mp hvalid) k.val k.isLt)

/-- Each `validatedChainCircuit` entry has `.code = codes.getD k.val ([], [])`. -/
theorem code_validatedChainCircuit {m : ℕ} {codes : List IntArithCode}
    (hvalid : chainValid m codes = true) (k : Fin (m + 1)) :
    (validatedChainCircuit codes hvalid k).code = codes.getD k.val ([], []) :=
  Circuit.code_of_ofCode_eq_some (Option.get_mem _)

/-- `chainCircuit` returns `some` of the `validatedChainCircuit` entry. -/
theorem chainCircuit_eq_some_validated {m : ℕ} {codes : List IntArithCode}
    (hvalid : chainValid m codes = true) (k : Fin (m + 1)) :
    chainCircuit codes k.val = some (validatedChainCircuit codes hvalid k) := by
  simp [validatedChainCircuit]

/-- Raw code of the `k`-th Laplace check circuit built from a list of raw candidate codes. -/
@[expose] def laplaceQueryCode (codes : List IntArithCode) (k : ℕ) : IntArithCode :=
  if k = 0 then laplaceBaseCode 0 (codes.getD 0 ([], []))
  else laplaceStepCode (k - 1) (codes.getD (k - 1) ([], [])) (codes.getD k ([], []))

/-- Default constant-zero circuit returned when `laplaceQuery` fails to decode. -/
@[expose] def fallbackZeroCircuit : Circuit (arithSignature ℤ) 0 1 :=
  Circuit.oneGate (ArithOp.const 0) fun i => Fin.elim0 i

/-- Bundles the decoded `k`-th Laplace check circuit (falling back to `fallbackZeroCircuit` if raw
decoding fails). -/
@[expose] def laplaceQuery (codes : List IntArithCode) (k : ℕ) :
    Σ n, Circuit (arithSignature ℤ) n 1 :=
  match Circuit.ofCode (σ := arithSignature ℤ) (k * k) 1 (laplaceQueryCode codes k) with
  | some c => ⟨k * k, c⟩
  | none => ⟨0, fallbackZeroCircuit⟩

/-- Binary encoding equation for `laplaceQuery` at any `(codes, k)`. -/
theorem encIntArithCircuit_laplaceQuery (codes : List IntArithCode) (k : ℕ) :
    encIntArithCircuit 1 (laplaceQuery codes k) =
      if (Circuit.ofCode (σ := arithSignature ℤ) (k * k) 1 (laplaceQueryCode codes k)).isSome then
        encProd encUnary encIntArithCode (k * k, laplaceQueryCode codes k)
      else encProd encUnary encIntArithCode (0, fallbackZeroCircuit.code) := by
  rw [laplaceQuery]
  cases h : Circuit.ofCode (σ := arithSignature ℤ) (k * k) 1 (laplaceQueryCode codes k) with
  | none => rfl
  | some c =>
    have hcode : c.code = laplaceQueryCode codes k := Circuit.code_of_ofCode_eq_some h
    simp [Circuit.encCircuit_apply, encIntArithCode, hcode]

/-- On a validated chain `codes`, `laplaceQuery codes k` equals `laplaceCheck` applied to
`validatedChainCircuit codes hvalid`. -/
theorem laplaceQuery_eq_laplaceCheck {m : ℕ} {codes : List IntArithCode}
    (hvalid : chainValid m codes = true) (k : Fin (m + 1)) :
    laplaceQuery codes k.val =
      ⟨k.val * k.val, laplaceCheck (validatedChainCircuit codes hvalid) k⟩ := by
  let C := validatedChainCircuit codes hvalid
  have hcode : (laplaceCheck C k).code = laplaceQueryCode codes k.val := by
    rcases k with ⟨_ | j, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
      rw [hk0, laplaceCheck_zero, code_laplaceBaseCircuit]
      dsimp only [C]
      rw [code_validatedChainCircuit hvalid]
      simp [laplaceQueryCode]
    · have hk' : (⟨j + 1, hk⟩ : Fin (m + 1)) = (⟨j, by omega⟩ : Fin m).succ := rfl
      rw [hk', laplaceCheck_succ, code_laplaceStepCircuit]
      dsimp only [C]
      rw [code_validatedChainCircuit hvalid, code_validatedChainCircuit hvalid]
      simp [laplaceQueryCode]
  have hof : Circuit.ofCode (σ := arithSignature ℤ) (k.val * k.val) 1
      (laplaceQueryCode codes k.val) = some (laplaceCheck C k) := by
    rw [← hcode, Circuit.ofCode_code]
  simp [laplaceQuery, hof, C]

/-! ### Bit extraction from the top candidate circuit -/

/-- Extracts bit `i` from evaluating the `A.length`-th candidate code modulo `p` at
`tableInputs A`. -/
@[expose] def chainBit (p : ℕ) (x : List (List Bool) × ℕ) (codes : List IntArithCode) : Bool :=
  ((intModularOutputs p (tableInputs x.1) (codes.getD x.1.length ([], []))).headD 0).testBit x.2

/-- When `chainCircuit codes x.1.length = some C` and `C` agrees modulo `p ≥ 2 ^ (m * m + 1)`
with `(genericMatrix ℤ m).permanent`, `chainBit p x codes` equals `(ZeroOnePermanent x.1).testBit
x.2`. -/
theorem chainBit_eq_testBit_of_map_eq (p : ℕ) (x : List (List Bool) × ℕ)
    (codes : List IntArithCode) (C : Circuit (arithSignature ℤ) (x.1.length * x.1.length) 1)
    (hC : chainCircuit codes x.1.length = some C)
    (hp : 2 ^ (x.1.length * x.1.length + 1) ≤ p)
    (hmap : MvPolynomial.map (Int.castRingHom (ZMod p)) (C.polynomial 0) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (genericMatrix ℤ x.1.length).permanent) :
    chainBit p x codes = (ZeroOnePermanent x.1).testBit x.2 := by
  have hcode : codes.getD x.1.length ([], []) = C.code := (Circuit.code_of_ofCode_eq_some hC).symm
  rw [chainBit, hcode, intModularOutputs_tableInputs_eq_of_map_eq x.1 C hp hmap, List.headD_cons]

/-! ### Polynomial-time computability of the shared raw chain routines -/

section PolyTime

variable {γ : Type} {encγ : γ ↪ List Bool}

private theorem computableInPolyTime_tableEntry {A : γ → List (List Bool)} {i : γ → ℕ}
    (hA : ComputableInPolyTime A encγ encBoolTable)
    (hi : ComputableInPolyTime i encγ encUnary) :
    ComputableInPolyTime
      (fun a => ((A a).getD (i a / (A a).length) [] |>.getD (i a % (A a).length) false).toNat)
      encγ encNat := by
  have hlen : ComputableInPolyTime (fun a => (A a).length) encγ encUnary := by polytime
  have _ : ComputableInPolyTime (fun a => i a / (A a).length) encγ encUnary :=
    ComputableInPolyTime.unary_div.comp (ComputableInPolyTime.pair hi hlen)
  have _ : ComputableInPolyTime (fun a => i a % (A a).length) encγ encUnary :=
    ComputableInPolyTime.unary_mod.comp (ComputableInPolyTime.pair hi hlen)
  polytime

/-- `tableInputs` is computable in polynomial time. -/
theorem computableInPolyTime_tableInputs {A : γ → List (List Bool)}
    (hA : ComputableInPolyTime A encγ encBoolTable) :
    ComputableInPolyTime (fun a => tableInputs (A a)) encγ (encList encNat) := by
  have _ : ComputableInPolyTime
      (fun x : γ × ℕ =>
        ((A x.1).getD (x.2 / (A x.1).length) [] |>.getD (x.2 % (A x.1).length) false).toNat)
      (encProd encγ encUnary) encNat :=
    computableInPolyTime_tableEntry (by polytime) (ComputableInPolyTime.snd encγ encUnary)
  polytime [tableInputs]

/-- `chainValid` is computable in polynomial time. -/
theorem computableInPolyTime_chainValid {m : γ → ℕ} {codes : γ → List IntArithCode}
    (hm : ComputableInPolyTime m encγ encUnary)
    (hc : ComputableInPolyTime codes encγ (encList encIntArithCode)) :
    ComputableInPolyTime (fun a => chainValid (m a) (codes a)) encγ encBool := by
  have _ : ComputableInPolyTime
      (fun x : γ × ℕ => (chainCircuit (codes x.1) x.2).isSome)
      (encProd encγ encUnary) encBool :=
    computableInPolyTime_isSome_ofCode (eF := encIntBin)
      (n := fun x : γ × ℕ => x.2 * x.2) (m := fun _ => 1)
      (code := fun x : γ × ℕ => (codes x.1).getD x.2 ([], []))
      (by polytime) (by polytime) (by polytime)
  polytime [chainValid]

/-- `laplaceQuery` is computable in polynomial time under `encIntArithCircuit 1`. -/
theorem computableInPolyTime_laplaceQuery {k : γ → ℕ} {codes : γ → List IntArithCode}
    (hk : ComputableInPolyTime k encγ encUnary)
    (hc : ComputableInPolyTime codes encγ (encList encIntArithCode)) :
    ComputableInPolyTime (fun a => laplaceQuery (codes a) (k a))
      encγ (encIntArithCircuit 1) := by
  have _ : ComputableInPolyTime (fun x : ℕ × IntArithCode => laplaceBaseCode x.1 x.2)
      (encProd encNat encIntArithCode) encIntArithCode :=
    computableInPolyTime_laplaceBaseCode (by polytime) (by polytime)
  have _ : ComputableInPolyTime
      (fun x : ℕ × IntArithCode × IntArithCode => laplaceStepCode x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd encIntArithCode encIntArithCode)) encIntArithCode :=
    computableInPolyTime_laplaceStepCode (by polytime) (by polytime) (by polytime)
  have hcode : ComputableInPolyTime (fun a => laplaceQueryCode (codes a) (k a))
      encγ encIntArithCode := by
    polytime [laplaceQueryCode]
  have hok : ComputableInPolyTime
      (fun a => (Circuit.ofCode (σ := arithSignature ℤ) (k a * k a) 1
        (laplaceQueryCode (codes a) (k a))).isSome)
      encγ encBool :=
    computableInPolyTime_isSome_ofCode (eF := encIntBin)
      (n := fun a => k a * k a) (m := fun _ => 1)
      (code := fun a => laplaceQueryCode (codes a) (k a))
      (by polytime) (by polytime) hcode
  have hrec : ComputableInPolyTime
      (fun a => if (Circuit.ofCode (σ := arithSignature ℤ) (k a * k a) 1
          (laplaceQueryCode (codes a) (k a))).isSome then
        encProd encUnary encIntArithCode (k a * k a, laplaceQueryCode (codes a) (k a))
      else encProd encUnary encIntArithCode (0, fallbackZeroCircuit.code))
      encγ encBits := by
    have h1 : ComputableInPolyTime
        (fun a => encProd encUnary encIntArithCode (k a * k a, laplaceQueryCode (codes a) (k a)))
        encγ encBits := by polytime
    have h0 : ComputableInPolyTime
        (fun _ : γ => encProd encUnary encIntArithCode (0, fallbackZeroCircuit.code))
        encγ encBits := by polytime
    exact hok.ite h1 h0
  exact hrec.of_enc_eq fun a => encIntArithCircuit_laplaceQuery (codes a) (k a)

/-- `chainBit` is computable in polynomial time when `p` is computable in binary. -/
theorem computableInPolyTime_chainBit {p : γ → ℕ} {x : γ → List (List Bool) × ℕ}
    {codes : γ → List IntArithCode}
    (hp : ComputableInPolyTime p encγ encNat)
    (hx : ComputableInPolyTime x encγ (encProd encBoolTable encNat))
    (hc : ComputableInPolyTime codes encγ (encList encIntArithCode)) :
    ComputableInPolyTime (fun a => chainBit (p a) (x a) (codes a)) encγ encBool := by
  have htin : ComputableInPolyTime (fun a => tableInputs (x a).1) encγ (encList encNat) :=
    computableInPolyTime_tableInputs (A := fun a => (x a).1) (by polytime)
  have hidx : ComputableInPolyTime (fun a => (x a).1.length) encγ encUnary := by polytime
  have hout : ComputableInPolyTime
      (fun a => intModularOutputs (p a) (tableInputs (x a).1)
        ((codes a).getD (x a).1.length ([], [])))
      encγ (encList encNat) :=
    computableInPolyTime_intModularOutputs.comp
      (hp.prod (htin.prod (listGetDWithInput hc hidx ([], []))))
  exact binary_testBit_binary (listHeadDWithInput hout (const 0)) (by polytime)

/-- `2 ^ ((A a).length * (A a).length + 1)` is computable in polynomial time in binary. -/
theorem computableInPolyTime_tableMod {A : γ → List (List Bool)}
    (hA : ComputableInPolyTime A encγ encBoolTable) :
    ComputableInPolyTime (fun a => 2 ^ ((A a).length * (A a).length + 1)) encγ encNat :=
  binary_pow' (const 2) (by polytime)

end PolyTime

/-! ### Decoders and `coNP` complement helper -/

/-- Canonical polynomial-time decoder for `encIntArithCode`. -/
@[expose] def decoderIntCode : Decoder encIntArithCode where
  decode w := (partialDecoderIntCode.decode w).getD ([], [])
  decode_enc c := by rw [partialDecoderIntCode.decode_enc]; rfl
  computable :=
    (optionGetDWithInput partialDecoderIntCode.computable (const ([], []))).exists_degree

/-- Canonical polynomial-time decoder for `encProd encBoolTable encNat`. -/
abbrev decoderBoolTableNat : Decoder (encProd encBoolTable encNat) :=
  (Decoder.list (Decoder.list Decoder.bool)).pair Decoder.nat

/-- If the `false`-bit set of `ZeroOnePermanent` lies in `NP (encProd encBoolTable encNat)`, then
`bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_coNP_of_false_mem_NP
    (hfalse :
      {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = false} ∈
        NP (encProd encBoolTable encNat)) :
    bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits := by
  rw [mem_coNP]
  let dec := decoderBoolTableNat
  have himage :
      (bitGraph encBoolTable ZeroOnePermanent)ᶜ =
        (encProd encBoolTable encNat ''
          {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = false}) ∪
          {w | encProd encBoolTable encNat (dec.decode w) ≠ w} := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, bitGraph]
    constructor
    · intro hw
      by_cases heq : encProd encBoolTable encNat (dec.decode w) = w
      · refine Or.inl ⟨dec.decode w, ?_, heq⟩
        cases hbit : (ZeroOnePermanent (dec.decode w).1).testBit (dec.decode w).2
        · rfl
        · exact False.elim (hw ⟨dec.decode w, hbit, heq⟩)
      · exact Or.inr heq
    · rintro (⟨x, hf, heq⟩ | hbad) ⟨x', ht, heq'⟩
      · obtain rfl := (encProd encBoolTable encNat).injective (heq.trans heq'.symm)
        simp [hf] at ht
      · exact hbad (by rw [← heq', dec.decode_enc])
  rw [himage]
  have h2 : {w | encProd encBoolTable encNat (dec.decode w) ≠ w} ∈ P encBits :=
    ⟨fun w => !(encProd encBoolTable encNat (dec.decode w) == w), by polytime, fun w => by simp⟩
  exact union_mem_NP (mem_NP_image dec hfalse) (P_subset_NP h2)

end Cslib.Circuits.Arithmetic.ChainCode
