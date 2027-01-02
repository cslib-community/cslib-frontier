/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.GetDBinaryDyn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Foundations.Data.List.FoldSnoc
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled CKKS Circuit and DAG Evaluation

Full-input native residue-list evaluator, canonical post-order compiler from `CKKS.Circuit`,
exact algebraic/decryption/approximate-decoding equivalences, and uniform `@[fun_prop]`
`ComputableInPolyTime` certificates for leveled Cheon–Kim–Kim–Song (CKKS) homomorphic circuits
over `Negacyclic (ZMod q) d`, reusing `CslibFrontier/Crypto/Computational/RLWE/CKKS/Native.lean`,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledNative.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`:

1. **Key tables, gates, circuits, and canonical compiler** (`CKKSCircuitKeysResidues`,
   `CKKSGateResidues`, `CKKSCircuitResidues`, `ckksCircuitKeysResidues`, `Circuit.AllInputsLt`,
   `Circuit.AllLevelsLe`, `ckksCompileCircuitGo`, `ckksCompileCircuit`): packs the shared gadget
   bit-width `b` and per-level moduli, gadget lengths, relinearization keys, and `τ_5` rotation
   keys into binary-encoded records via `enc_structure`, represents arbitrary wire-sharing DAGs as
   gate lists with tags `0` (addition at `level`), `1` (relinearized multiply-and-rescale from
   `level + 1` to `level`), and `2` (cyclic 1-slot rotation `τ_5` at `level`), and compiles any
   `CKKS.Circuit m ℓ` with an input wire table `inWire : ℕ → ℕ → ℕ` in post-order.
2. **Total native evaluators** (`ckksEvalGateResidues`, `ckksEvalTraceResidues`,
   `ckksEvalCircuitResidues`, `ckksEvalCircuitDecryptResidues`,
   `ckksEncryptEvalDecryptCircuitResidues`): evaluates gate lists against a growing trace of
   residue-pair ciphertexts (with fail-closed zero fallback `ctZ d = (List.replicate d 0,
   List.replicate d 0)` when `d = 0`, `qLvl ≤ 1`, `qHi ≤ 1` on `tag = 1`, or `tag ≥ 3`, and
   out-of-range wire/level defaults of `ctZ d`/`0`/`[]`), reduces the integer secret key `s_key`
   modulo the active input and output level moduli, and runs end-to-end heterogeneous-level fresh
   encryption, leveled evaluation, and centered integer decryption.
3. **Exact semantic equivalences, approximate-decoding bounds, and polynomial-time certificates**:
   proves per-gate DAG agreement, compiled agreement with `CKKS.Circuit.evalCt`, centered integer
   decryption, generalized `(Δ : ℝ)` bridges to `CKKS.decrypt`, complex-slot error bounds via
   `CKKS.approx_eval_error_le`, and uniform `@[fun_prop]` `ComputableInPolyTime` witnesses keeping
   **only** ring degree `d` unary (`encUnary`).

## Scope

This module supplies native word-level evaluation, exact algebraic and centered integer decryption
equivalences, approximate-decoding error bridges, and uniform efficiency certificates for the
deterministic leveled CKKS circuits in `CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`. All
headline theorems are registered in `CslibFrontierResults.Entries.CKKSLeveledCircuitNative`.

On all five `ComputableInPolyTime` certificates, only the polynomial ring degree `d` uses unary
encoding `encUnary`. Key bundles (`b`, `qs`, `ksLens`, `rlks`, `rotks`), gate tables, wire indices
`outWire`/`lhs`/`rhs`, level indices `level`/`outLvl`/`inLvls`, signed secret key `s_key`, masks,
messages, and errors use binary encodings (`encNat` / `encIntBin` / framed lists).
`ckksEncryptEvalDecryptCircuitResidues` zips `(((inLvls, masks), msgs), errs)` pairwise,
truncating to the shortest list when lengths differ, and emits `ctZ d` whenever
`keys.qs.getD lvl 0 ≤ 1`. `ckksEvalCircuitDecryptResidues` returns `List.replicate d 0` whenever
`keys.qs.getD outLvl 0 ≤ 1`. Any gate with `tag ≥ 3`, `d = 0`, `qLvl ≤ 1`,
or `qHi ≤ 1` on `tag = 1` evaluates to `(List.replicate d 0, List.replicate d 0)`, and out-of-range
wire reads default to `(List.replicate d 0, List.replicate d 0)`.

The polynomial-time certificates cover word-level evaluation and centered integer decryption only.
`CKKS.decode` and `CKKS.encode` operate over `ℂ` and are `noncomputable`, remaining outside the
computable word layer; `decode_ckksEvalCircuitDecryptResidues_compile_eq_decrypt`,
`decode_ckksEvalCircuitDecryptResidues_compile_error_le`, and
`decode_ckksEncryptEvalDecryptCircuitResidues_compile_error_le` bridge the native integer output to
`CKKS.decrypt` and `CKKS.Circuit.evalPlain`. No sampling claim, hardness assumption, NTT
optimization, or cryptographic security claim is made.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.CKKSCircuitKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSCircuitKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksCircuitKeysResidues`: shared gadget width and per-level moduli,
  gadget lengths, relinearization keys, and `τ_5` rotation keys with `enc_structure` encoding and
  canonical projection from `LeveledParams`.
* `Cslib.Crypto.RLWE.CKKS.CKKSGateResidues`, `Cslib.Crypto.RLWE.CKKS.encCKKSGateResidues`: DAG
  gate record (`tag`, `level`, `lhs`, `rhs`) with `enc_structure` encoding.
* `Cslib.Crypto.RLWE.CKKS.CKKSCircuitResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSCircuitResidues`: named circuit record (`gates`, `outWire`) with
  `enc_structure` encoding.
* `Cslib.Crypto.RLWE.CKKS.Circuit.AllInputsLt`, `Cslib.Crypto.RLWE.CKKS.Circuit.AllLevelsLe`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompileCircuitGo`, `Cslib.Crypto.RLWE.CKKS.ckksCompileCircuit`:
  input-wire and level-bound predicates and canonical post-order compiler from `CKKS.Circuit`.
* `Cslib.Crypto.RLWE.CKKS.ckksEvalGateResidues`, `Cslib.Crypto.RLWE.CKKS.ckksEvalTraceResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksEvalCircuitResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksEvalCircuitDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksEncryptEvalDecryptCircuitResidues`: total native residue-list
  evaluators.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksEvalGateResidues_add_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksEvalGateResidues_mulRescale_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksEvalGateResidues_rotate_eq`: per-gate algebraic agreement for tags
  `0` (`+`), `1` (`mulRescale`), and `2` (`rotate` via `τ_5`) on any wire-sharing DAG trace,
  collapsing cleanly when `P.q ℓ = 1` (and for `tag = 1`, when `P.q (ℓ + 1) = 1`).
* `Cslib.Crypto.RLWE.CKKS.ckksEvalCircuitResidues_compile_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksEvalCircuitDecryptResidues_compile_eq`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksEvalCircuitDecryptResidues_compile_eq_decrypt`: exact
  algebraic, centered integer decryption, and generalized `(Δ : ℝ)` `CKKS.decrypt` bridge on
  compiled `CKKS.Circuit`s.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksEvalCircuitDecryptResidues_compile_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksEncryptEvalDecryptCircuitResidues_compile_error_le`:
  end-to-end complex-slot approximation error bounds chaining through `CKKS.approx_eval_error_le`.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEvalGateResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEvalTraceResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEvalCircuitResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEvalCircuitDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEncryptEvalDecryptCircuitResidues`:
  unconditional uniform `@[fun_prop]` polynomial-time Turing machine certificates covering
  evaluation and centered integer decryption (only `d` is unary `encUnary`).

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, Lecture Notes in
  Computer Science, pp. 360–384, Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, Lecture Notes in
  Computer Science, vol. 10624, pp. 409–437, Springer, 2017.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Key Tables, Gate Records, and Post-Order Circuit Compiler -/

/-- Native key bundle for leveled CKKS circuit evaluation across levels `0, …, top`:
shared gadget bit-width `b`, per-level moduli `qs`, gadget digit counts `ksLens`,
relinearization keys `rlks`, and cyclic 1-slot rotation keys `rotks` (for `τ_5`). -/
@[ext] structure CKKSCircuitKeysResidues where
  /-- Shared base exponent `b` of the `2 ^ b` key-switching gadget. -/
  b : ℕ
  /-- Level moduli `q 0, …, q top`. -/
  qs : List ℕ
  /-- Gadget digit counts `ksLen 0, …, ksLen top`. -/
  ksLens : List ℕ
  /-- Relinearization keys `kskResidues (rlk j)` at each level `0, …, top`. -/
  rlks : List (List (List ℕ × List ℕ))
  /-- Rotation keys `kskResidues (rotk j)` for `τ_5` at each level `0, …, top`. -/
  rotks : List (List (List ℕ × List ℕ))
  deriving DecidableEq

/-- Framed binary encoding for `CKKSCircuitKeysResidues`. -/
enc_structure encCKKSCircuitKeysResidues : CKKSCircuitKeysResidues where
  b : encNat, qs : (encList encNat), ksLens : (encList encNat),
  rlks : (encList encKeySwitchKeyResidues), rotks : (encList encKeySwitchKeyResidues)

/-- Canonical residue-list projection of `LeveledParams m`, relinearization keys `rlk`, and
rotation keys `rotk` across levels `0, …, top`. -/
@[expose] def ckksCircuitKeysResidues {m : ℕ} (P : LeveledParams m)
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (top : ℕ) :
    CKKSCircuitKeysResidues where
  b := P.b
  qs := List.ofFn fun k : Fin (top + 1) => P.q k.val
  ksLens := List.ofFn fun k : Fin (top + 1) => P.ksLen k.val
  rlks := List.ofFn fun k : Fin (top + 1) => kskResidues (rlk k.val)
  rotks := List.ofFn fun k : Fin (top + 1) => kskResidues (rotk k.val)

/-- A single gate in a leveled CKKS evaluation DAG. `tag = 0` adds `lhs` and `rhs` at `level`,
`tag = 1` multiplies and relinearizes `lhs` and `rhs` at `level + 1` then rescales down to
`level`, `tag = 2` rotates `lhs` (`τ_5`) at `level` (ignoring `rhs`), and any `tag ≥ 3` yields
`ctZ d`. -/
@[ext] structure CKKSGateResidues where
  /-- Operation selector (`0 = add`, `1 = mulRescale`, `2 = rotate`, `≥ 3 = zero`). -/
  tag : ℕ
  /-- Target output level index into `CKKSCircuitKeysResidues`. -/
  level : ℕ
  /-- First input wire index in the evaluation trace. -/
  lhs : ℕ
  /-- Second input wire index in the evaluation trace (ignored for `tag = 2`). -/
  rhs : ℕ
  deriving DecidableEq

/-- Framed binary encoding for `CKKSGateResidues`. -/
enc_structure encCKKSGateResidues : CKKSGateResidues where
  tag : encNat, level : encNat, lhs : encNat, rhs : encNat

/-- Native residue record for a topologically ordered leveled CKKS DAG circuit. -/
@[ext] structure CKKSCircuitResidues where
  /-- Gates in execution order. -/
  gates : List CKKSGateResidues
  /-- Output wire index into the flat trace `inputs ++ gateOutputs`. -/
  outWire : ℕ
  deriving DecidableEq

/-- Framed binary encoding for `CKKSCircuitResidues`. -/
enc_structure encCKKSCircuitResidues : CKKSCircuitResidues where
  gates : (encList encCKKSGateResidues), outWire : encNat

/-- Predicate stating that every `.input ℓ idx` leaf satisfies `inWire ℓ idx < n`. -/
@[expose] def Circuit.AllInputsLt {m : ℕ} (inWire : ℕ → ℕ → ℕ) (n : ℕ) :
    {ℓ : ℕ} → Circuit m ℓ → Prop
  | _, .input ℓ idx => inWire ℓ idx < n
  | _, .add c₁ c₂ => c₁.AllInputsLt inWire n ∧ c₂.AllInputsLt inWire n
  | _, .mulRescale c₁ c₂ => c₁.AllInputsLt inWire n ∧ c₂.AllInputsLt inWire n
  | _, .rotate c => c.AllInputsLt inWire n

/-- Predicate stating that every node level in a `Circuit m ℓ` is at most `top`. -/
@[expose] def Circuit.AllLevelsLe {m : ℕ} (top : ℕ) : {ℓ : ℕ} → Circuit m ℓ → Prop
  | _, .input ℓ _ => ℓ ≤ top
  | _, .add c₁ c₂ => c₁.AllLevelsLe top ∧ c₂.AllLevelsLe top
  | _, .mulRescale c₁ c₂ => c₁.AllLevelsLe top ∧ c₂.AllLevelsLe top
  | _, .rotate c => c.AllLevelsLe top

/-- Post-order accumulator compiler from `CKKS.Circuit m ℓ` to a flat gate list starting after
`baseLen` input wires, mapping each `.input ℓ idx` leaf via `inWire ℓ idx`. -/
@[expose] def ckksCompileCircuitGo {m : ℕ} (inWire : ℕ → ℕ → ℕ) (baseLen : ℕ)
    (acc : List CKKSGateResidues) : {ℓ : ℕ} → Circuit m ℓ → List CKKSGateResidues × ℕ
  | _, .input ℓ idx => (acc, inWire ℓ idx)
  | ℓ, .add c₁ c₂ =>
      let r₁ := ckksCompileCircuitGo inWire baseLen acc c₁
      let r₂ := ckksCompileCircuitGo inWire baseLen r₁.1 c₂
      (r₂.1 ++ [⟨0, ℓ, r₁.2, r₂.2⟩], baseLen + r₂.1.length)
  | ℓ, .mulRescale c₁ c₂ =>
      let r₁ := ckksCompileCircuitGo inWire baseLen acc c₁
      let r₂ := ckksCompileCircuitGo inWire baseLen r₁.1 c₂
      (r₂.1 ++ [⟨1, ℓ, r₁.2, r₂.2⟩], baseLen + r₂.1.length)
  | ℓ, .rotate c =>
      let r₁ := ckksCompileCircuitGo inWire baseLen acc c
      (r₁.1 ++ [⟨2, ℓ, r₁.2, 0⟩], baseLen + r₁.1.length)

/-- Canonical post-order compilation of a `CKKS.Circuit m ℓ` expecting `nInputs` input wires. -/
@[expose] def ckksCompileCircuit {m : ℕ} (inWire : ℕ → ℕ → ℕ) (nInputs : ℕ)
    {ℓ : ℕ} (c : Circuit m ℓ) : CKKSCircuitResidues :=
  let r := ckksCompileCircuitGo inWire nInputs [] c
  ⟨r.1, r.2⟩

/-! ### 2. Total Native Residue-List Evaluators -/

/-- Evaluate one `CKKSGateResidues` against the current ciphertext residue `trace`. Fails closed
to `ctZ d = (List.replicate d 0, List.replicate d 0)` when `d = 0`, `keys.qs.getD g.level 0 ≤ 1`,
`g.tag ≥ 3`, or `keys.qs.getD (g.level + 1) 0 ≤ 1` on `g.tag = 1`. Out-of-range wire reads default
to `ctZ d`. -/
@[expose] def ckksEvalGateResidues (d : ℕ) (keys : CKKSCircuitKeysResidues)
    (trace : List (List ℕ × List ℕ)) (g : CKKSGateResidues) : List ℕ × List ℕ :=
  let z := ctZ d
  let qLvl := keys.qs.getD g.level 0
  if d = 0 ∨ qLvl ≤ 1 then z
  else
    let c₁ := trace.getD g.lhs z
    match g.tag with
    | 0 => ctAddResidues qLvl c₁ (trace.getD g.rhs z)
    | 1 =>
      let qHi := keys.qs.getD (g.level + 1) 0
      if qHi ≤ 1 then z
      else ckksMulRescaleResidues d qHi qLvl keys.b (keys.ksLens.getD (g.level + 1) 0)
        (keys.rlks.getD (g.level + 1) []) c₁ (trace.getD g.rhs z)
    | 2 =>
      automorphKeySwitchResidues d qLvl keys.b (keys.ksLens.getD g.level 0) 5
        (keys.rotks.getD g.level []) c₁
    | _ => z

/-- Evaluate a list of `CKKSGateResidues` sequentially starting from `inputs`, appending each
gate's output ciphertext residue pair to the trace. -/
@[expose] def ckksEvalTraceResidues (d : ℕ) (keys : CKKSCircuitKeysResidues)
    (gates : List CKKSGateResidues) (inputs : List (List ℕ × List ℕ)) :
    List (List ℕ × List ℕ) :=
  gates.foldl (fun acc g => acc ++ [ckksEvalGateResidues d keys acc g]) inputs

/-- Evaluate a leveled CKKS circuit record and read wire `circ.outWire` (defaulting to `ctZ d`
when `circ.outWire` is out of range). -/
@[expose] def ckksEvalCircuitResidues (d : ℕ) (keys : CKKSCircuitKeysResidues)
    (circ : CKKSCircuitResidues) (inputs : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  (ckksEvalTraceResidues d keys circ.gates inputs).getD circ.outWire (ctZ d)

/-- Evaluate a leveled CKKS circuit record and return centered integer decryption coefficients at
level `outLvl`, reducing the signed integer secret key `s_key` modulo `keys.qs.getD outLvl 0`
(returning `List.replicate d 0` whenever `keys.qs.getD outLvl 0 ≤ 1`). -/
@[expose] def ckksEvalCircuitDecryptResidues (d : ℕ) (keys : CKKSCircuitKeysResidues)
    (circ : CKKSCircuitResidues) (s_key : List ℤ) (inputs : List (List ℕ × List ℕ))
    (outLvl : ℕ) : List ℤ :=
  let qOut := keys.qs.getD outLvl 0
  if qOut ≤ 1 then List.replicate d 0
  else ckksDecryptIntResidues d qOut (s_key.map fun c => (c % (qOut : ℤ)).toNat)
    (ckksEvalCircuitResidues d keys circ inputs)

/-- Encrypt inputs pairwise at their individual levels `inLvls` using `s_key` reduced modulo each
input modulus `keys.qs.getD lvl 0` (emitting `ctZ d` when `keys.qs.getD lvl 0 ≤ 1`), evaluate
`circ`, and return centered integer decryption coefficients at level `outLvl`. Truncates to the
shortest of `inLvls`, `masks`, `msgs`, `errs`. -/
@[expose] def ckksEncryptEvalDecryptCircuitResidues (d : ℕ) (keys : CKKSCircuitKeysResidues)
    (circ : CKKSCircuitResidues) (s_key : List ℤ) (inLvls : List ℕ)
    (masks : List (List ℕ)) (msgs errs : List (List ℤ)) (outLvl : ℕ) : List ℤ :=
  let inputs := (((inLvls.zip masks).zip msgs).zip errs).map fun (((lvl, a), msg), e) =>
    let qIn := keys.qs.getD lvl 0
    if qIn ≤ 1 then ctZ d
    else ckksEncryptResidues d qIn (s_key.map fun c => (c % (qIn : ℤ)).toNat) a msg e
  ckksEvalCircuitDecryptResidues d keys circ s_key inputs outLvl

/-! ### 3. Exact Algebraic, Decryption, and Approximate-Decoding Theorems -/

private theorem keys_qs_getD_eq {m top k : ℕ} (P : LeveledParams m)
    (rlk rotk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (ckksCircuitKeysResidues P rlk rotk top).qs.getD k 0 = P.q k :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

private theorem keys_qs_getD_le_one_of_q_eq_one {m top k : ℕ} (P : LeveledParams m)
    (rlk rotk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hq : P.q k = 1) :
    (ckksCircuitKeysResidues P rlk rotk top).qs.getD k 0 ≤ 1 := by
  by_cases h : k ≤ top
  · rw [keys_qs_getD_eq P rlk rotk h, hq]
  · simp only [ckksCircuitKeysResidues, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (List.length_ofFn.symm ▸ Nat.lt_of_not_ge h)]
    simp

private theorem level_le_of_allLevelsLe {m top ℓ : ℕ} {c : Circuit m ℓ}
    (h : c.AllLevelsLe top) : ℓ ≤ top := by
  induction c with
  | input _ _ => exact h
  | add _ _ ih₁ _ => exact ih₁ h.1
  | mulRescale _ _ ih₁ _ => exact Nat.le_of_succ_le (ih₁ h.1)
  | rotate _ ih => exact ih h

private theorem ckksEvalGate_active_q {m top ℓ : ℕ} (P : LeveledParams m)
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (hℓ : ℓ ≤ top) (hq1 : P.q ℓ ≠ 1) :
    (ckksCircuitKeysResidues P rlk rotk top).qs.getD ℓ 0 = P.q ℓ ∧
      ¬((2 ^ m : ℕ) = 0 ∨ P.q ℓ ≤ 1) ∧ NeZero (P.q ℓ) :=
  ⟨keys_qs_getD_eq P rlk rotk hℓ,
    not_or.mpr ⟨pow_ne_zero m two_ne_zero, fun h => hq1 (Nat.le_antisymm h (P.q_pos ℓ))⟩,
    ⟨(P.q_pos ℓ).ne'⟩⟩

/-- Per-gate algebraic agreement for addition gates (`tag = 0`) on any wire-sharing DAG trace.
Collapses unconditionally when `P.q ℓ = 1` (including when `top < ℓ`). -/
theorem ckksEvalGateResidues_add_eq {m top ℓ : ℕ} (P : LeveledParams m)
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (tr : List (List ℕ × List ℕ)) (w₁ w₂ : ℕ) (hℓ : P.q ℓ ≠ 1 → ℓ ≤ top)
    (ct₁ ct₂ : Ciphertext (2 ^ m) (P.q ℓ))
    (h₁ : P.q ℓ ≠ 1 → tr.getD w₁ (ctZ (2 ^ m)) = ctResidues ct₁)
    (h₂ : P.q ℓ ≠ 1 → tr.getD w₂ (ctZ (2 ^ m)) = ctResidues ct₂) :
    ckksEvalGateResidues (2 ^ m) (ckksCircuitKeysResidues P rlk rotk top) tr ⟨0, ℓ, w₁, w₂⟩ =
      ctResidues (ct₁ + ct₂) := by
  by_cases hq1 : P.q ℓ = 1
  · rw [ckksEvalGateResidues,
      ite_eq_left (Or.inr (keys_qs_getD_le_one_of_q_eq_one P rlk rotk hq1)),
      ctResidues_q1 P hq1]
  · obtain ⟨hqe, hne, _⟩ := ckksEvalGate_active_q P rlk rotk (hℓ hq1) hq1
    have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
    rw [ckksEvalGateResidues, hqe, ite_eq_right hne, h₁ hq1, h₂ hq1]
    exact ctAddResidues_eq ct₁ ct₂

/-- Per-gate algebraic agreement for relinearized multiply-and-rescale gates (`tag = 1`) on any
wire-sharing DAG trace. Collapses unconditionally when `P.q ℓ = 1` or `P.q (ℓ + 1) = 1` (including
when `top ≤ ℓ`). -/
theorem ckksEvalGateResidues_mulRescale_eq {m top ℓ : ℕ} (P : LeveledParams m)
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (tr : List (List ℕ × List ℕ)) (w₁ w₂ : ℕ)
    (hℓ : P.q ℓ ≠ 1 → P.q (ℓ + 1) ≠ 1 → ℓ < top)
    (ct₁ ct₂ : Ciphertext (2 ^ m) (P.q (ℓ + 1)))
    (h₁ : P.q ℓ ≠ 1 → P.q (ℓ + 1) ≠ 1 → tr.getD w₁ (ctZ (2 ^ m)) = ctResidues ct₁)
    (h₂ : P.q ℓ ≠ 1 → P.q (ℓ + 1) ≠ 1 → tr.getD w₂ (ctZ (2 ^ m)) = ctResidues ct₂) :
    ckksEvalGateResidues (2 ^ m) (ckksCircuitKeysResidues P rlk rotk top) tr ⟨1, ℓ, w₁, w₂⟩ =
      ctResidues (mulRescale P rlk ℓ ct₁ ct₂) := by
  by_cases hq1 : P.q ℓ = 1
  · rw [ckksEvalGateResidues,
      ite_eq_left (Or.inr (keys_qs_getD_le_one_of_q_eq_one P rlk rotk hq1)),
      ctResidues_q1 P hq1]
  · by_cases hqh1 : P.q (ℓ + 1) = 1
    · have hmul0 : mulRescale P rlk ℓ ct₁ ct₂ = 0 :=
        rescale_eq_zero_of_le_one (Or.inl hqh1.le) _
      rw [ckksEvalGateResidues, hmul0, ctResidues_zero]
      by_cases h0 : (2 ^ m : ℕ) = 0 ∨ (ckksCircuitKeysResidues P rlk rotk top).qs.getD ℓ 0 ≤ 1
      · exact ite_eq_left h0
      · dsimp only
        rw [ite_eq_right h0, ite_eq_left (keys_qs_getD_le_one_of_q_eq_one P rlk rotk hqh1)]
        rfl
    · have hlt := hℓ hq1 hqh1
      obtain ⟨hqe, hne, _⟩ := ckksEvalGate_active_q P rlk rotk hlt.le hq1
      have hqhgt : ¬P.q (ℓ + 1) ≤ 1 := fun h => hqh1 (Nat.le_antisymm h (P.q_pos (ℓ + 1)))
      dsimp only [ckksEvalGateResidues]
      rw [hqe, keys_qs_getD_eq P rlk rotk (Nat.succ_le_of_lt hlt), ite_eq_right hne,
        h₁ hq1 hqh1, h₂ hq1 hqh1, ite_eq_right hqhgt]
      simp only [ckksCircuitKeysResidues,
        List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (Nat.succ_le_of_lt hlt)) 0,
        List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (Nat.succ_le_of_lt hlt)) []]
      exact ckksMulRescaleResidues_eq P.b (rlk (ℓ + 1)) ct₁ ct₂

/-- Per-gate algebraic agreement for cyclic 1-slot rotation gates (`tag = 2`, `τ_5`) on any
wire-sharing DAG trace and arbitrary second operand `w₂`. Collapses unconditionally when
`P.q ℓ = 1` (including when `top < ℓ`). -/
theorem ckksEvalGateResidues_rotate_eq {m top ℓ : ℕ} (P : LeveledParams m)
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (tr : List (List ℕ × List ℕ)) (w₁ w₂ : ℕ) (hℓ : P.q ℓ ≠ 1 → ℓ ≤ top)
    (ct₁ : Ciphertext (2 ^ m) (P.q ℓ))
    (h₁ : P.q ℓ ≠ 1 → tr.getD w₁ (ctZ (2 ^ m)) = ctResidues ct₁) :
    ckksEvalGateResidues (2 ^ m) (ckksCircuitKeysResidues P rlk rotk top) tr ⟨2, ℓ, w₁, w₂⟩ =
      ctResidues (CKKS.rotate P.b (P.ksLen ℓ) (rotk ℓ) ct₁) := by
  by_cases hq1 : P.q ℓ = 1
  · rw [ckksEvalGateResidues,
      ite_eq_left (Or.inr (keys_qs_getD_le_one_of_q_eq_one P rlk rotk hq1)),
      ctResidues_q1 P hq1]
  · obtain ⟨hqe, hne, _⟩ := ckksEvalGate_active_q P rlk rotk (hℓ hq1) hq1
    have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
    dsimp only [ckksEvalGateResidues]
    rw [hqe, ite_eq_right hne, h₁ hq1]
    simp only [ckksCircuitKeysResidues,
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (hℓ hq1)) 0,
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (hℓ hq1)) [], CKKS.rotate_eq]
    exact automorphKeySwitchResidues_eq P.b 5 odd_five (rotk ℓ) ct₁

private theorem ckksCompileCircuitGo_sound {m top n : ℕ} (P : LeveledParams m)
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inWire : ℕ → ℕ → ℕ) (inCt : (k : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q k))
    (inputs : List (List ℕ × List ℕ)) (hlen : inputs.length = n)
    (hin_eq : ∀ ℓ' idx', inWire ℓ' idx' < n → ℓ' ≤ top →
      inputs.getD (inWire ℓ' idx') (ctZ (2 ^ m)) = ctResidues (inCt ℓ' idx'))
    (acc : List CKKSGateResidues) {ℓ : ℕ} (c : Circuit m ℓ)
    (htop : c.AllLevelsLe top) (hIn : c.AllInputsLt inWire n) :
    let r := ckksCompileCircuitGo inWire n acc c
    let tr := ckksEvalTraceResidues (2 ^ m) (ckksCircuitKeysResidues P rlk rotk top) r.1 inputs
    (∃ ext, r.1 = acc ++ ext) ∧ r.2 < tr.length ∧
      tr.getD r.2 (ctZ (2 ^ m)) = ctResidues (c.evalCt P rlk rotk inCt) := by
  let keys := ckksCircuitKeysResidues P rlk rotk top
  let tr g := ckksEvalTraceResidues (2 ^ m) keys g inputs
  have hsnoc g₁ g := hlen ▸ Cslib.ForMathlib.List.getD_foldl_snoc_append
    (ckksEvalGateResidues (2 ^ m) keys) g₁ g inputs (ctZ (2 ^ m))
  have hkeep {g₁ g₂ w e} (h : g₂ = g₁ ++ e) (hw' : w < (tr g₁).length) :=
    h ▸ (List.foldl_append ▸ Cslib.ForMathlib.List.getD_foldl_snoc_lt e _ hw' (ctZ (2 ^ m)))
  induction c generalizing acc with
  | input ℓ' idx' =>
    have hlt_in : inWire ℓ' idx' < inputs.length := hlen.symm ▸ hIn
    exact ⟨⟨[], by simp [ckksCompileCircuitGo]⟩,
      (Cslib.ForMathlib.List.length_foldl_snoc _ acc inputs).symm ▸
        Nat.lt_of_lt_of_le hlt_in (Nat.le_add_right _ acc.length),
      (Cslib.ForMathlib.List.getD_foldl_snoc_lt acc inputs hlt_in _).trans
        (hin_eq ℓ' idx' hIn htop)⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨⟨_, p₁⟩, w₁, v₁⟩ := ih₁ acc htop.1 hIn.1
    obtain ⟨⟨_, p₂⟩, _, v₂⟩ := ih₂ _ htop.2 hIn.2
    refine ⟨⟨_, (congrArg (· ++ [_]) (p₂.trans (p₁ ▸ List.append_assoc _ _ _))).trans
        (List.append_assoc _ _ _)⟩, (hsnoc _ _).1,
      (hsnoc _ _).2.trans (ckksEvalGateResidues_add_eq P rlk rotk _ _ _
        (fun _ => level_le_of_allLevelsLe htop.1) _ _
        (fun _ => (hkeep p₂ w₁).trans v₁) (fun _ => v₂))⟩
  | mulRescale _ _ ih₁ ih₂ =>
    obtain ⟨⟨_, p₁⟩, w₁, v₁⟩ := ih₁ acc htop.1 hIn.1
    obtain ⟨⟨_, p₂⟩, _, v₂⟩ := ih₂ _ htop.2 hIn.2
    refine ⟨⟨_, (congrArg (· ++ [_]) (p₂.trans (p₁ ▸ List.append_assoc _ _ _))).trans
        (List.append_assoc _ _ _)⟩, (hsnoc _ _).1,
      (hsnoc _ _).2.trans (ckksEvalGateResidues_mulRescale_eq P rlk rotk _ _ _
        (fun _ _ => Nat.lt_of_succ_le (level_le_of_allLevelsLe htop.1)) _ _
        (fun _ _ => (hkeep p₂ w₁).trans v₁) (fun _ _ => v₂))⟩
  | rotate _ ih =>
    obtain ⟨⟨_, p₁⟩, _, v₁⟩ := ih acc htop hIn
    exact ⟨⟨_, p₁ ▸ List.append_assoc _ _ _⟩, (hsnoc _ _).1,
      (hsnoc _ _).2.trans (ckksEvalGateResidues_rotate_eq P rlk rotk _ _ _
        (fun _ => level_le_of_allLevelsLe htop) _ (fun _ => v₁))⟩

/-- Evaluating the compiled post-order circuit of `c : Circuit m ℓ` on the canonical residue
inputs yields `ctResidues (c.evalCt P rlk rotk inCt)`. Only requires `AllLevelsLe`, `AllInputsLt`,
and wire agreement when `P.q ℓ ≠ 1`, plus matching `P.q = 1` on an in-range `.input` leaf when
`P.q ℓ = 1`. -/
theorem ckksEvalCircuitResidues_compile_eq {m top ℓ n : ℕ} (P : LeveledParams m)
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inWire : ℕ → ℕ → ℕ) (inLvl inIdx : ℕ → ℕ)
    (inCt : (k : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q k))
    (c : Circuit m ℓ) (htop : P.q ℓ ≠ 1 → c.AllLevelsLe top)
    (hIn : P.q ℓ ≠ 1 → c.AllInputsLt inWire n)
    (hw : P.q ℓ ≠ 1 → ∀ ℓ' idx', inWire ℓ' idx' < n →
      inLvl (inWire ℓ' idx') = ℓ' ∧ inIdx (inWire ℓ' idx') = idx')
    (hleaf : P.q ℓ = 1 → ∀ idx', c = .input ℓ idx' → inWire ℓ idx' < n →
      P.q (inLvl (inWire ℓ idx')) = 1) :
    ckksEvalCircuitResidues (2 ^ m) (ckksCircuitKeysResidues P rlk rotk top)
        (ckksCompileCircuit inWire n c)
        (List.ofFn fun i : Fin n => ctResidues (inCt (inLvl i.val) (inIdx i.val))) =
      ctResidues (c.evalCt P rlk rotk inCt) := by
  by_cases hq1 : P.q ℓ = 1
  · rw [ctResidues_q1 P hq1]
    cases c with
    | input _ idx' =>
      dsimp only [ckksEvalCircuitResidues, ckksCompileCircuit, ckksCompileCircuitGo,
        ckksEvalTraceResidues]
      rw [List.foldl_nil]
      by_cases hlt : inWire ℓ idx' < n
      · rw [List.getD_ofFn_of_lt _ hlt]
        exact ctResidues_q1 (ℓ := inLvl (inWire ℓ idx')) P (hleaf hq1 idx' rfl hlt) _
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simpa [List.length_ofFn] using Nat.le_of_not_lt hlt),
          Option.getD_none]
    | add _ _ | mulRescale _ _ | rotate _ =>
      dsimp only [ckksEvalCircuitResidues, ckksCompileCircuit, ckksCompileCircuitGo,
        ckksEvalTraceResidues]
      conv_lhs =>
        enter [2, 1]
        rw [← List.length_ofFn
          (f := fun i : Fin n => ctResidues (inCt (inLvl i.val) (inIdx i.val)))]
      rw [(Cslib.ForMathlib.List.getD_foldl_snoc_append _ _ _ _ _).2, ckksEvalGateResidues,
        ite_eq_left (Or.inr (keys_qs_getD_le_one_of_q_eq_one P rlk rotk hq1))]
  · exact (ckksCompileCircuitGo_sound P rlk rotk inWire inCt _ List.length_ofFn
      (fun ℓ' idx' hlt _ => by
        rw [List.getD_ofFn_of_lt _ hlt]
        exact congrArg (fun p : ℕ × ℕ => ctResidues (inCt p.1 p.2))
          (show (inLvl (inWire ℓ' idx'), inIdx (inWire ℓ' idx')) = (ℓ', idx') from
            Prod.ext (hw hq1 ℓ' idx' hlt).1 (hw hq1 ℓ' idx' hlt).2))
      [] c (htop hq1) (hIn hq1)).2.2

/-- Evaluating and returning centered integer decryption coefficients of the compiled circuit of
`c : Circuit m ℓ` at level `ℓ` yields
`List.ofFn (centerLiftPoly ((c.evalCt P rlk rotk inCt).phase (castPoly s_int))).coeffs`
(collapsing unconditionally to `List.replicate (2 ^ m) 0` when `P.q ℓ = 1`). -/
theorem ckksEvalCircuitDecryptResidues_compile_eq {m top ℓ n : ℕ} (P : LeveledParams m)
    (s_int : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inWire : ℕ → ℕ → ℕ) (inLvl inIdx : ℕ → ℕ)
    (inCt : (k : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q k))
    (c : Circuit m ℓ) (htop : P.q ℓ ≠ 1 → c.AllLevelsLe top)
    (hIn : P.q ℓ ≠ 1 → c.AllInputsLt inWire n)
    (hw : P.q ℓ ≠ 1 → ∀ ℓ' idx', inWire ℓ' idx' < n →
      inLvl (inWire ℓ' idx') = ℓ' ∧ inIdx (inWire ℓ' idx') = idx') :
    ckksEvalCircuitDecryptResidues (2 ^ m) (ckksCircuitKeysResidues P rlk rotk top)
        (ckksCompileCircuit inWire n c) (List.ofFn s_int.coeffs)
        (List.ofFn fun i : Fin n => ctResidues (inCt (inLvl i.val) (inIdx i.val))) ℓ =
      List.ofFn (centerLiftPoly ((c.evalCt P rlk rotk inCt).phase
        (castPoly (q := P.q ℓ) s_int))).coeffs := by
  by_cases hq1 : P.q ℓ = 1
  · rw [centerLift_zero_of_q1 P hq1, ckksEvalCircuitDecryptResidues,
      ite_eq_left (keys_qs_getD_le_one_of_q_eq_one P rlk rotk hq1)]
  · obtain ⟨hqe, hne, _⟩ := ckksEvalGate_active_q P rlk rotk
      (level_le_of_allLevelsLe (htop hq1)) hq1
    dsimp only [ckksEvalCircuitDecryptResidues]
    rw [hqe, ite_eq_right (fun h => hne (Or.inr h)),
      intResidues_castPoly (fun _ => P.q_pos ℓ) s_int,
      ckksEvalCircuitResidues_compile_eq P rlk rotk inWire inLvl inIdx inCt c htop hIn hw
        (fun h => absurd h hq1)]
    exact ckksDecryptIntResidues_eq (fun _ => (P.q_pos ℓ).ne') _ _

/-- Applying `CKKS.decode` at any scale `Δ : ℝ` to `ckksEvalCircuitDecryptResidues` on a compiled
`Circuit m ℓ` recovers `CKKS.decrypt` (unconditional at `m = 0`, `Δ = 0`, or `P.q ℓ = 1`, with
level, input, and wire hypotheses guarded on `1 ≤ m → Δ ≠ 0 → P.q ℓ ≠ 1 →`). -/
theorem decode_ckksEvalCircuitDecryptResidues_compile_eq_decrypt {m top ℓ n : ℕ}
    (Δ : ℝ) (P : LeveledParams m) (s_int : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inWire : ℕ → ℕ → ℕ) (inLvl inIdx : ℕ → ℕ)
    (inCt : (k : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q k))
    (c : Circuit m ℓ) (htop : 1 ≤ m → Δ ≠ 0 → P.q ℓ ≠ 1 → c.AllLevelsLe top)
    (hIn : 1 ≤ m → Δ ≠ 0 → P.q ℓ ≠ 1 → c.AllInputsLt inWire n)
    (hw : 1 ≤ m → Δ ≠ 0 → P.q ℓ ≠ 1 → ∀ ℓ' idx', inWire ℓ' idx' < n →
      inLvl (inWire ℓ' idx') = ℓ' ∧ inIdx (inWire ℓ' idx') = idx') :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksEvalCircuitDecryptResidues (2 ^ m) (ckksCircuitKeysResidues P rlk rotk top)
          (ckksCompileCircuit inWire n c) (List.ofFn s_int.coeffs)
          (List.ofFn fun j : Fin n => ctResidues (inCt (inLvl j.val) (inIdx j.val))) ℓ).getD
          i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly (q := P.q ℓ) s_int)
        (c.evalCt P rlk rotk inCt) :=
  decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) Δ _ _ _ fun hd2 hΔ => by
    have hm : 1 ≤ m := by
      cases m with
      | zero => exact absurd hd2 (by decide)
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    exact ckksEvalCircuitDecryptResidues_compile_eq P s_int rlk rotk inWire inLvl inIdx inCt c
      (htop hm hΔ) (hIn hm hΔ) (hw hm hΔ)

/-- End-to-end complex-slot approximation error bound for native leveled CKKS circuit evaluation
and centered integer decryption, chaining directly through `CKKS.approx_eval_error_le`. -/
theorem decode_ckksEvalCircuitDecryptResidues_compile_error_le {m top ℓ n : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (s_int : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inWire : ℕ → ℕ → ℕ) (inLvl inIdx : ℕ → ℕ)
    (inputs : (k : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (inCt : (k : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q k))
    (hkeys : P.ValidKeys s_int rlk rotk) (hinCt : P.ValidInputs hm s_int inputs inCt)
    (hinMag : ∀ k idx j, ‖inputs k idx j‖ ≤ inMag k idx)
    (c : Circuit m ℓ) (htop : c.AllLevelsLe top) (hIn : c.AllInputsLt inWire n)
    (hw : ∀ ℓ' idx', inWire ℓ' idx' < n →
      inLvl (inWire ℓ' idx') = ℓ' ∧ inIdx (inWire ℓ' idx') = idx')
    (hnowrap : P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksEvalCircuitDecryptResidues (2 ^ m) (ckksCircuitKeysResidues P rlk rotk top)
          (ckksCompileCircuit inWire n c) (List.ofFn s_int.coeffs)
          (List.ofFn fun k : Fin n => ctResidues (inCt (inLvl k.val) (inIdx k.val))) ℓ).getD
          i.val 0) j - c.evalPlain hm inputs j‖ ≤
      c.errorBound P inMag / P.Δ ℓ := by
  rw [decode_ckksEvalCircuitDecryptResidues_compile_eq_decrypt (P.Δ ℓ) P s_int rlk rotk
    inWire inLvl inIdx inCt c (fun _ _ _ => htop) (fun _ _ _ => hIn) (fun _ _ _ => hw)]
  exact approx_eval_error_le hm P s_int rlk rotk inputs inMag inCt hkeys hinCt hinMag c hnowrap j

private theorem exists_leaf_of_allInputsLt {m n : ℕ} (inWire : ℕ → ℕ → ℕ) :
    ∀ {ℓ : ℕ} (c : Circuit m ℓ), c.AllInputsLt inWire n → ∃ ℓ' idx', inWire ℓ' idx' < n
  | _, .input ℓ' idx', h => ⟨ℓ', idx', h⟩
  | _, .add c₁ _, h => exists_leaf_of_allInputsLt inWire c₁ h.1
  | _, .mulRescale c₁ _, h => exists_leaf_of_allInputsLt inWire c₁ h.1
  | _, .rotate c₁, h => exists_leaf_of_allInputsLt inWire c₁ h

/-- End-to-end complex-slot approximation error bound for fresh heterogeneous-level encryption,
compiled native leveled CKKS circuit evaluation, and centered integer decryption. Does not
constrain `inLvl` on unread wires beyond `top`. -/
theorem decode_ckksEncryptEvalDecryptCircuitResidues_compile_error_le {m top ℓ n : ℕ} (hm : 1 ≤ m)
    (P : LeveledParams m) (s_int : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inWire : ℕ → ℕ → ℕ) (inLvl inIdx : ℕ → ℕ)
    (masks : (k : ℕ) → ℕ → Negacyclic (ZMod (P.q k)) (2 ^ m))
    (inputs : (k : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ)
    (errs : (k : ℕ) → ℕ → Negacyclic ℤ (2 ^ m)) (inMag : ℕ → ℕ → ℝ)
    (hkeys : P.ValidKeys s_int rlk rotk)
    (herrs : ∀ i < n, ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (errs (inLvl i) (inIdx i)) j‖ ≤ P.freshBound)
    (hinMag : ∀ k idx j, ‖inputs k idx j‖ ≤ inMag k idx)
    (c : Circuit m ℓ) (htop : c.AllLevelsLe top) (hIn : c.AllInputsLt inWire n)
    (hw : ∀ ℓ' idx', inWire ℓ' idx' < n →
      inLvl (inWire ℓ' idx') = ℓ' ∧ inIdx (inWire ℓ' idx') = idx')
    (hnowrap : P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let inLvls := List.ofFn fun i : Fin n => inLvl i.val
    let maskLs := List.ofFn fun i : Fin n => polyResidues (masks (inLvl i.val) (inIdx i.val)).coeffs
    let msgLs := List.ofFn fun i : Fin n =>
      List.ofFn (encode hm (P.Δ (inLvl i.val)) (inputs (inLvl i.val) (inIdx i.val))).coeffs
    let errLs := List.ofFn fun i : Fin n => List.ofFn (errs (inLvl i.val) (inIdx i.val)).coeffs
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksEncryptEvalDecryptCircuitResidues (2 ^ m) (ckksCircuitKeysResidues P rlk rotk top)
          (ckksCompileCircuit inWire n c) (List.ofFn s_int.coeffs)
          inLvls maskLs msgLs errLs ℓ).getD i.val 0) j - c.evalPlain hm inputs j‖ ≤
      c.errorBound P inMag / P.Δ ℓ := by
  classical
  let errs' (k idx : ℕ) : Negacyclic ℤ (2 ^ m) :=
    if ∃ i : Fin n, inLvl i.val = k ∧ inIdx i.val = idx then errs k idx else 0
  let inCt (k idx : ℕ) : Ciphertext (2 ^ m) (P.q k) :=
    encrypt (castPoly (q := P.q k) s_int) (masks k idx) (encode hm (P.Δ k) (inputs k idx))
      (errs' k idx)
  have hfresh_nn : 0 ≤ P.freshBound :=
    let ⟨_, _, h₀⟩ := exists_leaf_of_allInputsLt inWire c hIn
    (norm_nonneg _).trans (herrs _ h₀ ⟨0, halfDim_pos hm⟩)
  have hinCt : P.ValidInputs hm s_int inputs inCt := fun k idx =>
    ⟨errs' k idx, phase_encrypt _ _ _ _, fun j' => by
      by_cases h : ∃ i : Fin n, inLvl i.val = k ∧ inIdx i.val = idx
      · obtain ⟨i, h1, h2⟩ := h
        have hi := herrs i.val i.isLt j'
        rw [h1, h2] at hi
        simpa [errs', show ∃ i' : Fin n, inLvl i'.val = k ∧ inIdx i'.val = idx from ⟨i, h1, h2⟩]
          using hi
      · simpa [errs', h] using hfresh_nn⟩
  dsimp only [ckksEncryptEvalDecryptCircuitResidues]
  rw [Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn,
    Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  rw [decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (castPoly (q := P.q ℓ) s_int) (c.evalCt P rlk rotk inCt) _ fun _ _ => by
    by_cases hq1 : P.q ℓ = 1
    · rw [centerLift_zero_of_q1 P hq1, ckksEvalCircuitDecryptResidues,
        ite_eq_left (keys_qs_getD_le_one_of_q_eq_one P rlk rotk hq1)]
    · obtain ⟨hqe, hne, _⟩ := ckksEvalGate_active_q P rlk rotk
        (level_le_of_allLevelsLe htop) hq1
      dsimp only [ckksEvalCircuitDecryptResidues, ckksEvalCircuitResidues, ckksCompileCircuit]
      rw [hqe, ite_eq_right (fun h => hne (Or.inr h)),
        intResidues_castPoly (fun _ => P.q_pos ℓ) s_int,
        (ckksCompileCircuitGo_sound P rlk rotk inWire inCt _ List.length_ofFn
          (fun ℓ' idx' hlt hle => by
            obtain ⟨hl, hi⟩ := hw ℓ' idx' hlt
            rw [List.getD_ofFn_of_lt _ hlt]
            dsimp only [Function.comp_apply]
            rw [hl, hi]
            by_cases hq1' : P.q ℓ' = 1
            · rw [ctResidues_q1 P hq1',
                ite_eq_left (keys_qs_getD_le_one_of_q_eq_one P rlk rotk hq1')]
            · have hqgt : ¬P.q ℓ' ≤ 1 := Nat.not_le_of_lt
                (Nat.lt_of_le_of_ne (P.q_pos ℓ') (Ne.symm hq1'))
              rw [keys_qs_getD_eq P rlk rotk hle, ite_eq_right hqgt,
                intResidues_castPoly (fun _ => P.q_pos _) s_int]
              have hex : ∃ i' : Fin n, inLvl i'.val = ℓ' ∧ inIdx i'.val = idx' :=
                ⟨⟨inWire ℓ' idx', hlt⟩, hl, hi⟩
              simpa [inCt, errs', hex] using
                ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne') _ _ _ _)
          [] c htop hIn).2.2]
      exact ckksDecryptIntResidues_eq (fun _ => (P.q_pos ℓ).ne') _ _]
  exact approx_eval_error_le hm P s_int rlk rotk inputs inMag inCt hkeys hinCt hinMag c hnowrap j

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem ckksEvalGateResidues_inv {d maxLen maxBits : ℕ} (hd : d ≤ maxLen)
    (hzB : (encNat 0).length ≤ maxBits) (keys : CKKSCircuitKeysResidues)
    (hk : (encNat 0).length + (encCKKSCircuitKeysResidues keys).length ≤ maxBits)
    (tr : List (List ℕ × List ℕ)) (htr : ∀ c ∈ tr, c.1.length ≤ maxLen ∧ c.2.length ≤ maxLen)
    (g : CKKSGateResidues) : ctBounded maxLen maxBits (ckksEvalGateResidues d keys tr g) := by
  have hz := ctBounded_zero hd hzB
  have hqs : (encList encNat keys.qs).length ≤ (encCKKSCircuitKeysResidues keys).length := by
    enc_len [encCKKSCircuitKeysResidues_apply]
  have hqB : (encNat (keys.qs.getD g.level 0)).length ≤ maxBits :=
    (List.getD_mem_or keys.qs g.level 0).elim
      (fun h => (Nat.le_trans (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_succ _)).trans
        ((length_two_encElem_le_encList encNat h).trans
          (hqs.trans ((Nat.le_add_left _ _).trans hk))))
      (fun h => h.symm ▸ hzB)
  have hc1 := (List.getD_mem_or tr g.lhs (ctZ d)).elim (htr _) fun h => h.symm ▸ ⟨hz.1, hz.2.1⟩
  rcases g with ⟨_ | _ | _ | _, level, lhs, rhs⟩ <;> simp only [ckksEvalGateResidues] <;>
    split_ifs with h0 <;> try exact hz
  · exact (ctAddSub_ctBounded (keys.qs.getD level 0) maxLen maxBits
      (fun h => h0 (Or.inr (h.le.trans (Nat.zero_le 1)))) hqB _ _ hc1).1
  · exact ckksMulRescaleResidues_ctBounded d _ _ keys.b _ maxLen maxBits _ _ _ hd hqB hzB
  · obtain ⟨hl1, hl2, hb1, hb2⟩ := automorphKeySwitchResidues_bounds d (keys.qs.getD level 0)
      keys.b (keys.ksLens.getD level 0) 5 (fun _ h => h0 (Or.inr (h.le.trans (Nat.zero_le 1))))
      (keys.rotks.getD level []) (tr.getD lhs (ctZ d))
    exact ⟨hl1.trans hd, hl2.trans hd, fun r hr => (length_encNat_mono (hb1 r hr).le).trans hqB,
      fun r hr => (length_encNat_mono (hb2 r hr).le).trans hqB⟩

/-- `ckksEvalGateResidues` is computable in uniform polynomial time with unary `d` and binary
`keys`, `trace`, and `g`. -/
@[fun_prop]
theorem computableInPolyTime_ckksEvalGateResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {keys : α → CKKSCircuitKeysResidues}
    {trace : α → List (List ℕ × List ℕ)} {g : α → CKKSGateResidues}
    (hd : ComputableInPolyTime d enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSCircuitKeysResidues)
    (htrace : ComputableInPolyTime trace enc (encList encCtResidues))
    (hg : ComputableInPolyTime g enc encCKKSGateResidues) :
    ComputableInPolyTime (fun x => ckksEvalGateResidues (d x) (keys x) (trace x) (g x))
      enc encCtResidues := by
  let z x := ctZ (d x)
  let getN {L : α → List ℕ} {idx : α → ℕ}
      (hL : ComputableInPolyTime L enc (encList encNat))
      (hI : ComputableInPolyTime idx enc encNat) :=
    ComputableInPolyTime.listGetD_binary (encIn := enc) (encA := encNat) (encL := encList encNat)
      0 (l := L) (i := idx) hL hI
  let getK {L : α → List (List (List ℕ × List ℕ))} {idx : α → ℕ}
      (hL : ComputableInPolyTime L enc (encList encKeySwitchKeyResidues))
      (hI : ComputableInPolyTime idx enc encNat) :=
    ComputableInPolyTime.listGetD_binary (encIn := enc) (encA := encKeySwitchKeyResidues)
      (encL := encList encKeySwitchKeyResidues) [] (l := L) (i := idx) hL hI
  have hb := encCKKSCircuitKeysResidues_b_polyTime hkeys
  have hlvl := encCKKSGateResidues_level_polyTime hg
  have hlvl1 : ComputableInPolyTime (fun x => (g x).level + 1) enc encNat := by realize_ppt
  have hqL := getN (encCKKSCircuitKeysResidues_qs_polyTime hkeys) hlvl
  have hqH := getN (encCKKSCircuitKeysResidues_qs_polyTime hkeys) hlvl1
  have hℓL := getN (encCKKSCircuitKeysResidues_ksLens_polyTime hkeys) hlvl
  have hℓH := getN (encCKKSCircuitKeysResidues_ksLens_polyTime hkeys) hlvl1
  have hrlH := getK (encCKKSCircuitKeysResidues_rlks_polyTime hkeys) hlvl1
  have hrtL := getK (encCKKSCircuitKeysResidues_rotks_polyTime hkeys) hlvl
  have hz : ComputableInPolyTime z enc encCtResidues := by realize_ppt
  have hget (idx : α → ℕ) (hidx : ComputableInPolyTime idx enc encNat) :
      ComputableInPolyTime (fun x => (trace x).getD (idx x) (z x)) enc encCtResidues :=
    ComputableInPolyTime.listGetD_binary_dyn htrace hidx hz
  let c₁ x := (trace x).getD (g x).lhs (z x)
  let c₂ x := (trace x).getD (g x).rhs (z x)
  have hc₁ : ComputableInPolyTime c₁ enc encCtResidues :=
    hget _ (encCKKSGateResidues_lhs_polyTime hg)
  have hc₂ : ComputableInPolyTime c₂ enc encCtResidues :=
    hget _ (encCKKSGateResidues_rhs_polyTime hg)
  have hbody : ComputableInPolyTime (fun x =>
      if d x = 0 ∨ (keys x).qs.getD (g x).level 0 ≤ 1 then z x
      else if (g x).tag = 0 then ctAddResidues ((keys x).qs.getD (g x).level 0) (c₁ x) (c₂ x)
      else if (g x).tag = 1 then
        if (keys x).qs.getD ((g x).level + 1) 0 ≤ 1 then z x
        else ckksMulRescaleResidues (d x) ((keys x).qs.getD ((g x).level + 1) 0)
          ((keys x).qs.getD (g x).level 0) (keys x).b ((keys x).ksLens.getD ((g x).level + 1) 0)
          ((keys x).rlks.getD ((g x).level + 1) []) (c₁ x) (c₂ x)
      else if (g x).tag = 2 then
        automorphKeySwitchResidues (d x) ((keys x).qs.getD (g x).level 0) (keys x).b
          ((keys x).ksLens.getD (g x).level 0) 5 ((keys x).rotks.getD (g x).level []) (c₁ x)
      else z x) enc encCtResidues := by realize_ppt
  refine hbody.of_enc_eq fun x => congrArg encCtResidues ?_
  dsimp only [ckksEvalGateResidues, z, c₁, c₂]
  by_cases h0x : d x = 0 ∨ (keys x).qs.getD (g x).level 0 ≤ 1
  · simp only [h0x, ↓reduceIte]
  · simp only [h0x, ↓reduceIte]
    rcases (g x).tag with _ | _ | _ | _ <;> simp

/-- `ckksEvalTraceResidues` is computable in uniform polynomial time with unary `d` and binary
`keys`, `gates`, and `inputs`. -/
@[fun_prop]
theorem computableInPolyTime_ckksEvalTraceResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {keys : α → CKKSCircuitKeysResidues}
    {gates : α → List CKKSGateResidues} {inputs : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSCircuitKeysResidues)
    (hgates : ComputableInPolyTime gates enc (encList encCKKSGateResidues))
    (hinputs : ComputableInPolyTime inputs enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksEvalTraceResidues (d x) (keys x) (gates x) (inputs x))
      enc (encList encCtResidues) := by
  let step (p : ℕ × CKKSCircuitKeysResidues) acc g := acc ++ [ckksEvalGateResidues p.1 p.2 acc g]
  have hstep : ComputableInPolyTime (fun w => step w.1.1 w.1.2 w.2) (encProd (encProd
      (encProd encUnary encCKKSCircuitKeysResidues) (encList encCtResidues))
      encCKKSGateResidues) (encList encCtResidues) := by realize_ppt [step]
  let maxLen x := d x + (encList encCtResidues (inputs x)).length
  let maxBits x := (encNat 0).length + (encCKKSCircuitKeysResidues (keys x)).length +
    (encList encCtResidues (inputs x)).length
  let ctB x := 3 * (maxLen x * (2 * maxBits x + 1)) + 1
  refine (ComputableInPolyTime.foldlWith_spec (hd.prod hkeys) hgates hinputs hstep
    (fun x cs acc => acc.length = (inputs x).length + cs.length ∧
      ∀ c ∈ acc, ctBounded (maxLen x) (maxBits x) c)
    (fun x => ⟨by simp, fun c hc => by
      have h1 := length_two_encElem_le_encList encCtResidues hc
      have h2 : (encCtResidues c).length = 2 * (encList encNat c.1).length + 1 +
          (encList encNat c.2).length := by simp [encCtResidues, encProd_apply, length_delimit]
      have hb (l : List ℕ) (hl : (encList encNat l).length ≤
          (encList encCtResidues (inputs x)).length) :
          l.length ≤ maxLen x ∧ ∀ r ∈ l, (encNat r).length ≤ maxBits x :=
        ⟨(Cslib.Encoding.length_le_length_encList encNat l).trans (hl.trans (Nat.le_add_left _ _)),
         fun _ hr => (Nat.le_trans (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_succ _)).trans
           ((length_two_encElem_le_encList encNat hr).trans (hl.trans (Nat.le_add_left _ _)))⟩
      exact ⟨(hb c.1 (by omega)).1, (hb c.2 (by omega)).1,
        (hb c.1 (by omega)).2, (hb c.2 (by omega)).2⟩⟩)
    (fun x _ acc g _ ⟨hl, hm⟩ =>
      ⟨by simp [step, hl, Nat.add_assoc], fun c hc => (List.mem_append.mp hc).elim (hm c)
        fun h => (List.mem_singleton.mp h) ▸ ckksEvalGateResidues_inv
          (Nat.le_add_right _ _) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (keys x)
          (Nat.le_add_right _ _) acc (fun a ha => ⟨(hm a ha).1, (hm a ha).2.1⟩) g⟩)
    (size := fun x => ((inputs x).length + (gates x).length) * (2 * ctB x + 1))
    (by dsimp only [ctB, maxLen, maxBits]
        growth_poly)
    (fun x _ acc hpre ⟨hl, hm⟩ => length_encList_le_mul encCtResidues
      (hl.le.trans (Nat.add_le_add_left hpre.length_le _))
      fun c hc => ctBounded_enc_le (hm c hc))).1

/-- `ckksEvalCircuitResidues` is computable in uniform polynomial time with unary `d` and binary
`keys`, `circ`, and `inputs`. -/
@[fun_prop]
theorem computableInPolyTime_ckksEvalCircuitResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {keys : α → CKKSCircuitKeysResidues} {circ : α → CKKSCircuitResidues}
    {inputs : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSCircuitKeysResidues)
    (hcirc : ComputableInPolyTime circ enc encCKKSCircuitResidues)
    (hinputs : ComputableInPolyTime inputs enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksEvalCircuitResidues (d x) (keys x) (circ x) (inputs x))
      enc encCtResidues := by
  have htr := computableInPolyTime_ckksEvalTraceResidues hd hkeys
    (encCKKSCircuitResidues_gates_polyTime hcirc) hinputs
  have hz : ComputableInPolyTime (fun x => ctZ (d x)) enc encCtResidues := by realize_ppt
  exact ComputableInPolyTime.listGetD_binary_dyn htr (encCKKSCircuitResidues_outWire_polyTime
    hcirc) hz

/-- `ckksEvalCircuitDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `keys`, `circ`, `s_key`, `inputs`, and `outLvl` (computing centered integer decryption). -/
@[fun_prop]
theorem computableInPolyTime_ckksEvalCircuitDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d outLvl : α → ℕ} {keys : α → CKKSCircuitKeysResidues} {circ : α → CKKSCircuitResidues}
    {s_key : α → List ℤ} {inputs : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSCircuitKeysResidues)
    (hcirc : ComputableInPolyTime circ enc encCKKSCircuitResidues)
    (hs : ComputableInPolyTime s_key enc (encList encIntBin))
    (hinputs : ComputableInPolyTime inputs enc (encList encCtResidues))
    (hlvl : ComputableInPolyTime outLvl enc encNat) :
    ComputableInPolyTime
      (fun x => ckksEvalCircuitDecryptResidues (d x) (keys x) (circ x) (s_key x)
        (inputs x) (outLvl x))
      enc (encList encIntBin) := by
  have hqOut := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
    (encCKKSCircuitKeysResidues_qs_polyTime hkeys) hlvl
  have hsOut := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hqOut.comp (ComputableInPolyTime.fst enc encIntBin)))
    ComputableInPolyTime.id' hs
  realize_ppt [ckksEvalCircuitDecryptResidues]

/-- `ckksEncryptEvalDecryptCircuitResidues` is computable in uniform polynomial time with unary `d`
and binary `keys`, `circ`, `s_key`, `inLvls`, `masks`, `msgs`, `errs`, and `outLvl` (computing
fresh heterogeneous-level encryption, leveled evaluation, and centered integer decryption). -/
@[fun_prop]
theorem computableInPolyTime_ckksEncryptEvalDecryptCircuitResidues {α : Type}
    {enc : α ↪ List Bool} {d outLvl : α → ℕ} {keys : α → CKKSCircuitKeysResidues}
    {circ : α → CKKSCircuitResidues} {s_key : α → List ℤ} {inLvls : α → List ℕ}
    {masks : α → List (List ℕ)} {msgs errs : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSCircuitKeysResidues)
    (hcirc : ComputableInPolyTime circ enc encCKKSCircuitResidues)
    (hs : ComputableInPolyTime s_key enc (encList encIntBin))
    (hLvls : ComputableInPolyTime inLvls enc (encList encNat))
    (hmasks : ComputableInPolyTime masks enc (encList (encList encNat)))
    (hmsgs : ComputableInPolyTime msgs enc (encList (encList encIntBin)))
    (herrs : ComputableInPolyTime errs enc (encList (encList encIntBin)))
    (hlvl : ComputableInPolyTime outLvl enc encNat) :
    ComputableInPolyTime
      (fun x => ckksEncryptEvalDecryptCircuitResidues (d x) (keys x) (circ x) (s_key x)
        (inLvls x) (masks x) (msgs x) (errs x) (outLvl x))
      enc (encList encIntBin) := by
  let encRow := encProd (encProd (encProd encNat (encList encNat)) (encList encIntBin))
    (encList encIntBin)
  let encIn := encProd enc encRow
  have hrowX : ComputableInPolyTime (fun p => p.1) encIn enc :=
    ComputableInPolyTime.fst enc encRow
  have hlvlIn : ComputableInPolyTime (fun (_, (((lvl, _), _), _)) => lvl) encIn encNat := by
    realize_ppt
  have haIn : ComputableInPolyTime (fun (_, (((_, a), _), _)) => a) encIn (encList encNat) := by
    realize_ppt
  have hmIn : ComputableInPolyTime (fun (_, ((_, m), _)) => m) encIn (encList encIntBin) := by
    realize_ppt
  have heIn : ComputableInPolyTime (fun (_, (_, e)) => e) encIn (encList encIntBin) := by
    realize_ppt
  have hqIn : ComputableInPolyTime
      (fun p => (keys p.1).qs.getD (p.2 |> fun (((lvl, _), _), _) => lvl) 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
      ((encCKKSCircuitKeysResidues_qs_polyTime hkeys).comp hrowX) hlvlIn
  have hsIn : ComputableInPolyTime
      (fun p => (s_key p.1).map fun c =>
        (c % ((keys p.1).qs.getD (p.2 |> fun (((lvl, _), _), _) => lvl) 0 : ℤ)).toNat)
      encIn (encList encNat) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd encIn encIntBin)
        (hqIn.comp (ComputableInPolyTime.fst encIn encIntBin)))
      ComputableInPolyTime.id' (hs.comp hrowX)
  have hqLe1 : ComputableInPolyTime
      (fun p => decide ((keys p.1).qs.getD (p.2 |> fun (((lvl, _), _), _) => lvl) 0 ≤ 1))
      encIn encBool := by realize_ppt
  have hzIn : ComputableInPolyTime (fun p => ctZ (d p.1)) encIn encCtResidues := by realize_ppt
  have hencOne : ComputableInPolyTime
      (fun p =>
        let qIn := (keys p.1).qs.getD (p.2 |> fun (((lvl, _), _), _) => lvl) 0
        if qIn ≤ 1 then ctZ (d p.1)
        else ckksEncryptResidues (d p.1) qIn
          ((s_key p.1).map fun c => (c % (qIn : ℤ)).toNat)
          (p.2 |> fun (((_, a), _), _) => a)
          (p.2 |> fun ((_, m), _) => m)
          (p.2 |> fun (_, e) => e))
      encIn encCtResidues := by
    simpa only [decide_eq_true_eq, Function.comp_apply] using ComputableInPolyTime.ite' hqLe1 hzIn
      (computableInPolyTime_ckksEncryptResidues (hd.comp hrowX) hqIn hsIn haIn hmIn heIn)
  have hzip : ComputableInPolyTime
      (fun x => (((inLvls x).zip (masks x)).zip (msgs x)).zip (errs x)) enc (encList encRow) := by
    realize_ppt
  have hinputs := ComputableInPolyTime.mapWith hencOne ComputableInPolyTime.id' hzip
  exact computableInPolyTime_ckksEvalCircuitDecryptResidues hd hkeys hcirc hs hinputs hlvl

end Cslib.Crypto.RLWE.CKKS
