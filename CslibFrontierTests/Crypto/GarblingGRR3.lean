/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Garbling.GRR3
import CslibFrontier.Crypto.Primitives.Garbling.GRR3.Scheme
import CslibFrontier.Crypto.Primitives.Garbling.GRR3.Simulator
import CslibFrontier.Crypto.Primitives.Garbling.GRR3.Reduction
import CslibFrontier.Crypto.Primitives.Garbling.GRR3.Privacy
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
import CslibFrontier.Tactic.PolyTime

/-!
# Regression tests for GRR3 garbled row reduction

Checks the typed GRR3 construction (`GRR3`), the word-level scheme (`GRR3.Scheme`), the `prv.sim`
and `obv.sim` simulators (`GRR3.Simulator`), and the asymptotic security theorems (`GRR3.Privacy`)
under module encapsulation:

* Concrete 1-gate (`AND`, `XOR`, `NAND`) and 2-gate (`(x₀ && x₁) ^^ x₁`) evaluations on all four
  Boolean input pairs at `k = 2`.
* Exact `25%` typed table reduction (`card_nonZeroRow` = `3 * s` vs `4 * s` rows) and strict
  word-level size reduction (`GRR3.length_fnWord_lt_valid`) over `PointPermute.scheme`.
* Instantiations of `GRR3.scheme_isValid`, `GRR3.scheme_wellTyped`, `GRR3.scheme_isEfficient`,
  `GRR3.isPPTOn_simWord`, `GRR3.isPPTOn_simObvWord`,
  `PseudorandomFunction.prvSimSecureUniversal_grr3`, `PseudorandomFunction.prvSim_grr3`, and
  `PseudorandomFunction.negligible_obvSimAdvantage_simObvWord`.
* Negative counterexample perturbing the omitted `00` row of a 1-gate `AND` table (`expandTable`
  replaced on the all-false colour row by `(0, true)` instead of `(0, false)`), demonstrating that
  evaluation fails on the input exercising the omitted `00` row.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.GarblingGRR3

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling

/-! ### Concrete 1-gate and 2-gate circuits -/

/-- One `AND` gate on two inputs (`n = 2`, `m = 1`, `q = 1`). -/
def andGate : ConventionalCircuit := ⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩

/-- One `XOR` gate on two inputs (`n = 2`, `m = 1`, `q = 1`). -/
def xorGate : ConventionalCircuit := ⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => xor⟩

/-- One `NAND` gate on two inputs (`n = 2`, `m = 1`, `q = 1`). -/
def nandGate : ConventionalCircuit :=
  ⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ a b => !(a && b)⟩

/-- Two-gate circuit computing `x₁ ^^ (x₀ && x₁)` (`n = 2`, `m = 1`, `q = 2`). -/
def twoGate : ConventionalCircuit :=
  ⟨2, 1, 2,
    fun g => if g.val = 0 then 1 else 2,
    fun g => if g.val = 0 then 2 else 3,
    fun g => if g.val = 0 then (· && ·) else xor⟩

/-- Validity proofs for the concrete test circuits. -/
def validAnd : ValidCircuit := ⟨andGate, by decide⟩
def validXor : ValidCircuit := ⟨xorGate, by decide⟩
def validNand : ValidCircuit := ⟨nandGate, by decide⟩
def validTwo : ValidCircuit := ⟨twoGate, by decide⟩

/-- A polynomial-time keyed family on words for concrete execution tests. -/
def xorFamily (key t : List Bool) : List Bool := List.zipWith xor (key ++ key) (t ++ t ++ t)

/-- Fixed coins for `k = 2`, `n = 2`, `m = 1`, `q = 1` (`coinLen 2 2 1 1 = 21`). -/
def coins1 : List Bool := List.ofFn fun i : Fin 21 => decide (i.val % 3 = 1)

/-- Fixed coins for `k = 2`, `n = 2`, `m = 1`, `q = 2` (`coinLen 2 2 1 2 = 27`). -/
def coins2 : List Bool := List.ofFn fun i : Fin 27 => decide (i.val % 5 = 2)

/-- 1-gate `AND` evaluates and decodes accurately on all four input pairs. -/
example : ∀ x₀ x₁ : Bool,
    let g := (GRR3.scheme xorFamily).gb 2 validAnd coins1
    (GRR3.scheme xorFamily).decode g.decInfo
      ((GRR3.scheme xorFamily).evalGarbled g.fn
        ((GRR3.scheme xorFamily).encode g.encInfo [x₀, x₁])) =
      some [x₀ && x₁] := by
  simp only [GRR3.scheme, GRR3.fnWord, GRR3.evalWord, PointPermute.fnDecoder.decode_enc]
  decide

/-- 1-gate `XOR` evaluates and decodes accurately on all four input pairs. -/
example : ∀ x₀ x₁ : Bool,
    let g := (GRR3.scheme xorFamily).gb 2 validXor coins1
    (GRR3.scheme xorFamily).decode g.decInfo
      ((GRR3.scheme xorFamily).evalGarbled g.fn
        ((GRR3.scheme xorFamily).encode g.encInfo [x₀, x₁])) =
      some [xor x₀ x₁] := by
  simp only [GRR3.scheme, GRR3.fnWord, GRR3.evalWord, PointPermute.fnDecoder.decode_enc]
  decide

/-- 1-gate `NAND` evaluates and decodes accurately on all four input pairs. -/
example : ∀ x₀ x₁ : Bool,
    let g := (GRR3.scheme xorFamily).gb 2 validNand coins1
    (GRR3.scheme xorFamily).decode g.decInfo
      ((GRR3.scheme xorFamily).evalGarbled g.fn
        ((GRR3.scheme xorFamily).encode g.encInfo [x₀, x₁])) =
      some [!(x₀ && x₁)] := by
  simp only [GRR3.scheme, GRR3.fnWord, GRR3.evalWord, PointPermute.fnDecoder.decode_enc]
  decide

/-- 2-gate circuit `(x₀ && x₁) ^^ x₁` evaluates and decodes accurately on all four input pairs. -/
example : ∀ x₀ x₁ : Bool,
    let g := (GRR3.scheme xorFamily).gb 2 validTwo coins2
    (GRR3.scheme xorFamily).decode g.decInfo
      ((GRR3.scheme xorFamily).evalGarbled g.fn
        ((GRR3.scheme xorFamily).encode g.encInfo [x₀, x₁])) =
      some [xor (x₀ && x₁) x₁] := by
  simp only [GRR3.scheme, GRR3.fnWord, GRR3.evalWord, PointPermute.fnDecoder.decode_enc]
  decide

/-- Every outcome of `(GRR3.scheme xorFamily).garble` at every `k > 0` computes `twoGate`. -/
example (k : ℕ) (hk : 0 < k) (x₀ x₁ : Bool) (g : Scheme.Garbled)
    (hg : g ∈ (ProbComp.eval ((GRR3.scheme xorFamily).garble k validTwo)).support) :
    (GRR3.scheme xorFamily).decode g.decInfo
      ((GRR3.scheme xorFamily).evalGarbled g.fn
        ((GRR3.scheme xorFamily).encode g.encInfo [x₀, x₁])) =
      some [xor (x₀ && x₁) x₁] := by
  rw [(GRR3.scheme_isValid xorFamily).correct k hk validTwo [x₀, x₁] rfl g hg]
  cases x₀ <;> cases x₁ <;> rfl

/-! ### Exact 25% table reduction and strict word-level size reduction -/

/-- A binary circuit of `s` gates stores `3 * s` non-zero rows in `GRR3` (25% fewer than `4 * s`).
-/
example (f : ValidCircuit) :
    Fintype.card (GRR3.NonZeroRow (ConventionalCircuit.toCircuit f).topology) =
      3 * f.val.q := by
  rw [GRR3.card_nonZeroRow _ (ConventionalCircuit.arity_topology_toCircuit f),
    ConventionalCircuit.size_toCircuit]

/-- Strict word-level size reduction over `PointPermute` on any valid circuit (including `andGate`
and `twoGate`). -/
example (k : ℕ) (f : ValidCircuit) (c c' : List Bool) :
    (GRR3.fnWord xorFamily k f.val c).length <
      (PointPermute.fnWord xorFamily k f.val c').length :=
  GRR3.length_fnWord_lt_valid xorFamily k f c c'

/-- Concrete bit lengths at `k = 2`: `GRR3` is strictly shorter than `PointPermute` on both the
1-gate `AND` and the 2-gate circuit. -/
example :
    ((GRR3.scheme xorFamily).gb 2 validAnd coins1).fn.length <
      ((PointPermute.scheme xorFamily).gb 2 validAnd coins1).fn.length ∧
    ((GRR3.scheme xorFamily).gb 2 validTwo coins2).fn.length <
      ((PointPermute.scheme xorFamily).gb 2 validTwo coins2).fn.length := by
  decide

/-! ### Typed `Garbled3.run` and negative counterexample on the omitted `00` row -/

/-- Typed `Garbled3.run` recovers `C.eval` on the 1-gate `AND` circuit for all inputs, permutation
bits, base keys, and decoding coins. -/
example (permIn : Fin 2 → Bool) (decCoin : Fin 1 → Bool) (x : Fin 2 → Bool) :
    let C := ConventionalCircuit.toCircuit validAnd
    let F : BitString 2 → Slot C.topology → BitString 2 × Bool :=
      fun k _ => (k, false)
    ∀ baseKey : Wire validAnd.val.n C.size × Bool → BitString 2,
      let gb := GRR3.garble3With C fullInterpretation F id permIn baseKey decCoin
      gb.run F id x = C.eval fullInterpretation x := by
  intro C F baseKey gb
  exact GRR3.decode_Garbled3_run C fullInterpretation F id permIn baseKey decCoin x

/-- **Negative counterexample:** replacing the implicit all-zero `00` row `(0, false)` in
`GRR3.expandTable` with `(0, true)` flips the decoded colour bit whenever evaluation traverses the
`00` row (here `permIn = false`, `decCoin = false`, `F = 0`, input `x = (false, false)`). -/
example :
    let C := ConventionalCircuit.toCircuit validAnd
    let F : BitString 2 → Slot C.topology → BitString 2 × Bool :=
      fun _ _ => (0, false)
    let gb := GRR3.garble3With C fullInterpretation F id
      (fun _ => false) (fun _ => 0) (fun _ => false)
    let badGb : Garbled C.topology (BitString 2) :=
      { table := fun r =>
          if r.snd = fun _ => false then (0, true) else GRR3.expandTable gb.table r
        encoding := gb.encoding
        decoding := gb.decoding }
    let o : Fin validAnd.val.m := ⟨0, by decide⟩
    badGb.run F id (fun _ => false) o + gb.outFlip o ≠
      C.eval fullInterpretation (fun _ => false) o := by
  intro C F gb badGb o
  have hreal : C.eval fullInterpretation (fun _ => false) o = false := by
    have h := congrArg (fun l => l.getD 0 false)
      (ConventionalCircuit.eval_toCircuit validAnd (fun _ => false))
    have hval : (ConventionalCircuit.evalCirc validAnd.val
        (List.ofFn (fun _ : Fin validAnd.val.n => false))).getD 0 false = false := by
      decide
    rw [hval] at h
    have hm : 0 < validAnd.val.m := by decide
    simpa [C, o, hm] using h
  have hdiff : badGb.run F id (fun _ => false) o + gb.outFlip o = true := by
    have hgood := congrFun
      (GRR3.decode_Garbled3_run C fullInterpretation F id
        (fun _ => false) (fun _ => 0) (fun _ => false) (fun _ => false)) o
    have hbad_eval : badGb.run F id (fun _ => false) o = !(gb.toGarbled.run F id
        (fun _ => false) o) := by
      have hsz : C.size = 1 := ConventionalCircuit.size_toCircuit validAnd
      let g0 : Fin C.size := ⟨0, by omega⟩
      have hwire : C.topology.outputs o = .gate g0 := by
        apply Wire.toNat_injective
        change (C.outputs o).toNat = (Wire.gate g0).toNat
        rw [ConventionalCircuit.toNat_outputs_toCircuit]
        simp [validAnd, andGate, o, g0]
      have hinp : ∀ (a : Fin (C.topology.arity g0)),
          ∃ i : Fin validAnd.val.n, C.topology.wires g0 a = .input i := fun a => by
        have hord := C.isOrdered_topology g0 a
        match hw : C.topology.wires g0 a with
        | .input i => exact ⟨i, rfl⟩
        | .gate g' =>
          have : g'.val < g0.val := by
            simp only [hw, Wire.toNat_gate] at hord; omega
          omega
      have henc : ∀ i : Fin validAnd.val.n, (encode gb.encoding (fun _ => false) i).snd = false :=
        fun i => by
          simp only [encode, gb, GRR3.garble3With, inputEncoding, GRR3.grr3Perm,
            GRR3.grr3WireState_input]
          rfl
      have heval_tbl : ∀ (tbl : Row C.topology → BitString 2 × Bool),
          evaluate C.topology F id tbl (encode gb.encoding (fun _ => false)) o =
            tbl ⟨g0, fun _ => false⟩ := fun tbl => by
        simp only [evaluate, hwire, show validAnd.val.n = 2 from rfl, hsz,
          Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [evalStep]
        have hcol : (fun k =>
            (evalStep C.topology F id tbl (encode gb.encoding (fun _ => false))
              (evalStep C.topology F id tbl (encode gb.encoding (fun _ => false)) 0)
              (C.topology.wires g0 k)).snd) = fun _ => false := by
          funext a
          obtain ⟨i, hi⟩ := hinp a
          rw [hi, evalStep]
          exact henc i
        rw [hcol]
        have hzero :
            (∑ k : Fin (C.topology.arity g0),
              F (evalStep C.topology F id tbl (encode gb.encoding (fun _ => false))
                  (evalStep C.topology F id tbl (encode gb.encoding (fun _ => false)) 0)
                  (C.topology.wires g0 k)).fst
                (id ⟨⟨g0, fun _ => false⟩, k⟩)) = 0 :=
          Finset.sum_eq_zero fun _ _ => rfl
        rw [hzero, sub_zero]
      have h1 : badGb.run F id (fun _ => false) o = true := by
        simp only [Garbled.run, decode]
        change (evaluate C.topology F id badGb.table (encode gb.encoding (fun _ => false)) o).snd +
          false = true
        rw [heval_tbl badGb.table]
        simp only [badGb, ↓reduceIte]
        decide
      have h2 : gb.toGarbled.run F id (fun _ => false) o = false := by
        simp only [Garbled.run, decode, GRR3.Garbled3.toGarbled]
        change (evaluate C.topology F id (GRR3.expandTable gb.table)
          (encode gb.encoding (fun _ => false)) o).snd + false = false
        rw [heval_tbl (GRR3.expandTable gb.table)]
        simp only [GRR3.expandTable]
        rfl
      rw [h1, h2]
      rfl
    have hrun : gb.toGarbled.run F id (fun _ => false) o + gb.outFlip o = false := by
      simpa [GRR3.Garbled3.run, hreal] using hgood
    rw [hbad_eval]
    revert hrun
    cases gb.toGarbled.run F id (fun _ => false) o <;> cases gb.outFlip o <;> decide
  rw [hreal, hdiff]
  decide

/-! ### Efficiency and asymptotic `prv.sim` / `obv.sim` instantiations -/

section Asymptotic

open Turing.MultiTapeTM

private lemma xorFamily_polyTime :
    ComputableInPolyTime xorFamily.uncurry (encPair encBits encBits) encBits := by
  have hk : ComputableInPolyTime (fun p : List Bool × List Bool => p.fst)
      (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
  have ht : ComputableInPolyTime (fun p : List Bool × List Bool => p.snd)
      (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
  change ComputableInPolyTime
    (fun p : List Bool × List Bool => List.zipWith xor (p.fst ++ p.fst) (p.snd ++ p.snd ++ p.snd))
    (encPair encBits encBits) encBits
  polytime

/-- `GRR3.scheme` is valid, well-typed, and uniform strict PPT on `xorFamily`. -/
example : (GRR3.scheme xorFamily).IsValid := GRR3.scheme_isValid xorFamily
example : (GRR3.scheme xorFamily).WellTyped := GRR3.scheme_wellTyped xorFamily
example : (GRR3.scheme xorFamily).IsEfficient encValidCircuit :=
  GRR3.scheme_isEfficient xorFamily_polyTime

/-- Both `GRR3.simWord` and `GRR3.simObvWord` are uniform strict PPT on `xorFamily`. -/
example :
    Probability.IsPPTOn (encPair encUnary (encPair encBits encValidTopo)) encPrvView
      (fun p => GRR3.simWord xorFamily p.fst p.snd.fst p.snd.snd) :=
  GRR3.isPPTOn_simWord xorFamily_polyTime

example :
    Probability.IsPPTOn (encPair encUnary encValidTopo) GRR3.encObvView
      (fun p => GRR3.simObvWord xorFamily p.fst p.snd) :=
  GRR3.isPPTOn_simObvWord xorFamily_polyTime

/-- Any PRF family yields universal `prv.sim`, standard `prv.sim`, and `obv.sim` security for
`GRR3.scheme`. -/
example {family : List Bool → List Bool → List Bool} (h : PseudorandomFunction family) :
    (GRR3.scheme family).PrvSimSecureUniversal phiTopo encValidCircuit encValidTopo ∧
    (GRR3.scheme family).PrvSimSecure phiTopo encValidCircuit encValidTopo :=
  ⟨h.prvSimSecureUniversal_grr3, h.prvSim_grr3⟩

example {family : List Bool → List Bool → List Bool} (h : PseudorandomFunction family)
    {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → ObvSimAdversary ValidCircuit σ}
    (hB : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit)
      (encOption GRR3.encObvView) encBool encσ B) :
    Negligible fun k =>
      obvSimAdvantage (GRR3.scheme family) phiTopo k (GRR3.simObvWord family k) (B k) :=
  h.negligible_obvSimAdvantage_simObvWord hB

end Asymptotic

end CslibFrontierTests.Crypto.GarblingGRR3
