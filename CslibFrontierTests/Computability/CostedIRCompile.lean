/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.Turing
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# End-to-end tests and uniform algorithm pilots for `CostedIR` compilation

This file is a `module` client with ordinary imports: every check is an `example` (zero public
declarations). The examples verify four end-to-end compilation targets:

1. **Popcount at logarithmic word width (`fun bs : List Bool => bs.count true`)**
   uses one unclamped `foldrB` expression for all input lengths `N` with linear specialized cost
   and width annotation at most `Nat.log 2 N + 1`. It compiles to
   `WordRAM.UniformComputableInPolyTime .standard` at logarithmic word width and transfers to
   `Turing.MultiTapeTM.ComputableInPolyTime`.
2. **Element distinctness (`fun xs : List ℕ => decide xs.Nodup`)** uses a nested `whileB`,
   `caseList`, and unclamped `anyB` to decide `xs.Nodup` for all `xs : List ℕ`. The width annotation
   equals `listInputBitWidth xs` and the specialized cost is quadratic. Compilation gives both
   `WordRAM.UniformDecidableInTime .standard` and `Turing.MultiTapeTM.ComputableInPolyTime`.
3. **`by realize` `Memory.Prog` op inside a runtime-bounded `whileB` loop (and scalar composite)**:
   an arena-allocating `Memory.Prog` certified automatically by `by realize`, lifted through
   `UniformOpsRealization.ofRealizesExact`, invoked via `.op` inside both a runtime-bounded
   `whileB` + `caseList` loop over arbitrary-length `List ℕ` and a scalar `caseOpt`/`caseSum`
   expression, compiled to flat deterministic width-blind `WordRAM.Program .standard` and
   `Turing.MultiTapeTM.ComputableInPolyTime`.
4. **Unclamped `take`, `appendL`, `mapB`, `findB` composite**:
   exercises unclamped list combinators end-to-end on arbitrary `List ℕ` inputs into
   `Turing.MultiTapeTM.ComputableInPolyTime`.
-/

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM
  Cslib.WordRAM.Realization

/-! ## 1. Popcount at logarithmic word width -/

/-- One fixed unclamped `foldrB` expression computes `bs.count true` for every bitstring
`bs : List Bool` with width annotation at most `Nat.log 2 bs.length + 1`. It compiles to
logarithmic-width `WordRAM.UniformComputableInPolyTime .standard` and transfers to
`Turing.MultiTapeTM.ComputableInPolyTime`. -/
example :
    WordRAM.UniformComputableInPolyTime .standard
      (fun bs : List Bool => bs.count true) (fun _ => bitsToWords) List.length ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun bs : List Bool => bs.count true)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
  let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
  let O₀ : OpSig Empty :=
    { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
  let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
  let ePop : Expr O₀ [.list .nat] .nat := .foldrB .v0 (.nat 0) (.add .v0 .v1)
  have heval_fold : ∀ (ys : List Bool) (acc : ℕ),
      (bitsToWords ys).foldr (fun x a => x + a) acc = ys.count true + acc := by
    intro ys
    induction ys with
    | nil => intro acc; simp [bitsToWords]
    | cons b tl ih =>
      intro acc
      have hmap : bitsToWords (b :: tl) = (if b then 1 else 0) :: bitsToWords tl := rfl
      rw [hmap, List.foldr_cons, ih]
      cases b
      · simp
      · simp; omega
  have heval : ∀ bs : List Bool,
      ePop.eval OI₀ (.cons (bitsToWords bs) .nil) = bs.count true := fun bs => by
    simpa only [ePop, Expr.eval, Expr.v0, Expr.v1, Env.get, Nat.add_zero] using heval_fold bs 0
  have hcost_fold : ∀ (xs : List ℕ) (acc : ℕ),
      foldrCostAt (fun x a => x + a) (fun _ _ => 3) acc xs = 4 * xs.length := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons _ tl ih =>
      intro acc
      simp only [foldrCostAt, List.length_cons, ih]
      omega
  have hcost : ∀ bs : List Bool,
      ePop.costAt OI₀ (.cons (bitsToWords bs) .nil) ≤ 4 * bs.length + 3 := fun bs => by
    have hlen : (bitsToWords bs).length = bs.length := List.length_map ..
    have h0 : RAM.bitLength 0 = 1 := rfl
    simp only [ePop, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, h0, hcost_fold, hlen]
    omega
  have hwidth_fold : ∀ (W : ℕ) (ys : List Bool) (acc : ℕ),
      RAM.bitLength (ys.count true + acc) ≤ W →
      foldrWidthAt (fun x a => x + a) (fun W' x a => max W' (RAM.bitLength (x + a)))
        W acc (bitsToWords ys) ≤ W := by
    intro W ys
    induction ys with
    | nil => intro _ _; exact le_rfl
    | cons b tl ih =>
      intro acc hW
      have hsub : tl.count true + acc ≤ (b :: tl).count true + acc := by
        cases b <;> simp
      have hih := ih acc ((RAM.bitLength_mono hsub).trans hW)
      have hfoldEq : (bitsToWords tl).foldr (fun x a => x + a) acc = tl.count true + acc :=
        heval_fold tl acc
      have hsumEq : (if b then 1 else 0) + (tl.count true + acc) = (b :: tl).count true + acc := by
        cases b
        · simp
        · simp; omega
      have hmap : bitsToWords (b :: tl) = (if b then 1 else 0) :: bitsToWords tl := rfl
      rw [hmap, foldrWidthAt]
      simp only [hfoldEq, hsumEq]
      exact max_le hih hW
  have hwidth : ∀ bs : List Bool,
      ePop.widthAt OI₀ (listInputBitWidth (bitsToWords bs)) (.cons (bitsToWords bs) .nil) ≤
        1 * (Nat.log 2 bs.length + 1) := fun bs => by
    rw [listInputBitWidth_bitsToWords, Nat.one_mul]
    have h0 : RAM.bitLength 0 = 1 := rfl
    have hcnt : bs.count true ≤ bs.length := List.count_le_length
    have hbl : RAM.bitLength (bs.count true + 0) ≤ Nat.log 2 bs.length + 1 := by
      simpa only [Nat.add_zero, RAM.bitLength] using RAM.bitLength_mono hcnt
    have hmax : max (Nat.log 2 bs.length + 1) (max (Nat.log 2 bs.length + 1) (RAM.bitLength 0)) =
        Nat.log 2 bs.length + 1 := by rw [h0]; omega
    simp only [ePop, Expr.widthAt, Expr.eval, Expr.v0, Expr.v1, Env.get, hmax, max_self]
    exact hwidth_fold (Nat.log 2 bs.length + 1) bs 0 hbl
  let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
    { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
      unique := fun {b} => b.elim }
  let R := UniformOpsRealization.empty (inferInstanceAs (IsEmpty Empty)) OI₀ BRep
  let M := MapOpsRealization.empty OI₀ BRep
  have hO : OI₀.SizeHonest := fun o => o.elim
  have hord : LawfulMapEqFamily OI₀ (fun _ => none) := fun _ _ h => absurd h (by simp)
  have hresp : OpsMapCompatible OI₀ (fun _ => none) :=
    OpsMapCompatible.of_mapFree OI₀ (fun _ => none) fun o => o.elim
  have hOpValid : OpsMapValid OI₀ (fun _ => none) BRep :=
    OpsMapValid.of_mapFree OI₀ (fun _ => none) BRep fun o => o.elim
  have hu : UsesKeyOrd (fun _ => none) ePop := ⟨trivial, trivial, ⟨trivial, trivial⟩⟩
  have hCPoly : PolynomiallyBounded (fun n => 4 * n + 3) :=
    ((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id).add (.const 3)
  have hram := compileBitListProgram_uniformComputableInPolyTime R M hO hord hresp hOpValid
    ePop hu hCPoly hcost 1 hwidth
  have htm := compileBitListProgram_turingComputableInPolyTime R M hO hord hresp hOpValid
    ePop hu ((Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded List.length hCPoly).mono hcost)
  have hfun : (fun bs : List Bool => ePop.eval OI₀ (.cons (bitsToWords bs) .nil)) =
      (fun bs : List Bool => bs.count true) := funext heval
  rw [hfun] at hram htm
  exact ⟨hram, htm⟩

/-! ## 2. Element distinctness (`xs.Nodup`) at the input width bound -/

/-- One fixed nested `whileB` + `caseList` + unclamped `anyB` expression decides `xs.Nodup` for
every `xs : List ℕ` with width annotation equal to `listInputBitWidth xs` and quadratic specialized
cost, yielding `WordRAM.UniformDecidableInTime .standard` and
`Turing.MultiTapeTM.ComputableInPolyTime`. -/
example :
    (∃ time allowed,
      WordRAM.UniformDecidableInTime .standard {xs : List ℕ | xs.Nodup} (fun _ xs => xs)
        time allowed) ∧
    Turing.MultiTapeTM.ComputableInPolyTime (fun xs : List ℕ => decide xs.Nodup)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBool := by
  let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
  let O₀ : OpSig Empty :=
    { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
  let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
  let step : Expr O₀ [.prod (.list .nat) .bool, .list .nat] (.opt (.prod (.list .nat) .bool)) :=
    .caseList (.fst .v0) .none
      (.ite (.anyB .v1 (.eqN .v0 .v1))
        (.some (.pair .nil (.bool false)))
        (.some (.pair .v1 (.bool true))))
  let eDistinct : Expr O₀ [.list .nat] .bool :=
    .snd (.whileB (.len .v0) (.pair .v0 (.bool true)) step)
  have hstep_nil : ∀ (xs : List ℕ) (b : Bool),
      step.eval OI₀ (.cons ([], b) (.cons xs .nil)) = none := fun _ _ => rfl
  have hstep_cons : ∀ (xs : List ℕ) (hd : ℕ) (tl : List ℕ) (b : Bool),
      step.eval OI₀ (.cons (hd :: tl, b) (.cons xs .nil)) =
        some (if tl.any (fun y => decide (y = hd)) then ([], false) else (tl, true)) := by
    intro xs hd tl b
    simp only [step, Expr.eval, Expr.v0, Expr.v1, Env.get]
    split <;> rfl
  have hwhile_nil : ∀ (xs : List ℕ) (n : ℕ) (b : Bool),
      whileEval (fun s => step.eval OI₀ (.cons s (.cons xs .nil))) n ([], b) = ([], b) := by
    intro xs n b
    cases n with
    | zero => rfl
    | succ m => simp only [whileEval, hstep_nil]
  have hwhile_nodup : ∀ (xs : List ℕ) (ys : List ℕ) (n : ℕ), ys.length ≤ n →
      (whileEval (fun s => step.eval OI₀ (.cons s (.cons xs .nil))) n (ys, true)).2 =
        decide ys.Nodup := by
    intro xs ys
    induction ys with
    | nil =>
      intro n _
      simp [hwhile_nil]
    | cons hd tl ih =>
      intro n hn
      cases n with
      | zero => simp at hn
      | succ m =>
        simp only [whileEval, hstep_cons]
        cases hany : tl.any (fun y => decide (y = hd)) with
        | true =>
          simp only [↓reduceIte, hwhile_nil]
          obtain ⟨y, hy, heq⟩ := List.any_eq_true.1 hany
          have hmem : hd ∈ tl := (of_decide_eq_true heq) ▸ hy
          have hnot : ¬(hd :: tl).Nodup := fun hnd => (List.nodup_cons.1 hnd).1 hmem
          simp [hnot]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih m (by simp at hn; omega)]
          have hnotmem : hd ∉ tl := fun hmem => by
            have htrue : tl.any (fun y => decide (y = hd)) = true :=
              List.any_eq_true.2 ⟨hd, hmem, decide_eq_true rfl⟩
            rw [hany] at htrue
            exact Bool.false_ne_true htrue
          simp [List.nodup_cons, hnotmem]
  have heval : ∀ xs : List ℕ, eDistinct.eval OI₀ (.cons xs .nil) = decide xs.Nodup := fun xs =>
    hwhile_nodup xs xs xs.length le_rfl
  have hfindW : ∀ (W : ℕ) (pVal : ℕ → Bool) (tl : List ℕ),
      findWidthAt pVal (fun W' _ => W') W tl = W := by
    intro W pVal tl
    induction tl with
    | nil => rfl
    | cons _ rest ih =>
      simp only [findWidthAt, ih]
      split <;> simp
  have hstepW : ∀ (xs : List ℕ) (W : ℕ) (s : List ℕ × Bool), 1 ≤ W →
      step.widthAt OI₀ W (.cons s (.cons xs .nil)) = W := by
    intro xs W ⟨ys, b⟩ hW
    cases ys with
    | nil => rfl
    | cons hd tl =>
      simp only [step, Expr.widthAt, Expr.eval, Expr.v0, Expr.v1, Env.get, max_self, hfindW]
      split <;> simp [max_eq_left hW]
  have hwhileW : ∀ (xs : List ℕ) (n W : ℕ) (s : List ℕ × Bool), 1 ≤ W →
      whileWidthAt (fun s => step.eval OI₀ (.cons s (.cons xs .nil)))
        (fun W' s => step.widthAt OI₀ W' (.cons s (.cons xs .nil))) W n s = W := by
    intro xs n
    induction n with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro W s hW
      simp only [whileWidthAt, hstepW xs W s hW]
      cases step.eval OI₀ (.cons s (.cons xs .nil)) with
      | none => rfl
      | some s' => exact ih W s' hW
  have _hwidth_zero_growth : ∀ xs : List ℕ,
      eDistinct.widthAt OI₀ (listInputBitWidth xs) (.cons xs .nil) = listInputBitWidth xs := by
    intro xs
    have h1 : 1 ≤ listInputBitWidth xs :=
      (RAM.one_le_bitLength xs.length).trans (bitLength_length_le_listInputBitWidth xs)
    simpa only [eDistinct, Expr.widthAt, Expr.eval, Expr.v0, Env.get, max_self] using
      hwhileW xs xs.length (listInputBitWidth xs) (xs, true) h1
  have hfindC : ∀ (c : ℕ) (pVal : ℕ → Bool) (tl : List ℕ),
      findCostAt pVal (fun _ => c) tl ≤ (c + 1) * tl.length := by
    intro c pVal tl
    induction tl with
    | nil => simp [findCostAt]
    | cons _ rest ih =>
      simp only [findCostAt, List.length_cons]
      split <;> nlinarith
  have hstepC : ∀ (xs : List ℕ) (ys : List ℕ) (b : Bool),
      step.costAt OI₀ (.cons (ys, b) (.cons xs .nil)) ≤ 4 * ys.length + 10 := by
    intro xs ys b
    cases ys with
    | nil => simp [step, Expr.costAt, Expr.eval, Expr.v0, Env.get]
    | cons hd tl =>
      have hf := hfindC (1 + 1 + 1) (fun y => decide (y = hd)) tl
      change (1 + 1) +
          (1 + findCostAt (fun y => decide (y = hd)) (fun _ => 1 + 1 + 1) tl + 1 +
            (if tl.any (fun y => decide (y = hd)) then 1 + 1 + 1 + 1 else 1 + 1 + 1 + 1) + 1) +
          1 ≤ 4 * (tl.length + 1) + 10
      simp only [ite_self]
      omega
  have hwhileC : ∀ (xs : List ℕ) (n : ℕ) (ys : List ℕ) (b : Bool),
      whileCostAt (fun s => step.eval OI₀ (.cons s (.cons xs .nil)))
        (fun s => step.costAt OI₀ (.cons s (.cons xs .nil))) n (ys, b) ≤
        n * (4 * ys.length + 11) := by
    intro xs n
    induction n with
    | zero => intro _ _; simp [whileCostAt]
    | succ m ih =>
      intro ys b
      have hsc := hstepC xs ys b
      cases ys with
      | nil =>
        simp only [whileCostAt, hstep_nil]
        nlinarith
      | cons hd tl =>
        simp only [whileCostAt, hstep_cons]
        cases tl.any (fun y => decide (y = hd)) with
        | true =>
          simp only [↓reduceIte]
          have htail := ih [] false
          simp only [List.length_nil, List.length_cons] at htail hsc ⊢
          nlinarith
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have htail := ih tl true
          simp only [List.length_cons] at hsc ⊢
          nlinarith
  have hcost : Turing.MultiTapeTM.PolyBounded
      (fun xs : List ℕ => (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat xs).length)
      (fun xs => eDistinct.costAt OI₀ (.cons xs .nil)) := by
    refine Turing.MultiTapeTM.PolyBounded.of_forall_le 22 2 fun xs => ?_
    have hwc := hwhileC xs xs.length xs true
    have hlen := Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encNat xs
    simp only [eDistinct, Expr.costAt, Expr.eval, Expr.v0, Env.get]
    nlinarith
  let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
    { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
      unique := fun {b} => b.elim }
  let R := UniformOpsRealization.empty (inferInstanceAs (IsEmpty Empty)) OI₀ BRep
  let M := MapOpsRealization.empty OI₀ BRep
  have hO : OI₀.SizeHonest := fun o => o.elim
  have hord : LawfulMapEqFamily OI₀ (fun _ => none) := fun _ _ h => absurd h (by simp)
  have hresp : OpsMapCompatible OI₀ (fun _ => none) :=
    OpsMapCompatible.of_mapFree OI₀ (fun _ => none) fun o => o.elim
  have hOpValid : OpsMapValid OI₀ (fun _ => none) BRep :=
    OpsMapValid.of_mapFree OI₀ (fun _ => none) BRep fun o => o.elim
  have hu : UsesKeyOrd (fun _ => none) eDistinct :=
    ⟨trivial, ⟨trivial, trivial⟩,
      ⟨trivial, trivial, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩
  have hdec := compileListProgram_uniformDecidableInTime R M hO hord hresp hOpValid eDistinct hu
  have hset : {xs : List ℕ | eDistinct.eval OI₀ (.cons xs .nil) = true} =
      {xs : List ℕ | xs.Nodup} := by
    ext xs
    simp [heval]
  rw [hset] at hdec
  have htm := compileListProgram_turingDecider_polyTime R M hO hord hresp hOpValid
    eDistinct hu hcost
  have hfun : (fun xs : List ℕ => eDistinct.eval OI₀ (.cons xs .nil)) =
      (fun xs : List ℕ => decide xs.Nodup) := funext heval
  rw [hfun] at htm
  exact ⟨⟨_, _, hdec⟩, htm⟩

/-! ## 3. Pilot 3: `by realize` `Memory.Prog` Inside Runtime `whileB` and Scalar Composite -/

/-- An arena-allocating `Memory.Prog` certified automatically by `by realize`, lifted into
`CostedIR.UniformOpsRealization` via `UniformOpsRealization.ofRealizesExact`, invoked via `.op`
inside both a runtime-bounded `whileB` + `caseList` loop over arbitrary-length `List ℕ` and a
scalar composite expression (`letE`, `pair`, `fst`, `snd`, `some`, `caseOpt`, `inl`, `caseSum`,
`ite`), compiled to flat deterministic width-blind `WordRAM.Program .standard` and transported to
`Turing.MultiTapeTM.ComputableInPolyTime`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O_inc : OpSig Empty :=
      { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat, cost := fun _ => 1 }
    let OI_inc : OpsInterp S₀ O_inc := { eval := fun _ n => n + 1 }
    let eScalar : Expr O_inc [.nat] .nat :=
      .letE (.op () .v0)
        (.letE (.pair .v0 (.mulK 2 .v1))
          (.caseOpt (.some (.fst .v0)) (.nat 0)
            (.caseSum (.inl (.add .v0 (.snd .v1)))
              (.ite (.lt .v0 (.nat 10)) (.add .v0 (.nat 1)) .v0)
              .v0)))
    let stepLoop : Expr O_inc [.prod (.list .nat) .nat, .list .nat]
        (.opt (.prod (.list .nat) .nat)) :=
      .caseList (.fst .v0) .none
        (.some (.pair .v1 (.op () (.snd (.var (.succ (.succ .zero)))))))
    let eLoopOp : Expr O_inc [.list .nat] .nat :=
      .snd (.whileB (.len .v0) (.pair .v0 (.nat 0)) stepLoop)
    eScalar.eval OI_inc (.cons 2 .nil) = 8 ∧
      (∀ xs : List ℕ, eLoopOp.eval OI_inc (.cons xs .nil) = xs.length) ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun n => eScalar.eval OI_inc (.cons n .nil))
        Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun xs : List ℕ => xs.length)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  intro S₀ O_inc OI_inc eScalar stepLoop eLoopOp
  let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
    { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
      unique := fun {b} => b.elim }
  let prog : Unit → ℕ → Memory.Prog ℕ := fun _ d => do
    let p ← Memory.allocDirty 1
    Memory.write p (d + 1)
    Memory.read p
  let safe : Unit → ℕ → ℕ → Memory.State → Prop := fun _ w d s =>
    Fits w (d + 1) ∧ Fits w (s.frontier + 1)
  have hreal : ∀ o : O_inc.Op, Realizes .exact (prog o)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (safe o) (fun _ _ => 0) := fun _ => by
    realize
    · exact h.2.of_le (by omega)
    · exact h.1
  have hU : ∃ r, Nonempty (UniformOpsRealization OI_inc BRep r) := by
    refine UniformOpsRealization.ofRealizesExact OI_inc BRep prog safe (fun _ _ _ => 0) 4 1 hreal ?_
    intro w _ s ptr a W _ hpos haFits hW haRep hSp
    obtain ⟨hptr, _⟩ := haRep
    subst hptr
    have hbit : RAM.bitLength (ptr + 1) ≤ W + 1 :=
      (RAM.bitLength_add_le_max ptr 1).trans (by
        have h1 : RAM.bitLength 1 = 1 := rfl
        have hle : RAM.bitLength ptr ≤ W := haFits
        have hge : 1 ≤ RAM.bitLength ptr := RAM.one_le_bitLength ptr
        omega)
    have hfitA1 : Fits w (ptr + 1) := fits_of_bitLength_le (hbit.trans hW)
    have hfitF1 : Fits w (s.frontier + 1) := hSp.of_le (by omega)
    refine ⟨⟨hfitA1, hfitF1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient, StateTransitionSpec.ofFn,
        StateTransitionSpec.ValidHistory, PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind,
        Pure.pure, Memory.step, Memory.valid]
      exact ⟨hfitF1, ⟨Nat.lt_succ_self _, hfitA1⟩, Nat.lt_succ_self _, trivial⟩
    · simp only [prog, memoryCost, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
        StateTransitionSpec.totalCost, StateTransitionSpec.clientHistory,
        StateTransitionSpec.runClient, StateTransitionSpec.ofFn, Memory.charge, Memory.step,
        PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind, Pure.pure, O_inc]
      omega
    · refine ⟨le_rfl, ?_, fun addr haddr => ?_⟩
      · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient, StateTransitionSpec.ofFn,
          PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind, Pure.pure, Memory.step]
        exact Nat.le_succ _
      · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient, StateTransitionSpec.ofFn,
          PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind, Pure.pure, Memory.step]
        exact Function.update_of_ne (by omega) _ _
    · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
        StateTransitionSpec.clientState, StateTransitionSpec.runClient, StateTransitionSpec.ofFn,
        PFunctor.FreeM.lift, Bind.bind, PFunctor.FreeM.bind, Pure.pure, Memory.step, O_inc]
      omega
    · simp only [prog, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
        StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
        StateTransitionSpec.runClient, StateTransitionSpec.ofFn, PFunctor.FreeM.lift,
        Bind.bind, PFunctor.FreeM.bind, Pure.pure, Memory.step, OI_inc, Function.update_self]
      exact ⟨rfl, hfitA1⟩
  obtain ⟨rOp, ⟨R⟩⟩ := hU
  let M := MapOpsRealization.empty OI_inc BRep
  have hO : OI_inc.SizeHonest := fun _ a W ha =>
    (RAM.bitLength_add_le_max a 1).trans (by
      have h1 : RAM.bitLength 1 = 1 := rfl
      have hle : RAM.bitLength a ≤ W := ha
      have hge : 1 ≤ RAM.bitLength a := RAM.one_le_bitLength a
      simp only [O_inc]
      omega)
  have hord : LawfulMapEqFamily OI_inc (fun _ => none) := fun _ _ h => absurd h (by simp)
  have hresp : OpsMapCompatible OI_inc (fun _ => none) :=
    OpsMapCompatible.of_mapFree OI_inc (fun _ => none) fun _ => ⟨rfl, rfl⟩
  have hOpValid : OpsMapValid OI_inc (fun _ => none) BRep :=
    OpsMapValid.of_mapFree OI_inc (fun _ => none) BRep fun _ => rfl
  have huS : UsesKeyOrd (fun _ => none) eScalar :=
    ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩
  have hsS : eScalar.IsStatic :=
    ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩
  have huL : UsesKeyOrd (fun _ => none) eLoopOp :=
    ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨trivial, trivial⟩⟩⟩
  have hstepLoop_nil : ∀ (xs : List ℕ) (acc : ℕ),
      stepLoop.eval OI_inc (.cons ([], acc) (.cons xs .nil)) = none := fun _ _ => rfl
  have hstepLoop_cons : ∀ (xs : List ℕ) (hd : ℕ) (tl : List ℕ) (acc : ℕ),
      stepLoop.eval OI_inc (.cons (hd :: tl, acc) (.cons xs .nil)) = some (tl, acc + 1) :=
    fun _ _ _ _ => rfl
  have hstepLoop_cost : ∀ (xs : List ℕ) (s : List ℕ × ℕ),
      stepLoop.costAt OI_inc (.cons s (.cons xs .nil)) ≤ 10 := fun xs ⟨ys, acc⟩ => by
    cases ys <;> simp [stepLoop, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, O_inc]
  have hloop_eval : ∀ (xs ys : List ℕ) (acc : ℕ),
      (whileEval (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
        ys.length (ys, acc)).2 = acc + ys.length := by
    intro xs ys
    induction ys with
    | nil => intro acc; simp [whileEval]
    | cons hd tl ih =>
      intro acc
      have hstep : (whileEval (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
          (tl.length + 1) (hd :: tl, acc)).2 =
          (whileEval (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
            tl.length (tl, acc + 1)).2 := by
        simp only [whileEval, hstepLoop_cons]
      rw [List.length_cons, hstep, ih (acc + 1)]
      exact Nat.add_right_comm acc 1 tl.length
  have hevalL : ∀ xs : List ℕ, eLoopOp.eval OI_inc (.cons xs .nil) = xs.length := fun xs => by
    simpa only [eLoopOp, Expr.eval, Expr.v0, Env.get, Nat.zero_add] using hloop_eval xs xs 0
  have hloop_cost : ∀ (xs : List ℕ) (n : ℕ) (s : List ℕ × ℕ),
      whileCostAt (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
        (fun s => stepLoop.costAt OI_inc (.cons s (.cons xs .nil))) n s ≤ 11 * n := by
    intro xs n
    induction n with
    | zero => intro _; simp [whileCostAt]
    | succ m ih =>
      intro ⟨ys, acc⟩
      have hsc := hstepLoop_cost xs (ys, acc)
      cases ys with
      | nil =>
        simp only [whileCostAt, hstepLoop_nil]
        omega
      | cons hd tl =>
        have htail := ih (tl, acc + 1)
        simp only [whileCostAt, hstepLoop_cons]
        omega
  have hcostS : Turing.MultiTapeTM.PolyBounded (fun n : ℕ => (Turing.MultiTapeTM.encNat n).length)
      (fun n => eScalar.costAt OI_inc (.cons n .nil)) :=
    (Turing.MultiTapeTM.PolyBounded.const eScalar.cost).mono fun n =>
      eScalar.costAt_le_cost OI_inc hsS _
  have hcostL : Turing.MultiTapeTM.PolyBounded
      (fun xs : List ℕ => (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat xs).length)
      (fun xs => eLoopOp.costAt OI_inc (.cons xs .nil)) := by
    refine Turing.MultiTapeTM.PolyBounded.of_forall_le 19 1 fun xs => ?_
    have hwc := hloop_cost xs xs.length (xs, 0)
    have hlen := Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encNat xs
    have h0 : RAM.bitLength 0 = 1 := rfl
    simp only [eLoopOp, Expr.costAt, Expr.eval, Expr.v0, Env.get, h0, pow_one]
    omega
  have _hNoWidthS := compileNatProgram_not_readsWidth R M eScalar huS
  have _hDetS := compileNatProgram_isRandFree R M eScalar huS
  have _hRAMS := compileNatProgram_computesInTime R M hO hord hresp hOpValid eScalar huS
  have _hNoWidthL := compileListProgram_not_readsWidth R M eLoopOp huL
  have _hDetL := compileListProgram_isRandFree R M eLoopOp huL
  have _hRAML := compileListProgram_computesInTime R M hO hord hresp hOpValid eLoopOp huL
  have htmL := compileListProgram_turingComputableInPolyTime R M hO hord hresp hOpValid
    eLoopOp huL hcostL
  have hfunL : (fun xs : List ℕ => eLoopOp.eval OI_inc (.cons xs .nil)) =
      (fun xs : List ℕ => xs.length) := funext hevalL
  rw [hfunL] at htmL
  exact ⟨rfl, hevalL,
    compileNatProgram_turingComputableInPolyTime R M hO hord hresp hOpValid eScalar huS hcostS,
    htmL⟩

/-! ## 4. Unclamped List Combinators (`take`, `appendL`, `mapB`, `findB`) End-to-End -/

/-- Unclamped `take`, `appendL`, `mapB`, `findB`, `len`, and `cons` compose and compile to a flat
deterministic width-blind `WordRAM.Program .standard` and `Turing.MultiTapeTM.ComputableInPolyTime`
on arbitrary-length `List ℕ` inputs. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let eList : Expr O₀ [.list .nat] .nat :=
      .letE (.appendL (.take (.nat 2) .v0) (.cons (.len .v0) .nil))
        (.letE (.mapB .v0 (.add .v0 (.nat 1)))
          (.add
            (.foldrB .v0 (.nat 0) (.add .v0 .v1))
            (.caseOpt (.findB .v0 (.lt (.nat 3) .v0)) (.nat 0) .v0)))
    eList.eval OI₀ (.cons [2, 5, 1] .nil) = 19 ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun xs => eList.eval OI₀ (.cons xs .nil))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  intro S₀ O₀ OI₀ eList
  let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
    { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
      unique := fun {b} => b.elim }
  let R := UniformOpsRealization.empty (inferInstanceAs (IsEmpty Empty)) OI₀ BRep
  let M := MapOpsRealization.empty OI₀ BRep
  have hO : OI₀.SizeHonest := fun o => o.elim
  have hord : LawfulMapEqFamily OI₀ (fun _ => none) := fun _ _ h => absurd h (by simp)
  have hresp : OpsMapCompatible OI₀ (fun _ => none) :=
    OpsMapCompatible.of_mapFree OI₀ (fun _ => none) fun o => o.elim
  have hOpValid : OpsMapValid OI₀ (fun _ => none) BRep :=
    OpsMapValid.of_mapFree OI₀ (fun _ => none) BRep fun o => o.elim
  have huL : UsesKeyOrd (fun _ => none) eList :=
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
     ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
      ⟨⟨trivial, trivial, ⟨trivial, trivial⟩⟩,
       ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial, trivial⟩⟩⟩⟩
  have hmapC : ∀ (l : List ℕ), mapCostAt (fun _ => 3) l = 4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ tl ih => simp only [mapCostAt, List.length_cons, ih]; omega
  have hfoldC : ∀ (l : List ℕ) (acc : ℕ),
      foldrCostAt (fun x a => x + a) (fun _ _ => 3) acc l = 4 * l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ tl ih => intro acc; simp only [foldrCostAt, List.length_cons, ih]; omega
  have hfindC : ∀ (c : ℕ) (pVal : ℕ → Bool) (l : List ℕ),
      findCostAt pVal (fun _ => c) l ≤ (c + 1) * l.length := by
    intro c pVal l
    induction l with
    | nil => simp [findCostAt]
    | cons _ tl ih => simp only [findCostAt, List.length_cons]; split <;> nlinarith
  have hcostL : Turing.MultiTapeTM.PolyBounded
      (fun xs : List ℕ => (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat xs).length)
      (fun xs => eList.costAt OI₀ (.cons xs .nil)) := by
    refine Turing.MultiTapeTM.PolyBounded.of_forall_le 80 1 fun xs => ?_
    have htake : (xs.take 2).length ≤ 2 := List.length_take_le 2 xs
    have h0 : RAM.bitLength 0 = 1 := rfl
    have h1 : RAM.bitLength 1 = 1 := rfl
    have h2 : RAM.bitLength 2 = 2 := rfl
    have h3 : RAM.bitLength 3 = 2 := rfl
    have hmlen : ((xs.take 2 ++ [xs.length]).map (· + 1)).length ≤ 3 := by
      simp only [List.length_map, List.length_append, List.length_singleton]; omega
    have hfc := hfindC (2 + 1 + 1) (fun x => decide (3 < x))
      ((xs.take 2 ++ [xs.length]).map (· + 1))
    simp only [eList, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, h0, h1, h2, h3, hmapC,
      hfoldC, List.length_map, List.length_append, List.length_singleton, Ty.denote, pow_one]
    split <;> omega
  exact ⟨rfl,
    compileListProgram_turingComputableInPolyTime R M hO hord hresp hOpValid eList huL hcostL⟩
