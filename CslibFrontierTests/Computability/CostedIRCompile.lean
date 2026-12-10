/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.Turing
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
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
   quadratic `WordRAM.UniformDecidableInTime .standard` at `listInputBitWidth xs ≤ w` and
   `Turing.MultiTapeTM.ComputableInPolyTime`.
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

set_option linter.privateModule false

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM
  Cslib.WordRAM.Realization

/-! ## Shared Test Fixtures -/

private abbrev S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }

private abbrev O₀ : OpSig Empty :=
  { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }

private abbrev OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }

private def BRep₀ (w : ℕ) : BaseRepr S₀ w :=
  { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
    unique := fun {b} => b.elim }

private def R₀ := UniformOpsRealization.empty (inferInstanceAs (IsEmpty Empty)) OI₀ BRep₀

private def M₀ := MapOpsRealization.empty OI₀ BRep₀

private theorem hO₀ : OI₀.SizeHonest := fun o => o.elim

private theorem hord₀ : LawfulMapEqFamily OI₀ (fun _ => none) := fun _ _ h => absurd h (by simp)

private theorem hresp₀ : OpsMapCompatible OI₀ (fun _ => none) :=
  OpsMapCompatible.of_mapFree OI₀ (fun _ => none) fun o => o.elim

private theorem hOpValid₀ : OpsMapValid OI₀ (fun _ => none) BRep₀ :=
  OpsMapValid.of_mapFree OI₀ (fun _ => none) BRep₀ fun o => o.elim

private theorem foldrAdd_costAt (xs : List ℕ) (acc : ℕ) :
    foldrCostAt (fun x a => x + a) (fun _ _ => 3) acc xs = 4 * xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons _ tl ih =>
    simp only [foldrCostAt, List.length_cons, ih]
    omega

private theorem findCostAt_const_le (c : ℕ) (pVal : ℕ → Bool) (tl : List ℕ) :
    findCostAt pVal (fun _ => c) tl ≤ (c + 1) * tl.length := by
  induction tl with
  | nil => simp [findCostAt]
  | cons _ rest ih =>
    simp only [findCostAt, List.length_cons]
    split <;> nlinarith

/-! ## 1. Popcount at logarithmic word width -/

private def ePop : Expr O₀ [.list .nat] .nat := .foldrB .v0 (.nat 0) (.add .v0 .v1)

private theorem ePop_fold_eval (ys : List Bool) (acc : ℕ) :
    (bitsToWords ys).foldr (fun x a => x + a) acc = ys.count true + acc := by
  induction ys generalizing acc with
  | nil => simp [bitsToWords]
  | cons b tl ih =>
    have hmap : bitsToWords (b :: tl) = (if b then 1 else 0) :: bitsToWords tl := rfl
    rw [hmap, List.foldr_cons, ih]
    cases b
    · simp
    · simp; omega

private theorem ePop_eval (bs : List Bool) :
    ePop.eval OI₀ (.cons (bitsToWords bs) .nil) = bs.count true := by
  simpa only [ePop, Expr.eval, Expr.v0, Expr.v1, Env.get, Nat.add_zero] using ePop_fold_eval bs 0

private theorem ePop_cost (bs : List Bool) :
    ePop.costAt OI₀ (.cons (bitsToWords bs) .nil) ≤ 4 * bs.length + 3 := by
  have hlen : (bitsToWords bs).length = bs.length := List.length_map ..
  have h0 : RAM.bitLength 0 = 1 := rfl
  simp only [ePop, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, h0, foldrAdd_costAt, hlen]
  omega

private theorem ePop_width_fold (W : ℕ) (ys : List Bool) (acc : ℕ)
    (hW : RAM.bitLength (ys.count true + acc) ≤ W) :
    foldrWidthAt (fun x a => x + a) (fun W' x a => max W' (RAM.bitLength (x + a)))
      W acc (bitsToWords ys) ≤ W := by
  induction ys generalizing acc with
  | nil => exact le_rfl
  | cons b tl ih =>
    have hsub : tl.count true + acc ≤ (b :: tl).count true + acc := by cases b <;> simp
    have hsumEq : (if b then 1 else 0) + (tl.count true + acc) = (b :: tl).count true + acc := by
      cases b
      · simp
      · simp; omega
    have hmap : bitsToWords (b :: tl) = (if b then 1 else 0) :: bitsToWords tl := rfl
    rw [hmap, foldrWidthAt]
    simp only [ePop_fold_eval, hsumEq]
    exact max_le (ih acc ((RAM.bitLength_mono hsub).trans hW)) hW

private theorem ePop_width (bs : List Bool) :
    ePop.widthAt OI₀ (listInputBitWidth (bitsToWords bs)) (.cons (bitsToWords bs) .nil) ≤
      1 * (Nat.log 2 bs.length + 1) := by
  rw [listInputBitWidth_bitsToWords, Nat.one_mul]
  have h0 : RAM.bitLength 0 = 1 := rfl
  have hbl : RAM.bitLength (bs.count true + 0) ≤ Nat.log 2 bs.length + 1 := by
    simpa only [Nat.add_zero, RAM.bitLength] using RAM.bitLength_mono (List.count_le_length)
  have hmax : max (Nat.log 2 bs.length + 1) (max (Nat.log 2 bs.length + 1) (RAM.bitLength 0)) =
      Nat.log 2 bs.length + 1 := by
    rw [h0]
    omega
  simp only [ePop, Expr.widthAt, Expr.eval, Expr.v0, Expr.v1, Env.get, hmax, max_self]
  exact ePop_width_fold (Nat.log 2 bs.length + 1) bs 0 hbl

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
  have hu : UsesKeyOrd (fun _ => none) ePop := ⟨trivial, trivial, ⟨trivial, trivial⟩⟩
  have hCPoly : PolynomiallyBounded (fun n => 4 * n + 3) :=
    ((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id).add (.const 3)
  have hram := compileBitListProgram_uniformComputableInPolyTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀
    ePop hu hCPoly ePop_cost 1 ePop_width
  have htm := compileBitListProgram_turingComputableInPolyTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀
    ePop hu ((Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded List.length hCPoly).mono
      ePop_cost)
  have hfun : (fun bs : List Bool => ePop.eval OI₀ (.cons (bitsToWords bs) .nil)) =
      (fun bs : List Bool => bs.count true) := funext ePop_eval
  rw [hfun] at hram htm
  exact ⟨hram, htm⟩

/-! ## 2. Element distinctness (`xs.Nodup`) at the input width bound -/

private def stepDistinct :
    Expr O₀ [.prod (.list .nat) .bool, .list .nat] (.opt (.prod (.list .nat) .bool)) :=
  .caseList (.fst .v0) .none
    (.ite (.anyB .v1 (.eqN .v0 .v1))
      (.some (.pair .nil (.bool false)))
      (.some (.pair .v1 (.bool true))))

private def eDistinct : Expr O₀ [.list .nat] .bool :=
  .snd (.whileB (.len .v0) (.pair .v0 (.bool true)) stepDistinct)

private theorem stepDistinct_cons (xs : List ℕ) (hd : ℕ) (tl : List ℕ) (b : Bool) :
    stepDistinct.eval OI₀ (.cons (hd :: tl, b) (.cons xs .nil)) =
      some (if tl.any (fun y => decide (y = hd)) then ([], false) else (tl, true)) := by
  simp only [stepDistinct, Expr.eval, Expr.v0, Expr.v1, Env.get]
  split <;> rfl

private theorem whileDistinct_nil (xs : List ℕ) (n : ℕ) (b : Bool) :
    whileEval (fun s => stepDistinct.eval OI₀ (.cons s (.cons xs .nil))) n ([], b) = ([], b) := by
  cases n with
  | zero => rfl
  | succ _ => rfl

private theorem whileDistinct_nodup (xs ys : List ℕ) (n : ℕ) (hn : ys.length ≤ n) :
    (whileEval (fun s => stepDistinct.eval OI₀ (.cons s (.cons xs .nil))) n (ys, true)).2 =
      decide ys.Nodup := by
  induction ys generalizing n with
  | nil => rw [whileDistinct_nil]; rfl
  | cons hd tl ih =>
    cases n with
    | zero => simp at hn
    | succ m =>
      rw [whileEval, stepDistinct_cons]
      cases hany : tl.any (fun y => decide (y = hd)) with
      | true =>
        simp only [↓reduceIte]
        rw [whileDistinct_nil]
        obtain ⟨y, hy, heq⟩ := List.any_eq_true.1 hany
        have hnot : ¬(hd :: tl).Nodup := fun hnd =>
          (List.nodup_cons.1 hnd).1 ((of_decide_eq_true heq) ▸ hy)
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

private theorem eDistinct_width (xs : List ℕ) :
    eDistinct.widthAt OI₀ (listInputBitWidth xs) (.cons xs .nil) = listInputBitWidth xs := by
  have hfindW : ∀ (W : ℕ) (pVal : ℕ → Bool) (tl : List ℕ),
      findWidthAt pVal (fun W' _ => W') W tl = W := by
    intro W pVal tl
    induction tl with
    | nil => rfl
    | cons _ _ ih => simp only [findWidthAt, ih]; split <;> simp
  have hstepW : ∀ (W : ℕ) (s : List ℕ × Bool), 1 ≤ W →
      stepDistinct.widthAt OI₀ W (.cons s (.cons xs .nil)) = W := by
    intro W ⟨ys, b⟩ hW
    cases ys with
    | nil => rfl
    | cons _ _ =>
      simp only [stepDistinct, Expr.widthAt, Expr.eval, Expr.v0, Expr.v1, Env.get, max_self, hfindW]
      split <;> simp [max_eq_left hW]
  have hwhileW : ∀ (n W : ℕ) (s : List ℕ × Bool), 1 ≤ W →
      whileWidthAt (fun s => stepDistinct.eval OI₀ (.cons s (.cons xs .nil)))
        (fun W' s => stepDistinct.widthAt OI₀ W' (.cons s (.cons xs .nil))) W n s = W := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ _ ih =>
      intro W s hW
      simp only [whileWidthAt, hstepW W s hW]
      cases stepDistinct.eval OI₀ (.cons s (.cons xs .nil)) with
      | none => rfl
      | some s' => exact ih W s' hW
  have h1 : 1 ≤ listInputBitWidth xs :=
    (RAM.one_le_bitLength xs.length).trans (bitLength_length_le_listInputBitWidth xs)
  simpa only [eDistinct, Expr.widthAt, Expr.eval, Expr.v0, Env.get, max_self] using
    hwhileW xs.length (listInputBitWidth xs) (xs, true) h1

private theorem eDistinct_cost_le (xs : List ℕ) :
    eDistinct.costAt OI₀ (.cons xs .nil) ≤ 22 * (xs.length + 1) ^ 2 := by
  have hstepC : ∀ (ys : List ℕ) (b : Bool),
      stepDistinct.costAt OI₀ (.cons (ys, b) (.cons xs .nil)) ≤ 4 * ys.length + 10 := by
    intro ys b
    cases ys with
    | nil => simp [stepDistinct, Expr.costAt, Expr.eval, Expr.v0, Env.get]
    | cons hd tl =>
      have hf := findCostAt_const_le (1 + 1 + 1) (fun y => decide (y = hd)) tl
      change (1 + 1) +
          (1 + findCostAt (fun y => decide (y = hd)) (fun _ => 1 + 1 + 1) tl + 1 +
            (if tl.any (fun y => decide (y = hd)) then 1 + 1 + 1 + 1 else 1 + 1 + 1 + 1) + 1) +
          1 ≤ 4 * (tl.length + 1) + 10
      simp only [ite_self]
      omega
  have hwhileC : ∀ (n : ℕ) (ys : List ℕ) (b : Bool),
      whileCostAt (fun s => stepDistinct.eval OI₀ (.cons s (.cons xs .nil)))
        (fun s => stepDistinct.costAt OI₀ (.cons s (.cons xs .nil))) n (ys, b) ≤
        n * (4 * ys.length + 11) := by
    intro n
    have hstepNil : ∀ b : Bool,
        stepDistinct.eval OI₀ (.cons ([], b) (.cons xs .nil)) = none := fun _ => rfl
    induction n with
    | zero => intro _ _; simp [whileCostAt]
    | succ _ ih =>
      intro ys b
      have hsc := hstepC ys b
      cases ys with
      | nil => simp only [whileCostAt, hstepNil]; nlinarith
      | cons hd tl =>
        rw [whileCostAt, stepDistinct_cons]
        cases tl.any (fun y => decide (y = hd)) with
        | true =>
          have htail := ih [] false
          simp only [↓reduceIte, List.length_nil, List.length_cons] at htail hsc ⊢
          nlinarith
        | false =>
          have htail := ih tl true
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hsc ⊢
          nlinarith
  have hwc := hwhileC xs.length xs true
  simp only [eDistinct, Expr.costAt, Expr.eval, Expr.v0, Env.get]
  nlinarith

/-- One fixed nested `whileB` + `caseList` + unclamped `anyB` expression decides `xs.Nodup` for
every `xs : List ℕ` with width annotation equal to `listInputBitWidth xs` and quadratic specialized
cost, yielding quadratic `WordRAM.UniformDecidableInTime .standard` at `listInputBitWidth xs ≤ w`
and `Turing.MultiTapeTM.ComputableInPolyTime`. -/
example :
    (∃ c : ℕ, WordRAM.UniformDecidableInTime .standard {xs : List ℕ | xs.Nodup}
      (fun _ xs => xs) (fun xs _ => c * (xs.length + 1) ^ 2)
      (fun xs w => listInputBitWidth xs ≤ w ∧ Fits w (c * (xs.length + 1) ^ 2))) ∧
    Turing.MultiTapeTM.ComputableInPolyTime (fun xs : List ℕ => decide xs.Nodup)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encBool := by
  have hu : UsesKeyOrd (fun _ => none) eDistinct :=
    ⟨trivial, ⟨trivial, trivial⟩,
      ⟨trivial, trivial, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩
  have heval : ∀ xs : List ℕ, eDistinct.eval OI₀ (.cons xs .nil) = decide xs.Nodup := fun xs =>
    whileDistinct_nodup xs xs xs.length le_rfl
  let c := 22 * max (compileTimeFactor R₀ M₀) (compileSpaceFactor R₀ M₀) + 27
  have hdec0 := compileListProgram_decidesInTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀ eDistinct hu
  have hset : {xs : List ℕ | eDistinct.eval OI₀ (.cons xs .nil) = true} =
      {xs : List ℕ | xs.Nodup} := by
    ext xs
    simp [heval]
  rw [hset] at hdec0
  have hdec : (compileListProgram R₀ M₀ eDistinct hu).DecidesInTime (fun _ xs => xs)
      {xs : List ℕ | xs.Nodup} (fun xs _ => c * (xs.length + 1) ^ 2)
      (fun xs w => listInputBitWidth xs ≤ w ∧ Fits w (c * (xs.length + 1) ^ 2)) :=
    hdec0.mono
      (fun xs _ => by
        have hc := eDistinct_cost_le xs
        have hT : compileTimeFactor R₀ M₀ ≤ max (compileTimeFactor R₀ M₀)
            (compileSpaceFactor R₀ M₀) := le_max_left ..
        dsimp only [c]
        nlinarith)
      (fun xs w ⟨hw, hfit⟩ => ⟨by rw [eDistinct_width]; exact hw, hfit.of_le (by
        have hc := eDistinct_cost_le xs
        have hS : compileSpaceFactor R₀ M₀ ≤ max (compileTimeFactor R₀ M₀)
            (compileSpaceFactor R₀ M₀) := le_max_right ..
        dsimp only [c]
        nlinarith)⟩)
  have hadmit : InputAdmissible (fun _ (xs : List ℕ) => xs)
      (fun xs w => listInputBitWidth xs ≤ w ∧ Fits w (c * (xs.length + 1) ^ 2)) := fun xs => by
    obtain ⟨w, hle, hfit⟩ := InputFits.exists_width xs
      (listInputBitWidth xs + c * (xs.length + 1) ^ 2)
    exact ⟨w, ⟨by omega, (fits_self _).mono (by omega)⟩, hfit⟩
  have hcost : Turing.MultiTapeTM.PolyBounded
      (fun xs : List ℕ => (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat xs).length)
      (fun xs => eDistinct.costAt OI₀ (.cons xs .nil)) :=
    Turing.MultiTapeTM.PolyBounded.of_forall_le 22 2 fun xs => by
      have hlen := Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encNat xs
      exact (eDistinct_cost_le xs).trans (by nlinarith)
  have htm := compileListProgram_turingDecider_polyTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀
    eDistinct hu hcost
  rw [show (fun xs : List ℕ => eDistinct.eval OI₀ (.cons xs .nil)) =
    (fun xs : List ℕ => decide xs.Nodup) from funext heval] at htm
  exact ⟨⟨c, _, compileListProgram R₀ M₀ eDistinct hu, hdec, hadmit⟩, htm⟩

/-! ## 3. Pilot 3: `by realize` `Memory.Prog` Inside Runtime `whileB` and Scalar Composite -/

private abbrev O_inc : OpSig Empty :=
  { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat, cost := fun _ => 1 }

private abbrev OI_inc : OpsInterp S₀ O_inc := { eval := fun _ n => n + 1 }

private def eScalar : Expr O_inc [.nat] .nat :=
  .letE (.op () .v0)
    (.letE (.pair .v0 (.mulK 2 .v1))
      (.caseOpt (.some (.fst .v0)) (.nat 0)
        (.caseSum (.inl (.add .v0 (.snd .v1)))
          (.ite (.lt .v0 (.nat 10)) (.add .v0 (.nat 1)) .v0)
          .v0)))

private def stepLoop : Expr O_inc [.prod (.list .nat) .nat, .list .nat]
    (.opt (.prod (.list .nat) .nat)) :=
  .caseList (.fst .v0) .none
    (.some (.pair .v1 (.op () (.snd (.var (.succ (.succ .zero)))))))

private def eLoopOp : Expr O_inc [.list .nat] .nat :=
  .snd (.whileB (.len .v0) (.pair .v0 (.nat 0)) stepLoop)

private theorem incUniformOps : ∃ r, Nonempty (UniformOpsRealization OI_inc BRep₀ r) := by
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
  refine UniformOpsRealization.ofRealizesExact OI_inc BRep₀ prog safe (fun _ _ _ => 0) 4 1 hreal ?_
  intro w _ s ptr a W _ _ haFits hW ⟨hptr, _⟩ hSp
  subst hptr
  have hbit : RAM.bitLength (ptr + 1) ≤ W + 1 :=
    (RAM.bitLength_add_le_max ptr 1).trans (by
      have h1 : RAM.bitLength 1 = 1 := rfl
      have hle : RAM.bitLength ptr ≤ W := haFits
      have hge : 1 ≤ RAM.bitLength ptr := RAM.one_le_bitLength ptr
      omega)
  have hfitA1 : Fits w (ptr + 1) := fits_of_bitLength_le (hbit.trans hW)
  have hfitF1 : Fits w (s.frontier + 1) := hSp.of_le (by omega)
  simp only [prog, memoryCost, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
    StateTransitionSpec.totalCost, StateTransitionSpec.clientHistory,
    StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient, StateTransitionSpec.ofFn, StateTransitionSpec.ValidHistory,
    Memory.charge, Memory.step, Memory.valid, PFunctor.FreeM.lift, Bind.bind,
    PFunctor.FreeM.bind, Pure.pure, O_inc, Function.update_self]
  exact ⟨⟨hfitA1, hfitF1⟩, ⟨hfitF1, ⟨Nat.lt_succ_self _, hfitA1⟩, Nat.lt_succ_self _, trivial⟩,
    by omega, ⟨le_rfl, Nat.le_succ _, fun _ ha => Function.update_of_ne (by omega) _ _⟩,
    by omega, ⟨rfl, hfitA1⟩⟩

private theorem eLoopOp_eval (xs : List ℕ) : eLoopOp.eval OI_inc (.cons xs .nil) = xs.length := by
  have hloop : ∀ (ys : List ℕ) (acc : ℕ),
      (whileEval (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
        ys.length (ys, acc)).2 = acc + ys.length := by
    intro ys
    induction ys with
    | nil => intro acc; simp [whileEval]
    | cons _ tl ih =>
      intro acc
      rw [List.length_cons, whileEval]
      change (whileEval (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
        tl.length (tl, acc + 1)).2 = _
      rw [ih (acc + 1)]
      exact Nat.add_right_comm acc 1 tl.length
  simpa only [eLoopOp, Expr.eval, Expr.v0, Env.get, Nat.zero_add] using hloop xs 0

private theorem eLoopOp_cost :
    Turing.MultiTapeTM.PolyBounded
      (fun xs : List ℕ => (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat xs).length)
      (fun xs => eLoopOp.costAt OI_inc (.cons xs .nil)) := by
  refine Turing.MultiTapeTM.PolyBounded.of_forall_le 19 1 fun xs => ?_
  have hstepC : ∀ s : List ℕ × ℕ, stepLoop.costAt OI_inc (.cons s (.cons xs .nil)) ≤ 10 := by
    intro ⟨ys, _⟩
    cases ys <;> simp [stepLoop, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, O_inc]
  have hloopC : ∀ (n : ℕ) (s : List ℕ × ℕ),
      whileCostAt (fun s => stepLoop.eval OI_inc (.cons s (.cons xs .nil)))
        (fun s => stepLoop.costAt OI_inc (.cons s (.cons xs .nil))) n s ≤ 11 * n := by
    intro n
    induction n with
    | zero => intro _; simp [whileCostAt]
    | succ _ ih =>
      intro ⟨ys, acc⟩
      have hsc := hstepC (ys, acc)
      cases ys with
      | nil =>
        have hnil : stepLoop.eval OI_inc (.cons ([], acc) (.cons xs .nil)) = none := rfl
        simp only [whileCostAt, hnil]
        omega
      | cons _ tl =>
        have htail := ih (tl, acc + 1)
        simp only [whileCostAt]
        change stepLoop.costAt OI_inc (.cons (_ :: tl, acc) (.cons xs .nil)) + 1 +
          whileCostAt _ _ _ (tl, acc + 1) ≤ _
        omega
  have hwc := hloopC xs.length (xs, 0)
  have hlen := Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encNat xs
  have h0 : RAM.bitLength 0 = 1 := rfl
  simp only [eLoopOp, Expr.costAt, Expr.eval, Expr.v0, Env.get, h0, pow_one]
  omega

/-- An arena-allocating `Memory.Prog` certified by `by realize`, lifted into
`CostedIR.UniformOpsRealization` via `UniformOpsRealization.ofRealizesExact`, invoked via `.op`
inside both a runtime-bounded `whileB` + `caseList` loop over arbitrary-length `List ℕ` and a
scalar composite expression (`letE`, `pair`, `fst`, `snd`, `some`, `caseOpt`, `inl`, `caseSum`,
`ite`), compiled to flat deterministic width-blind `WordRAM.Program .standard` and transported to
`Turing.MultiTapeTM.ComputableInPolyTime`. -/
example :
    eScalar.eval OI_inc (.cons 2 .nil) = 8 ∧
      (∀ xs : List ℕ, eLoopOp.eval OI_inc (.cons xs .nil) = xs.length) ∧
      (∃ (rOp : ℕ) (R : UniformOpsRealization OI_inc BRep₀ rOp)
          (huS : UsesKeyOrd (fun _ => none) eScalar) (huL : UsesKeyOrd (fun _ => none) eLoopOp),
        let M := MapOpsRealization.empty OI_inc BRep₀
        ¬(compileNatProgram R M eScalar huS).ReadsWidth ∧
          (compileNatProgram R M eScalar huS).IsRandFree ∧
          ¬(compileListProgram R M eLoopOp huL).ReadsWidth ∧
          (compileListProgram R M eLoopOp huL).IsRandFree) ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun n => eScalar.eval OI_inc (.cons n .nil))
        Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun xs : List ℕ => xs.length)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  obtain ⟨rOp, ⟨R⟩⟩ := incUniformOps
  let M := MapOpsRealization.empty OI_inc BRep₀
  have hO : OI_inc.SizeHonest := fun _ a W ha =>
    (RAM.bitLength_add_le_max a 1).trans (by
      have h1 : RAM.bitLength 1 = 1 := rfl
      have hle : RAM.bitLength a ≤ W := ha
      have hge : 1 ≤ RAM.bitLength a := RAM.one_le_bitLength a
      change _ ≤ W + 1
      omega)
  have hord : LawfulMapEqFamily OI_inc (fun _ => none) := fun _ _ h => absurd h (by simp)
  have hresp : OpsMapCompatible OI_inc (fun _ => none) :=
    OpsMapCompatible.of_mapFree OI_inc (fun _ => none) fun _ => ⟨rfl, rfl⟩
  have hOpValid : OpsMapValid OI_inc (fun _ => none) BRep₀ :=
    OpsMapValid.of_mapFree OI_inc (fun _ => none) BRep₀ fun _ => rfl
  have huS : UsesKeyOrd (fun _ => none) eScalar :=
    ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩
  have hsS : eScalar.IsStatic :=
    ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩
  have huL : UsesKeyOrd (fun _ => none) eLoopOp :=
    ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, ⟨trivial, trivial⟩⟩⟩
  have hcostS : Turing.MultiTapeTM.PolyBounded (fun n : ℕ => (Turing.MultiTapeTM.encNat n).length)
      (fun n => eScalar.costAt OI_inc (.cons n .nil)) :=
    (Turing.MultiTapeTM.PolyBounded.const eScalar.cost).mono fun n =>
      eScalar.costAt_le_cost OI_inc hsS _
  have htmL := compileListProgram_turingComputableInPolyTime R M hO hord hresp hOpValid
    eLoopOp huL eLoopOp_cost
  rw [show (fun xs : List ℕ => eLoopOp.eval OI_inc (.cons xs .nil)) =
    (fun xs : List ℕ => xs.length) from funext eLoopOp_eval] at htmL
  exact ⟨rfl, eLoopOp_eval,
    ⟨rOp, R, huS, huL, compileNatProgram_not_readsWidth R M eScalar huS,
      compileNatProgram_isRandFree R M eScalar huS,
      compileListProgram_not_readsWidth R M eLoopOp huL,
      compileListProgram_isRandFree R M eLoopOp huL⟩,
    compileNatProgram_turingComputableInPolyTime R M hO hord hresp hOpValid eScalar huS hcostS,
    htmL⟩

/-! ## 4. Unclamped List Combinators (`take`, `appendL`, `mapB`, `findB`) End-to-End -/

private def eList : Expr O₀ [.list .nat] .nat :=
  .letE (.appendL (.take (.nat 2) .v0) (.cons (.len .v0) .nil))
    (.letE (.mapB .v0 (.add .v0 (.nat 1)))
      (.add
        (.foldrB .v0 (.nat 0) (.add .v0 .v1))
        (.caseOpt (.findB .v0 (.lt (.nat 3) .v0)) (.nat 0) .v0)))

/-- Unclamped `take`, `appendL`, `mapB`, `findB`, `len`, and `cons` compose and compile to a flat
deterministic width-blind `WordRAM.Program .standard` and `Turing.MultiTapeTM.ComputableInPolyTime`
on arbitrary-length `List ℕ` inputs. -/
example :
    eList.eval OI₀ (.cons [2, 5, 1] .nil) = 19 ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun xs => eList.eval OI₀ (.cons xs .nil))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat := by
  have huL : UsesKeyOrd (fun _ => none) eList :=
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
     ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
      ⟨⟨trivial, trivial, ⟨trivial, trivial⟩⟩,
       ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial, trivial⟩⟩⟩⟩
  have hmapC : ∀ l : List ℕ, mapCostAt (fun _ => 3) l = 4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [mapCostAt, List.length_cons, ih]; omega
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
      simp only [List.length_map, List.length_append, List.length_singleton]
      omega
    have hfc := findCostAt_const_le (2 + 1 + 1) (fun x => decide (3 < x))
      ((xs.take 2 ++ [xs.length]).map (· + 1))
    simp only [eList, Expr.costAt, Expr.eval, Expr.v0, Expr.v1, Env.get, h0, h1, h2, h3, hmapC,
      foldrAdd_costAt, List.length_map, List.length_append, List.length_singleton, Ty.denote,
      pow_one]
    split <;> omega
  exact ⟨rfl,
    compileListProgram_turingComputableInPolyTime R₀ M₀ hO₀ hord₀ hresp₀ hOpValid₀ eList huL hcostL⟩
