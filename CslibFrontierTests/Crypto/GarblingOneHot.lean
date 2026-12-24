/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Mayank Rathee
-/

module

public import CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHotObliviousness
public import CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHot.Asymptotic
meta import CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Tactic.PolyTime

/-! # Garbled one-hot conversion: checked instances

The one-hot product on a concrete table; the gadget over one-bit labels `ZMod 2`, evaluated on
every input with a toy hash; the correctness and table-product theorems for these labels; the
query bound of the reduction; the per-instance reduction identity with step-separated tweaks,
which checks that its tweak hypothesis is satisfiable; and executable `#guard` regressions for
materialized `BinaryToOneHot.garble` and `BinaryToOneHot.evaluate` at `n = 10` (exhaustive over
all `2 ^ 11` positions) and `n = 14` (`2 ^ 15` positions). -/

@[expose] public section

namespace CslibFrontierTests.GarblingOneHot

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Garbling.BinaryToOneHot

/-- A two-row table with two output bits: row `0` is `(true, false)` and row `1` is
`(true, true)`. -/
def tab : Fin 2 → Fin 2 → Bool := ![![true, false], ![true, true]]

-- The product with a one-hot vector reads the selected row, by computation.
example : tableMulBits tab (oneHot 0) = tab 0 ∧ tableMulBits tab (oneHot 1) = tab 1 := by
  decide

/-- A toy hash on one-bit labels; it ignores the tweak and is not correlation robust. -/
def toyH (g : ZMod 2) (_ : Unit) : ZMod 2 := g + 1

/-- The only tweak. -/
def toyTw (t : ℕ) (_ : Fin (t + 1) → Bool) : Unit := ()

-- With two input bits and one ciphertext, the evaluator obtains the labels of the one-hot vector
-- of its input on every input and every choice of zero-labels and offset, by computation.
example : ∀ (Δ : ZMod 2) (X : Fin 2 → ZMod 2) (x : Fin 2 → Bool) (j : Fin 2 → Bool),
    evaluate toyH toyTw 1 x (fun t => X t + bitOffset Δ (x t)) (garble toyH toyTw Δ 1 X).2 j =
      (garble toyH toyTw Δ 1 X).1 j + bitOffset Δ (oneHot x j) := by
  decide

-- The general correctness theorem specializes to the same statement for three input bits.
example (Δ : ZMod 2) (X : Fin 3 → ZMod 2) (x : Fin 3 → Bool) :
    evaluate toyH toyTw 2 x (fun t => X t + bitOffset Δ (x t)) (garble toyH toyTw Δ 2 X).2 =
      fun j => (garble toyH toyTw Δ 2 X).1 j + bitOffset Δ (oneHot x j) :=
  evaluate_garble toyH toyTw Δ 2 X x

-- The table product of the evaluator's labels is a label of the selected row.
example (Δ : ZMod 2) (X : Fin 2 → ZMod 2) (x : Fin 2 → Bool)
    (T : (Fin 2 → Bool) → Fin 3 → Bool) :
    tableMul T (evaluate toyH toyTw 1 x (fun t => X t + bitOffset Δ (x t))
        (garble toyH toyTw Δ 1 X).2) =
      fun u => tableMul T (garble toyH toyTw Δ 1 X).1 u + bitOffset Δ (T x u) :=
  tableMul_evaluate_garble toyH toyTw Δ 1 X x T

/-- A toy tweakable hash on one-bit labels, with tweaks in `Fin 2`. -/
def toyH2 (g : ZMod 2) (τ : Fin 2) : ZMod 2 := g + (τ.val : ZMod 2)

/-- Step `t` uses tweak `t mod 2` at every position, so the two steps of a three-input gadget use
different tweaks. -/
def stepTw (t : ℕ) (_ : Fin (t + 1) → Bool) : Fin 2 := Fin.ofNat 2 t

theorem stepTw_separated : ∀ t t' (j : Fin (t + 1) → Bool) (j' : Fin (t' + 1) → Bool),
    t < 2 → t' < 2 → stepTw t j = stepTw t' j' → t = t' := by
  intro t t' j j' ht ht' h
  have := congrArg Fin.val h
  simp only [stepTw, Fin.val_ofNat] at this
  omega

-- Each reduction makes one query per doubling step, and at most one query per tweak when the
-- tweaks of distinct steps do not collide.
example (x : Fin 3 → Bool) (D : OneHotView (ZMod 2) 2 → ProbComp Bool) :
    (reduction toyH2 stepTw 2 x D).IsQueryBounded 2 :=
  isQueryBounded_reduction toyH2 stepTw 2 x D

example (x : Fin 3 → Bool) (D : OneHotView (ZMod 2) 2 → ProbComp Bool) :
    CCR.IsTweakUnique (reduction toyH2 stepTw 2 x D) :=
  isTweakUnique_reduction toyH2 stepTw 2 stepTw_separated x D

-- The per-instance reduction identity applies with step-separated tweaks and a uniform offset,
-- for every distinguisher. With the toy hash the right side is not small; this checks that `htw`
-- is satisfiable.
example (x : Fin 3 → Bool) (D : OneHotView (ZMod 2) 2 → ProbComp Bool) :
    Game.advantage (realGame toyH2 stepTw id 2 x D) (simGame 2 D) =
      CCR.advantage toyH2 id id (reduction toyH2 stepTw 2 x D) :=
  advantage_realGame_simGame_eq toyH2 stepTw id 2 stepTw_separated x D

/-! ### Asymptotic word-level obliviousness -/

section AsymptoticTests

open Probability Turing.MultiTapeTM

/-- A word-level toy hash: XOR the label with three copies of the tweak. -/
def toyWordHash (x t : List Bool) : List Bool := List.zipWith xor x (t ++ t ++ t)

/-- The word-level toy hash is computed in polynomial time. -/
theorem toyWordHash_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => toyWordHash p.1 p.2)
    (Cslib.Encoding.encProd encBits encBits) encBits := by
  unfold toyWordHash
  polytime

/-- A constant width schedule. -/
def constWidth (n : ℕ) : ℕ → ℕ := fun _ => n

/-- Every constant width schedule is computable in unary polynomial time. -/
theorem constWidth_polyTime (n : ℕ) : ComputableInPolyTime (constWidth n) encUnary encUnary :=
  ComputableInPolyTime.const n

/-- Every constant width schedule has polynomially bounded `2 ^ width k`. -/
theorem pow_constWidth_polyBounded (n : ℕ) :
    PolynomiallyBounded fun k => 2 ^ constWidth n k := by
  refine ⟨1, (Filter.eventually_ge_atTop (2 ^ n)).mono fun k hk => ?_⟩
  simpa [constWidth] using hk

/-- A logarithmic width schedule: `Nat.clog 2 (k + 1)`. -/
def logWidth (k : ℕ) : ℕ := Nat.clog 2 (k + 1)

-- Concrete checks of `logWidth`.
example : logWidth 0 = 0 ∧ logWidth 3 = 2 ∧ logWidth 4 = 3 := by decide

/-- `logWidth` is computable in unary polynomial time via `binary_clog_two`. -/
theorem logWidth_polyTime : ComputableInPolyTime logWidth encUnary encUnary := by
  have hinc : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encUnary := by polytime
  exact ComputableInPolyTime.binary_clog_two.comp (ComputableInPolyTime.unary_to_binary.comp hinc)

/-- `fun k => 2 ^ logWidth k` is polynomially bounded (`≤ k ^ 2` for `k ≥ 4`). -/
theorem pow_logWidth_polyBounded : PolynomiallyBounded fun k => 2 ^ logWidth k := by
  refine ⟨2, (Filter.eventually_ge_atTop 4).mono fun k hk => ?_⟩
  have hcpos : 0 < Nat.clog 2 (k + 1) := Nat.clog_pos (by decide) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (k + 1) - 1) < k + 1 :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hcpos Nat.zero_lt_one)
  calc 2 ^ logWidth k
      = 2 ^ (Nat.clog 2 (k + 1) - 1 + 1) := by simp [logWidth, Nat.sub_add_cancel hcpos]
    _ = 2 * 2 ^ (Nat.clog 2 (k + 1) - 1) := by rw [pow_succ']
    _ ≤ 2 * k := by omega
    _ ≤ k * k := Nat.mul_le_mul_right k (by omega)
    _ = k ^ 2 := (sq k).symm

/-- A uniform adversary choosing the all-false bit list of length `w k + 1` and guessing the first
bit of the view word (or `false` on `none`). -/
def wordAdv (w : ℕ → ℕ) : ℕ → OneHotAdversary Unit := fun k =>
  ⟨fun () => pure (List.replicate (w k + 1) false, ()),
    fun () view => pure ((view.getD []).getD 0 false)⟩

/-- For any unary-polytime width schedule `w`, `wordAdv w` is uniform strict PPT. -/
theorem wordAdv_isPPT {w : ℕ → ℕ} (hw : ComputableInPolyTime w encUnary encUnary) :
    TwoStage.IsPPT encUnit encBits (encSilentOption encBits) encBool encUnit (wordAdv w) where
  choose := by
    have hw1 : ComputableInPolyTime (fun p : ℕ × Unit => w p.1 + 1)
        (Cslib.Encoding.encProd encUnary encUnit) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((hw.comp (ComputableInPolyTime.fst encUnary encUnit)).prod (ComputableInPolyTime.const 1))
    exact (((ComputableInPolyTime.bitsReplicate false).comp hw1).prod
      (ComputableInPolyTime.const ())).isPPTOn
  guess := (by polytime : ComputableInPolyTime
    (fun p : ℕ × (Unit × Option (List Bool)) => (p.2.2.getD []).getD 0 false)
    (Cslib.Encoding.encProd encUnary (Cslib.Encoding.encProd encUnit (encSilentOption encBits)))
    encBool).isPPTOn

-- The word simulator samples the expected bit length.
example : (oneHotSimWord 2 2).eval = BitString.uniformList 20 := by
  simp [oneHotSimWord, BitString.eval_sampleList]

-- With the toy hash, the reduction is uniform strict oracle PPT and tweak-unique at every level,
-- both for constant width `2` and for logarithmic width `logWidth`.
example : IsOraclePPT encBool
    (oneHotReduction toyWordHash (constWidth 2) (wordAdv (constWidth 2))) :=
  isOraclePPT_oneHotReduction toyWordHash_polyTime (constWidth_polyTime 2)
    (pow_constWidth_polyBounded 2) (wordAdv_isPPT (constWidth_polyTime 2))

example : IsOraclePPT encBool (oneHotReduction toyWordHash logWidth (wordAdv logWidth)) :=
  isOraclePPT_oneHotReduction toyWordHash_polyTime logWidth_polyTime
    pow_logWidth_polyBounded (wordAdv_isPPT logWidth_polyTime)

example (k : ℕ) :
    CCR.IsTweakUnique
      ((CCR.codec k).adapt (oneHotReduction toyWordHash logWidth (wordAdv logWidth) k [])) :=
  isTweakUnique_oneHotReduction toyWordHash logWidth (wordAdv logWidth) k

-- Exact finite CCR identity at `k = 2` for constant width `2` and logarithmic width `logWidth`
-- (`2 ≤ 2 ^ 2` and `Nat.clog 2 3 = 2 ≤ 2 ^ 2`).
example : oneHotObvAdvantage toyWordHash (constWidth 2) (wordAdv (constWidth 2)) 2 =
    CCR.advantage (CCR.atLevel toyWordHash 2) CCR.offset CCR.offset
      ((CCR.codec 2).adapt
        (oneHotReduction toyWordHash (constWidth 2) (wordAdv (constWidth 2)) 2 [])) :=
  oneHotObvAdvantage_eq toyWordHash (constWidth 2) (wordAdv (constWidth 2)) (by decide)

example : oneHotObvAdvantage toyWordHash logWidth (wordAdv logWidth) 2 =
    CCR.advantage (CCR.atLevel toyWordHash 2) CCR.offset CCR.offset
      ((CCR.codec 2).adapt (oneHotReduction toyWordHash logWidth (wordAdv logWidth) 2 [])) :=
  oneHotObvAdvantage_eq toyWordHash logWidth (wordAdv logWidth) (by decide)

-- Under circular correlation robustness, asymptotic obliviousness holds for both constant width
-- and logarithmic width `logWidth`.
example {hash : List Bool → List Bool → List Bool} (h : CircularCorrelationRobust hash) (n : ℕ) :
    OneHotObvSecure hash (constWidth n) :=
  CircularCorrelationRobust.oneHotObvSecure h (constWidth_polyTime n)
    (pow_constWidth_polyBounded n)

example {hash : List Bool → List Bool → List Bool} (h : CircularCorrelationRobust hash) :
    Negligible fun k => oneHotObvAdvantage hash logWidth (wordAdv logWidth) k :=
  CircularCorrelationRobust.negligible_oneHotObvAdvantage h logWidth_polyTime
    pow_logWidth_polyBounded (wordAdv_isPPT logWidth_polyTime)

example {hash : List Bool → List Bool → List Bool} (h : CircularCorrelationRobust hash) :
    OneHotObvSecure hash logWidth :=
  CircularCorrelationRobust.oneHotObvSecure h logWidth_polyTime pow_logWidth_polyBounded

end AsymptoticTests

/-! ### Executable materialized binary-to-one-hot regressions -/

section MaterializedRegressions

private def fastHash (k : ZMod 2) (t : ℕ) : ZMod 2 := k + (t : ZMod 2)

private def fastTw (t : ℕ) (j : Fin (t + 1) → Bool) : ℕ :=
  t + (if j 0 then 1 else 0) + (if j (Fin.last t) then 2 else 0)

private def checkOneHotPoint (n : ℕ) : Bool :=
  let Δ : ZMod 2 := 1
  let X : Fin (n + 1) → ZMod 2 := fun i => ((i.val + 1 : ℕ) : ZMod 2)
  let x : Fin (n + 1) → Bool := fun i => i.val % 2 == 0
  let A : Fin (n + 1) → ZMod 2 := fun i => X i + bitOffset Δ (x i)
  let (G, cts) := garble fastHash fastTw Δ n X
  let E := evaluate fastHash fastTw n x A cts
  let flipAt (idx : ℕ) : Fin (n + 1) → Bool := fun i => if i.val = idx then !(x i) else x i
  let pts : List (Fin (n + 1) → Bool) :=
    [x, flipAt 0, flipAt (n / 2), flipAt n, fun _ => false, fun _ => true]
  let ctsCorrupt : Fin n → ZMod 2 := fun i => if i.val + 1 = n then cts i + 1 else cts i
  let ECorrupt := evaluate fastHash fastTw n x A ctsCorrupt
  pts.all (fun j => E j == G j + bitOffset Δ (oneHot x j)) &&
    (n == 0 || ECorrupt x != E x) &&
    (n == 0 || ECorrupt (flipAt 0) == E (flipAt 0))

private def checkOneHotExhaustive (n : ℕ) : Bool :=
  let Δ : ZMod 2 := 1
  let X : Fin (n + 1) → ZMod 2 := fun i => ((i.val + 1 : ℕ) : ZMod 2)
  let x : Fin (n + 1) → Bool := fun i => i.val % 3 == 1
  let A : Fin (n + 1) → ZMod 2 := fun i => X i + bitOffset Δ (x i)
  let (G, cts) := garble fastHash fastTw Δ n X
  let E := evaluate fastHash fastTw n x A cts
  (List.range (2 ^ (n + 1))).all fun idx =>
    let j : Fin (n + 1) → Bool := fun r => idx.testBit r.val
    E j == G j + bitOffset Δ (oneHot x j)

set_option linter.hashCommand false in
#guard checkOneHotPoint 0 && checkOneHotPoint 10 && checkOneHotPoint 14

set_option linter.hashCommand false in
#guard checkOneHotExhaustive 10

end MaterializedRegressions

end CslibFrontierTests.GarblingOneHot
