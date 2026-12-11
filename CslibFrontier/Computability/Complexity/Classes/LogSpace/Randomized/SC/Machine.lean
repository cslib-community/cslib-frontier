/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Combinatorics
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Flat `QueryMachine` and invariants for Nisan (1994)

Defines the flat deterministic `Turing.QueryMachine` implementing Nisan's `BPL ⊆ SC²`
derandomization ([Nisan1994]) on a read-only input tape, together with its structured state
encodings, scalar size invariant `ValidState`, and trajectory segment invariant `RunsValid`.

Separating the `O(log² m)`-bit list `hs` of chosen Toeplitz hash seeds from the `O(log m)`-bit
mutable loop scalars (`NisanScalars`) allows every scalar step (`scalarNext`) to run in
`O(log m)` space (hence `poly(m)` time by configuration counting), while coin evaluation
(`coinBit`) folds `toeplitzHashNat` over `hs` in `poly(m)` time and `O(log² m)` space.

## Main definitions

* `Cslib.Complexity.NisanSC.NisanParams`, `NisanScalars`, `NisanState`, `CoinArgs`, `ScalarIn`:
  machine state records and their `enc_structure` binary encodings.
* `Cslib.Complexity.NisanSC.coinBit`, `scalarNext`, `nisanQM`: coin evaluator, scalar transition,
  and flat `QueryMachine`.
* `Cslib.Complexity.NisanSC.pOf`, `ValidState`, `RunsValid`, `GoodSeedList`, `ValidStateLengths`,
  `FullRunResult`: parameter bundle, visited-state invariants, and end-to-end run specification.

## Main results

* `Cslib.Complexity.NisanSC.coinBit_eq_blockOfSeeds`: `coinBit` matches bit 0 of `blockOfSeeds`.
* `Cslib.Complexity.NisanSC.RunsValid.trans`, `RunsValid.snoc`, `RunsValid.iterate`: compositional
  trajectory combinators for `nisanQM`.

## Implementation notes

`pOf` is a semireducible `def` (not an `abbrev`), paired with explicit `pOf_*` equation lemmas,
so `Nat.pow` fields such as `2 ^ b` and `2 ^ (3 * b - 1)` stay compact during trajectory proofs.
The linear scale helpers (`nisanVertexExp`, `nisanLevelSlope`, `nisanBlockSlope`,
`nisanParamScale`) and `NisanState.coinBound` centralize the parameter-size formulas shared by
`SC.Certificates` and `SC.Main`.

## References

* [N. Nisan, *RL ⊆ SC*][Nisan1994]
-/

public section

namespace Cslib.Complexity.NisanSC

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib.Probability

/-! ### 1. Machine state records and `enc_structure` encodings -/

/-- Fixed `O(log m)`-bit parameters computed once from the input length `m`. -/
structure NisanParams where
  /-- Input length `m = w.length`. -/
  m : ℕ
  /-- Radix `B = radix D m` of the compact configuration graph. -/
  B : ℕ
  /-- Vertex count `N = vertexBound B` of the compact configuration graph. -/
  N : ℕ
  /-- Initial configuration vertex ID `u0 = startID M.toNTM B`. -/
  u0 : ℕ
  /-- Number of doubling levels `dLvl = d * (Nat.log2 m + 2) + 1`. -/
  dLvl : ℕ
  /-- Cached power `2 ^ dLvl`. -/
  twoPowDLvl : ℕ
  /-- Even Toeplitz block width `b = 2 * (2 * logN + dLvl + 3)`. -/
  b : ℕ
  /-- Cached power `2 ^ b`. -/
  twoPowB : ℕ
  /-- Cached power `2 ^ (2 * b)`. -/
  twoPow2B : ℕ
  /-- Cached candidate seed bound `2 ^ (3 * b - 1)`. -/
  twoPow3B1 : ℕ

/-- Binary encoding of `NisanParams` as framed `encNat` fields in declaration order. -/
enc_structure encNisanParams : NisanParams where
  m : encNat, B : encNat, N : encNat, u0 : encNat, dLvl : encNat, twoPowDLvl : encNat,
  b : encNat, twoPowB : encNat, twoPow2B : encNat, twoPow3B1 : encNat

/-- All `O(log m)`-bit mutable loop scalars (kept separate from the `O(log² m)`-bit seed list
`hs`, so the entire scalar transition runs in `O(log m)` space and hence `poly(m)` time). -/
structure NisanScalars where
  /-- Fixed input-length parameters. -/
  p : NisanParams
  /-- Current doubling level `lvl = hs.length`. -/
  lvl : ℕ
  /-- Cached power `2 ^ lvl`. -/
  twoPowLvl : ℕ
  /-- Current candidate Toeplitz hash seed under test. -/
  hCand : ℕ
  /-- Outer source vertex loop index `q1 < N`. -/
  q1 : ℕ
  /-- Outer target vertex loop index `q3 < N`. -/
  q3 : ℕ
  /-- Inner intermediate vertex loop index `q2 < N`. -/
  q2 : ℕ
  /-- Accumulated integer `ℓ¹` squaring error for `hCand`. -/
  totalErr : ℕ
  /-- Accumulated inner-product sum `∑ q2, P(q1, q2) * P(q2, q3)`. -/
  sumProd : ℕ
  /-- Saved count `P(q1, q2)` from phase 0. -/
  cnt1 : ℕ
  /-- Control phase (`0`: `P(q1, q2)`, `1`: `P(q2, q3)`, `2`: direct `P'(q1, q3)`,
  `3`: final acceptance count, `4`: halted). -/
  phase : ℕ
  /-- Seed index `x < 2 ^ b` in the current counting loop. -/
  x : ℕ
  /-- Hit accumulator across `x < 2 ^ b`. -/
  accCnt : ℕ
  /-- Step counter `r < walkLenOf sc` inside the current walk. -/
  r : ℕ
  /-- Current compact vertex ID along the active walk. -/
  cur : ℕ

/-- Binary encoding of `NisanScalars` as framed `encNisanParams` and `encNat` fields in declaration
order. -/
enc_structure encNisanScalars : NisanScalars where
  p : encNisanParams, lvl : encNat, twoPowLvl : encNat, hCand : encNat, q1 : encNat, q3 : encNat,
  q2 : encNat, totalErr : encNat, sumProd : encNat, cnt1 : encNat, phase : encNat, x : encNat,
  accCnt : encNat, r : encNat, cur : encNat

/-- Full state of Nisan's flat `QueryMachine`: the `O(log² m)`-bit list of chosen Toeplitz seeds
`hs` and the `O(log m)`-bit scalar registers `sc`. -/
@[ext]
structure NisanState where
  /-- List of selected packed Toeplitz hash seeds (head is most recently added level). -/
  hs : List ℕ
  /-- Mutable `O(log m)`-bit loop scalars. -/
  sc : NisanScalars

/-- Binary encoding of `NisanState` as framed `encList encNat` followed by `encNisanScalars`. -/
enc_structure encNisanState : NisanState where
  hs : (encList encNat), sc : encNisanScalars

/-- Arguments of the `O(log² m)`-space coin generator `coinBit`. -/
structure CoinArgs where
  /-- Even Toeplitz block width `b`. -/
  b : ℕ
  /-- Current doubling level `lvl`. -/
  lvl : ℕ
  /-- Candidate seed used when `phase = 2`. -/
  hCand : ℕ
  /-- Current control phase. -/
  phase : ℕ
  /-- Initial `b`-bit seed `x`. -/
  x : ℕ
  /-- Walk step index `r`. -/
  r : ℕ

/-- Binary encoding of `CoinArgs` as framed `encNat` fields in declaration order. -/
enc_structure encCoinArgs : CoinArgs where
  b : encNat, lvl : encNat, hCand : encNat, phase : encNat, x : encNat, r : encNat

/-- Inputs to `scalarNext`: current scalar state, input symbol, and current coin bit. -/
structure ScalarIn where
  /-- Current scalar registers. -/
  sc : NisanScalars
  /-- Symbol read from the read-only input tape at the queried index. -/
  sym : Option Bool
  /-- Pseudorandom coin bit evaluated by `coinBit`. -/
  coin : Bool

/-- Binary encoding of `ScalarIn` as framed `encNisanScalars`, `encOption encBool`, and
`encBool`. -/
enc_structure encScalarIn : ScalarIn where
  sc : encNisanScalars, sym : (encOption encBool), coin : encBool

/-! ### 2. Machine constructors, parameter-scale helpers, and transition functions -/

/-- Compute the fixed `NisanParams` bundle for a machine `M`, radix exponent `D`, clock degree `d`,
and input length `m`. -/
@[expose] noncomputable def mkNisanParams (k : ℕ) {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d m : ℕ) : NisanParams :=
  let ℓ := Nat.log2 m
  let B := radix D m
  let N := vertexBound (k := k) B
  let u0 := startID M.toNTM B
  let dLvl := d * (ℓ + 2) + 1
  let logN := D * Fintype.card (Register k) * (ℓ + 2)
  let b := 2 * (2 * logN + dLvl + 3)
  ⟨m, B, N, u0, dLvl, 2 ^ dLvl, b, 2 ^ b, 2 ^ (2 * b), 2 ^ (3 * b - 1)⟩

/-- Fresh `NisanScalars` at level `lvl` with `twoPowLvl`, candidate `hCand`, `phase`, and `cur`
(all loop counters and accumulators zero). -/
@[expose] def NisanScalars.fresh (p : NisanParams) (lvl twoPowLvl hCand phase cur : ℕ) :
    NisanScalars :=
  ⟨p, lvl, twoPowLvl, hCand, 0, 0, 0, 0, 0, 0, phase, 0, 0, 0, cur⟩

/-- Initial `NisanState` for `nisanQM M` on an input of length `m`. -/
@[expose] noncomputable def mkNisanStart (k : ℕ) {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (D d m : ℕ) : NisanState :=
  ⟨[], .fresh (mkNisanParams k M D d m) 0 1 0 0 0⟩

/-- Active walk length in `NisanScalars`: `2 * twoPowLvl` in phase `2`, `twoPowLvl` otherwise. -/
@[expose] def walkLenOf (sc : NisanScalars) : ℕ :=
  if sc.phase = 2 then sc.twoPowLvl + sc.twoPowLvl else sc.twoPowLvl

/-- Active walk start vertex in `NisanScalars`. -/
@[expose] def startVertexOf (sc : NisanScalars) : ℕ :=
  if sc.phase = 0 then sc.q1
  else if sc.phase = 1 then sc.q2
  else if sc.phase = 2 then sc.q1
  else sc.p.u0

/-- Active walk hit predicate on `sc.cur`. -/
@[expose] noncomputable def walkHitOf (k : ℕ) {State : Type} [Fintype State]
    (sc : NisanScalars) : Bool :=
  if sc.phase = 0 then decide (sc.cur = sc.q2)
  else if sc.phase = 1 then decide (sc.cur = sc.q3)
  else if sc.phase = 2 then decide (sc.cur = sc.q3)
  else bad (k := k) (State := State) sc.p.B sc.p.m sc.cur

/-- Coin-generator arguments extracted from `s : NisanState`. -/
@[expose] def NisanState.coinArgs (s : NisanState) : CoinArgs :=
  ⟨s.sc.p.b, s.sc.lvl, s.sc.hCand, s.sc.phase, s.sc.x, s.sc.r⟩

/-- Combined bit-length envelope controlling the exponential factor in `coinBit`'s running time. -/
@[expose] def coinArgsBound (hs : List ℕ) (a : CoinArgs) : ℕ :=
  listMax (fun h => (encNat h).length) hs + (encCoinArgs a).length + a.b + 4

/-- `coinArgsBound` evaluated at a full `NisanState`. -/
@[expose] def NisanState.coinBound (s : NisanState) : ℕ :=
  coinArgsBound s.hs s.coinArgs

/-- Exponent `D * |Register k|` of the compact configuration vertex count `N = (m + 2) ^ E_N`. -/
@[expose] def nisanVertexExp (k D : ℕ) : ℕ :=
  D * Fintype.card (Register k)

/-- Linear slope `2 * d + 1` bounding `dLvl ≤ nisanLevelSlope d * (Nat.log2 m + 1)`. -/
@[expose] def nisanLevelSlope (d : ℕ) : ℕ :=
  2 * d + 1

/-- Linear slope bounding the even block width `b ≤ nisanBlockSlope k D d * (Nat.log2 m + 1)`. -/
@[expose] def nisanBlockSlope (k D d : ℕ) : ℕ :=
  8 * nisanVertexExp k D + 4 * d + 10

/-- Combined linear scale constant bounding all `O(log m)`-bit scalar fields of `NisanParams` and
`NisanScalars`. -/
@[expose] def nisanParamScale (k D d : ℕ) : ℕ :=
  nisanVertexExp k D + D + nisanBlockSlope k D d + nisanLevelSlope d + 10

/-- Evaluates the coin bit needed by the current walk step `(r, x)` from `hs` and `CoinArgs`. -/
@[expose] def coinBit (hs : List ℕ) (a : CoinArgs) : Bool :=
  let y0 := if a.phase = 2 then
      if a.r.testBit a.lvl then toeplitzHashNat a.b a.hCand 0 a.x else a.x
    else a.x
  (seedFold a.b a.r hs a.lvl y0).2.testBit 0

theorem coinBit_eq_blockOfSeeds (hs : List ℕ) (a : CoinArgs) (hlvl : a.lvl = hs.length)
    (hr : a.r < 2 ^ (if a.phase = 2 then hs.length + 1 else hs.length)) :
    coinBit hs a =
      (blockOfSeeds a.b (if a.phase = 2 then a.hCand :: hs else hs) a.x a.r).testBit 0 := by
  unfold coinBit
  by_cases hp : a.phase = 2
  · simp only [hp, ↓reduceIte, hlvl] at hr ⊢
    by_cases hlt : a.r < 2 ^ hs.length
    · rw [Nat.testBit_lt_two_pow hlt, blockOfSeeds_cons_lt _ _ _ _ _ hlt]
      rfl
    · have hr' : a.r - 2 ^ hs.length < 2 ^ hs.length := by
        rw [pow_succ, mul_two] at hr
        omega
      have heq : a.r = 2 ^ hs.length + (a.r - 2 ^ hs.length) := by omega
      have htop : a.r.testBit hs.length = true := by
        rw [heq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr', Bool.not_false]
      rw [htop]
      simp only [↓reduceIte]
      have hlow : ∀ j < hs.length, a.r.testBit j = (a.r - 2 ^ hs.length).testBit j := fun j hj => by
        conv_lhs => rw [heq]
        exact Nat.testBit_two_pow_add_gt hj _
      conv_rhs => rw [heq, blockOfSeeds_cons_add _ _ _ _ _ hr']
      exact congrArg (·.testBit 0)
        (blockOfSeeds_congr_testBit a.b hs (toeplitzHashNat a.b a.hCand 0 a.x)
          a.r (a.r - 2 ^ hs.length) hlow)
  · simp only [hp, ↓reduceIte, hlvl]
    rfl

/-- Pure scalar transition `(sc, sym, coin) ↦ (sc', doPrependHCand)` on `O(log m)`-bit scalars. -/
@[expose] noncomputable def scalarNext {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (q : ScalarIn) :
    NisanScalars × Bool :=
  let sc := q.sc
  let sym := q.sym
  let coin := q.coin
  if 4 ≤ sc.phase then (sc, false)
  else if sc.x < sc.p.twoPowB then
    if sc.r < walkLenOf sc then
      ({ sc with
          r := sc.r + 1
          cur := MultiTapePTM.ConfigurationGraph.coinSuccID M sc.p.B sc.p.m sc.cur sym coin },
        false)
    else
      let newAcc := if walkHitOf k (State := State) sc then sc.accCnt + 1 else sc.accCnt
      ({ sc with x := sc.x + 1, accCnt := newAcc, r := 0, cur := startVertexOf sc }, false)
  else if sc.phase = 0 then
    ({ sc with cnt1 := sc.accCnt, phase := 1, x := 0, accCnt := 0, r := 0, cur := sc.q2 }, false)
  else if sc.phase = 1 then
    let newSum := sc.sumProd + sc.cnt1 * sc.accCnt
    if sc.q2 + 1 < sc.p.N then
      ({ sc with
          q2 := sc.q2 + 1, sumProd := newSum, phase := 0, x := 0, accCnt := 0, r := 0,
          cur := sc.q1 }, false)
    else
      ({ sc with sumProd := newSum, phase := 2, x := 0, accCnt := 0, r := 0, cur := sc.q1 }, false)
  else if sc.phase = 2 then
    let lhs := sc.p.twoPowB * sc.accCnt
    let newErr := sc.totalErr + ((lhs - sc.sumProd) + (sc.sumProd - lhs))
    if sc.q3 + 1 < sc.p.N then
      ({ sc with
          q3 := sc.q3 + 1, q2 := 0, totalErr := newErr, sumProd := 0, cnt1 := 0,
          phase := 0, x := 0, accCnt := 0, r := 0, cur := sc.q1 }, false)
    else if sc.q1 + 1 < sc.p.N then
      ({ sc with
          q1 := sc.q1 + 1, q3 := 0, q2 := 0, totalErr := newErr, sumProd := 0, cnt1 := 0,
          phase := 0, x := 0, accCnt := 0, r := 0, cur := sc.q1 + 1 }, false)
    else if 8 * sc.p.twoPowDLvl * newErr ≤ sc.p.twoPow2B then
      let nextLvl := sc.lvl + 1
      let nextTwoPow := sc.twoPowLvl + sc.twoPowLvl
      if nextLvl < sc.p.dLvl then (.fresh sc.p nextLvl nextTwoPow 0 0 0, true)
      else (.fresh sc.p nextLvl nextTwoPow 0 3 sc.p.u0, true)
    else
      (.fresh sc.p sc.lvl sc.twoPowLvl (sc.hCand + 1) 0 0, false)
  else
    ({ sc with phase := 4 }, false)

/-- Flat `QueryMachine` implementing Nisan (1994) on read-only input `w`. -/
@[expose] noncomputable def nisanQM {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) : QueryMachine NisanState where
  init := ⟨[], .fresh ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 0 0 4 0⟩
  query s := queryIndex (k := k) s.sc.p.B s.sc.cur
  next p :=
    let s := p.1
    let sym := p.2
    let coin := coinBit s.hs s.coinArgs
    let res := scalarNext M ⟨s.sc, sym, coin⟩
    ⟨if res.2 then s.sc.hCand :: s.hs else s.hs, res.1⟩
  emit _ := []
  halted s := decide (4 ≤ s.sc.phase)
  finish s := encBool (decide (s.sc.p.twoPowB < s.sc.accCnt + s.sc.accCnt))

/-- Number of steps for checking a single pair `(q1, q3)` at level `lvl`. -/
@[expose] def pairStepsOf (N twoPowB twoPowLvl : ℕ) : ℕ :=
  N * (2 * (twoPowB * (twoPowLvl + 1) + 1)) + (twoPowB * (2 * twoPowLvl + 1) + 1)

/-- State entered at the start of level `hs.length` (phase 0 if `< dLvl`, else phase 3). -/
@[expose] def levelEntryState (P : NisanParams) (hs : List ℕ) : NisanState :=
  if hs.length < P.dLvl then
    ⟨hs, .fresh P hs.length (2 ^ hs.length) 0 0 0⟩
  else
    ⟨hs, .fresh P hs.length (2 ^ hs.length) 0 3 P.u0⟩

/-- Encoding-length bounds on `s.sc`, `s`, and `s.coinBound` for a valid `nisanQM` state `s` on
input `w`. -/
structure ValidStateLengths (C_sc C_st : ℕ) (w : List Bool) (s : NisanState) : Prop where
  /-- Scalar registers occupy `O(log |w|)` bits. -/
  scalars_len_le : (encNisanScalars s.sc).length ≤ C_sc * (Nat.log2 w.length + 1)
  /-- Full state (seed list plus scalars) occupies `O((log |w|)²)` bits. -/
  state_len_le : (encNisanState s).length ≤ C_st * (Nat.log2 w.length + 1) ^ 2
  /-- Coin-generator argument envelope occupies `O(log |w|)` bits. -/
  coinBound_le : s.coinBound ≤ C_sc * (Nat.log2 w.length + 1)

/-! ### 3. Fixed-input parameter bundle `pOf`, `ValidState`, and `RunsValid` -/

section Invariants

variable {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)
variable (D d : ℕ) (w : List Bool)

/-- Fixed parameters for `nisanQM` on input `w`, kept semireducible (not `abbrev`) so `Nat.pow`
fields stay compact behind `pOf_*` lemmas during trajectory proofs. -/
@[expose] noncomputable def pOf : NisanParams := mkNisanParams k M D d w.length

theorem pOf_m : (pOf M D d w).m = w.length := rfl
theorem pOf_B : (pOf M D d w).B = radix D w.length := rfl
theorem pOf_N : (pOf M D d w).N = vertexBound (k := k) (radix D w.length) := rfl
theorem pOf_u0 : (pOf M D d w).u0 = startID M.toNTM (radix D w.length) := rfl
theorem pOf_dLvl : (pOf M D d w).dLvl = d * (Nat.log2 w.length + 2) + 1 := rfl

theorem pOf_b :
    (pOf M D d w).b =
      2 * (2 * (D * Fintype.card (Register k) * (Nat.log2 w.length + 2)) +
        (d * (Nat.log2 w.length + 2) + 1) + 3) := rfl

theorem pOf_twoPowDLvl : (pOf M D d w).twoPowDLvl = 2 ^ (pOf M D d w).dLvl := by
  dsimp only [pOf, mkNisanParams]

theorem pOf_twoPowB : (pOf M D d w).twoPowB = 2 ^ (pOf M D d w).b := by
  dsimp only [pOf, mkNisanParams]

theorem pOf_twoPow2B : (pOf M D d w).twoPow2B = 2 ^ (2 * (pOf M D d w).b) := by
  dsimp only [pOf, mkNisanParams]

theorem pOf_twoPow3B1 : (pOf M D d w).twoPow3B1 = 2 ^ (3 * (pOf M D d w).b - 1) := by
  dsimp only [pOf, mkNisanParams]

theorem pOf_twoPowB_mul :
    (pOf M D d w).twoPowB * (pOf M D d w).twoPowB = (pOf M D d w).twoPow2B := by
  rw [pOf_twoPowB, pOf_twoPow2B, ← pow_add, ← two_mul]

theorem pOf_N_pos : 0 < (pOf M D d w).N := by
  rw [pOf_N]
  exact pow_pos (radix_pos D w.length) _

theorem pOf_dLvl_pos : 1 ≤ (pOf M D d w).dLvl := by
  rw [pOf_dLvl]
  omega

theorem pOf_b_ge_six : 6 ≤ (pOf M D d w).b := by
  rw [pOf_b]
  omega

theorem pOf_u0_lt (c : ℕ)
    (hs_run : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    (pOf M (radixExponent State c) d w).u0 < (pOf M (radixExponent State c) d w).N := by
  rw [pOf_u0, pOf_N, ← vertexID_init M.toNTM _ w]
  exact vertexID_lt (fits_of_runsInSpace c hs_run .refl)

theorem transCount_le_twoPowB (hs : List ℕ) (u v : Fin (pOf M D d w).N) :
    transCount (compactCoinStep M D w) (pOf M D d w).b hs u v ≤ (pOf M D d w).twoPowB :=
  (transCount_le_two_pow ..).trans_eq (pOf_twoPowB M D d w).symm

/-- Every seed `hs[j]` in `hs` achieves the integer squaring-discrepancy bound against its suffix
`hs.drop (j + 1)`. -/
@[expose] def GoodSeedList (hs : List ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < hs.length),
    8 * (pOf M D d w).twoPowDLvl *
      squaringErrNat (compactCoinStep M D w) (pOf M D d w).b (hs.drop (j + 1)) hs[j] ≤
      (pOf M D d w).twoPow2B

/-- Scalar size invariant for every visited state of `nisanQM` on `w`. -/
structure ValidState (s : NisanState) : Prop where
  /-- Fixed parameters match `pOf M D d w`. -/
  p_eq : s.sc.p = pOf M D d w
  /-- Level counter matches `s.hs.length`. -/
  lvl_eq : s.sc.lvl = s.hs.length
  /-- Level does not exceed `dLvl`. -/
  lvl_le : s.sc.lvl ≤ (pOf M D d w).dLvl
  /-- Cached `twoPowLvl` equals `2 ^ lvl`. -/
  twoPowLvl_eq : s.sc.twoPowLvl = 2 ^ s.sc.lvl
  /-- Every already-selected seed lies below `2 ^ (3 * b - 1)`. -/
  hs_lt : ∀ h ∈ s.hs, h < (pOf M D d w).twoPow3B1
  /-- Current candidate seed is at most `2 ^ (3 * b - 1)`. -/
  hCand_le : s.sc.hCand ≤ (pOf M D d w).twoPow3B1
  /-- Outer source index `q1 < N`. -/
  q1_lt : s.sc.q1 < (pOf M D d w).N
  /-- Outer target index `q3 < N`. -/
  q3_lt : s.sc.q3 < (pOf M D d w).N
  /-- Inner vertex index `q2 < N`. -/
  q2_lt : s.sc.q2 < (pOf M D d w).N
  /-- Accumulated total squaring error fits in `N^2 * (N + 1) * 2^(2b)`. -/
  totalErr_le :
    s.sc.totalErr ≤ (pOf M D d w).N ^ 2 * ((pOf M D d w).N + 1) * (pOf M D d w).twoPow2B
  /-- Accumulated inner product fits in `N * 2^(2b)`. -/
  sumProd_le : s.sc.sumProd ≤ (pOf M D d w).N * (pOf M D d w).twoPow2B
  /-- Saved count `cnt1 ≤ 2 ^ b`. -/
  cnt1_le : s.sc.cnt1 ≤ (pOf M D d w).twoPowB
  /-- Phase index is at most `4`. -/
  phase_le : s.sc.phase ≤ 4
  /-- Seed loop index `x ≤ 2 ^ b`. -/
  x_le : s.sc.x ≤ (pOf M D d w).twoPowB
  /-- Hit accumulator `accCnt ≤ 2 ^ b`. -/
  accCnt_le : s.sc.accCnt ≤ (pOf M D d w).twoPowB
  /-- Walk step counter `r ≤ 2 * 2 ^ dLvl`. -/
  r_le : s.sc.r ≤ 2 * (pOf M D d w).twoPowDLvl
  /-- Active walk vertex `cur < N`. -/
  cur_lt : s.sc.cur < (pOf M D d w).N

theorem ValidState.of_fresh {hs : List ℕ} {hCand phase cur : ℕ}
    (hlvl : hs.length ≤ (pOf M D d w).dLvl)
    (hhs : ∀ h ∈ hs, h < (pOf M D d w).twoPow3B1)
    (hhC : hCand ≤ (pOf M D d w).twoPow3B1) (hph : phase ≤ 4)
    (hcur : cur < (pOf M D d w).N) :
    ValidState M D d w ⟨hs, .fresh (pOf M D d w) hs.length (2 ^ hs.length) hCand phase cur⟩ :=
  ⟨rfl, rfl, hlvl, rfl, hhs, hhC, pOf_N_pos M D d w, pOf_N_pos M D d w, pOf_N_pos M D d w,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hph, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, hcur⟩

section DotMethods

variable {M} {D d} {w}

theorem ValidState.withWalk {s : NisanState} (hvs : ValidState M D d w s)
    {x accCnt r cur : ℕ} (hx : x ≤ (pOf M D d w).twoPowB)
    (hacc : accCnt ≤ (pOf M D d w).twoPowB) (hr : r ≤ 2 * (pOf M D d w).twoPowDLvl)
    (hcur : cur < (pOf M D d w).N) :
    ValidState M D d w ⟨s.hs, { s.sc with x, accCnt, r, cur }⟩ :=
  ⟨hvs.p_eq, hvs.lvl_eq, hvs.lvl_le, hvs.twoPowLvl_eq, hvs.hs_lt, hvs.hCand_le, hvs.q1_lt,
    hvs.q3_lt, hvs.q2_lt, hvs.totalErr_le, hvs.sumProd_le, hvs.cnt1_le, hvs.phase_le,
    hx, hacc, hr, hcur⟩

theorem ValidState.withPhase {s : NisanState} (hvs : ValidState M D d w s)
    {q2 sumProd cnt1 phase x accCnt r cur : ℕ}
    (hq2 : q2 < (pOf M D d w).N) (hsp : sumProd ≤ (pOf M D d w).N * (pOf M D d w).twoPow2B)
    (hc1 : cnt1 ≤ (pOf M D d w).twoPowB) (hph : phase ≤ 4)
    (hx : x ≤ (pOf M D d w).twoPowB) (hacc : accCnt ≤ (pOf M D d w).twoPowB)
    (hr : r ≤ 2 * (pOf M D d w).twoPowDLvl) (hcur : cur < (pOf M D d w).N) :
    ValidState M D d w ⟨s.hs, { s.sc with q2, sumProd, cnt1, phase, x, accCnt, r, cur }⟩ :=
  ⟨hvs.p_eq, hvs.lvl_eq, hvs.lvl_le, hvs.twoPowLvl_eq, hvs.hs_lt, hvs.hCand_le, hvs.q1_lt,
    hvs.q3_lt, hq2, hvs.totalErr_le, hsp, hc1, hph, hx, hacc, hr, hcur⟩

theorem ValidState.walkLen_le {s : NisanState} (hvs : ValidState M D d w s) :
    walkLenOf s.sc ≤ 2 * (pOf M D d w).twoPowDLvl := by
  have hpow : s.sc.twoPowLvl ≤ (pOf M D d w).twoPowDLvl := by
    rw [hvs.twoPowLvl_eq, pOf_twoPowDLvl]
    exact Nat.pow_le_pow_right two_pos hvs.lvl_le
  dsimp only [walkLenOf]
  split_ifs <;> omega

theorem ValidState.walkLen_eq_two_pow {s : NisanState} (hvs : ValidState M D d w s) :
    walkLenOf s.sc = 2 ^ (if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs).length := by
  dsimp only [walkLenOf]
  split_ifs <;> simp only [List.length_cons, pow_succ, mul_two, ← hvs.lvl_eq, hvs.twoPowLvl_eq]

end DotMethods

/-- A valid non-halting trajectory segment of `nisanQM M` from `s` to `s'` in `steps` steps. -/
structure RunsValid (s : NisanState) (steps : ℕ) (s' : NisanState) : Prop where
  /-- Final state after `steps` transitions. -/
  eq : (nisanQM M).runFrom w s steps = s'
  /-- Every intermediate state satisfies `ValidState`. -/
  valid : ∀ t ≤ steps, ValidState M D d w ((nisanQM M).runFrom w s t)
  /-- The machine does not halt strictly before step `steps`. -/
  notHalted : ∀ t < steps, (nisanQM M).halted ((nisanQM M).runFrom w s t) = false

section RunsValidMethods

variable {M} {D d} {w}

theorem RunsValid.trans {s s₁ s₂ : NisanState} {t₁ t₂ : ℕ}
    (h1 : RunsValid M D d w s t₁ s₁) (h2 : RunsValid M D d w s₁ t₂ s₂) :
    RunsValid M D d w s (t₁ + t₂) s₂ :=
  ⟨by rw [QueryMachine.runFrom_add, h1.eq, h2.eq],
    fun t ht => by
      by_cases hlt : t ≤ t₁
      · exact h1.valid t hlt
      · rw [← Nat.add_sub_of_le (Nat.le_of_not_le hlt), QueryMachine.runFrom_add, h1.eq]
        exact h2.valid (t - t₁) (by omega),
    fun t ht => by
      by_cases hlt : t < t₁
      · exact h1.notHalted t hlt
      · rw [← Nat.add_sub_of_le (Nat.le_of_not_lt hlt), QueryMachine.runFrom_add, h1.eq]
        exact h2.notHalted (t - t₁) (by omega)⟩

theorem RunsValid.snoc {s s₁ s₂ : NisanState} {t₁ : ℕ}
    (h1 : RunsValid M D d w s t₁ s₁) (hnh : (nisanQM M).halted s₁ = false)
    (hstep : (nisanQM M).next (s₁, (nisanQM M).read w s₁) = s₂)
    (hv2 : ValidState M D d w s₂) :
    RunsValid M D d w s (t₁ + 1) s₂ := by
  have hstep1 : (nisanQM M).runFrom w s₁ 1 = s₂ := by
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step, hnh]
    simpa only [Bool.false_eq_true, ↓reduceIte] using hstep
  exact h1.trans ⟨hstep1,
    fun t ht => by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simpa only [QueryMachine.runFrom_zero, ← h1.eq] using h1.valid t₁ le_rfl
      · rwa [hstep1],
    fun t ht => by
      obtain rfl : t = 0 := by omega
      simpa only [QueryMachine.runFrom_zero] using hnh⟩

end RunsValidMethods

theorem RunsValid.iterate {s : NisanState} (st : ℕ → NisanState) (stride n : ℕ)
    (h0 : st 0 = s) (hv0 : ValidState M D d w s)
    (hstep : ∀ j < n, RunsValid M D d w (st j) stride (st (j + 1))) :
    RunsValid M D d w s (n * stride) (st n) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨by rw [QueryMachine.runFrom_zero, h0],
      fun t ht => by
        obtain rfl := Nat.le_zero.mp ht
        simpa only [QueryMachine.runFrom_zero] using hv0,
      fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | succ n ih =>
    have htot :=
      (ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)).trans (hstep n (Nat.lt_succ_self n))
    rwa [← Nat.succ_mul] at htot

end Invariants

/-- Complete end-to-end halting run specification for `nisanQM M` starting from
`mkNisanStart k M (radixExponent State c) d w.length`. -/
structure FullRunResult {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (c d : ℕ) (w : List Bool)
    (hs_run : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (hsFinal : List ℕ) (steps : ℕ) : Prop where
  /-- Exact number of constructed levels equals `dLvl`. -/
  hs_length : hsFinal.length = (pOf M (radixExponent State c) d w).dLvl
  /-- Every constructed seed satisfies the per-level squaring-discrepancy bound. -/
  good_seeds : GoodSeedList M (radixExponent State c) d w hsFinal
  /-- At least one transition step occurs before halting. -/
  steps_pos : 1 ≤ steps
  /-- Explicit polynomial-in-parameters step budget. -/
  steps_le :
    steps ≤
      (pOf M (radixExponent State c) d w).dLvl *
        ((pOf M (radixExponent State c) d w).twoPow3B1 *
          ((pOf M (radixExponent State c) d w).N * (pOf M (radixExponent State c) d w).N *
            pairStepsOf (pOf M (radixExponent State c) d w).N
              (pOf M (radixExponent State c) d w).twoPowB
              (pOf M (radixExponent State c) d w).twoPowDLvl)) +
      ((pOf M (radixExponent State c) d w).twoPowB *
        ((pOf M (radixExponent State c) d w).twoPowDLvl + 1) + 1)
  /-- The machine halts at step `steps`. -/
  halted_end :
    (nisanQM M).halted
      ((nisanQM M).runFrom w (mkNisanStart k M (radixExponent State c) d w.length) steps) = true
  /-- The machine has not halted strictly before step `steps`. -/
  notHalted_lt :
    ∀ t < steps,
      (nisanQM M).halted
        ((nisanQM M).runFrom w (mkNisanStart k M (radixExponent State c) d w.length) t) = false
  /-- Every visited state up to halting satisfies `ValidState`. -/
  valid_le :
    ∀ t ≤ steps,
      ValidState M (radixExponent State c) d w
        ((nisanQM M).runFrom w (mkNisanStart k M (radixExponent State c) d w.length) t)
  /-- The parameter bundle is preserved at halting. -/
  params_end :
    ((nisanQM M).runFrom w (mkNisanStart k M (radixExponent State c) d w.length) steps).sc.p =
      pOf M (radixExponent State c) d w
  /-- At halting, `accCnt` equals the number of `b`-bit seeds whose final generated walk lands
  on an accepting compact configuration. -/
  accCnt_end :
    ((nisanQM M).runFrom w (mkNisanStart k M (radixExponent State c) d w.length) steps).sc.accCnt =
      ((List.range (pOf M (radixExponent State c) d w).twoPowB).filter fun x =>
        bad (k := k) (State := State) (pOf M (radixExponent State c) d w).B
          (pOf M (radixExponent State c) d w).m
          (walkOfSeeds (compactCoinStep M (radixExponent State c) w)
            (pOf M (radixExponent State c) d w).b hsFinal x
            ⟨(pOf M (radixExponent State c) d w).u0, pOf_u0_lt M d w c hs_run⟩).val).length

end Cslib.Complexity.NisanSC
