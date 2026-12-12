/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Word
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# `(q + 1)`-SDH Assumption and Modular Polynomial Helpers for BBS+

This module formalizes the non-interactive `(q + 1)`-Strong Diffie–Hellman (`QSDHHard`)
assumption over asymmetric pairing group families, along with polynomial-time modular polynomial
arithmetic and `G₀` group-exponentiation evaluation helpers used in the BBS+ reduction.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.encQSDHInput`, `Cslib.Crypto.BBSPlusSig.QSDHAdversary`,
  `Cslib.Crypto.BBSPlusSig.QSDHAdversary.IsPPT`, `Cslib.Crypto.BBSPlusSig.qsdhWin`,
  `Cslib.Crypto.BBSPlusSig.qsdhExperiment`, `Cslib.Crypto.BBSPlusSig.qsdhGame`,
  `Cslib.Crypto.BBSPlusSig.QSDHHard`: non-interactive `(q + 1)`-Strong Diffie–Hellman
  assumption over `PairingGroupFamily`.
* `Cslib.Crypto.BBSPlusSig.evalNatList`, `Cslib.Crypto.BBSPlusSig.polyMulLinearMod`,
  `Cslib.Crypto.BBSPlusSig.polyProdRootsMod`, `Cslib.Crypto.BBSPlusSig.polyDivLinearMod`,
  `Cslib.Crypto.BBSPlusSig.evalPolyG₀`: little-endian `ℕ`-list polynomial operations modulo `q`
  and linear combination of `G₀` power encodings.

## Main results

* `Cslib.Crypto.BBSPlusSig.not_qsdhHard_const`: nonvacuity witness showing that `QSDHHard`
  fails on every constant setup distribution.
* Algebraic evaluation identities and `ComputableInPolyTime` certificates for the modular
  polynomial operations and `evalPolyG₀`.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Non-interactive `(q + 1)`-Strong Diffie–Hellman assumption -/

/-- Input encoding for `(q + 1)`-SDH solvers: unary security parameter `n`, group parameters `d`,
encoded `G₁` public element `x • g₁`, and the list of encoded `G₀` powers
`[g₀, x • g₀, ..., x ^ (q + 1) • g₀]`. -/
@[expose] def encQSDHInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List (List Bool)) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encList encBits)))

/-- Non-interactive `(q + 1)`-SDH solver over `P`, outputting candidate words `(eWord, aWord)`. -/
abbrev QSDHAdversary (P : PairingGroupFamily) :=
  ℕ → P.G₀.Desc × List Bool × List (List Bool) → ProbComp (List Bool × List Bool)

/-- Uniform strict-PPT efficiency for a `QSDHAdversary`. -/
@[expose] def QSDHAdversary.IsPPT (P : PairingGroupFamily) (adversary : QSDHAdversary P) : Prop :=
  IsPPTOn (encQSDHInput P) (encProd encBits encBits) fun input => adversary input.1 input.2

/-- Winning predicate for `(q + 1)`-SDH on secret `x ∈ ZMod q` and candidate words
`(eWord, aWord)`: `eWord` canonically encodes `e* ∈ ZMod q` with `x + e* ≠ 0` and `aWord`
canonically encodes `A* ∈ G₀` satisfying `(x + e*) • A* = g₀`. -/
@[expose] noncomputable def qsdhWin (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x : ZMod (P.G₀.order d)) (out : List Bool × List Bool) : Bool := by
  classical
  exact match scalarModDecoder (P.G₀.order d) out.1 with
    | none => false
    | some eStar =>
      decide (x + eStar ≠ 0 ∧
        ∃ aStar : P.G₀.Carrier d,
          out.2 = P.G₀.encode d aStar ∧ (x + eStar) • aStar = P.G₀.generator d)

/-- Fixed-group `(q + 1)`-SDH experiment for power bound `qBound`. -/
@[expose] noncomputable def qsdhExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (qBound : ℕ) (adversary : QSDHAdversary P) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := List.ofFn fun i : Fin (qBound + 2) =>
      P.G₀.encode d ((x ^ i.val) • P.G₀.generator d)
    (ProbComp.eval (adversary n (d, pk₁Word, powerWords))).map (qsdhWin P d x)

/-- Asymptotic `(q + 1)`-SDH game relative to parameter setup `setup` and polynomially bounded
power schedule `qBound`. -/
@[expose] noncomputable def qsdhGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (qBound : ℕ → P.G₀.Desc → ℕ) (adversary : QSDHAdversary P) (n : ℕ) : Game :=
  (setup n).bind fun d => qsdhExperiment P d (qBound n d) adversary n

/-- Hardness of `(q + 1)`-Strong Diffie–Hellman relative to `setup`: for every polynomial-time
computable unary power bound `qBound` and every uniform strict-PPT solver `adversary`, the winning
probability in `qsdhGame` is negligible.

This predicate is novel to this library; it captures the standard algebraic `(q + 1)`-SDH assumption
in asymmetric pairing groups relative to arbitrary setup distributions `setup : ℕ → PMF P.G₀.Desc`,
and is motivated by generic bilinear group arguments. Taking `qBound = 0` supplies the challenge
`(d, x • g₁, [g₀, x • g₀])` while still requiring an inverse-exponent witness `(e, A)` with
`x + e ≠ 0` and `(x + e) • A = g₀`; this library does not prove an implication between `QSDHHard`
and `CDH` or `DiscreteLog`. -/
@[expose] def QSDHHard (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ qBound : ℕ → P.G₀.Desc → ℕ,
    ComputableInPolyTime (fun p : ℕ × P.G₀.Desc => qBound p.1 p.2)
      (encProd encUnary P.G₀.encDesc) encUnary →
    ∀ adversary : QSDHAdversary P,
      QSDHAdversary.IsPPT P adversary →
      Negligible fun n => Game.succProbability (qsdhGame P setup qBound adversary n)

/-! ### Constant-setup nonvacuity witness -/

private noncomputable def breakZeroQSDHAdversary (P : PairingGroupFamily) : QSDHAdversary P :=
  fun _ inp => pure (encNat 1, P.G₀.encode inp.1 (P.G₀.generator inp.1))

private theorem isPPT_breakZeroQSDHAdversary (P : PairingGroupFamily) :
    QSDHAdversary.IsPPT P (breakZeroQSDHAdversary P) := by
  have hd : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool × List (List Bool) => x.2.1)
      (encQSDHInput P) P.G₀.encDesc := by fun_prop
  have h1 : ComputableInPolyTime
      (fun _ : ℕ × P.G₀.Desc × List Bool × List (List Bool) => encNat 1)
      (encQSDHInput P) encBits :=
    ComputableInPolyTime.const _
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  exact (h1.prod hg₀).isPPTOn

/-- `QSDHHard` fails on every constant setup distribution: returning `(1, g₀)` with `qBound = 0`
wins whenever `x = 0`, which occurs with constant probability `1 / P.G₀.order d`. -/
theorem not_qsdhHard_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ QSDHHard P fun _ => PMF.pure d := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hgt1 : 1 < P.G₀.order d := hprime.elim.one_lt
  intro hQSDH
  have hneg := hQSDH (fun _ _ => 0) (ComputableInPolyTime.const 0)
    (breakZeroQSDHAdversary P) (isPPT_breakZeroQSDHAdversary P)
  have hdec1 : scalarModDecoder (P.G₀.order d) (encNat 1) = some (1 : ZMod (P.G₀.order d)) := by
    have h1lt : (1 : ZMod (P.G₀.order d)).val = 1 := ZMod.val_one_eq_one_mod _ |>.trans
      (Nat.mod_eq_of_lt hgt1)
    simpa [h1lt] using scalarModDecoder_encNat (1 : ZMod (P.G₀.order d))
  have hwin : ∀ x : ZMod (P.G₀.order d),
      qsdhWin P d x (encNat 1, P.G₀.encode d (P.G₀.generator d)) = decide (x = 0) := by
    intro x
    simp only [qsdhWin, hdec1, decide_eq_decide]
    constructor
    · rintro ⟨_, aStar, haEnc, haEq⟩
      obtain rfl := P.G₀.encode_injective d haEnc
      have hsc : x + 1 = 1 :=
        P.G₀.smul_generator_injective d (by simpa only [one_smul] using haEq)
      exact add_eq_right.mp hsc
    · rintro rfl
      exact ⟨by simpa only [zero_add] using one_ne_zero, P.G₀.generator d, rfl, by simp⟩
  have hsucc : ∀ n, Game.succProbability
      (qsdhGame P (fun _ => PMF.pure d) (fun _ _ => 0) (breakZeroQSDHAdversary P) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
    intro n
    have hgame : qsdhGame P (fun _ => PMF.pure d) (fun _ _ => 0) (breakZeroQSDHAdversary P) n =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x => PMF.pure (decide (x = 0)) := by
      simp only [qsdhGame, qsdhExperiment, PMF.pure_bind,
        breakZeroQSDHAdversary, ProbComp.eval_pure, PMF.pure_map, hwin]
    have hp : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind
        fun x => PMF.pure (decide (x = 0))) true = (P.G₀.order d : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply, tsum_eq_single (0 : ZMod (P.G₀.order d))]
      · simp [PMF.uniformOfFintype_apply, ZMod.card]
      · intro x hx
        simp [hx]
    rw [hgame, Game.succProbability, hp, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  simp only [hsucc] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr hprime.elim.ne_zero)) hneg

/-! ### Little-endian modular polynomial list arithmetic -/

/-- Evaluate a little-endian coefficient list `cs = [c₀, c₁, ...]` at `x : ZMod q`. -/
@[expose] def evalNatList {q : ℕ} (cs : List ℕ) (x : ZMod q) : ZMod q :=
  match cs with
  | [] => 0
  | c :: cs => (c : ZMod q) + x * evalNatList cs x

@[simp] theorem evalNatList_nil {q : ℕ} (x : ZMod q) : evalNatList ([] : List ℕ) x = 0 := rfl

@[simp] theorem evalNatList_cons {q : ℕ} (c : ℕ) (cs : List ℕ) (x : ZMod q) :
    evalNatList (c :: cs) x = (c : ZMod q) + x * evalNatList cs x := rfl

theorem evalNatList_append {q : ℕ} (xs ys : List ℕ) (x : ZMod q) :
    evalNatList (xs ++ ys) x = evalNatList xs x + x ^ xs.length * evalNatList ys x := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    simp only [List.cons_append, evalNatList_cons, ih, List.length_cons, pow_succ']
    ring

theorem evalNatList_singleton {q : ℕ} (c : ℕ) (x : ZMod q) :
    evalNatList [c] x = (c : ZMod q) := by simp

theorem evalNatList_mod {q : ℕ} (cs : List ℕ) (x : ZMod q) :
    evalNatList (cs.map (· % q)) x = evalNatList cs x := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ZMod.natCast_mod, ih]

/-- Bounded modular residue returning `0` when `q = 0` and `a % q` when `0 < q`. -/
@[expose] def modPos (q a : ℕ) : ℕ :=
  if q == 0 then 0 else a % q

theorem modPos_eq {q : ℕ} (hq : 0 < q) (a : ℕ) : modPos q a = a % q := by
  simp [modPos, hq.ne']

theorem modPos_le (q a : ℕ) : modPos q a ≤ q := by
  by_cases h0 : q = 0
  · simp only [modPos, beq_iff_eq, h0, ↓reduceIte, Nat.zero_le]
  · simp only [modPos, beq_iff_eq, h0, ↓reduceIte]
    exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le

theorem modPos_lt {q : ℕ} (hq : 0 < q) (a : ℕ) : modPos q a < q := by
  rw [modPos_eq hq]
  exact Nat.mod_lt _ hq

theorem computableInPolyTime_modPos {α : Type} {enc : α ↪ List Bool} {q a : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat) (ha : ComputableInPolyTime a enc encNat) :
    ComputableInPolyTime (fun x => modPos (q x) (a x)) enc encNat :=
  ((hq.beq (ComputableInPolyTime.const 0)).ite (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.binary_mod' ha hq)).of_enc_eq fun _ => rfl

/-- Single fold step multiplying a little-endian polynomial by `(a * X + b)` modulo `q`. -/
@[expose] def polyMulLinearStep (q a b : ℕ) (st : List ℕ × ℕ) (c : ℕ) : List ℕ × ℕ :=
  (modPos q (b * c + a * st.2) :: st.1, c)

/-- Multiply little-endian polynomial `cs` by `(a * X + b)` modulo `q`. -/
@[expose] def polyMulLinearMod (q a b : ℕ) (cs : List ℕ) : List ℕ :=
  let st := cs.foldl (polyMulLinearStep q a b) ([], 0)
  (modPos q (a * st.2) :: st.1).reverse

private theorem evalNatList_polyMulLinearAux (q a b : ℕ) (hq : 0 < q) (x : ZMod q) :
    ∀ (cs revAcc : List ℕ) (prev : ℕ),
      evalNatList (let st := cs.foldl (polyMulLinearStep q a b) (revAcc, prev);
        (modPos q (a * st.2) :: st.1).reverse) x =
        evalNatList revAcc.reverse x +
          x ^ revAcc.length * ((a : ZMod q) * (prev : ZMod q) +
            ((a : ZMod q) * x + (b : ZMod q)) * evalNatList cs x)
  | [], revAcc, prev => by
    simp [evalNatList_append, modPos_eq hq, ZMod.natCast_mod]
  | c :: cs, revAcc, prev => by
    have ih := evalNatList_polyMulLinearAux q a b hq x cs
      (modPos q (b * c + a * prev) :: revAcc) c
    have hstep : evalNatList ((modPos q (b * c + a * prev) :: revAcc).reverse) x =
        evalNatList revAcc.reverse x +
          x ^ revAcc.length * ((b : ZMod q) * (c : ZMod q) + (a : ZMod q) * (prev : ZMod q)) := by
      simp [evalNatList_append, modPos_eq hq, ZMod.natCast_mod]
    simp only [List.foldl_cons, polyMulLinearStep] at ih ⊢
    rw [ih, hstep, List.length_cons, evalNatList_cons, pow_succ]
    ring

theorem evalNatList_polyMulLinearMod {q : ℕ} (hq : 0 < q) (a b : ℕ) (cs : List ℕ) (x : ZMod q) :
    evalNatList (polyMulLinearMod q a b cs) x =
      ((a : ZMod q) * x + (b : ZMod q)) * evalNatList cs x := by
  simpa [polyMulLinearMod] using evalNatList_polyMulLinearAux q a b hq x cs [] 0

private theorem polyMulLinearStep_entries_le (q a b : ℕ) (cs revAcc : List ℕ)
    (prev : ℕ) (hacc : ∀ v ∈ revAcc, v ≤ q) :
    let st := cs.foldl (polyMulLinearStep q a b) (revAcc, prev)
    st.1.length = revAcc.length + cs.length ∧ ∀ v ∈ st.1, v ≤ q := by
  induction cs generalizing revAcc prev with
  | nil => exact ⟨rfl, hacc⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, polyMulLinearStep, List.length_cons]
    have hacc' : ∀ v ∈ modPos q (b * c + a * prev) :: revAcc, v ≤ q := by
      rintro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact modPos_le q _
      · exact hacc v hv'
    obtain ⟨hlen, hlt⟩ := ih (modPos q (b * c + a * prev) :: revAcc) c hacc'
    rw [List.length_cons] at hlen
    exact ⟨by omega, hlt⟩

theorem polyMulLinearMod_length (q a b : ℕ) (cs : List ℕ) :
    (polyMulLinearMod q a b cs).length = cs.length + 1 := by
  have hlen : ∀ (xs revAcc : List ℕ) (prev : ℕ),
      (xs.foldl (polyMulLinearStep q a b) (revAcc, prev)).1.length =
        revAcc.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro revAcc _; rfl
    | cons c xs ih =>
      intro revAcc prev
      simp only [List.foldl_cons, polyMulLinearStep]
      have hsub := ih (modPos q (b * c + a * prev) :: revAcc) c
      rw [List.length_cons] at hsub ⊢
      omega
  dsimp only [polyMulLinearMod]
  rw [List.length_reverse, List.length_cons, hlen cs [] 0]
  simp

private theorem polyMulLinearMod_entries_le (q a b : ℕ) (cs : List ℕ) :
    ∀ v ∈ polyMulLinearMod q a b cs, v ≤ q := by
  intro v hv
  rw [polyMulLinearMod, List.mem_reverse, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact modPos_le q _
  · exact (polyMulLinearStep_entries_le q a b cs [] 0 (fun _ h => absurd h (by simp))).2 v hv

/-- Compute little-endian coefficients of `∏ r ∈ roots, (X + r)` modulo `q`. -/
@[expose] def polyProdRootsMod (q : ℕ) (roots : List ℕ) : List ℕ :=
  roots.foldl (fun acc r => polyMulLinearMod q 1 r acc) [modPos q 1]

private theorem evalNatList_polyProdRootsAux (q : ℕ) (hq : 0 < q) (x : ZMod q) :
    ∀ (roots acc : List ℕ),
      evalNatList (roots.foldl (fun a r => polyMulLinearMod q 1 r a) acc) x =
        evalNatList acc x * (roots.map fun (r : ℕ) => x + (r : ZMod q)).prod
  | [], acc => by simp
  | r :: roots, acc => by
    rw [List.foldl_cons, evalNatList_polyProdRootsAux q hq x roots _,
      evalNatList_polyMulLinearMod hq, Nat.cast_one, one_mul, List.map_cons, List.prod_cons]
    ring

theorem evalNatList_polyProdRootsMod {q : ℕ} (hq : 0 < q) (roots : List ℕ) (x : ZMod q) :
    evalNatList (polyProdRootsMod q roots) x =
      (roots.map fun (r : ℕ) => x + (r : ZMod q)).prod := by
  simpa [polyProdRootsMod, modPos_eq hq, ZMod.natCast_mod] using
    evalNatList_polyProdRootsAux q hq x roots [modPos q 1]

private theorem polyProdRootsMod_step_len_le (q : ℕ) (rs acc : List ℕ)
    (hacc : ∀ v ∈ acc, v ≤ q) :
    let out := rs.foldl (fun a r => polyMulLinearMod q 1 r a) acc
    out.length = acc.length + rs.length ∧ ∀ v ∈ out, v ≤ q := by
  induction rs generalizing acc with
  | nil => exact ⟨rfl, hacc⟩
  | cons r rs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hl, hlt⟩ := ih (polyMulLinearMod q 1 r acc) (polyMulLinearMod_entries_le q 1 r acc)
    rw [polyMulLinearMod_length] at hl
    exact ⟨by simp only [List.length_cons]; omega, hlt⟩

theorem polyProdRootsMod_length (q : ℕ) (roots : List ℕ) :
    (polyProdRootsMod q roots).length = roots.length + 1 := by
  simpa only [polyProdRootsMod, List.length_singleton, Nat.add_comm] using
    (polyProdRootsMod_step_len_le q roots [modPos q 1] (fun _ hv => by
      simp only [List.mem_singleton] at hv; exact hv ▸ modPos_le q 1)).1

/-- Single synthetic-division step by `(X + e)` modulo `q` over reversed coefficients. -/
@[expose] def polyDivLinearStep (q e : ℕ) (st : List ℕ × ℕ) (c : ℕ) : List ℕ × ℕ :=
  (st.2 :: st.1, modPos q (c + (q - modPos q e) * st.2))

/-- Divide little-endian polynomial `cs` by `(X + e)` modulo `q`, returning `(quotient, rem)`. -/
@[expose] def polyDivLinearMod (q e : ℕ) (cs : List ℕ) : List ℕ × ℕ :=
  cs.reverse.foldl (polyDivLinearStep q e) ([], 0)

private theorem evalNatList_polyDivLinearAux (q e : ℕ) (hq : 0 < q) (x : ZMod q) :
    ∀ (rs : List ℕ),
      let st := rs.foldl (polyDivLinearStep q e) ([], 0)
      evalNatList st.1 x * (x + (e : ZMod q)) + (st.2 : ZMod q) = evalNatList rs.reverse x := by
  intro rs
  refine List.reverseRecOn rs (by simp) fun rs c ih => ?_
  dsimp only at ih ⊢
  rw [List.foldl_concat]
  dsimp only [polyDivLinearStep]
  have hlt : e % q < q := Nat.mod_lt _ hq
  have hneg : ((modPos q (c + (q - modPos q e) *
      (rs.foldl (polyDivLinearStep q e) ([], 0)).2) : ℕ) : ZMod q) =
      (c : ZMod q) - (e : ZMod q) * ((rs.foldl (polyDivLinearStep q e) ([], 0)).2 : ZMod q) := by
    rw [modPos_eq hq, modPos_eq hq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_mod]
    ring
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, evalNatList_cons,
    evalNatList_cons, hneg, ← ih]
  ring

theorem evalNatList_polyDivLinearMod {q : ℕ} (hq : 0 < q) (e : ℕ) (cs : List ℕ) (x : ZMod q) :
    let res := polyDivLinearMod q e cs
    evalNatList cs x = evalNatList res.1 x * (x + (e : ZMod q)) + (res.2 : ZMod q) := by
  simpa only [polyDivLinearMod, List.reverse_reverse] using
    (evalNatList_polyDivLinearAux q e hq x cs.reverse).symm

theorem evalNatList_neg_eq_rem {q : ℕ} (hq : 0 < q) (e : ℕ) (cs : List ℕ) :
    evalNatList cs (-(e : ZMod q)) = ((polyDivLinearMod q e cs).2 : ZMod q) := by
  have h := evalNatList_polyDivLinearMod hq e cs (-(e : ZMod q))
  simpa only [neg_add_cancel, mul_zero, zero_add] using h

private theorem polyDivLinearStep_length_and_le (q e : ℕ) :
    ∀ (rs qAcc : List ℕ) (rem : ℕ), rem ≤ q → (∀ v ∈ qAcc, v ≤ q) →
      let st := rs.foldl (polyDivLinearStep q e) (qAcc, rem)
      st.1.length = qAcc.length + rs.length ∧ st.2 ≤ q ∧ ∀ v ∈ st.1, v ≤ q
  | [], _, _, hrem, hacc => ⟨rfl, hrem, hacc⟩
  | c :: rs, qAcc, rem, hrem, hacc => by
    have hacc' : ∀ v ∈ rem :: qAcc, v ≤ q := by
      rintro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hrem
      · exact hacc v hv'
    obtain ⟨hl, hr, hlt⟩ := polyDivLinearStep_length_and_le q e rs (rem :: qAcc)
      (modPos q (c + (q - modPos q e) * rem)) (modPos_le q _) hacc'
    rw [List.length_cons] at hl
    exact ⟨by simp only [List.foldl_cons, polyDivLinearStep, List.length_cons]; omega, hr, hlt⟩

theorem polyDivLinearMod_length (q e : ℕ) (cs : List ℕ) :
    (polyDivLinearMod q e cs).1.length = cs.length := by
  simpa only [polyDivLinearMod, List.length_nil, Nat.zero_add, List.length_reverse] using
    (polyDivLinearStep_length_and_le q e cs.reverse [] 0 (Nat.zero_le _)
      (fun _ h => by simp at h)).1

theorem polyDivLinearMod_snd_lt {q : ℕ} (hq : 0 < q) (e : ℕ) (cs : List ℕ) :
    (polyDivLinearMod q e cs).2 < q := by
  dsimp only [polyDivLinearMod]
  refine List.reverseRecOn cs.reverse hq fun rs c _ => ?_
  simpa only [List.foldl_concat, polyDivLinearStep] using modPos_lt hq _

/-! ### Group-exponent evaluation of polynomials from `G₀` powers -/

/-- Single step accumulating `c • pw` into a `G₀`-encoded accumulator when inputs are valid `G₀`
elements, maintaining a `G₀`-encoded invariant on every state. -/
@[expose] def evalPolyG₀Step (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (st : List Bool × List (List Bool)) (c : ℕ) : List Bool × List (List Bool) :=
  let pw := st.2.headD []
  let term := if P.isElem₀ (d, pw) then P.G₀.smul (d, c, pw) else P.G₀.encode d 0
  let nextAcc := if P.isElem₀ (d, st.1) then P.G₀.add (d, st.1, term) else P.G₀.encode d 0
  (nextAcc, st.2.tail)

/-- Evaluate `∑ i, coeffs[i] • powers[i]` in `P.G₀` starting from `P.G₀.encode d 0`. -/
@[expose] def evalPolyG₀ (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (coeffs : List ℕ) (powers : List (List Bool)) : List Bool :=
  (coeffs.foldl (evalPolyG₀Step P d) (P.G₀.encode d 0, powers)).1

private theorem evalPolyG₀Aux (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (x : ZMod (P.G₀.order d)) :
    ∀ (coeffs : List ℕ) (k : ℕ) (acc : ZMod (P.G₀.order d)) (powers : List (List Bool))
      (hlen : coeffs.length ≤ powers.length),
      (∀ (j : ℕ) (hj : j < coeffs.length),
        powers[j]'(Nat.lt_of_lt_of_le hj hlen) =
          P.G₀.encode d ((x ^ (k + j)) • P.G₀.generator d)) →
      (coeffs.foldl (evalPolyG₀Step P d) (P.G₀.encode d (acc • P.G₀.generator d), powers)).1 =
        P.G₀.encode d ((acc + x ^ k * evalNatList coeffs x) • P.G₀.generator d)
  | [], _, acc, _, _, _ => by simp
  | _ :: _, _, _, [], hlen, _ => by
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  | c :: cs, k, acc, pw :: ps, hlen, hpows => by
    have hpw : pw = P.G₀.encode d ((x ^ k) • P.G₀.generator d) := by
      simpa using hpows 0 (by simp)
    have hps : ∀ (j : ℕ) (hj : j < cs.length),
        ps[j]'(by simp only [List.length_cons] at hlen; omega) =
          P.G₀.encode d ((x ^ (k + 1 + j)) • P.G₀.generator d) := by
      intro j hj
      have hidx := hpows (j + 1) (by simp only [List.length_cons]; omega)
      rw [show k + (j + 1) = k + 1 + j by omega] at hidx
      exact hidx
    have hisA : P.isElem₀ (d, P.G₀.encode d (acc • P.G₀.generator d)) = true :=
      P.toDecodableG₀.isElem_encode d _
    have hisP : P.isElem₀ (d, P.G₀.encode d ((x ^ k) • P.G₀.generator d)) = true :=
      P.toDecodableG₀.isElem_encode d _
    have hstep1 :
        (evalPolyG₀Step P d (P.G₀.encode d (acc • P.G₀.generator d), pw :: ps) c).1 =
          P.G₀.encode d ((acc + (c : ZMod (P.G₀.order d)) * x ^ k) • P.G₀.generator d) := by
      simp only [evalPolyG₀Step, List.headD_cons, hpw, hisA, hisP, ↓reduceIte,
        P.G₀.smul_encode, smul_smul, P.G₀.add_encode, ← add_smul]
    have hstep : evalPolyG₀Step P d (P.G₀.encode d (acc • P.G₀.generator d), pw :: ps) c =
        (P.G₀.encode d ((acc + (c : ZMod (P.G₀.order d)) * x ^ k) • P.G₀.generator d), ps) :=
      Prod.ext hstep1 rfl
    simp only [List.foldl_cons, hstep]
    rw [evalPolyG₀Aux P d x cs (k + 1) _ ps
      (by simp only [List.length_cons] at hlen; omega) hps]
    congr 2
    rw [evalNatList_cons, pow_succ]
    ring

theorem evalPolyG₀_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (x : ZMod (P.G₀.order d)) (coeffs : List ℕ) (powers : List (List Bool))
    (hlen : coeffs.length ≤ powers.length)
    (hpows : ∀ (j : ℕ) (hj : j < coeffs.length),
      powers[j]'(by omega) = P.G₀.encode d ((x ^ j) • P.G₀.generator d)) :
    evalPolyG₀ P d coeffs powers =
      P.G₀.encode d (evalNatList coeffs x • P.G₀.generator d) := by
  simpa only [evalPolyG₀, zero_smul, zero_add, pow_zero, one_mul] using
    evalPolyG₀Aux P d x coeffs 0 0 powers hlen (by simpa only [Nat.zero_add] using hpows)

/-! ### Polynomial-time certificates for modular polynomial helpers -/

private theorem computableInPolyTime_polyMulLinearStep :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × (List ℕ × ℕ)) × ℕ =>
        polyMulLinearStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encNat (encProd encNat encNat))
        (encProd encNatList encNat)) encNat)
      (encProd encNatList encNat) := by
  have h1 := ComputableInPolyTime.fst (encProd (encProd encNat (encProd encNat encNat))
    (encProd encNatList encNat)) encNat
  have hpar := (ComputableInPolyTime.fst _ (encProd encNatList encNat)).comp h1
  have hst := (ComputableInPolyTime.snd _ (encProd encNatList encNat)).comp h1
  have hq := (ComputableInPolyTime.fst encNat (encProd encNat encNat)).comp hpar
  have hab := (ComputableInPolyTime.snd encNat (encProd encNat encNat)).comp hpar
  have ha := (ComputableInPolyTime.fst encNat encNat).comp hab
  have hb := (ComputableInPolyTime.snd encNat encNat).comp hab
  have hacc := (ComputableInPolyTime.fst encNatList encNat).comp hst
  have hprev := (ComputableInPolyTime.snd encNatList encNat).comp hst
  have hc := ComputableInPolyTime.snd (encProd (encProd encNat (encProd encNat encNat))
    (encProd encNatList encNat)) encNat
  have hterm := computableInPolyTime_modPos hq
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' hb hc)
      (ComputableInPolyTime.binary_mul' ha hprev))
  exact ((ComputableInPolyTime.cons encNat).comp (hterm.prod hacc)).prod hc

private theorem polyBounded_of_poly {α : Type} (enc : α ↪ List Bool) (P : ℕ → ℕ)
    (hP : PolynomiallyBounded P) :
    PolyBounded (fun x => (enc x).length) (fun x => P ((enc x).length)) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hP
  exact PolyBounded.of_forall_le c d fun _ => hcd _

private theorem polyMulLinearStep_snd_mem (q a b : ℕ) :
    ∀ (xs revAcc : List ℕ) (prev : ℕ),
      (xs.foldl (polyMulLinearStep q a b) (revAcc, prev)).2 = prev ∨
        (xs.foldl (polyMulLinearStep q a b) (revAcc, prev)).2 ∈ xs
  | [], _, _ => Or.inl rfl
  | c :: rest, revAcc, prev => by
    simp only [List.foldl_cons, polyMulLinearStep]
    rcases polyMulLinearStep_snd_mem q a b rest _ c with h0 | hm
    · rw [h0]; exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ hm)

private theorem computableInPolyTime_polyMulLinearFold {α : Type} {enc : α ↪ List Bool}
    {q a b : α → ℕ} {cs : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hcs : ComputableInPolyTime cs enc encNatList) :
    ComputableInPolyTime
      (fun x => (cs x).foldl (polyMulLinearStep (q x) (a x) (b x)) ([], 0))
      enc (encProd encNatList encNat) := by
  obtain ⟨cQ, dQ, hQ⟩ := hq.polyBounded_length.exists_le
  obtain ⟨cL, dL, hL⟩ := hcs.polyBounded_length.exists_le
  let P : ℕ → ℕ := fun m =>
    2 * ((cL * (m + 1) ^ dL) * (2 * (cQ * (m + 1) ^ dQ) + 1)) + 1 +
    2 * (cL * (m + 1) ^ dL) + 1
  have hB : PolyBounded (fun x => (enc x).length) (fun x => P (enc x).length) :=
    polyBounded_of_poly enc P (by dsimp [P]; fun_prop)
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encB := encProd encNatList encNat)
    (encL := encNatList) (step := fun p st c => polyMulLinearStep p.1 p.2.1 p.2.2 st c)
    (hq.prod (ha.prod hb)) hcs
    ((ComputableInPolyTime.const ([] : List ℕ)).prod (ComputableInPolyTime.const 0))
    computableInPolyTime_polyMulLinearStep hB fun x i hi => ?_
  have hst := polyMulLinearStep_entries_le (q x) (a x) (b x)
    ((cs x).take i) [] 0 (fun _ h => absurd h (by simp))
  have hl1 : ((cs x).take i).length ≤ (encNatList (cs x)).length :=
    (List.take_sublist i (cs x)).length_le.trans (length_le_length_encList encNat (cs x))
  have hl2 : (((cs x).take i).foldl (polyMulLinearStep (q x) (a x) (b x)) ([], 0)).1.length ≤
      (encNatList (cs x)).length := by
    rw [hst.1, List.length_nil, Nat.zero_add]
    exact hl1
  have haccLen : (encNatList (((cs x).take i).foldl
      (polyMulLinearStep (q x) (a x) (b x)) ([], 0)).1).length ≤
      (cL * ((enc x).length + 1) ^ dL) * (2 * (cQ * ((enc x).length + 1) ^ dQ) + 1) :=
    (length_encList_le encNat _ fun v hv =>
      (length_encNat_mono (hst.2 v hv)).trans (hQ x)).trans
      (Nat.mul_le_mul_right _ (hl2.trans (hL x)))
  have hprevLen : (encNat (((cs x).take i).foldl
      (polyMulLinearStep (q x) (a x) (b x)) ([], 0)).2).length ≤
      cL * ((enc x).length + 1) ^ dL := by
    rcases polyMulLinearStep_snd_mem (q x) (a x) (b x) ((cs x).take i) [] 0 with h0 | hm
    · rw [h0]; exact (by simp : (encNat 0).length ≤ cL * ((enc x).length + 1) ^ dL)
    · exact (SizedListEncoding.length_elem_le (cs x) _
        (List.mem_of_mem_take hm)).trans (hL x)
  change (encProd encNatList encNat (((cs x).take i).foldl
    (polyMulLinearStep (q x) (a x) (b x)) ([], 0))).length ≤ P (enc x).length
  rw [length_encProd]
  dsimp only [P]
  omega

theorem computableInPolyTime_polyMulLinearMod {α : Type} {enc : α ↪ List Bool}
    {q a b : α → ℕ} {cs : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hcs : ComputableInPolyTime cs enc encNatList) :
    ComputableInPolyTime (fun x => polyMulLinearMod (q x) (a x) (b x) (cs x)) enc encNatList := by
  have hfold := computableInPolyTime_polyMulLinearFold hq ha hb hcs
  have hlast := computableInPolyTime_modPos hq
    (ComputableInPolyTime.binary_mul' ha ((ComputableInPolyTime.snd encNatList encNat).comp hfold))
  have hrev := (ComputableInPolyTime.listReverse encNat).comp
    ((ComputableInPolyTime.cons encNat).comp
      (hlast.prod ((ComputableInPolyTime.fst encNatList encNat).comp hfold)))
  exact hrev.of_enc_eq fun _ => rfl

theorem computableInPolyTime_polyProdRootsMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {roots : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hroots : ComputableInPolyTime roots enc encNatList) :
    ComputableInPolyTime (fun x => polyProdRootsMod (q x) (roots x)) enc encNatList := by
  obtain ⟨cQ, dQ, hQ⟩ := hq.polyBounded_length.exists_le
  obtain ⟨cR, dR, hR⟩ := hroots.polyBounded_length.exists_le
  let P : ℕ → ℕ := fun m => (cR * (m + 1) ^ dR + 1) * (2 * (cQ * (m + 1) ^ dQ) + 1)
  have hB : PolyBounded (fun x => (enc x).length) (fun x => P (enc x).length) :=
    polyBounded_of_poly enc P (by dsimp [P]; fun_prop)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ => polyMulLinearMod p.1.1 1 p.2 p.1.2)
      (encProd (encProd encNat encNatList) encNat) encNatList :=
    computableInPolyTime_polyMulLinearMod
      ((ComputableInPolyTime.fst encNat encNatList).comp (ComputableInPolyTime.fst _ encNat))
      (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.snd (encProd encNat encNatList) encNat)
      ((ComputableInPolyTime.snd encNat encNatList).comp (ComputableInPolyTime.fst _ encNat))
  have hinit : ComputableInPolyTime (fun x => [modPos (q x) 1]) enc encNatList :=
    (ComputableInPolyTime.cons encNat).comp
      ((computableInPolyTime_modPos hq (ComputableInPolyTime.const 1)).prod
        (ComputableInPolyTime.const ([] : List ℕ)))
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encB := encNatList)
    (encL := encNatList) (step := fun q acc r => polyMulLinearMod q 1 r acc)
    hq hroots hinit hstep hB fun x i _ => ?_
  have hst := polyProdRootsMod_step_len_le (q x) ((roots x).take i) [modPos (q x) 1]
    (fun v hv => by rcases List.mem_singleton.mp hv with rfl; exact modPos_le (q x) 1)
  have hl1 : ((roots x).take i).length ≤ (encNatList (roots x)).length :=
    (List.take_sublist i (roots x)).length_le.trans (length_le_length_encList encNat (roots x))
  have hl2 : (((roots x).take i).foldl (fun a r => polyMulLinearMod (q x) 1 r a)
      [modPos (q x) 1]).length ≤ cR * ((enc x).length + 1) ^ dR + 1 := by
    rw [hst.1, List.length_singleton]
    have hl1' := hl1.trans (hR x)
    omega
  exact (length_encList_le encNat _ fun v hv =>
    (length_encNat_mono (hst.2 v hv)).trans (hQ x)).trans (Nat.mul_le_mul_right _ hl2)

private theorem computableInPolyTime_polyDivLinearStep :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ =>
        polyDivLinearStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encNat encNat) (encProd encNatList encNat)) encNat)
      (encProd encNatList encNat) := by
  have h1 := ComputableInPolyTime.fst (encProd (encProd encNat encNat) (encProd encNatList encNat))
    encNat
  have hpar := (ComputableInPolyTime.fst _ (encProd encNatList encNat)).comp h1
  have hst := (ComputableInPolyTime.snd _ (encProd encNatList encNat)).comp h1
  have hq := (ComputableInPolyTime.fst encNat encNat).comp hpar
  have he := (ComputableInPolyTime.snd encNat encNat).comp hpar
  have hacc := (ComputableInPolyTime.fst encNatList encNat).comp hst
  have hrem := (ComputableInPolyTime.snd encNatList encNat).comp hst
  have hc := ComputableInPolyTime.snd (encProd (encProd encNat encNat) (encProd encNatList encNat))
    encNat
  have hsub := ComputableInPolyTime.binary_sub' hq (computableInPolyTime_modPos hq he)
  have hrem' := computableInPolyTime_modPos hq
    (ComputableInPolyTime.binary_add' hc (ComputableInPolyTime.binary_mul' hsub hrem))
  exact ((ComputableInPolyTime.cons encNat).comp (hrem.prod hacc)).prod hrem'

theorem computableInPolyTime_polyDivLinearMod {α : Type} {enc : α ↪ List Bool}
    {q e : α → ℕ} {cs : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (he : ComputableInPolyTime e enc encNat)
    (hcs : ComputableInPolyTime cs enc encNatList) :
    ComputableInPolyTime (fun x => polyDivLinearMod (q x) (e x) (cs x))
      enc (encProd encNatList encNat) := by
  obtain ⟨cQ, dQ, hQ⟩ := hq.polyBounded_length.exists_le
  obtain ⟨cL, dL, hL⟩ := hcs.polyBounded_length.exists_le
  let P : ℕ → ℕ := fun m =>
    2 * ((cL * (m + 1) ^ dL) * (2 * (cQ * (m + 1) ^ dQ) + 1)) + 1 +
    2 * (cQ * (m + 1) ^ dQ) + 1
  have hB : PolyBounded (fun x => (enc x).length) (fun x => P (enc x).length) :=
    polyBounded_of_poly enc P (by dsimp [P]; fun_prop)
  have hrev := (ComputableInPolyTime.listReverse encNat).comp hcs
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encB := encProd encNatList encNat)
    (encL := encNatList) (step := fun p st c => polyDivLinearStep p.1 p.2 st c)
    (hq.prod he) hrev
    ((ComputableInPolyTime.const ([] : List ℕ)).prod (ComputableInPolyTime.const 0))
    computableInPolyTime_polyDivLinearStep hB fun x i _ => ?_
  have hst := polyDivLinearStep_length_and_le (q x) (e x)
    ((cs x).reverse.take i) [] 0 (Nat.zero_le _) (fun _ h => absurd h (by simp))
  have hl1 : ((cs x).reverse.take i).length ≤ (encNatList (cs x)).length := by
    refine (List.take_sublist i (cs x).reverse).length_le.trans ?_
    simpa only [List.length_reverse] using length_le_length_encList encNat (cs x)
  have hl2 : (((cs x).reverse.take i).foldl
      (polyDivLinearStep (q x) (e x)) ([], 0)).1.length ≤ (encNatList (cs x)).length := by
    rw [hst.1, List.length_nil, Nat.zero_add]
    exact hl1
  have haccLen : (encNatList (((cs x).reverse.take i).foldl
      (polyDivLinearStep (q x) (e x)) ([], 0)).1).length ≤
      (cL * ((enc x).length + 1) ^ dL) * (2 * (cQ * ((enc x).length + 1) ^ dQ) + 1) :=
    (length_encList_le encNat _ fun v hv =>
      (length_encNat_mono (hst.2.2 v hv)).trans (hQ x)).trans
      (Nat.mul_le_mul_right _ (hl2.trans (hL x)))
  have hremLen : (encNat (((cs x).reverse.take i).foldl
      (polyDivLinearStep (q x) (e x)) ([], 0)).2).length ≤ cQ * ((enc x).length + 1) ^ dQ :=
    (length_encNat_mono hst.2.1).trans (hQ x)
  change (encProd encNatList encNat (((cs x).reverse.take i).foldl
    (polyDivLinearStep (q x) (e x)) ([], 0))).length ≤ P (enc x).length
  rw [length_encProd]
  dsimp only [P]
  omega

private theorem computableInPolyTime_evalPolyG₀Step (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (P.G₀.Desc × (List Bool × List (List Bool))) × ℕ =>
        evalPolyG₀Step P p.1.1 p.1.2 p.2)
      (encProd (encProd P.G₀.encDesc (encProd encBits (encList encBits))) encNat)
      (encProd encBits (encList encBits)) := by
  have h1 := ComputableInPolyTime.fst (encProd P.G₀.encDesc (encProd encBits (encList encBits)))
    encNat
  have hd := (ComputableInPolyTime.fst P.G₀.encDesc (encProd encBits (encList encBits))).comp h1
  have hst := (ComputableInPolyTime.snd P.G₀.encDesc (encProd encBits (encList encBits))).comp h1
  have hacc := (ComputableInPolyTime.fst encBits (encList encBits)).comp hst
  have hps := (ComputableInPolyTime.snd encBits (encList encBits)).comp hst
  have hc := ComputableInPolyTime.snd (encProd P.G₀.encDesc (encProd encBits (encList encBits)))
    encNat
  have hpw := ComputableInPolyTime.listHeadDWithInput hps
    (ComputableInPolyTime.const ([] : List Bool))
  have hzero := P.G₀.computableInPolyTime_encode_zero hd
  have hsmul := (P.G₀.computableInPolyTime_smul.comp (hd.prod (hc.prod hpw))).of_enc_eq
    fun _ => rfl
  have hterm := ((P.computableInPolyTime_isElem₀_app hd hpw).ite hsmul hzero).of_enc_eq
    fun _ => rfl
  have hadd := (P.G₀.computableInPolyTime_add.comp (hd.prod (hacc.prod hterm))).of_enc_eq
    fun _ => rfl
  have hnext := ((P.computableInPolyTime_isElem₀_app hd hacc).ite hadd hzero).of_enc_eq
    fun _ => rfl
  exact hnext.prod ((ComputableInPolyTime.listTail encBits).comp hps)

private theorem evalPolyG₀Step_state_inv (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ∀ (cs : List ℕ) (acc : List Bool) (ps : List (List Bool)),
      (∃ u : P.G₀.Carrier d, acc = P.G₀.encode d u) →
      let st := cs.foldl (evalPolyG₀Step P d) (acc, ps)
      (∃ u : P.G₀.Carrier d, st.1 = P.G₀.encode d u) ∧ st.2 = ps.drop cs.length
  | [], _, _, hacc => ⟨hacc, rfl⟩
  | c :: cs, acc, ps, hacc => by
    obtain ⟨u, rfl⟩ := hacc
    have hisA : P.isElem₀ (d, P.G₀.encode d u) = true := P.toDecodableG₀.isElem_encode d u
    have hnext : ∃ w : P.G₀.Carrier d, (evalPolyG₀Step P d (P.G₀.encode d u, ps) c).1 =
        P.G₀.encode d w := by
      dsimp only [evalPolyG₀Step]
      simp only [hisA, ↓reduceIte]
      by_cases hp : P.isElem₀ (d, ps.headD []) = true
      · obtain ⟨(v : P.G₀.Carrier d), hv, _⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hp
        have hdec : ps.headD [] = P.G₀.encode d v := P.encode_eq_of_decode₀_eq_some hv
        have hisV : P.isElem₀ (d, P.G₀.encode d v) = true := P.toDecodableG₀.isElem_encode d v
        simp only [hdec, hisV, ↓reduceIte, P.G₀.smul_encode, P.G₀.add_encode]
        exact ⟨_, rfl⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, P.G₀.add_encode]
        exact ⟨_, rfl⟩
    obtain ⟨hw, hdrop⟩ := evalPolyG₀Step_state_inv P d cs _ ps.tail hnext
    refine ⟨hw, ?_⟩
    change (cs.foldl (evalPolyG₀Step P d)
        ((evalPolyG₀Step P d (P.G₀.encode d u, ps) c).1, ps.tail)).2 = ps.drop (cs.length + 1)
    rw [hdrop, ← List.drop_one, List.drop_drop, Nat.add_comm]

/-- For arbitrary inputs `coeffs` and `powers`, `evalPolyG₀` always returns a canonical
`P.G₀.encode d u` word. -/
theorem evalPolyG₀_exists_encode (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (coeffs : List ℕ) (powers : List (List Bool)) :
    ∃ u : P.G₀.Carrier d, evalPolyG₀ P d coeffs powers = P.G₀.encode d u :=
  (evalPolyG₀Step_state_inv P d coeffs (P.G₀.encode d 0) powers ⟨0, rfl⟩).1

theorem computableInPolyTime_evalPolyG₀ (P : DecodablePairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {coeffs : α → List ℕ}
    {powers : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hcoeffs : ComputableInPolyTime coeffs enc encNatList)
    (hpowers : ComputableInPolyTime powers enc (encList encBits)) :
    ComputableInPolyTime (fun x => evalPolyG₀ P (d x) (coeffs x) (powers x)) enc encBits := by
  obtain ⟨c₀, d₀, hbound₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨cD, dD, hD⟩ := hd.polyBounded_length.exists_le
  obtain ⟨cP, dP, hP⟩ := hpowers.polyBounded_length.exists_le
  let P0 : ℕ → ℕ := fun m =>
    2 * (c₀ * ((cD * (m + 1) ^ dD) + 1) ^ d₀) + 1 + 2 * (cP * (m + 1) ^ dP) + 1
  have hB : PolyBounded (fun x => (enc x).length) (fun x => P0 (enc x).length) :=
    polyBounded_of_poly enc P0 (by dsimp [P0]; fun_prop)
  have hinit : ComputableInPolyTime (fun x => (P.G₀.encode (d x) 0, powers x)) enc
      (encProd encBits (encList encBits)) :=
    (P.G₀.computableInPolyTime_encode_zero hd).prod hpowers
  have hfold := ComputableInPolyTime.foldlWith (encA := encNat)
    (encB := encProd encBits (encList encBits)) (encL := encNatList) hd hcoeffs hinit
    (computableInPolyTime_evalPolyG₀Step P) hB fun x i _ => by
      have hinv := evalPolyG₀Step_state_inv P (d x) ((coeffs x).take i)
        (P.G₀.encode (d x) 0) (powers x) ⟨0, rfl⟩
      obtain ⟨u, hu⟩ := hinv.1
      have hlen1 : ((coeffs x).take i |>.foldl (evalPolyG₀Step P (d x))
          (P.G₀.encode (d x) 0, powers x)).1.length ≤
          c₀ * ((cD * ((enc x).length + 1) ^ dD) + 1) ^ d₀ := by
        rw [hu]
        exact (hbound₀ (d x) u).trans
          (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (Nat.add_le_add_right (hD x) 1) d₀))
      have hlen2 : (encList encBits ((coeffs x).take i |>.foldl (evalPolyG₀Step P (d x))
          (P.G₀.encode (d x) 0, powers x)).2).length ≤ cP * ((enc x).length + 1) ^ dP := by
        rw [hinv.2]
        exact (SizedListEncoding.length_drop_le (encA := encBits)
          (encL := encList encBits) (powers x) _).trans (hP x)
      rw [length_encProd]
      dsimp [P0]
      omega
  exact (ComputableInPolyTime.fst encBits (encList encBits)).comp hfold

end Cslib.Crypto.BBSPlusSig
