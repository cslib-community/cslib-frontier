/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The `q`-DBDHI Assumption and Shifted Linear Polynomial Evaluation

This file defines the `q`-Decisional Bilinear Diffie-Hellman Inversion (`q`-DBDHI) hardness
assumption for an asymmetric `PairingGroupFamily`, together with polynomial-time algorithms for
building shifted linear-factor products `(X + j - x₀)` modulo `q` and evaluating polynomials in the
exponent from powers `g₀, α • g₀, ..., α^q • g₀`.

## Main definitions

- `Cslib.Crypto.PairingGroupFamily.QDBDHIInput`
- `Cslib.Crypto.PairingGroupFamily.powersEnc`
- `Cslib.Crypto.PairingGroupFamily.encQDBDHIInput`
- `Cslib.Crypto.PairingGroupFamily.QDBDHIDistinguisher`
- `Cslib.Crypto.PairingGroupFamily.QDBDHIDistinguisher.IsPPT`
- `Cslib.Crypto.PairingGroupFamily.qDbdhiRealGame`
- `Cslib.Crypto.PairingGroupFamily.qDbdhiRandomGame`
- `Cslib.Crypto.PairingGroupFamily.QDBDHI`
- `Cslib.Crypto.DodisYampolskiyVRF.polyMulLinear`
- `Cslib.Crypto.DodisYampolskiyVRF.shiftedRoots`
- `Cslib.Crypto.DodisYampolskiyVRF.shiftedLinearPoly`
- `Cslib.Crypto.DodisYampolskiyVRF.evalPowers₀`

## Main results

- `Cslib.Crypto.PairingGroupFamily.encQDBDHIInput_powers₀_bits`
- `Cslib.Crypto.DodisYampolskiyVRF.length_polyMulLinear`
- `Cslib.Crypto.DodisYampolskiyVRF.mem_polyMulLinear_lt`
- `Cslib.Crypto.DodisYampolskiyVRF.evalCoeffList_polyMulLinear`
- `Cslib.Crypto.DodisYampolskiyVRF.length_shiftedLinearPoly_le`
- `Cslib.Crypto.DodisYampolskiyVRF.mem_shiftedLinearPoly_lt`
- `Cslib.Crypto.DodisYampolskiyVRF.evalCoeffList_shiftedLinearPoly_none`
- `Cslib.Crypto.DodisYampolskiyVRF.evalCoeffList_shiftedLinearPoly_some`
- `Cslib.Crypto.DodisYampolskiyVRF.evalCoeffList_headD_add_tail`
- `Cslib.Crypto.DodisYampolskiyVRF.computableInPolyTime_shiftedLinearPoly`
- `Cslib.Crypto.DodisYampolskiyVRF.evalPowers₀_ofFn`
- `Cslib.Crypto.DodisYampolskiyVRF.computableInPolyTime_evalPowers₀`
-/

public section

open Turing.MultiTapeTM Cslib.Probability

namespace Cslib.Crypto.PairingGroupFamily

/-- Input provided to a `q`-DBDHI distinguisher over an asymmetric pairing group family `P`. -/
structure QDBDHIInput (P : PairingGroupFamily) where
  /-- The security parameter. -/
  secParam : ℕ
  /-- The public group description. -/
  groupParameters : P.G₀.Desc
  /-- The list `[g₀, α • g₀, ..., α^(degree n) • g₀]` in `G₀`. -/
  powers₀ : List (P.G₀.Carrier groupParameters)
  /-- The element `α • g₁` in `G₁`. -/
  leftOne : P.G₁.Carrier groupParameters
  /-- The challenge element in `GT` (`α⁻¹ • gT` in the real game, uniform in the random game). -/
  targetChallenge : P.GT.Carrier groupParameters

/-- Binary bit-string embedding of `P.G₀` elements used inside `encQDBDHIInput`. -/
abbrev powersEnc (P : PairingGroupFamily) (d : P.G₀.Desc) :
    P.G₀.Carrier d ↪ List Bool :=
  ⟨P.G₀.encode d, P.G₀.encode_injective d⟩

/-- Structured polynomial-time encoding of `QDBDHIInput P`. -/
enc_structure encQDBDHIInput (P : PairingGroupFamily) : QDBDHIInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  powers₀ : (encList (powersEnc P groupParameters)) using
    ((encList (powersEnc P groupParameters)).injective),
  leftOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  targetChallenge : (P.GT.encode groupParameters) using (P.GT.encode_injective groupParameters)

/-- Projecting `powers₀` from `QDBDHIInput` as a list of encoded group words is computable in
polynomial time. -/
theorem encQDBDHIInput_powers₀_bits (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x => x.powers₀.map (P.G₀.encode x.groupParameters))
      P.encQDBDHIInput (encList encBits) := by
  refine (encQDBDHIInput_powers₀_polyTime P ComputableInPolyTime.id').of_enc_eq fun x => ?_
  simp [encList, powersEnc, List.flatMap_map, Function.comp_def]

/-- Type of distinguishers for the `q`-DBDHI assumption over `P`. -/
abbrev QDBDHIDistinguisher (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → List (P.G₀.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d →
    ProbComp Bool

/-- A `q`-DBDHI distinguisher is PPT if it runs in probabilistic polynomial time on
`encQDBDHIInput`. -/
@[expose] def QDBDHIDistinguisher.IsPPT {P : PairingGroupFamily}
    (D : P.QDBDHIDistinguisher) : Prop :=
  Cslib.Probability.IsPPTOn P.encQDBDHIInput encBool
    (fun x : QDBDHIInput P =>
      D x.secParam x.groupParameters x.powers₀ x.leftOne x.targetChallenge)

/-- The real `q`-DBDHI experiment, where the challenge element in `GT` is `α⁻¹ • gT`. -/
@[expose] noncomputable def qDbdhiRealGame (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (D : P.QDBDHIDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
  ProbComp.eval (D n d powers₀ (α • P.G₁.generator d) (α⁻¹ • P.GT.generator d))

/-- The random `q`-DBDHI experiment, where the challenge element in `GT` is `β • gT` for an
independent uniform scalar `β`. -/
@[expose] noncomputable def qDbdhiRandomGame (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (D : P.QDBDHIDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let powers₀ := List.ofFn fun i : Fin (degree n + 1) => (α ^ i.val) • P.G₀.generator d
  ProbComp.eval (D n d powers₀ (α • P.G₁.generator d) (β • P.GT.generator d))

/-- The `q`-Decisional Bilinear Diffie-Hellman Inversion (`q`-DBDHI) assumption over an asymmetric
pairing group family `P`, parameterized by a degree bound `degree : ℕ → ℕ` and parameter
generator `setup`. This asymmetric formulation is novel to this library: it adapts the `q`-DBDHI
assumption of Dodis and Yampolskiy (PKC 2005) from symmetric pairings to an asymmetric
`PairingGroupFamily` by providing powers `g₀, α • g₀, ..., α^(degree n) • g₀` in `G₀` together
with `α • g₁` in `G₁`, and asking the distinguisher to tell `α⁻¹ • gT` apart from a uniformly
random element `β • gT` in `GT`. -/
@[expose] def QDBDHI (P : PairingGroupFamily) (degree : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  Game.Indistinguishable (P.qDbdhiRealGame degree setup) (P.qDbdhiRandomGame degree setup)
    QDBDHIDistinguisher.IsPPT

end Cslib.Crypto.PairingGroupFamily

namespace Cslib.Crypto.DodisYampolskiyVRF

open Cslib.Crypto.PairingGroupFamily

/-- Multiplies a polynomial given by its coefficient list `p` (constant term first) by the linear
polynomial `X + c`, reducing every coefficient modulo `q`. -/
@[expose] def polyMulLinear (q c : ℕ) (p : List ℕ) : List ℕ :=
  ((0 :: p).zip ((p.map fun a => c * a % q) ++ [0])).map fun ab => (ab.1 + ab.2) % q

/-- Multiplying a coefficient list `p` by a linear factor increases its length by `1`. -/
theorem length_polyMulLinear (q c : ℕ) (p : List ℕ) :
    (polyMulLinear q c p).length = p.length + 1 := by
  simp [polyMulLinear]

/-- Every coefficient produced by `polyMulLinear q c p` is strictly less than `q` when `0 < q`. -/
theorem mem_polyMulLinear_lt {q c : ℕ} (hq : 0 < q) {p : List ℕ} {a : ℕ}
    (ha : a ∈ polyMulLinear q c p) : a < q := by
  simp only [polyMulLinear, List.mem_map] at ha
  obtain ⟨ab, _, rfl⟩ := ha
  exact Nat.mod_lt _ hq

private lemma evalCoeffList_zip_add_mod {q : ℕ} [NeZero q] (α : ZMod q) :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      Polynomial.evalCoeffList α
        (((l₁.zip l₂).map fun ab => (ab.1 + ab.2) % q).map Nat.cast) =
      Polynomial.evalCoeffList α (l₁.map Nat.cast) +
        Polynomial.evalCoeffList α (l₂.map Nat.cast)
  | [], [], _ => by simp [Polynomial.evalCoeffList_nil]
  | a :: l₁, b :: l₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zip_cons_cons, List.map_cons, Polynomial.evalCoeffList_cons,
      ZMod.natCast_mod, Nat.cast_add]
    rw [evalCoeffList_zip_add_mod α hlen]
    ring

private lemma evalCoeffList_map_mul_append_zero {q : ℕ} [NeZero q] (c : ℕ) (α : ZMod q) :
    ∀ (p : List ℕ),
      Polynomial.evalCoeffList α (((p.map fun a => c * a % q) ++ [0]).map Nat.cast) =
        (c : ZMod q) * Polynomial.evalCoeffList α (p.map Nat.cast)
  | [] => by simp [Polynomial.evalCoeffList_cons, Polynomial.evalCoeffList_nil]
  | a :: p => by
    simp only [List.map_cons, List.cons_append, Polynomial.evalCoeffList_cons,
      ZMod.natCast_mod, Nat.cast_mul]
    rw [evalCoeffList_map_mul_append_zero c α p]
    ring

/-- Evaluating `polyMulLinear q c p` at `α : ZMod q` multiplies the evaluation of `p` by
`α + c`. -/
theorem evalCoeffList_polyMulLinear {q : ℕ} [NeZero q] (c : ℕ) (p : List ℕ) (α : ZMod q) :
    Polynomial.evalCoeffList α ((polyMulLinear q c p).map Nat.cast) =
      (α + (c : ZMod q)) * Polynomial.evalCoeffList α (p.map Nat.cast) := by
  unfold polyMulLinear
  rw [evalCoeffList_zip_add_mod α (by simp), evalCoeffList_map_mul_append_zero]
  simp only [List.map_cons, Nat.cast_zero, Polynomial.evalCoeffList_cons, zero_add]
  ring

/-- Candidate root offsets `(j - xGuess) mod q` for `j < bound`,
skipping `xGuess` and `skipSecond`. -/
@[expose] def shiftedRoots (q bound xGuess : ℕ) (skipSecond : Option ℕ) : List ℕ :=
  ((List.range bound).filter fun j =>
    decide (j ≠ xGuess) && match skipSecond with
      | none => true
      | some x => decide (j ≠ x)).map fun j => (j + q - xGuess % q) % q

/-- Builds the coefficient list modulo `q` of
`∏_{j < bound, j ≠ xGuess, j ∉ skipSecond} (X + j - xGuess)`. -/
@[expose] def shiftedLinearPoly (q bound xGuess : ℕ) (skipSecond : Option ℕ) : List ℕ :=
  (shiftedRoots q bound xGuess skipSecond).foldl
    (fun acc c => polyMulLinear q c acc) [1 % q]

private lemma length_foldl_polyMulLinear (q : ℕ) :
    ∀ (cs init : List ℕ),
      (cs.foldl (fun acc c => polyMulLinear q c acc) init).length = init.length + cs.length
  | [], init => by simp
  | c :: cs, init => by
    simp only [List.foldl_cons, List.length_cons]
    rw [length_foldl_polyMulLinear q cs (polyMulLinear q c init), length_polyMulLinear]
    ring

private lemma length_shiftedRoots_le (q bound xGuess : ℕ) (skipSecond : Option ℕ) :
    (shiftedRoots q bound xGuess skipSecond).length ≤ bound := by
  unfold shiftedRoots
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- The coefficient list produced by `shiftedLinearPoly` has length at most `bound + 1`. -/
theorem length_shiftedLinearPoly_le (q bound xGuess : ℕ) (skipSecond : Option ℕ) :
    (shiftedLinearPoly q bound xGuess skipSecond).length ≤ bound + 1 := by
  unfold shiftedLinearPoly
  rw [length_foldl_polyMulLinear]
  simp only [List.length_singleton]
  have h := length_shiftedRoots_le q bound xGuess skipSecond
  omega

private lemma mem_foldl_polyMulLinear_lt {q : ℕ} (hq : 0 < q) (cs : List ℕ) :
    ∀ (init : List ℕ), (∀ a ∈ init, a < q) →
      ∀ a ∈ cs.foldl (fun acc c => polyMulLinear q c acc) init, a < q := by
  induction cs with
  | nil => exact fun _ hinit _ ha => hinit _ ha
  | cons c cs ih =>
    exact fun init _ _ ha =>
      ih (polyMulLinear q c init) (fun _ hb => mem_polyMulLinear_lt hq hb) _ ha

/-- Every coefficient produced by `shiftedLinearPoly` is strictly less than `q` when `0 < q`. -/
theorem mem_shiftedLinearPoly_lt {q : ℕ} (hq : 0 < q) (bound xGuess : ℕ)
    (skipSecond : Option ℕ) :
    ∀ a ∈ shiftedLinearPoly q bound xGuess skipSecond, a < q := by
  unfold shiftedLinearPoly
  refine mem_foldl_polyMulLinear_lt hq _ [1 % q] ?_
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  exact Nat.mod_lt 1 hq

private lemma evalCoeffList_foldl_polyMulLinear {q : ℕ} [NeZero q] (α : ZMod q) :
    ∀ (cs init : List ℕ),
      Polynomial.evalCoeffList α
        ((cs.foldl (fun acc c => polyMulLinear q c acc) init).map Nat.cast) =
      (cs.map fun c : ℕ => α + (c : ZMod q)).prod *
        Polynomial.evalCoeffList α (init.map Nat.cast)
  | [], init => by simp
  | c :: cs, init => by
    simp only [List.foldl_cons]
    rw [evalCoeffList_foldl_polyMulLinear α cs (polyMulLinear q c init),
      evalCoeffList_polyMulLinear, List.map_cons, List.prod_cons]
    ring

private lemma natCast_shift_mod {q : ℕ} [NeZero q] (j xGuess : ℕ) :
    (((j + q - xGuess % q) % q : ℕ) : ZMod q) = (j : ZMod q) - (xGuess : ZMod q) := by
  have hle : xGuess % q ≤ j + q :=
    le_trans (Nat.mod_lt xGuess (NeZero.pos q)).le (Nat.le_add_left q j)
  have hsub : j + q - xGuess % q + xGuess % q = j + q := Nat.sub_add_cancel hle
  have hcast := congrArg (Nat.cast : ℕ → ZMod q) hsub
  simp only [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero] at hcast
  rw [ZMod.natCast_mod]
  exact eq_sub_of_add_eq hcast

private lemma map_val_finRange (bound : ℕ) :
    (List.finRange bound).map Fin.val = List.range bound := by
  ext i; simp

private lemma list_prod_range_filter {q : ℕ} (bound : ℕ) (p : ℕ → Bool) (g : ℕ → ZMod q) :
    (((List.range bound).filter p).map g).prod =
      ∏ j ∈ Finset.univ.filter (fun j : Fin bound => p j.val), g j.val := by
  rw [← map_val_finRange bound, List.filter_map, List.map_map]
  have hnodup : ((List.finRange bound).filter (p ∘ Fin.val)).Nodup :=
    (List.nodup_finRange bound).filter _
  rw [← List.prod_toFinset _ hnodup]
  congr 1
  ext j
  simp

private lemma evalCoeffList_shiftedLinearPoly_aux {q : ℕ} [NeZero q] (bound xGuess : ℕ)
    (skipSecond : Option ℕ) (α : ZMod q) :
    Polynomial.evalCoeffList α
      ((shiftedLinearPoly q bound xGuess skipSecond).map Nat.cast) =
    ∏ j ∈ Finset.univ.filter (fun j : Fin bound =>
      (decide (j.val ≠ xGuess) && match skipSecond with
        | none => true
        | some x => decide (j.val ≠ x)) = true),
      (α + ((j.val : ZMod q) - (xGuess : ZMod q))) := by
  unfold shiftedLinearPoly shiftedRoots
  rw [evalCoeffList_foldl_polyMulLinear]
  have hinit : Polynomial.evalCoeffList α (([1 % q] : List ℕ).map Nat.cast) = 1 := by
    simp [Polynomial.evalCoeffList_cons, Polynomial.evalCoeffList_nil, ZMod.natCast_mod]
  rw [hinit, mul_one, List.map_map]
  have hfn : ((fun c : ℕ => α + (c : ZMod q)) ∘
      fun j : ℕ => (j + q - xGuess % q) % q) =
      fun j : ℕ => α + ((j : ZMod q) - (xGuess : ZMod q)) := by
    ext j
    dsimp only [Function.comp_apply]
    rw [natCast_shift_mod]
  rw [hfn, list_prod_range_filter]

/-- Evaluating `shiftedLinearPoly q bound xGuess none` at `α : ZMod q` yields the product of
`α + j - xGuess` over all `j < bound` with `j ≠ xGuess`. -/
theorem evalCoeffList_shiftedLinearPoly_none {q : ℕ} [NeZero q] (bound xGuess : ℕ)
    (α : ZMod q) :
    Polynomial.evalCoeffList α ((shiftedLinearPoly q bound xGuess none).map Nat.cast) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin bound => j.val ≠ xGuess),
        (α + ((j.val : ZMod q) - (xGuess : ZMod q))) := by
  rw [evalCoeffList_shiftedLinearPoly_aux]
  congr 1
  ext j
  simp

/-- Multiplying the evaluation of `shiftedLinearPoly q bound xGuess (some x)` by `α + x - xGuess`
recovers the evaluation of `shiftedLinearPoly q bound xGuess none`. -/
theorem evalCoeffList_shiftedLinearPoly_some {q : ℕ} [NeZero q] {bound xGuess x : ℕ}
    (hx : x < bound) (hne : x ≠ xGuess) (α : ZMod q) :
    (α + ((x : ZMod q) - (xGuess : ZMod q))) *
      Polynomial.evalCoeffList α ((shiftedLinearPoly q bound xGuess (some x)).map Nat.cast) =
    Polynomial.evalCoeffList α ((shiftedLinearPoly q bound xGuess none).map Nat.cast) := by
  rw [evalCoeffList_shiftedLinearPoly_aux, evalCoeffList_shiftedLinearPoly_none]
  let S := Finset.univ.filter (fun j : Fin bound => j.val ≠ xGuess ∧ j.val ≠ x)
  have hS : Finset.univ.filter (fun j : Fin bound =>
      (decide (j.val ≠ xGuess) && decide (j.val ≠ x)) = true) = S := by
    ext j
    simp [S]
  rw [hS]
  have hins : Finset.univ.filter (fun j : Fin bound => j.val ≠ xGuess) =
      insert ⟨x, hx⟩ S := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    rcases eq_or_ne j.val x with hj | hj <;> simp [hj, hne]
  have hnotmem : ⟨x, hx⟩ ∉ S := by
    simp [S]
  rw [hins, Finset.prod_insert hnotmem]

/-- Splits `Polynomial.evalCoeffList α (l.map Nat.cast)` into its constant term `l.headD 0` plus
`α` times the evaluation of `l.tail`. -/
theorem evalCoeffList_headD_add_tail {q : ℕ} (l : List ℕ) (α : ZMod q) :
    Polynomial.evalCoeffList α (l.map Nat.cast) =
      (l.headD 0 : ZMod q) + α * Polynomial.evalCoeffList α (l.tail.map Nat.cast) := by
  cases l with
  | nil => simp [Polynomial.evalCoeffList_nil]
  | cons a l => simp [Polynomial.evalCoeffList_cons]

private lemma foldl_zip_range_aux {q : ℕ} :
    ∀ (cs : List ℕ) (k : ℕ) (acc : List ℕ),
      acc.length = k + 1 →
      cs.foldl (fun a c => polyMulLinear q c a) acc =
        (cs.zip (List.range' k cs.length)).foldl
          (fun a ci => polyMulLinear q ci.1 (a.take (ci.2 + 1))) acc
  | [], _, acc, _ => by simp
  | c :: cs, k, acc, hlen => by
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldl_cons]
    have htake : acc.take (k + 1) = acc := List.take_of_length_le hlen.le
    rw [htake]
    exact foldl_zip_range_aux cs (k + 1) (polyMulLinear q c acc)
      (by rw [length_polyMulLinear, hlen])

private lemma range'_zero_eq_range (n : ℕ) : List.range' 0 n = List.range n :=
  List.range_eq_range'.symm

private lemma computableInPolyTime_polyMulLinear :
    ComputableInPolyTime (fun ⟨⟨q, c⟩, p⟩ => polyMulLinear q c p)
      (encProd (encProd encNat encNat) (encList encNat)) (encList encNat) := by
  unfold polyMulLinear
  have hleft : ComputableInPolyTime
      (fun ⟨⟨_, _⟩, p⟩ => (0 :: p : List ℕ))
      (encProd (encProd encNat encNat) (encList encNat)) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.snd _ _))
  have hmul : ComputableInPolyTime
      (fun ⟨⟨q, c⟩, p⟩ => p.map fun a => c * a % q)
      (encProd (encProd encNat encNat) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.mapWith
      (f := fun p : (ℕ × ℕ) × ℕ => p.1.2 * p.2 % p.1.1)
      (.binary_mod' (by polytime) (by polytime))
      (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _)
  have hright : ComputableInPolyTime
      (fun ⟨⟨q, c⟩, p⟩ => (p.map fun a => c * a % q) ++ [0])
      (encProd (encProd encNat encNat) (encList encNat)) (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp
      (hmul.prod (ComputableInPolyTime.const [0]))
  have hzip := (ComputableInPolyTime.zip encNat encNat).comp (hleft.prod hright)
  exact ComputableInPolyTime.mapWith
    (f := fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => (x.2.1 + x.2.2) % x.1.1.1)
    (.binary_mod' (by polytime) (by polytime))
    ComputableInPolyTime.id'
    hzip

private lemma computableInPolyTime_shiftedRoots {γ : Type} {encIn : γ ↪ List Bool}
    {q bound xGuess : γ → ℕ} {skipSecond : γ → Option ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hxGuess : ComputableInPolyTime xGuess encIn encUnary)
    (hskip : ComputableInPolyTime skipSecond encIn (encSilentOption encUnary)) :
    ComputableInPolyTime
      (fun a => shiftedRoots (q a) (bound a) (xGuess a) (skipSecond a))
      encIn (encList encNat) := by
  have hp : ComputableInPolyTime
      (fun p : γ × ℕ => decide (p.2 ≠ xGuess p.1) && match skipSecond p.1 with
        | none => true
        | some x => decide (p.2 ≠ x))
      (encProd encIn encUnary) encBool := by
    have heq : (fun p : γ × ℕ =>
        decide (p.2 ≠ xGuess p.1) && match skipSecond p.1 with
          | none => true
          | some x => decide (p.2 ≠ x)) =
        fun p : γ × ℕ =>
          !(decide (p.2 = xGuess p.1)) &&
            (!(skipSecond p.1).isSome || !(decide (p.2 = (skipSecond p.1).getD 0))) := by
      ext ⟨a, j⟩
      cases skipSecond a <;> simp
    rw [heq]
    polytime
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun a j => decide (j ≠ xGuess a) && match skipSecond a with
      | none => true
      | some x => decide (j ≠ x))
    (ComputableInPolyTime.range.comp hbound) hp
  have hq_fst := hq.comp (ComputableInPolyTime.fst encIn encUnary)
  have hx_fst := ComputableInPolyTime.unary_to_binary.comp
    (hxGuess.comp (ComputableInPolyTime.fst encIn encUnary))
  have hj_snd := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.snd encIn encUnary)
  have hmapBody : ComputableInPolyTime
      (fun p : γ × ℕ => (p.2 + q p.1 - xGuess p.1 % q p.1) % q p.1)
      (encProd encIn encUnary) encNat :=
    .binary_mod' (.binary_sub' (.binary_add' hj_snd hq_fst) (.binary_mod' hx_fst hq_fst)) hq_fst
  exact ComputableInPolyTime.mapWith hmapBody ComputableInPolyTime.id' hfilt

private lemma encList_nat_length_le {q : ℕ} :
    ∀ l : List ℕ, (∀ x ∈ l, x < q) →
      (encList encNat l).length ≤ l.length * (2 * (encNat q).length + 1)
  | [], _ => by simp
  | x :: xs, hx => by
    have hxlen : (encNat x).length ≤ (encNat q).length :=
      length_encNat_mono (le_of_lt (hx x (List.mem_cons_self ..)))
    have htail := encList_nat_length_le xs fun y hy => hx y (List.mem_cons_of_mem _ hy)
    rw [encList_cons, List.length_append, length_delimit]
    simp only [List.length_cons]
    have hmul : (xs.length + 1) * (2 * (encNat q).length + 1) =
        xs.length * (2 * (encNat q).length + 1) + (2 * (encNat q).length + 1) := by ring
    omega

private lemma shiftedLinearPoly_inv_bound {γ : Type} {encIn : γ ↪ List Bool}
    {q bound : γ → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hbound : ComputableInPolyTime bound encIn encUnary) :
    ∃ size : γ → ℕ, PolyBounded (fun a => (encIn a).length) size ∧
      ∀ a (acc : List ℕ),
        (acc.length ≤ bound a + 1 ∧ ∀ x ∈ acc, x < q a) →
        (encList encNat acc).length ≤ size a := by
  obtain ⟨c₁, k₁, hq_bound⟩ := hq.polyBounded_length.exists_le
  obtain ⟨c₂, k₂, hb_bound⟩ := hbound.polyBounded_length.exists_le
  refine ⟨fun a => 2 * (c₂ + 2) * (c₁ + 1) * ((encIn a).length + 1) ^ (k₂ + k₁),
    PolyBounded.of_forall_le (2 * (c₂ + 2) * (c₁ + 1)) (k₂ + k₁) fun _ => le_rfl,
    fun a acc ⟨hlen, hmem⟩ => ?_⟩
  have hlist := encList_nat_length_le acc hmem
  have hb_len : acc.length ≤ (c₂ + 2) * ((encIn a).length + 1) ^ k₂ := by
    have hunary : (encUnary (bound a)).length = bound a := by
      rw [encUnary_apply, List.length_replicate]
    have hb := hb_bound a
    rw [hunary] at hb
    have h1 : 1 ≤ ((encIn a).length + 1) ^ k₂ :=
      Nat.one_le_pow k₂ _ (Nat.succ_pos _)
    have hring : (c₂ + 2) * ((encIn a).length + 1) ^ k₂ =
        c₂ * ((encIn a).length + 1) ^ k₂ + 2 * ((encIn a).length + 1) ^ k₂ := by ring
    omega
  have hq_len : (encNat (q a)).length + 1 ≤ (c₁ + 1) * ((encIn a).length + 1) ^ k₁ := by
    have h1 : 1 ≤ ((encIn a).length + 1) ^ k₁ :=
      Nat.one_le_pow k₁ _ (Nat.succ_pos _)
    have hqb := hq_bound a
    have hring : (c₁ + 1) * ((encIn a).length + 1) ^ k₁ =
        c₁ * ((encIn a).length + 1) ^ k₁ + ((encIn a).length + 1) ^ k₁ := by ring
    omega
  calc (encList encNat acc).length
      ≤ acc.length * (2 * (encNat (q a)).length + 1) := hlist
    _ ≤ acc.length * (2 * ((encNat (q a)).length + 1)) := by
          refine Nat.mul_le_mul_left _ ?_
          omega
    _ = 2 * acc.length * ((encNat (q a)).length + 1) := by ring
    _ ≤ 2 * ((c₂ + 2) * ((encIn a).length + 1) ^ k₂) *
          ((c₁ + 1) * ((encIn a).length + 1) ^ k₁) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb_len) hq_len
    _ = 2 * (c₂ + 2) * (c₁ + 1) * ((encIn a).length + 1) ^ (k₂ + k₁) := by
          rw [pow_add]
          ring

/-- Computing the shifted linear-factor product polynomial `shiftedLinearPoly` runs in
polynomial time. -/
theorem computableInPolyTime_shiftedLinearPoly {γ : Type} {encIn : γ ↪ List Bool}
    {q bound xGuess : γ → ℕ} {skipSecond : γ → Option ℕ}
    (hq_pos : ∀ a, 0 < q a)
    (hq : ComputableInPolyTime q encIn encNat)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hxGuess : ComputableInPolyTime xGuess encIn encUnary)
    (hskip : ComputableInPolyTime skipSecond encIn (encSilentOption encUnary)) :
    ComputableInPolyTime
      (fun a => shiftedLinearPoly (q a) (bound a) (xGuess a) (skipSecond a))
      encIn (encList encNat) := by
  have hroots := computableInPolyTime_shiftedRoots hq hbound hxGuess hskip
  have hzip := (ComputableInPolyTime.zip encNat encUnary).comp
    (hroots.prod (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list' hroots)))
  have hinit : ComputableInPolyTime (fun a => ([1 % q a] : List ℕ)) encIn (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hq).prod
        (ComputableInPolyTime.const []))
  have hstep : ComputableInPolyTime
      (fun p : (γ × List ℕ) × (ℕ × ℕ) => polyMulLinear (q p.1.1) p.2.1 (p.1.2.take (p.2.2 + 1)))
      (encProd (encProd encIn (encList encNat)) (encProd encNat encUnary)) (encList encNat) := by
    have hfst := ComputableInPolyTime.fst (encProd encIn (encList encNat)) (encProd encNat encUnary)
    have hsnd := ComputableInPolyTime.snd (encProd encIn (encList encNat)) (encProd encNat encUnary)
    have hq_arg := hq.comp ((ComputableInPolyTime.fst encIn (encList encNat)).comp hfst)
    have hc_arg := (ComputableInPolyTime.fst encNat encUnary).comp hsnd
    have hacc_arg := (ComputableInPolyTime.snd encIn (encList encNat)).comp hfst
    have hidx_arg := ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.snd encNat encUnary).comp hsnd)
      (ComputableInPolyTime.const 1)
    have htake_arg := ComputableInPolyTime.listTakeWithInput hacc_arg hidx_arg
    exact computableInPolyTime_polyMulLinear.comp ((hq_arg.prod hc_arg).prod htake_arg)
  obtain ⟨size, hsize, hbound_inv⟩ := shiftedLinearPoly_inv_bound hq hbound
  have hfold := ComputableInPolyTime.foldlWith_inv
    (step := fun a acc cidx => polyMulLinear (q a) cidx.1 (acc.take (cidx.2 + 1)))
    (ComputableInPolyTime.id' (encIn := encIn)) hzip hinit hstep
    (fun a acc => acc.length ≤ bound a + 1 ∧ ∀ x ∈ acc, x < q a)
    (fun a => ⟨by simp, fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact Nat.mod_lt 1 (hq_pos a)⟩)
    (fun a acc cidx hmem_zip ⟨_, hmem⟩ => by
      rcases cidx with ⟨c, idx⟩
      have hidx_mem : idx ∈
          List.range (shiftedRoots (q a) (bound a) (xGuess a) (skipSecond a)).length :=
        (List.of_mem_zip hmem_zip).2
      have hidx_lt : idx < bound a :=
        lt_of_lt_of_le (List.mem_range.mp hidx_mem) (length_shiftedRoots_le _ _ _ _)
      refine ⟨?_, fun x hx => mem_polyMulLinear_lt (hq_pos a) hx⟩
      rw [length_polyMulLinear]
      dsimp only
      have htake_le : (acc.take (idx + 1)).length ≤ idx + 1 :=
        List.length_take_le _ _
      omega)
    hsize
    hbound_inv
  refine hfold.of_enc_eq fun a => congrArg (encList encNat) ?_
  unfold shiftedLinearPoly
  rw [foldl_zip_range_aux _ 0 _ (by simp), range'_zero_eq_range]
  rfl

/-- Evaluates a polynomial given by `coeffs` in the exponent of `P.G₀`, given the encoded powers
`powersWords` of `P.G₀.generator d`. -/
@[expose] def evalPowers₀ (P : PairingGroupFamily) (d : P.G₀.Desc) (coeffs : List ℕ)
    (powersWords : List (List Bool)) : List Bool :=
  (coeffs.zip powersWords).foldl
    (fun acc cw => P.G₀.add (d, acc, P.G₀.smul (d, cw.1, cw.2)))
    (P.G₀.encode d 0)

private lemma evalPowers₀_foldl_aux (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (m : ℕ) :
    ∀ (coeffs : List ℕ) (k : ℕ) (accVal : P.G₀.Carrier d),
      k + coeffs.length ≤ m →
      (coeffs.zip ((List.ofFn fun i : Fin (m - k) =>
        (α ^ (k + i.val)) • P.G₀.generator d).map (P.G₀.encode d))).foldl
        (fun acc cw => P.G₀.add (d, acc, P.G₀.smul (d, cw.1, cw.2)))
        (P.G₀.encode d accVal) =
      P.G₀.encode d (accVal +
        ((α ^ k) * Polynomial.evalCoeffList α (coeffs.map Nat.cast)) • P.G₀.generator d)
  | [], k, accVal, _ => by simp [Polynomial.evalCoeffList_nil]
  | c :: cs, k, accVal, hlen => by
    have hsub : m - k = (m - (k + 1)) + 1 := by
      simp only [List.length_cons] at hlen
      omega
    have hofFn : (List.ofFn fun i : Fin (m - k) =>
        (α ^ (k + i.val)) • P.G₀.generator d) =
        ((α ^ k) • P.G₀.generator d) ::
          List.ofFn fun j : Fin (m - (k + 1)) =>
            (α ^ ((k + 1) + j.val)) • P.G₀.generator d := by
      rw [show m - k = (m - (k + 1)) + 1 from hsub, List.ofFn_succ]
      simp [Nat.add_left_comm, Nat.add_comm]
    rw [hofFn, List.map_cons, List.zip_cons_cons, List.foldl_cons]
    have hstep : P.G₀.add (d, P.G₀.encode d accVal,
        P.G₀.smul (d, c, P.G₀.encode d ((α ^ k) • P.G₀.generator d))) =
        P.G₀.encode d (accVal + ((c : ZMod (P.G₀.order d)) * α ^ k) • P.G₀.generator d) := by
      rw [P.G₀.smul_encode, P.G₀.add_encode, smul_smul]
    rw [hstep, evalPowers₀_foldl_aux P d α m cs (k + 1) _ (by simp at hlen; omega)]
    congr 1
    simp only [List.map_cons, Polynomial.evalCoeffList_cons]
    rw [add_assoc, ← add_smul, show (c : ZMod (P.G₀.order d)) * α ^ k +
        α ^ (k + 1) * Polynomial.evalCoeffList α (cs.map Nat.cast) =
      α ^ k * ((c : ZMod (P.G₀.order d)) +
        α * Polynomial.evalCoeffList α (cs.map Nat.cast)) by rw [pow_succ]; ring]

/-- Evaluating `evalPowers₀` on the encoded powers `[g₀, α • g₀, ..., α^(m - 1) • g₀]` yields the
encoding of `(evalCoeffList α coeffs) • g₀`. -/
theorem evalPowers₀_ofFn (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (m : ℕ) (coeffs : List ℕ) (hlen : coeffs.length ≤ m) :
    evalPowers₀ P d coeffs
      ((List.ofFn fun i : Fin m => (α ^ i.val) • P.G₀.generator d).map (P.G₀.encode d)) =
    P.G₀.encode d ((Polynomial.evalCoeffList α (coeffs.map Nat.cast)) • P.G₀.generator d) := by
  unfold evalPowers₀
  have h0 : (List.ofFn fun i : Fin m => (α ^ i.val) • P.G₀.generator d) =
      List.ofFn fun i : Fin (m - 0) => (α ^ (0 + i.val)) • P.G₀.generator d := by
    simp
  rw [h0, evalPowers₀_foldl_aux P d α m coeffs 0 0 (by simpa using hlen)]
  simp

/-- Computing `evalPowers₀` runs in polynomial time whenever the input `powersWords` consists of
valid group element encodings. -/
theorem computableInPolyTime_evalPowers₀ {γ : Type} {encIn : γ ↪ List Bool}
    (P : PairingGroupFamily) {d : γ → P.G₀.Desc} {coeffs : γ → List ℕ}
    {powersWords : γ → List (List Bool)}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hcoeffs : ComputableInPolyTime coeffs encIn (encList encNat))
    (hpowers : ComputableInPolyTime powersWords encIn (encList encBits))
    (hvalid : ∀ a, ∀ pw ∈ powersWords a, ∃ u : P.G₀.Carrier (d a), pw = P.G₀.encode (d a) u) :
    ComputableInPolyTime (fun a => evalPowers₀ P (d a) (coeffs a) (powersWords a))
      encIn encBits := by
  have hstep : ComputableInPolyTime
      (fun ⟨⟨a, acc⟩, ⟨c, pw⟩⟩ => P.G₀.add (d a, acc, P.G₀.smul (d a, c, pw)))
      (encProd (encProd encIn encBits) (encProd encNat encBits)) encBits := by
    have hsmul : ComputableInPolyTime
        (fun ⟨⟨a, _⟩, ⟨c, pw⟩⟩ => P.G₀.smul (d a, c, pw))
        (encProd (encProd encIn encBits) (encProd encNat encBits)) encBits :=
      P.G₀.computableInPolyTime_smul.comp (by polytime)
    exact P.G₀.computableInPolyTime_add.comp (by polytime)
  have hinit : ComputableInPolyTime (fun a => P.G₀.encode (d a) 0) encIn encBits :=
    (P.G₀.computableInPolyTime_smul_comp hd (.const 0)
      (P.G₀.computableInPolyTime_encode_generator hd)).of_enc_eq fun a => by
        simp only [encBits_apply]
        rw [P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  obtain ⟨c₀, k₀, hgrp_bound⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, k₁, hd_bound⟩ := hd.polyBounded_length.exists_le
  have hzip := (ComputableInPolyTime.zip encNat encBits).comp (hcoeffs.prod hpowers)
  exact ComputableInPolyTime.foldlWith_inv
    (ComputableInPolyTime.id' (encIn := encIn)) hzip hinit hstep
    (fun a acc => ∃ u : P.G₀.Carrier (d a), acc = P.G₀.encode (d a) u)
    (fun a => ⟨0, rfl⟩)
    (fun a acc cw hmem ⟨u, hacc⟩ => by
      rcases cw with ⟨c, pw⟩
      obtain ⟨v, hpw⟩ := hvalid a pw (List.of_mem_zip hmem).2
      refine ⟨u + (c : ZMod (P.G₀.order (d a))) • v, ?_⟩
      rw [hacc, hpw, P.G₀.smul_encode, P.G₀.add_encode])
    (PolyBounded.of_forall_le (c₀ * (c₁ + 1) ^ k₀) (k₁ * k₀) fun _ => le_rfl)
    fun a acc ⟨u, hacc⟩ => by
      rw [hacc]
      have hgb := hgrp_bound (d a) u
      have hdb := hd_bound a
      have hpow : (P.G₀.encDesc (d a)).length + 1 ≤ (c₁ + 1) * ((encIn a).length + 1) ^ k₁ := by
        have h1 : 1 ≤ ((encIn a).length + 1) ^ k₁ := Nat.one_le_pow k₁ _ (Nat.succ_pos _)
        have hring : (c₁ + 1) * ((encIn a).length + 1) ^ k₁ =
            c₁ * ((encIn a).length + 1) ^ k₁ + ((encIn a).length + 1) ^ k₁ := by ring
        omega
      calc (P.G₀.encode (d a) u).length
          ≤ c₀ * ((P.G₀.encDesc (d a)).length + 1) ^ k₀ := hgb
        _ ≤ c₀ * ((c₁ + 1) * ((encIn a).length + 1) ^ k₁) ^ k₀ :=
            Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hpow k₀)
        _ = (c₀ * (c₁ + 1) ^ k₀) * ((encIn a).length + 1) ^ (k₁ * k₀) := by
            rw [mul_pow, ← pow_mul]
            ring

end Cslib.Crypto.DodisYampolskiyVRF
