/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.OracleFormula
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Cslib.Computability.Encoding.Basic
import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Size

/-!
# Local oracle circuits over parities, and sparse promise problems

Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam read some magnification theorems as oracle
formulas of the class Formula-XOR: De Morgan formulas whose leaves are parities of arbitrarily many
input bits, with size the number of leaves
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 5.1.2; Section 2.1, p. 12]. An
`XorOracleFormula` is such a formula with oracle gates, and `LocalXorFormulaClass` is their
Definition 11 for it [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 2.5, p. 13].

Some of the circuits of the source have the AND-O-XOR shape: a conjunction of oracle gates, each
reading parity gates [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 5.1.1,
Proposition 39 (A1O), p. 70:26]. `XorOracleFormula.IsAndOfQueries` is this shape, constants allowed
as arguments, and `LocalAndXorClass` the local classes of such formulas.

A promise problem with few yes-instances at each length is in a local class of this shape
(`localAndXorClass_of_ncard_le`): a conjunction of oracle gates, each reading a few parities of
the input, where the oracle answers whether some yes-instance has the same parities. The supports
of the parities are chosen nonuniformly by counting; Definition 11 allows any oracle language, and
no bound on the complexity of this one is claimed.

For the GapAND frontier the source places the oracle gates under a GapAND gate, which answers `1`
when all its inputs are `1` and `0` when at most a tenth of them are. The proof of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 25] feeds its oracle gates with parities:
`LocalGapAndXorClass` is a GapAND over such gates, and a sparse promise problem is in it too
(`localGapAndXorClass_of_ncard_le`): the same oracle gates, with enough parities each that for every
word outside the yes-instances at most a tenth of the gates answer `1`. The source states the
outcome with each parity gate replaced by a De Morgan formula
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 47 (D1O)]; `LocalGapAndFormulaClass` is
that shape, and contains the first (`LocalGapAndXorClass.localGapAndFormulaClass`).

## Main definitions

* `Cslib.Circuits.Boolean.XorOracleFormula`: oracle formulas over parity leaves, with
  `XorOracleFormula.eval` and `XorOracleFormula.numLeaves`.
* `Cslib.Circuits.Boolean.xorFormulaModel`: these formulas as an `OracleModel`.
* `Cslib.Circuits.Boolean.LocalXorFormulaClass`: the local classes `[q, ℓ, a]–Formula-XOR[S]`.
* `Cslib.Circuits.Boolean.XorOracleFormula.IsAndOfQueries`, `Cslib.Circuits.Boolean.andXorModel`,
  `Cslib.Circuits.Boolean.LocalAndXorClass`: the AND-O-XOR shape and its local classes.
* `Cslib.Circuits.Boolean.LocalGapAndXorClass`,
  `Cslib.Circuits.Boolean.LocalGapAndFormulaClass`: local classes of a GapAND over oracle gates on
  parity gates, and on De Morgan formulas.

## Main results

* `Cslib.Circuits.Boolean.localAndXorClass_of_ncard_le`: if at most `2 ^ k N` words of length
  `N` are yes-instances, the promise problem is computed by AND-O-XOR formulas with `N / 2 + 1`
  oracle gates of fan-in at most `k N + 6 size N + 5`.
* `Cslib.Circuits.Boolean.localXorFormulaClass_of_ncard_le`: the same in the Formula-XOR classes,
  `[N, k N + 6 size N + 5, 1]–Formula-XOR[N (k N + 6 size N + 5) + 1]`.
* `Cslib.Circuits.Boolean.eventually_andXor_bounds`: if `k N = N ^ o(1)`, these bounds on the
  fan-in and the number of leaves are `N ^ o(1)` and `N ^ (1 + o(1))`.
* `Cslib.Circuits.Boolean.localGapAndXorClass_of_ncard_le`: a GapAND of `N + 1` oracle gates of
  fan-in at most `k N + 6 size N + 23`, each reading parity gates and constants.
* `Cslib.Circuits.Boolean.LocalGapAndXorClass.localGapAndFormulaClass`: such a circuit reads De
  Morgan formulas with at most `4 ^ ⌈log₂ N⌉` leaves in place of the parity gates.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset Cslib.Encoding

/-- A De Morgan formula with oracle gates above a layer of parity gates: the leaf `.input j` of
`formula` is the parity of the input bits in `support j`. A parity gate used by several leaves is
counted once for each. -/
structure XorOracleFormula (n : ℕ) where
  /-- The number of parity gates. -/
  parities : ℕ
  /-- The input bits read by each parity gate. -/
  support : Fin parities → Finset (Fin n)
  /-- The oracle formula over the parity gates. -/
  formula : OracleFormula parities

namespace XorOracleFormula

variable {n : ℕ}

/-- The output under the oracle `O`: the formula applied to the parities of the input. -/
@[expose] noncomputable def eval (E : XorOracleFormula n) (O : Language Bool) (x : BitString n) :
    Bool :=
  E.formula.eval (oracleInterpretation O) fun j => parityOn (E.support j) x

/-- The number of leaves: occurrences of parity gates, and nullary gates such as constants
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 2.1, p. 12]. -/
@[expose] def numLeaves (E : XorOracleFormula n) : ℕ :=
  E.formula.leafSize + E.formula.cost fun op => if OracleOp.arity op = 0 then 1 else 0

end XorOracleFormula

/-- Oracle formulas over parity leaves as a model of oracle devices: size is the number of leaves,
constants included, and the quantity, locality and adaptivity are those of the oracle formula above
the parity gates. -/
@[expose] noncomputable def xorFormulaModel : OracleModel where
  Device := XorOracleFormula
  eval E O x := E.eval O x
  size E := E.numLeaves
  queryCount E := OracleFormula.queryCount E.formula
  QueryArityAtMost E ℓ := OracleFormula.maxQueryArity E.formula ≤ ℓ
  adaptivity E := OracleFormula.adaptivity E.formula
  queryArityAtMost_mono h hℓ := h.trans hℓ

/-- **Local Formula-XOR classes** [ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 2.5,
Definition 11, p. 13], for promise problems: one oracle language serves every length `m`, and some
oracle formula over parities of the `m` input bits, with at most `S m` leaves, at most `q m` oracle
gates of fan-in at most `ℓ m`, and at most `a m` oracle gates on any path from a leaf to the root,
accepts the yes-instances and rejects the no-instances of length `m`. This is
`OracleModel.LocalClass` for `xorFormulaModel`. Paths from constants count towards the adaptivity,
so it is at least the source's, which counts paths from inputs. -/
abbrev LocalXorFormulaClass (q ℓ a S : ℕ → ℕ) (Yes No : Language Bool) : Prop :=
  xorFormulaModel.LocalClass q ℓ a S Yes No

/-- The **AND-O-XOR** shape
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 39 (A1O), p. 70:26]: a conjunction of
oracle gates, each argument of which is a parity gate (`Sum.inr`) or a constant (`Sum.inl`). -/
@[expose] def XorOracleFormula.IsAndOfQueries {n : ℕ} (E : XorOracleFormula n) : Prop :=
  ∃ gates : List (List (Bool ⊕ Fin E.parities)),
    E.formula = OracleFormula.all (gates.map fun args => OracleFormula.query
      (args.map (Sum.elim (fun b => .gate (.const b) Fin.elim0) Formula.input)))

/-- AND-O-XOR formulas as a model of oracle devices, with the measures of `xorFormulaModel`. -/
@[expose] noncomputable def andXorModel : OracleModel where
  Device n := {E : XorOracleFormula n // E.IsAndOfQueries}
  eval E O x := E.val.eval O x
  size E := E.val.numLeaves
  queryCount E := OracleFormula.queryCount E.val.formula
  QueryArityAtMost E ℓ := OracleFormula.maxQueryArity E.val.formula ≤ ℓ
  adaptivity E := OracleFormula.adaptivity E.val.formula
  queryArityAtMost_mono h hℓ := h.trans hℓ

/-- **Local AND-O-XOR classes**: `OracleModel.LocalClass` for `andXorModel`. -/
abbrev LocalAndXorClass (q ℓ a S : ℕ → ℕ) (Yes No : Language Bool) : Prop :=
  andXorModel.LocalClass q ℓ a S Yes No

/-- An AND-O-XOR formula is a Formula-XOR oracle formula. -/
theorem LocalAndXorClass.localXorFormulaClass {q ℓ a S : ℕ → ℕ} {Yes No : Language Bool}
    (h : LocalAndXorClass q ℓ a S Yes No) : LocalXorFormulaClass q ℓ a S Yes No :=
  h.imp fun _ hO m => (hO m).imp' Subtype.val fun _ h => h

/-- **Local GapAND-O-XOR classes**, for promise problems: one oracle language serves every length
`N`, and the circuit at length `N` is a GapAND gate of fan-in `q N` over oracle gates of fan-in at
most `ℓ N`, each argument of which is a parity gate (`Sum.inr`) or a constant (`Sum.inl`). Every
oracle gate answers `true` on a yes-instance, and at most a tenth of them do on a no-instance,
which is the promise under which GapAND is defined. The fan-in `q N` is positive: with no inputs the
two halves of the promise would hold together. The oracle gates in the proof of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 25] read parities in this way; where its
sampling step puts a conjunction of a few of them under one input of the GapAND gate, a single
oracle gate of larger fan-in can answer the conjunction. -/
@[expose] def LocalGapAndXorClass (q ℓ : ℕ → ℕ) (Yes No : Language Bool) : Prop :=
  ∃ O : Language Bool, ∀ N, 0 < q N ∧ ∃ E : Fin (q N) → XorOracleFormula N,
    (∀ r, ∃ args : List (Bool ⊕ Fin (E r).parities), args.length ≤ ℓ N ∧
        (E r).formula = OracleFormula.query
          (args.map (Sum.elim (fun b => .gate (.const b) Fin.elim0) Formula.input))) ∧
      (∀ x : BitString N, List.ofFn x ∈ Yes → ∀ r, (E r).eval O x = true) ∧
      ∀ x : BitString N, List.ofFn x ∈ No → 10 * #{r | (E r).eval O x = true} ≤ q N

/-- **Local GapAND-O-Formula classes**, the shape of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 47 (D1O)], for promise problems: as
`LocalGapAndXorClass`, with each argument of an oracle gate a De Morgan formula of the `N` input
bits with at most `S N` leaves in place of a parity gate or a constant. -/
@[expose] def LocalGapAndFormulaClass (q ℓ S : ℕ → ℕ) (Yes No : Language Bool) : Prop :=
  ∃ O : Language Bool, ∀ N, 0 < q N ∧ ∃ args : Fin (q N) → List (Formula signature N),
    (∀ r, (args r).length ≤ ℓ N) ∧ (∀ r, ∀ F ∈ args r, F.leafSize ≤ S N) ∧
      (∀ x : BitString N, List.ofFn x ∈ Yes →
        ∀ r, (OracleFormula.query (args r)).eval (oracleInterpretation O) x = true) ∧
      ∀ x : BitString N, List.ofFn x ∈ No →
        10 * #{r | (OracleFormula.query (args r)).eval (oracleInterpretation O) x = true} ≤ q N

/-! ### Random parities separate a word from a small set -/

/-- Two distinct words have the same parity on exactly half of the sets of positions: the sets are
the strings orthogonal to the sum of the words (`Cslib.BitString.card_dotProduct_eq_false`). -/
private theorem two_mul_card_parityOn_eq {N : ℕ} {x y : BitString N} (hxy : x ≠ y) :
    2 * #{S : Finset (Fin N) | parityOn S x = parityOn S y} = 2 ^ N := by
  have key (v : Fin N → Bool) : v ⬝ᵥ (x - y) = false ↔
      parityOn {i | v i = true} x = parityOn {i | v i = true} y := by
    rw [dotProduct_sub, ← BitString.dotProduct_eq_parityOn, ← BitString.dotProduct_eq_parityOn,
      dotProduct_comm x, dotProduct_comm y]
    exact sub_eq_zero
  have hS (S : Finset (Fin N)) : ({i | decide (i ∈ S) = true} : Finset (Fin N)) = S := by
    ext
    simp
  have h : #{S : Finset (Fin N) | parityOn S x = parityOn S y} =
      #{v : Fin N → Bool | v ⬝ᵥ (x - y) = false} := by
    refine card_bij' (fun S _ i => decide (i ∈ S)) (fun v _ => ({i | v i = true} : Finset (Fin N)))
      (fun S h => ?_) (fun v h => ?_) (fun S _ => hS S) (fun v _ => by ext; simp)
    · simpa only [mem_filter, mem_univ, true_and, key, hS] using h
    · simpa only [mem_filter, mem_univ, true_and, key] using h
  obtain ⟨j, -⟩ := Function.ne_iff.1 hxy
  rw [h, BitString.card_dotProduct_eq_false (sub_ne_zero.2 hxy), ← pow_succ']
  exact congrArg (2 ^ ·) (Nat.sub_add_cancel j.pos)

/-- The blocks of `t` supports on which `x` has the same parities as some word of `Y`. -/
private abbrev confused {N : ℕ} (Y : Finset (BitString N)) (t : ℕ) (x : BitString N) :
    Finset (Fin t → Finset (Fin N)) :=
  Y.biUnion fun y => Fintype.piFinset fun _ => {S | parityOn S x = parityOn S y}

/-- A word outside a set of at most `2 ^ k` words has the same `k + j` parities as some word of
the set for at most a `2 ^ -j` share of the choices of supports. -/
private theorem two_pow_mul_card_confused_le {N k j : ℕ} (Y : Finset (BitString N))
    (hY : #Y ≤ 2 ^ k) {x : BitString N} (hx : x ∉ Y) :
    2 ^ j * #(confused Y (k + j) x) ≤ 2 ^ (N * (k + j)) := by
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ k) ?_ (Nat.two_pow_pos k)
  have hy : ∀ y ∈ Y, 2 ^ (k + j) * #(Fintype.piFinset fun _ : Fin (k + j) =>
      {S : Finset (Fin N) | parityOn S x = parityOn S y}) = 2 ^ (N * (k + j)) := fun y hy => by
    rw [Fintype.card_piFinset_const, ← mul_pow,
      two_mul_card_parityOn_eq (ne_of_mem_of_not_mem hy hx).symm, ← pow_mul]
  rw [← mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum, sum_congr rfl hy, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hY

/-- **Random parities.** For a set `Y` of at most `2 ^ k` words of length `N < 2 R`, there are `R`
blocks of `k + 2` sets of positions such that every word outside `Y` is told apart from all of `Y`
by the parities of one block. -/
private theorem exists_separating_parities {N k R : ℕ} (Y : Finset (BitString N))
    (hY : #Y ≤ 2 ^ k) (hR : N < 2 * R) :
    ∃ A : Fin R → Fin (k + 2) → Finset (Fin N),
      ∀ x ∉ Y, ∃ r, ∀ y ∈ Y, ∃ i, parityOn (A r i) x ≠ parityOn (A r i) y := by
  by_contra! h
  let B (x : BitString N) : Finset (Fin (k + 2) → Finset (Fin N)) := confused Y (k + 2) x
  have hcover : (univ : Finset (Fin R → Fin (k + 2) → Finset (Fin N))) ⊆
      ({x | x ∉ Y} : Finset (BitString N)).biUnion fun x => Fintype.piFinset fun _ => B x := by
    intro A _
    obtain ⟨x, hx, hA⟩ := h A
    refine mem_biUnion.2 ⟨x, by simpa using hx, Fintype.mem_piFinset.2 fun r => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hA r
    exact mem_biUnion.2 ⟨y, hy, by simpa [Fintype.mem_piFinset] using hxy⟩
  have hbad : 4 ^ R * #(univ : Finset (Fin R → Fin (k + 2) → Finset (Fin N))) ≤
      2 ^ N * (2 ^ (N * (k + 2))) ^ R := by
    refine (Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)).trans ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ ((2 ^ (N * (k + 2))) ^ R) fun x hx => ?_).trans ?_
    · rw [Fintype.card_piFinset_const, ← mul_pow]
      exact Nat.pow_le_pow_left (two_pow_mul_card_confused_le (j := 2) Y hY (by simpa using hx)) R
    · exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (by simp))
  rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul 2 N] at hbad
  have := Nat.le_of_mul_le_mul_right hbad (Nat.pow_pos (Nat.two_pow_pos _))
  rw [show 4 = 2 ^ 2 by rfl, ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at this
  omega

/-- **Random parities, for most blocks.** For a set `Y` of at most `2 ^ k` words of length
`N < R`, there are `R` blocks of `k + 20` sets of positions such that every word outside `Y` is
told apart from all of `Y` by the parities of all blocks but at most a tenth. -/
private theorem exists_mostly_separating_parities {N k R : ℕ} (Y : Finset (BitString N))
    (hY : #Y ≤ 2 ^ k) (hR : N < R) :
    ∃ A : Fin R → Fin (k + 20) → Finset (Fin N),
      ∀ x ∉ Y, 10 * #{r | A r ∈ confused Y (k + 20) x} ≤ R := by
  by_contra! h
  let G : Finset (Fin (k + 20) → Finset (Fin N)) := univ
  have hG : #G = 2 ^ (N * (k + 20)) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul]
  let bad (x : BitString N) : Finset (Fin R → Fin (k + 20) → Finset (Fin N)) :=
    {A ∈ Fintype.piFinset fun _ => G | R / 10 + 1 ≤ #{r | A r ∈ confused Y (k + 20) x}}
  have hbad (x : BitString N) (hx : x ∉ Y) :
      2 ^ (20 * (R / 10 + 1)) * #(bad x) ≤ 2 ^ R * #G ^ R := by
    have hcount : #(bad x) ≤ 2 ^ R * #(confused Y (k + 20) x) ^ (R / 10 + 1) *
        #G ^ (R - (R / 10 + 1)) := by
      simpa only [Fintype.card_fin] using
        Fintype.card_filter_le_card_apply_mem_le (ι := Fin R) (R / 10 + 1) G
          (confused Y (k + 20) x)
    have hD : 2 ^ 20 * #(confused Y (k + 20) x) ≤ #G :=
      (two_pow_mul_card_confused_le Y hY hx).trans_eq hG.symm
    calc 2 ^ (20 * (R / 10 + 1)) * #(bad x)
        ≤ 2 ^ (20 * (R / 10 + 1)) * _ := Nat.mul_le_mul_left _ hcount
      _ = 2 ^ R * (2 ^ 20 * #(confused Y (k + 20) x)) ^ (R / 10 + 1) *
            #G ^ (R - (R / 10 + 1)) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ 2 ^ R * #G ^ (R / 10 + 1) * #G ^ (R - (R / 10 + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _))
      _ = 2 ^ R * #G ^ R := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have hcover : (Fintype.piFinset fun _ : Fin R => G) ⊆
      ({x | x ∉ Y} : Finset (BitString N)).biUnion bad := by
    intro A hA
    obtain ⟨x, hx, hA'⟩ := h A
    exact mem_biUnion.2 ⟨x, by simpa using hx, mem_filter.2 ⟨hA, by omega⟩⟩
  have htot : 2 ^ (20 * (R / 10 + 1)) * #G ^ R ≤ 2 ^ N * (2 ^ R * #G ^ R) := by
    rw [← Fintype.card_piFinset_const G R]
    refine (Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)).trans ?_
    rw [mul_sum, Fintype.card_piFinset_const]
    refine (sum_le_card_nsmul _ _ (2 ^ R * #G ^ R) fun x hx => hbad x (by simpa using hx)).trans ?_
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (by simp))
  rw [← mul_assoc, ← pow_add] at htot
  have hpos : 0 < #G := by rw [hG]; exact Nat.two_pow_pos _
  have := Nat.le_of_mul_le_mul_right htot (Nat.pow_pos hpos)
  rw [Nat.pow_le_pow_iff_right one_lt_two] at this
  omega

/-! ### The oracle formula of a sparse promise problem -/

/-- The word asked by gate `r` at input length `N`: the pair `(N, r)`, delimited, then the parity
bits. -/
private def encParityQuery : (ℕ × ℕ) × List Bool ↪ List Bool :=
  encProd (encProd encNat encNat) encBits

/-- The oracle: the queries whose parity bits are those of some yes-instance, for the supports `A`
chosen at each length. -/
private def parityOracle (Yes : Language Bool) {R t : ℕ → ℕ}
    (A : ∀ N, Fin (R N) → Fin (t N) → Finset (Fin N)) : Language Bool :=
  ({w | ∃ (N : ℕ) (r : Fin (R N)) (y : BitString N), List.ofFn y ∈ Yes ∧
    w = encParityQuery ((N, r), List.ofFn fun i => parityOn (A N r i) y)} : Set (List Bool))

private theorem mem_parityOracle_iff {Yes : Language Bool} {R t : ℕ → ℕ}
    (A : ∀ N, Fin (R N) → Fin (t N) → Finset (Fin N)) {N : ℕ} (r : Fin (R N))
    (b : Fin (t N) → Bool) :
    encParityQuery ((N, r), List.ofFn b) ∈ parityOracle Yes A ↔
      ∃ y : BitString N, List.ofFn y ∈ Yes ∧ ∀ i, parityOn (A N r i) y = b i := by
  refine ⟨fun ⟨N', r', y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ⟨N, r, y, hy, by rw [funext h]⟩⟩
  have h' := encParityQuery.injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨⟨rfl, hr⟩, hb⟩ := h'
  obtain rfl := Fin.ext hr
  exact ⟨y, hy, congrFun (List.ofFn_injective hb).symm⟩

/-- The arguments of gate `r`: the delimited pair `(N, r)` as constants (`Sum.inl`), then the `t`
parity gates of block `r` (`Sum.inr`). -/
private def parityLeaves (N : ℕ) {R t : ℕ} (r : Fin R) : List (Bool ⊕ Fin (R * t)) :=
  (delimit (encProd encNat encNat (N, r))).map Sum.inl ++
    List.ofFn fun i => Sum.inr (finProdFinEquiv (r, i))

/-- `parityLeaves` as formulas over the parity leaves. -/
private def parityArgs (N : ℕ) {R t : ℕ} (r : Fin R) : List (Formula signature (R * t)) :=
  (parityLeaves N r).map (Sum.elim (fun b => .gate (.const b) Fin.elim0) Formula.input)

/-- The supports of `R` blocks of `t` parity gates, laid out in one row. -/
private abbrev blockSupport {N R t : ℕ} (A : Fin R → Fin t → Finset (Fin N)) (j : Fin (R * t)) :
    Finset (Fin N) :=
  A (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- The conjunction of `R` oracle gates, gate `r` reading the parities on `A r`. -/
private abbrev andParityFormula {N R t : ℕ} (A : Fin R → Fin t → Finset (Fin N)) :
    XorOracleFormula N :=
  ⟨R * t, blockSupport A,
    OracleFormula.all (List.ofFn fun r => OracleFormula.query (parityArgs N r))⟩

/-- Oracle gate `r` alone, reading the parities on `A r`. -/
private abbrev parityGate {N R t : ℕ} (A : Fin R → Fin t → Finset (Fin N)) (r : Fin R) :
    XorOracleFormula N :=
  ⟨R * t, blockSupport A, OracleFormula.query (parityArgs N r)⟩

/-- The values of the arguments of gate `r` when the parity leaves take the values `b`. -/
private theorem map_eval_parityArgs {N R t : ℕ} (r : Fin R) (b : Fin (R * t) → Bool) :
    (parityArgs N r).map (fun F => F.eval interpretation b) =
      delimit (encProd encNat encNat (N, r)) ++ List.ofFn fun i => b (finProdFinEquiv (r, i)) := by
  simp only [parityArgs, parityLeaves, List.map_append, List.map_map, List.map_ofFn]
  exact congrArg₂ (· ++ ·) ((List.map_congr_left fun _ _ => rfl).trans (List.map_id _)) rfl

private theorem eval_parityGate {N R t : ℕ} (A : Fin R → Fin t → Finset (Fin N))
    (O : Language Bool) (x : BitString N) (r : Fin R) :
    (parityGate A r).eval O x = true ↔
      encParityQuery ((N, r), List.ofFn fun i => parityOn (A r i) x) ∈ O := by
  rw [XorOracleFormula.eval, OracleFormula.eval_query_eq_true_iff]
  refine Eq.to_iff (congrArg (· ∈ O) ?_)
  rw [map_eval_parityArgs]
  simp only [blockSupport, Equiv.symm_apply_apply]
  rfl

private theorem eval_andParityFormula {N R t : ℕ} (A : Fin R → Fin t → Finset (Fin N))
    (O : Language Bool) (x : BitString N) :
    (andParityFormula A).eval O x = true ↔
      ∀ r : Fin R, encParityQuery ((N, r), List.ofFn fun i => parityOn (A r i) x) ∈ O := by
  simp only [andParityFormula, XorOracleFormula.eval, OracleFormula.eval_all, decide_eq_true_eq,
    List.forall_mem_ofFn_iff]
  exact forall_congr' fun r => eval_parityGate A O x r

private theorem isAndOfQueries_andParityFormula {N R t : ℕ}
    (A : Fin R → Fin t → Finset (Fin N)) : (andParityFormula A).IsAndOfQueries := by
  refine ⟨List.ofFn fun r : Fin R => parityLeaves N r, ?_⟩
  simp only [List.map_ofFn, Function.comp_def]
  rfl

private theorem numLeaves_all {n : ℕ} (Fs : List (OracleFormula n)) :
    (OracleFormula.all Fs).leafSize +
        (OracleFormula.all Fs).cost (fun op => if OracleOp.arity op = 0 then 1 else 0) =
      (Fs.map fun F => F.leafSize + F.cost fun op => if OracleOp.arity op = 0 then 1 else 0).sum +
        1 := by
  rw [OracleFormula.leafSize_all, OracleFormula.cost_all, List.sum_map_add]
  simp [OracleOp.arity, add_assoc]

private theorem numLeaves_query_parityArgs {N R t : ℕ} (ht : t ≠ 0) (r : Fin R) :
    (OracleFormula.query (parityArgs (t := t) N r)).leafSize +
        (OracleFormula.query (parityArgs (t := t) N r)).cost
          (fun op => if OracleOp.arity op = 0 then 1 else 0) =
      (parityArgs (t := t) N r).length := by
  have hone : ∀ F ∈ parityArgs (t := t) N r, F.leafSize +
      (F.mapOp toOracle).cost (fun op => if OracleOp.arity op = 0 then 1 else 0) = 1 :=
    fun F hF => by
      rw [parityArgs, List.mem_map] at hF
      obtain ⟨a, -, rfl⟩ := hF
      cases a with
      | inl b => rfl
      | inr i => simp
  have hne : (parityArgs (t := t) N r).length ≠ 0 := by simp [parityArgs, parityLeaves, ht]
  rw [OracleFormula.leafSize_query, OracleFormula.cost_query,
    ite_eq_right (show OracleOp.arity (.query _) ≠ 0 from hne), add_zero, ← List.sum_map_add,
    List.map_congr_left hone]
  simp

private theorem length_parityArgs_le {N R t : ℕ} {r : Fin R} (hr : (r : ℕ) ≤ N) :
    (parityArgs (t := t) N r).length ≤ t + 6 * Nat.size N + 3 := by
  have := Nat.size_le_size hr
  enc_len [parityArgs, parityLeaves, List.length_map, encNat_apply, Nat.size_eq_bits_len,
    List.length_ofFn]

/-- **Sparse promise problems have local AND-O-XOR formulas.** If at most `2 ^ k N` words of
length `N` are yes-instances, then the promise problem is in the local AND-O-XOR class with, at
input length `N`,
- at most `N / 2 + 1` oracle gates (quantity), the fan-in of the conjunction,
- each of fan-in at most `k N + 6 size N + 5` (locality), where `size N` is the bit length of `N`,
- at most one oracle gate on any path (adaptivity),
- at most `(N / 2 + 1) (k N + 6 size N + 5) + 1` leaves, parities and constants.

The formula at length `N` is the conjunction of `N / 2 + 1` oracle gates; gate `r` reads the
constants `(N, r)` and `k N + 2` parities of the input, and the oracle answers whether some
yes-instance of length `N` has these parities. The supports are fixed by counting. -/
theorem localAndXorClass_of_ncard_le {Yes No : Language Bool} {k : ℕ → ℕ}
    (hdisj : Disjoint Yes No) (hYes : ∀ N, {x : BitString N | List.ofFn x ∈ Yes}.ncard ≤ 2 ^ k N) :
    LocalAndXorClass (fun N => N / 2 + 1) (fun N => k N + 6 * Nat.size N + 5) (fun _ => 1)
      (fun N => (N / 2 + 1) * (k N + 6 * Nat.size N + 5) + 1) Yes No := by
  classical
  choose A hA using fun N => exists_separating_parities (k := k N) (R := N / 2 + 1)
    {x : BitString N | List.ofFn x ∈ Yes}.toFinset
    (by rw [← Set.ncard_eq_toFinset_card']; exact hYes N) (by omega)
  have hNo : ∀ w ∈ No, w ∉ Yes := fun w hw hw' => Set.disjoint_left.1 hdisj hw' hw
  refine ⟨parityOracle Yes A, fun N => ?_⟩
  have hlen (r : Fin (N / 2 + 1)) : (parityArgs (t := k N + 2) N r).length ≤
      k N + 6 * Nat.size N + 5 :=
    (length_parityArgs_le (by omega)).trans (by omega)
  refine ⟨⟨andParityFormula (A N), isAndOfQueries_andParityFormula _⟩, ?_, ?_, ?_, ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · change (OracleFormula.all _).leafSize + (OracleFormula.all _).cost _ ≤ _
    rw [numLeaves_all, List.map_ofFn, List.sum_ofFn]
    refine Nat.succ_le_succ ((sum_le_card_nsmul _ _ (k N + 6 * Nat.size N + 5) fun r _ => ?_).trans
      (by simp))
    exact (numLeaves_query_parityArgs (by omega) r).trans_le (hlen r)
  · change OracleFormula.queryCount (OracleFormula.all _) ≤ N / 2 + 1
    rw [OracleFormula.queryCount_all, List.map_ofFn, List.sum_ofFn]
    simp
  · refine OracleFormula.maxQueryArity_all_le (List.forall_mem_ofFn_iff.2 fun r => ?_)
    exact (OracleFormula.maxQueryArity_query _).trans_le (hlen r)
  · exact OracleFormula.adaptivity_all_le (List.forall_mem_ofFn_iff.2 fun r =>
      (OracleFormula.adaptivity_query _).le)
  · refine (eval_andParityFormula _ _ _).2 fun r => ?_
    exact (mem_parityOracle_iff A r _).2 ⟨x, hx, fun _ => rfl⟩
  · obtain ⟨r, hr⟩ := hA N x (by simpa using hNo _ hx)
    refine Bool.eq_false_iff.2 fun h => ?_
    obtain ⟨y, hy, hxy⟩ := (mem_parityOracle_iff A r _).1 ((eval_andParityFormula _ _ _).1 h r)
    obtain ⟨i, hi⟩ := hr y (by simpa using hy)
    exact hi (hxy i).symm

/-- **Sparse promise problems have local Formula-XOR formulas.** If at most `2 ^ k N` words of
length `N` are yes-instances, then the promise problem is in the local class with, at input length
`N`,
- at most `N` oracle gates (quantity),
- each of fan-in at most `k N + 6 size N + 5` (locality), where `size N` is the bit length of `N`,
- at most one oracle gate on any path (adaptivity),
- at most `N (k N + 6 size N + 5) + 1` leaves, parities and constants.

At length `N ≥ 1` the formula is that of `localAndXorClass_of_ncard_le`. At length `0` it is a
constant, and the `+ 1` in the size bound pays for it. -/
theorem localXorFormulaClass_of_ncard_le {Yes No : Language Bool} {k : ℕ → ℕ}
    (hdisj : Disjoint Yes No) (hYes : ∀ N, {x : BitString N | List.ofFn x ∈ Yes}.ncard ≤ 2 ^ k N) :
    LocalXorFormulaClass (fun N => N) (fun N => k N + 6 * Nat.size N + 5) (fun _ => 1)
      (fun N => N * (k N + 6 * Nat.size N + 5) + 1) Yes No := by
  classical
  obtain ⟨O, h⟩ := (localAndXorClass_of_ncard_le hdisj hYes).localXorFormulaClass
  refine ⟨O, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hNo : ∀ w ∈ No, w ∉ Yes := fun w hw hw' => Set.disjoint_left.1 hdisj hw' hw
    refine ⟨⟨0, Fin.elim0, .gate (.base (.const (decide (([] : List Bool) ∈ Yes)))) Fin.elim0⟩,
      ?_, ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · simp [xorFormulaModel, XorOracleFormula.numLeaves, OracleOp.arity]
    · simp [xorFormulaModel]
    · simp [xorFormulaModel, OracleOp.queryArity]
    · simp [xorFormulaModel, OracleOp.queryWeight]
    · rw [List.ofFn_zero] at hx
      exact decide_eq_true hx
    · rw [List.ofFn_zero] at hx
      exact decide_eq_false (hNo _ hx)
  obtain ⟨E, hS, hq, hℓ, ha, hyes, hno⟩ := h N
  have hR : N / 2 + 1 ≤ N := by omega
  exact ⟨E, hS.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hR)), hq.trans hR, hℓ, ha,
    hyes, hno⟩

/-! ### A GapAND of oracle gates -/

/-- Every parity of a set of positions of `N` bits has a De Morgan formula with at most
`4 ^ ⌈log₂ N⌉` leaves, which is `N ^ 2` when `N` is a power of two: the parity formula on
`2 ^ ⌈log₂ N⌉` bits (`exists_formula_parity_two_pow`) with the other bits set to `false`. -/
private theorem exists_formula_parityOn {N : ℕ} (S : Finset (Fin N)) :
    ∃ F : Formula signature N, F.leafSize ≤ 4 ^ Nat.clog 2 N ∧
      ∀ x : BitString N, F.eval interpretation x = parityOn S x := by
  have hN : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog one_lt_two N
  obtain ⟨F, hF, hL⟩ := exists_formula_parity_two_pow (Nat.clog 2 N)
  let T : Finset (Fin (2 ^ Nat.clog 2 N)) := S.map (Fin.castLEEmb hN)
  let s (i : Fin (2 ^ Nat.clog 2 N)) : Formula signature N :=
    if h : (i : ℕ) < N then if i ∈ T then .input ⟨i, h⟩ else .const false else .const false
  refine ⟨F.bind s, ?_, fun x => ?_⟩
  · refine (Formula.leafSize_bind_le (fun i => ?_) F).trans_eq (hL.trans ?_)
    · simp only [s]
      split_ifs <;> simp [Formula.const, Formula.leafSize]
    · rw [← pow_mul, mul_comm, pow_mul]
      rfl
  have hs (i : Fin (2 ^ Nat.clog 2 N)) : (s i).eval interpretation x =
      if i ∈ T then (if h : (i : ℕ) < N then x ⟨i, h⟩ else false) else 0 := by
    simp only [s]
    split_ifs <;> simp <;> rfl
  rw [Formula.eval_bind, hF, parity, parityOn_eq_sum, parityOn_eq_sum,
    sum_congr rfl fun i _ => hs i, sum_ite_mem, univ_inter, sum_map]
  exact sum_congr rfl fun j _ => by simp

/-- A GapAND-O-XOR circuit is a GapAND-O-Formula circuit with the same oracle: each parity gate
becomes a De Morgan formula with at most `4 ^ ⌈log₂ N⌉` leaves, which is `N ^ 2` when `N` is a power
of two. -/
theorem LocalGapAndXorClass.localGapAndFormulaClass {q ℓ : ℕ → ℕ} {Yes No : Language Bool}
    (h : LocalGapAndXorClass q ℓ Yes No) :
    LocalGapAndFormulaClass q ℓ (fun N => 4 ^ Nat.clog 2 N) Yes No := by
  obtain ⟨O, h⟩ := h
  refine ⟨O, fun N => ?_⟩
  obtain ⟨hq, E, hE, hyes, hno⟩ := h N
  choose args hlen hform using hE
  choose P hsize hP using fun S : Finset (Fin N) => exists_formula_parityOn S
  let F (r : Fin (q N)) : List (Formula signature N) :=
    (args r).map (Sum.elim (fun b => .gate (.const b) Fin.elim0) fun j => P ((E r).support j))
  have heval (r : Fin (q N)) (x : BitString N) :
      (OracleFormula.query (F r)).eval (oracleInterpretation O) x = (E r).eval O x := by
    rw [Bool.eq_iff_iff, XorOracleFormula.eval, hform r, OracleFormula.eval_query_eq_true_iff,
      OracleFormula.eval_query_eq_true_iff]
    refine Eq.to_iff (congrArg (· ∈ O) ?_)
    simp only [F, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    cases a with
    | inl b => rfl
    | inr j => exact hP _ _
  refine ⟨hq, F, fun r => by simpa [F] using hlen r, fun r G hG => ?_,
    fun x hx r => (heval r x).trans (hyes x hx r), fun x hx => by simpa only [heval] using hno x hx⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hG
  cases a with
  | inl b => simp
  | inr j => exact hsize _

/-- **Sparse promise problems have local GapAND-O-XOR circuits.** If at most `2 ^ k N` words of
length `N` are yes-instances, then the promise problem is in the local class with, at input length
`N`,
- a GapAND gate of fan-in `N + 1` over oracle gates,
- each of fan-in at most `k N + 6 size N + 23`, where `size N` is the bit length of `N`, reading
  parity gates and constants.

Gate `r` reads the constants `(N, r)` and `k N + 20` parities of the input, and the oracle answers
whether some yes-instance of length `N` has these parities. The supports are fixed by counting.
`LocalGapAndXorClass.localGapAndFormulaClass` turns the parity gates into De Morgan formulas. -/
theorem localGapAndXorClass_of_ncard_le {Yes No : Language Bool} {k : ℕ → ℕ}
    (hdisj : Disjoint Yes No) (hYes : ∀ N, {x : BitString N | List.ofFn x ∈ Yes}.ncard ≤ 2 ^ k N) :
    LocalGapAndXorClass (fun N => N + 1) (fun N => k N + 6 * Nat.size N + 23) Yes No := by
  classical
  choose A hA using fun N => exists_mostly_separating_parities (k := k N) (R := N + 1)
    {x : BitString N | List.ofFn x ∈ Yes}.toFinset
    (by rw [← Set.ncard_eq_toFinset_card']; exact hYes N) N.lt_succ_self
  have hNo : ∀ w ∈ No, w ∉ Yes := fun w hw hw' => Set.disjoint_left.1 hdisj hw' hw
  refine ⟨parityOracle Yes A, fun N => ⟨N.succ_pos, parityGate (A N), fun r => ?_,
    fun x hx r => ?_, fun x hx => ?_⟩⟩
  · refine ⟨parityLeaves N r, ?_, rfl⟩
    have := length_parityArgs_le (t := k N + 20) (Nat.le_of_lt_succ r.isLt)
    rw [parityArgs, List.length_map] at this
    change _ ≤ k N + 6 * Nat.size N + 23
    omega
  · exact (eval_parityGate _ _ _ r).2 ((mem_parityOracle_iff A r _).2 ⟨x, hx, fun _ => rfl⟩)
  · refine (Nat.mul_le_mul_left 10 (card_le_card fun r hr => ?_)).trans
      (hA N x (by simpa using hNo _ hx))
    rw [mem_filter] at hr ⊢
    obtain ⟨y, hy, hxy⟩ := (mem_parityOracle_iff A r _).1 ((eval_parityGate _ _ _ r).1 hr.2)
    refine ⟨mem_univ _, mem_biUnion.2 ⟨y, by simpa using hy, Fintype.mem_piFinset.2 fun i => ?_⟩⟩
    simpa using (hxy i).symm

/-! ### The bounds when there are few yes-instances -/

/-- If `k N = N ^ o(1)`, then the fan-in bound `k N + 6 size N + 5` of
`localAndXorClass_of_ncard_le` is `N ^ o(1)`, and its bound on the number of leaves is
`N ^ (1 + o(1))`. -/
theorem eventually_andXor_bounds {k : ℕ → ℕ}
    (hk : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (k N : ℝ) ≤ (N : ℝ) ^ ε) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ((k N + 6 * Nat.size N + 5 : ℕ) : ℝ) ≤ (N : ℝ) ^ ε) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (((N / 2 + 1) * (k N + 6 * Nat.size N + 5) + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
  have htwo (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hfan : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ((k N + 6 * Nat.size N + 5 : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
    intro ε hε
    have hlog : (fun x : ℝ => 6 / Real.log 2 * Real.log x + 11) =o[atTop] fun x => x ^ (ε / 2) :=
      ((isLittleO_log_rpow_atTop (half_pos hε)).const_mul_left _).add
        (Asymptotics.isLittleO_const_left.2
          (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (half_pos hε)))))
    filter_upwards [hk _ (half_pos hε), htwo _ (half_pos hε), eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (hlog.def one_pos)] with N hkN h2 hN hlogN
    have hsize : (Nat.size N : ℝ) ≤ Real.log N / Real.log 2 + 1 := by
      have h : Nat.size N ≤ Nat.log 2 N + 1 :=
        Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two N)
      have h' : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
        simpa [Real.logb] using Real.natLog_le_logb N 2
      cast_linarith [h, h']
    rw [one_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (ε / 2))] at hlogN
    have hsplit : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add (by exact_mod_cast hN), add_halves]
    have hrest : 6 * (Nat.size N : ℝ) + 5 ≤ (N : ℝ) ^ (ε / 2) := by
      refine le_trans ?_ ((Real.le_norm_self _).trans hlogN)
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith
    push_cast
    rw [hsplit]
    nlinarith
  refine ⟨hfan, fun ε hε => ?_⟩
  filter_upwards [hfan _ (half_pos hε), htwo _ (half_pos hε), eventually_ge_atTop 2]
    with N hℓ h2 hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hnat : (N / 2 + 1) * (k N + 6 * Nat.size N + 5) + 1 ≤
      2 * (N * (k N + 6 * Nat.size N + 5)) := by
    have h1 := Nat.mul_le_mul_right (k N + 6 * Nat.size N + 5) (show N / 2 + 1 ≤ N by omega)
    have h2 := Nat.mul_le_mul (show 1 ≤ N by omega)
      (show 1 ≤ k N + 6 * Nat.size N + 5 by omega)
    omega
  refine le_trans (Nat.cast_le.2 hnat) ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two, add_comm 1 ε,
    show ε + 1 = ε / 2 + (1 + ε / 2) by ring, Real.rpow_add hpos, Real.rpow_add hpos,
    Real.rpow_one]
  exact mul_le_mul h2 (mul_le_mul_of_nonneg_left hℓ hpos.le) (by positivity) (by positivity)

end Cslib.Circuits.Boolean
