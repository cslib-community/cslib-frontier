/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalPure
public import CslibFrontier.Computability.Complexity.Problems.WordProblem
import Cslib.Computability.Circuit.Boolean.Complexity
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# Pure self-reductions for word problems, and their local classes

Allender and Koucký reduce the word problem over a finite monoid to the word problem on `n ^ ε`
letters by pure oracle circuits of depth `O(1/ε)` and `O(n)` wires
[AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]: a tree of oracle gates that
multiply blocks of letters, padded with the letter for `1`. With the number of oracle gates counted,
this puts the word problem over `S₅` and `s`–`t` connectivity in graphs of width five in the local
classes `[O(n ^ (1 - β)), n ^ β, O(1/β)]` of constant-depth circuits with `O(n)` wires
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet, Appendix A.2,
p. 52].

* The oracle of `exists_pureReduction_chunkProd` is `productBits`: a gate of the source computes all
  letters of a product at once, while an oracle gate here answers one bit, so a block has one gate
  for each of the `w` bits of a letter, a constant number.
* Letters are read from bit strings by a total map `val` with a section `code`. For the word problem
  over `S₅` the words that are not permutation matrices are read as the zero of `S₅` with zero.
* The circuits are nonuniform; the source's Dlogtime uniformity is not formalized.
* The bounds are stated for `0 < β < 1`. For `β > 1` the bound `O(n ^ (1 - β))` on the number of
  oracle gates is below one for large `n`, so that the statement would put these `NC¹`-complete
  problems in constant depth with `O(n)` wires and no oracle gates.

## Main definitions

* `Cslib.Circuits.Boolean.chunkProd`: the product of the letters of a word.
* `Cslib.Circuits.Boolean.productBits`: the oracle answering the bits of such products.

## Main results

* `Cslib.Circuits.Boolean.exists_pureReduction_chunkProd`: Proposition 7 of Allender and Koucký,
  nonuniformly, with the number of oracle gates.
* `Cslib.Circuits.Boolean.localPureClass_wordProblemS5`,
  `Cslib.Circuits.Boolean.localPureClass_w5STConn`: the word problem over `S₅` and `s`–`t`
  connectivity in graphs of width five are in these local classes.

## References

* [E. Allender and M. Koucký, *Amplifying lower bounds by means of
  self-reducibility*][AllenderKoucky2010]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity
open Cslib.Circuits.Linear (boolMul boolMul_apply)

section Monoid

variable {M : Type*} [Monoid M] {w : ℕ}

/-- The product of the `L` letters of `w` bits of a word, each read by `val`. -/
@[expose] def chunkProd (val : BitString w → M) {L : ℕ} (x : BitString (L * w)) : M :=
  (List.ofFn fun i => val (BitString.block x i)).prod

/-- **The product oracle** of a word problem. A query is `w` bits of which only bit `j` is set,
followed by letters of `w` bits; the answer is bit `j` of the code of their product. -/
def productBits (val : BitString w → M) (code : M → BitString w) : Language Bool :=
  {q | ∃ (j : Fin w) (L : ℕ) (x : BitString (L * w)),
    q = List.ofFn (fun i => decide (i = j)) ++ List.ofFn x ∧ code (chunkProd val x) j = true}

/-- The answer of the product oracle to a query for bit `j` of the product of `L` letters. -/
theorem slice_productBits (val : BitString w → M) (code : M → BitString w) (j : Fin w) {L : ℕ}
    (x : BitString (L * w)) :
    (productBits val code).slice (w + L * w) (Fin.append (fun i => decide (i = j)) x) =
      code (chunkProd val x) j := by
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, List.ofFn_fin_append]
  refine ⟨fun ⟨j', L', x', h, hbit⟩ => ?_, fun h => ⟨j, L, x, rfl, h⟩⟩
  obtain ⟨hj, hx⟩ := List.append_inj h (by simp)
  obtain rfl : j = j' := by
    simpa using congrFun (List.ofFn_injective hj) j
  have hL : L = L' := by
    have := congrArg List.length hx
    simp only [List.length_ofFn] at this
    exact Nat.eq_of_mul_eq_mul_right j.pos this
  subst hL
  rwa [List.ofFn_injective hx]

/-- The source of bit `j` of letter `m` of a word of `L` letters padded with the letter `e`. -/
private def paddedSource (e : BitString w) (L m : ℕ) (j : Fin w) : Fin (L * w) ⊕ Bool :=
  if h : m < L then .inl (finProdFinEquiv (⟨m, h⟩, j)) else .inr (e j)

/-- Letter `m` of a word padded with the letter `e`. -/
private def paddedLetter (e : BitString w) {L : ℕ} (x : BitString (L * w)) (m : ℕ) : BitString w :=
  substitute (paddedSource e L m) x

private theorem ofFn_val_eq_map_range {α : Type*} (F : ℕ → α) (k : ℕ) :
    (List.ofFn fun i : Fin k => F i) = (List.range k).map F :=
  List.ext_getElem (by simp) fun i _ _ => by simp

/-- Padding with a letter for `1` keeps the product. -/
private theorem prod_paddedLetter (val : BitString w → M) {L K : ℕ} (hK : L ≤ K)
    (x : BitString (L * w)) {e : BitString w} (he : val e = 1) :
    ((List.range K).map fun m => val (paddedLetter e x m)).prod = chunkProd val x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [List.range_add, List.map_append, List.prod_append]
  have hlow : (List.range L).map (fun m => val (paddedLetter e x m)) =
      List.ofFn fun i => val (BitString.block x i) := by
    refine List.ext_getElem (by simp) fun i _ h₂ => ?_
    have hi : i < L := by simpa using h₂
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine congrArg val (funext fun j => ?_)
    simp [paddedLetter, substitute, paddedSource, hi, BitString.block]
  have hhigh : (((List.range d).map (L + ·)).map fun m => val (paddedLetter e x m)).prod = 1 := by
    refine List.prod_eq_one fun a ha => ?_
    rw [List.map_map] at ha
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 ha
    change val (paddedLetter e x (L + m)) = 1
    refine (congrArg val (funext fun j => ?_)).trans he
    simp [paddedLetter, substitute, paddedSource]
  rw [hlow, hhigh, mul_one, chunkProd]

/-- The product of `b` consecutive letters of a sequence. -/
private theorem chunkProd_blocks (val : BitString w → M) (q : ℕ → BitString w) (b : ℕ) :
    chunkProd val (BitString.blocksEquiv.symm fun j : Fin b => q j) =
      ((List.range b).map fun j => val (q j)).prod := by
  rw [chunkProd, BitString.block_blocksEquiv_symm,
    ofFn_val_eq_map_range (fun j => val (q j))]

/-- Multiplying `k` blocks of `b` letters multiplies the `k b` letters. -/
private theorem prod_range_mul (q : ℕ → M) (k b : ℕ) :
    ((List.range k).map fun i => ((List.range b).map fun j => q (i * b + j)).prod).prod =
      ((List.range (k * b)).map q).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Nat.succ_mul, List.range_add,
      List.map_append, List.prod_append, List.map_map]
    simp [Function.comp_def]

/-- **A tree of block circuits.** If `B` computes the product of `b ≥ 2` letters under the oracle,
then the product of `L ≤ b ^ (t + 1)` letters is computed by `t + 1` levels made of `N` copies of
`B`, where `b N ≤ 2 L + (2 t + 1) b`. -/
private theorem exists_blockTree (val : BitString w → M) {code : M → BitString w}
    (hcode : ∀ m, val (code m) = m) {b : ℕ} (hb : 2 ≤ b) (O : Language Bool)
    (B : Circuit oracleSignature (b * w) w)
    (hB : ∀ y, B.eval (oracleInterpretation O) y = code (chunkProd val y)) :
    ∀ t L : ℕ, L ≤ b ^ (t + 1) → ∃ c : Circuit oracleSignature (L * w) w,
      (∀ x, c.eval (oracleInterpretation O) x = code (chunkProd val x)) ∧
      c.depth ≤ (t + 1) * (B.depth + 1) ∧
      ∃ N, b * N ≤ 2 * L + (2 * t + 1) * b ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
          c.program.cost f = N * B.program.cost f := by
  intro t
  induction t with
  | zero =>
    intro L hL
    rw [Nat.zero_add, pow_one] at hL
    obtain ⟨s, hs, hsd, hsc⟩ := exists_sourceCircuit fun p : Fin (b * w) =>
      paddedSource (code 1) L (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    refine ⟨B.comp s, fun x => ?_, ?_, 1, by omega, fun f hf => ?_⟩
    · have hword : s.eval (oracleInterpretation O) x =
          BitString.blocksEquiv.symm fun j : Fin b => paddedLetter (code 1) x j := by
        rw [hs]
        rfl
      rw [Circuit.eval_comp, hB, hword, chunkProd_blocks val (paddedLetter (code 1) x),
        prod_paddedLetter val hL x (hcode 1)]
    · exact (Circuit.depth_comp_le _ _).trans (by omega)
    · rw [Circuit.cost_program_comp, hsc f hf, Nat.zero_add, Nat.one_mul]
  | succ t ih =>
    intro L hL
    obtain ⟨k, hk, hLk, hkL⟩ : ∃ k, k ≤ b ^ (t + 1) ∧ L ≤ k * b ∧ b * k ≤ L + b := by
      refine ⟨(L + b - 1) / b, ?_, ?_, ?_⟩
      · refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
        rw [Nat.succ_mul, ← pow_succ]
        omega
      · have h₁ := Nat.div_add_mod (L + b - 1) b
        have h₂ := Nat.mod_lt (L + b - 1) (show 0 < b by omega)
        rw [Nat.mul_comm]
        omega
      · exact (Nat.mul_div_le _ _).trans (by omega)
    obtain ⟨s, hs, hsd, hsc⟩ := exists_copiesCircuit B fun (i : Fin k) (p : Fin (b * w)) =>
      paddedSource (code 1) L (i * b + (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
    obtain ⟨c, hc, hcd, N, hN, hcc⟩ := ih k hk
    refine ⟨c.comp s, fun x => ?_, ?_, N + k, ?_, fun f hf => ?_⟩
    · have hblock (i : Fin k) : val (BitString.block (s.eval (oracleInterpretation O) x) i) =
          ((List.range b).map fun j => val (paddedLetter (code 1) x (i * b + j))).prod := by
        have hword : substitute (fun p : Fin (b * w) => paddedSource (code 1) L
              (i * b + (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) x =
            BitString.blocksEquiv.symm fun j : Fin b => paddedLetter (code 1) x (i * b + j) :=
          rfl
        rw [hs, hB, hcode, hword]
        exact chunkProd_blocks val (fun j => paddedLetter (code 1) x (i * b + j)) b
      rw [Circuit.eval_comp, hc]
      refine congrArg code ?_
      rw [chunkProd, funext hblock,
        ofFn_val_eq_map_range fun i =>
          ((List.range b).map fun j => val (paddedLetter (code 1) x (i * b + j))).prod,
        prod_range_mul (fun m => val (paddedLetter (code 1) x m)),
        prod_paddedLetter val hLk x (hcode 1)]
    · calc (c.comp s).depth ≤ c.depth + s.depth := Circuit.depth_comp_le _ _
        _ ≤ (t + 1) * (B.depth + 1) + (B.depth + 1) := Nat.add_le_add hcd hsd
        _ = (t + 1 + 1) * (B.depth + 1) := (Nat.succ_mul _ _).symm
    · have h2k : 2 * k ≤ b * k := Nat.mul_le_mul_right k hb
      have e : (2 * (t + 1) + 1) * b = (2 * t + 1) * b + 2 * b := by ring
      rw [Nat.mul_add]
      omega
    · rw [Circuit.cost_program_comp, hsc f hf, hcc f hf, ← Nat.add_mul, Nat.add_comm k N]

/-- **Word problems over a monoid reduce to their products on `n ^ ε` bits**
[AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11], nonuniformly and with the
number of oracle gates. Let the letters of `w` bits be read by `val`, with a section `code` into
the monoid `M`. There is an `A` such that for every `ε` in `(0, 1)` there is a `C` such that for
every number `L` of letters, with `n = L w` input bits, a pure oracle circuit with the oracle
`productBits val code`
- has depth at most `⌊A / ε⌋`,
- has at most `C n` wires,
- has at most `C n ^ (1 - ε)` oracle gates,
- each of fan-in at most `⌊n ^ ε⌋`,
- and computes the code of the product of the `L` letters. -/
theorem exists_pureReduction_chunkProd (val : BitString w → M) (code : M → BitString w)
    (hcode : ∀ m, val (code m) = m) :
    ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ L : ℕ,
      ∃ c : Circuit oracleSignature (L * w) w,
        c.depth ≤ ⌊(A : ℝ) / ε⌋₊ ∧
        (c.program.cost OracleOp.arity : ℝ) ≤ C * (L * w : ℕ) ∧
        (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * ((L * w : ℕ) : ℝ) ^ (1 - ε) ∧
        c.QueryArityAtMost ⌊((L * w : ℕ) : ℝ) ^ ε⌋₊ ∧
        ∀ x, c.eval (oracleInterpretation (productBits val code)) x = code (chunkProd val x) := by
  -- The De Morgan circuit multiplying two letters, used at the short input lengths.
  obtain ⟨c₀, hc₀⟩ := Interpretation.IsComplete.exists_computes (I := interpretation)
    fun y : BitString (2 * w) => code (chunkProd val y)
  refine ⟨12 + 13 * w * (c₀.depth + 1), fun ε hε hε1 => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ⌈2 / ε⌉₊ := ⟨_, rfl⟩
  have hTlow : 2 ≤ T * ε := by
    rw [hT, ← div_le_iff₀ hε]
    exact Nat.le_ceil _
  have hTup : T * ε ≤ 2 + ε := by
    have h : (T : ℝ) ≤ 2 / ε + 1 := by
      rw [hT]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have := mul_le_mul_of_nonneg_right h hε.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hε.ne'] at this
  refine ⟨((2 * w ^ 2 * (2 * T + 3) + (4 * w + w * (2 * T + 1)) +
    (2 * (4 * w * T) + 2) * (c₀.mapOp toOracle).program.cost OracleOp.arity : ℕ) : ℝ),
    fun L => ?_⟩
  rcases Nat.eq_zero_or_pos (L * w) with hn | hn
  · obtain ⟨c, hc, hcd, hcc⟩ := exists_sourceCircuit (n := L * w) fun j => .inr (code 1 j)
    refine ⟨c, hcd.trans (Nat.le_floor ?_), ?_, ?_, ?_, fun x => ?_⟩
    · rw [Nat.cast_one, le_div_iff₀ hε]
      push_cast
      have : (0 : ℝ) ≤ 13 * w * (c₀.depth + 1) := by positivity
      linarith
    · rw [hcc _ fun _ => rfl, Nat.cast_zero]
      positivity
    · rw [hcc _ fun _ => rfl, Nat.cast_zero]
      positivity
    · exact (Program.queryArityAtMost_iff_cost_eq_zero _ _).2
        (hcc _ fun _ => ite_eq_left (Nat.zero_le _))
    · rw [hc]
      funext j
      rcases Nat.mul_eq_zero.1 hn with rfl | rfl
      · simp [substitute, chunkProd]
      · exact j.elim0
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hL : L ≤ L * w := Nat.le_mul_of_pos_right L hw
  obtain ⟨n, hnL⟩ : ∃ n : ℝ, n = ((L * w : ℕ) : ℝ) := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by
    rw [hnL]
    exact Nat.one_le_cast.2 hn
  have hn0 : 0 < n := zero_lt_one.trans_le hn1
  have hwR : (1 : ℝ) ≤ w := Nat.one_le_cast.2 hw
  by_cases hbig : (4 * w : ℝ) ≤ n ^ (ε / 2)
  · -- Long inputs: blocks of about `n ^ ε / w` letters, multiplied by oracle gates.
    obtain ⟨z, hz⟩ : ∃ z, z = n ^ (ε / 2) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = n ^ ε := ⟨_, rfl⟩
    rw [← hz] at hbig
    have hyz : y = z * z := by rw [hy, hz, ← Real.rpow_add hn0, add_halves]
    have hz1 : 1 ≤ z := le_trans (by linarith) hbig
    have hyw : 4 * (w : ℝ) ≤ y :=
      hyz ▸ hbig.trans (le_mul_of_one_le_left (by linarith) hz1)
    obtain ⟨q, hq⟩ : ∃ q, q = ⌊y⌋₊ / w := ⟨_, rfl⟩
    have hq1 : w * q ≤ ⌊y⌋₊ := hq ▸ Nat.mul_div_le _ _
    have hq2 : ⌊y⌋₊ < w * (q + 1) := hq ▸ Nat.lt_mul_div_succ _ hw
    have hfloor : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hq3 : y < w * q + w := by
      have h : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ (w * (q + 1) : ℕ) := Nat.cast_le.2 hq2
      push_cast at h
      linarith [Nat.lt_floor_add_one y]
    obtain ⟨b, hb⟩ : ∃ b, q = b + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
      rw [h, Nat.cast_zero, mul_zero, zero_add] at hq3
      linarith
    have hwb : y ≤ 2 * (w * b) := by
      rw [hb] at hq3
      push_cast at hq3
      linarith
    have hzb : z ≤ b := by
      have h : (2 * w : ℝ) * (2 * z) ≤ (2 * w) * b := by
        have := mul_le_mul_of_nonneg_right hbig (zero_le_one.trans hz1)
        linarith
      have := le_of_mul_le_mul_left h (by positivity)
      linarith
    have hb2 : 2 ≤ b := by
      have : (2 : ℝ) ≤ b := le_trans (by linarith) hzb
      exact_mod_cast this
    have hbn : b ≤ L * w := by
      have h : b ≤ ⌊y⌋₊ := (show b ≤ q by omega).trans ((Nat.le_mul_of_pos_left q hw).trans hq1)
      have : (b : ℝ) ≤ n := (Nat.cast_le.2 h).trans <| hfloor.trans <| hy ▸
        (Real.rpow_le_rpow_of_exponent_le hn1 hε1.le).trans_eq (Real.rpow_one n)
      rw [hnL] at this
      exact_mod_cast this
    have hquery : w + b * w ≤ ⌊y⌋₊ := by
      have : w + b * w = w * q := by rw [hb]; ring
      omega
    have ht : L ≤ b ^ (T + 1) := by
      have : n ≤ (b : ℝ) ^ (T + 1) := by
        calc n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
          _ ≤ n ^ (ε / 2 * (T + 1 : ℕ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
            push_cast
            linarith
          _ = z ^ (T + 1) := by rw [Real.rpow_mul hn0.le, Real.rpow_natCast, hz]
          _ ≤ (b : ℝ) ^ (T + 1) := pow_le_pow_left₀ (zero_le_one.trans hz1) hzb _
      rw [hnL] at this
      exact hL.trans (by exact_mod_cast this)
    have hgate (j : Fin w) := exists_queryCircuit
      (Fin.append (fun i => .inr (decide (i = j))) (Sum.inl : Fin (b * w) → Fin (b * w) ⊕ Bool))
    choose Q hQ hQd hQc using hgate
    have hB (v : BitString (b * w)) : (Circuit.pi Q).eval
        (oracleInterpretation (productBits val code)) v = code (chunkProd val v) := by
      funext j
      have : substitute (Fin.append (fun i => .inr (decide (i = j))) Sum.inl) v =
          Fin.append (fun i => decide (i = j)) v := by
        funext p
        refine Fin.addCases (fun i => ?_) (fun i => ?_) p <;> simp [substitute]
      simp only [Circuit.eval_pi]
      rw [hQ, this, slice_productBits]
    have hBd : (Circuit.pi Q).depth ≤ 2 := Circuit.depth_pi_le _ hQd
    have hBc (f : OracleOp → ℕ) (hf : ∀ v, f (.base (.const v)) = 0) :
        (Circuit.pi Q).program.cost f = w * f (.query (w + b * w)) := by
      rw [Circuit.cost_program_pi, Finset.sum_congr rfl fun j _ => hQc j f hf, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨c, hc, hcd, N, hN, hcc⟩ := exists_blockTree val hcode hb2 _ (Circuit.pi Q) hB T L ht
    refine ⟨c, ?_, ?_, ?_, ?_, hc⟩
    · refine hcd.trans ((Nat.mul_le_mul_left (T + 1)
        (show (Circuit.pi Q).depth + 1 ≤ 3 by omega)).trans (Nat.le_floor ?_))
      rw [le_div_iff₀ hε]
      push_cast
      have : (0 : ℝ) ≤ 13 * w * (c₀.depth + 1) := by positivity
      linarith
    · rw [hcc _ fun _ => rfl, hBc _ fun _ => rfl, ← Nat.cast_mul, Nat.cast_le]
      have h₁ : N * (b + 1) ≤ 2 * (b * N) := by
        have : N ≤ b * N := Nat.le_mul_of_pos_left N (by omega)
        rw [Nat.mul_succ, Nat.mul_comm N b]
        omega
      have h₂ : b * N ≤ (2 * T + 3) * (L * w) := by
        calc b * N ≤ 2 * L + (2 * T + 1) * b := hN
          _ ≤ 2 * (L * w) + (2 * T + 1) * (L * w) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 hL) (Nat.mul_le_mul_left _ hbn)
          _ = (2 * T + 3) * (L * w) := by ring
      calc N * (w * (w + b * w)) = w ^ 2 * (N * (b + 1)) := by ring
        _ ≤ w ^ 2 * (2 * ((2 * T + 3) * (L * w))) :=
          Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_left 2 h₂))
        _ = 2 * w ^ 2 * (2 * T + 3) * (L * w) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · rw [hcc _ fun _ => rfl, hBc _ fun _ => rfl, OracleOp.queryWeight_query, mul_one, ← hnL]
      obtain ⟨P, hP⟩ : ∃ P, P = n ^ (1 - ε) := ⟨_, rfl⟩
      have hP1 : 1 ≤ P := hP ▸ Real.one_le_rpow hn1 (by linarith)
      have hPy : P * y = n := by
        rw [hP, hy, ← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one]
      have hNb : (b : ℝ) * N ≤ 2 * L + (2 * T + 1) * b := by exact_mod_cast hN
      have hnR : n = (L : ℝ) * w := by rw [hnL, Nat.cast_mul]
      have hbR : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
      have hmain : ((N : ℝ) * w) * b ≤ ((4 * w + w * (2 * T + 1)) * P) * b := by
        have h₁ : n ≤ P * (2 * (w * b)) :=
          hPy ▸ mul_le_mul_of_nonneg_left hwb (zero_le_one.trans hP1)
        have h₂ : ((2 * T + 1) * (b * w) : ℝ) * 1 ≤ ((2 * T + 1) * (b * w)) * P :=
          mul_le_mul_of_nonneg_left hP1 (by positivity)
        have h₃ := mul_le_mul_of_nonneg_right hNb (show (0 : ℝ) ≤ w by positivity)
        calc ((N : ℝ) * w) * b = (b * N) * w := by ring
          _ ≤ (2 * L + (2 * T + 1) * b) * w := h₃
          _ = 2 * n + (2 * T + 1) * (b * w) := by rw [hnR]; ring
          _ ≤ 2 * (P * (2 * (w * b))) + ((2 * T + 1) * (b * w)) * P := by linarith
          _ = ((4 * w + w * (2 * T + 1)) * P) * b := by ring
      have hNw := le_of_mul_le_mul_right hmain hbR
      rw [← hP, Nat.cast_mul]
      refine hNw.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hP1))
      exact_mod_cast (show 4 * w + w * (2 * T + 1) ≤ _ by omega)
    · rw [← hnL, ← hy]
      refine (Program.queryArityAtMost_iff_cost_eq_zero _ _).2 ?_
      rw [hcc _ fun _ => ite_eq_left (Nat.zero_le _), hBc _ fun _ => ite_eq_left (Nat.zero_le _),
        OracleOp.queryArity_query, ite_eq_left hquery, mul_zero, mul_zero]
  · -- Short inputs: a tree of De Morgan circuits multiplying two letters, without oracle gates.
    rw [not_le] at hbig
    have hnT : L * w ≤ 2 ^ (4 * w * T) := by
      have : n ≤ (2 : ℝ) ^ (4 * w * T) := by
        calc n = (n ^ (ε / 2)) ^ (2 / ε) := by
              rw [← Real.rpow_mul hn0.le, show ε / 2 * (2 / ε) = 1 by field_simp, Real.rpow_one]
          _ ≤ (4 * w : ℝ) ^ (2 / ε) :=
            Real.rpow_le_rpow (by positivity) hbig.le (by positivity)
          _ ≤ (4 * w : ℝ) ^ (T : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (hT ▸ Nat.le_ceil _)
          _ = (4 * w : ℝ) ^ T := Real.rpow_natCast _ _
          _ ≤ ((2 : ℝ) ^ (4 * w)) ^ T :=
            pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast (Nat.lt_two_pow_self (n := 4 * w)).le) _
          _ = (2 : ℝ) ^ (4 * w * T) := (pow_mul _ _ _).symm
      rw [hnL] at this
      exact_mod_cast this
    have ht : L ≤ 2 ^ (4 * w * T + 1) :=
      (hL.trans hnT).trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
    have hB (v : BitString (2 * w)) : (c₀.mapOp toOracle).eval
        (oracleInterpretation (productBits val code)) v = code (chunkProd val v) := by
      rw [Circuit.eval_mapOp (I := interpretation), hc₀]
    obtain ⟨c, hc, hcd, N, hN, hcc⟩ :=
      exists_blockTree val hcode le_rfl _ (c₀.mapOp toOracle) hB (4 * w * T) L ht
    have h0 (f : OracleOp → ℕ) (hf : ∀ op, f (.base op) = 0) : c.program.cost f = 0 := by
      rw [hcc f fun v => hf (.const v), cost_mapOp_toOracle_eq_zero _ hf, mul_zero]
    refine ⟨c, ?_, ?_, ?_, ?_, hc⟩
    · refine hcd.trans (Nat.le_floor ?_)
      rw [Circuit.depth_mapOp, le_div_iff₀ hε]
      push_cast
      have h : (4 * w * T + 1 : ℝ) * ε ≤ 13 * w := by
        have h₁ : (T : ℝ) * ε ≤ 3 := by linarith
        have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 4 * w by positivity)
        linarith
      have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ c₀.depth + 1 by positivity)
      linarith
    · rw [hcc _ fun _ => rfl, ← Nat.cast_mul, Nat.cast_le]
      have hN' : N ≤ (2 * (4 * w * T) + 2) * (L * w) := by
        have h₁ : N ≤ L + (2 * (4 * w * T) + 1) := by omega
        have h₂ : 2 * (4 * w * T) + 1 ≤ (2 * (4 * w * T) + 1) * (L * w) :=
          Nat.le_mul_of_pos_right _ hn
        calc N ≤ L * w + (2 * (4 * w * T) + 1) * (L * w) := h₁.trans (Nat.add_le_add hL h₂)
          _ = (2 * (4 * w * T) + 2) * (L * w) := by ring
      refine (Nat.mul_le_mul_right _ hN').trans ?_
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [h0 _ fun _ => rfl, Nat.cast_zero]
      positivity
    · exact (Program.queryArityAtMost_iff_cost_eq_zero _ _).2
        (h0 _ fun _ => ite_eq_left (Nat.zero_le _))

end Monoid

/-! ### The word problem over `S₅` -/

open Classical in
/-- The permutation whose matrix a letter writes, and zero for the other letters. -/
private noncomputable def permValue (a : BitString (5 * 5)) : WithZero (Equiv.Perm (Fin 5)) :=
  if h : ∃ σ, a = matrixLetter (permutationAdjacency σ) then h.choose else 0

/-- The letter of a permutation, and the letter without any set bit for zero. -/
private def permLetter : WithZero (Equiv.Perm (Fin 5)) → BitString (5 * 5) :=
  WithZero.recZeroCoe (fun _ => false) fun σ => matrixLetter (permutationAdjacency σ)

private theorem permValue_letter (σ : Equiv.Perm (Fin 5)) :
    permValue (matrixLetter (permutationAdjacency σ)) = σ := by
  have h : ∃ τ, matrixLetter (permutationAdjacency σ) = matrixLetter (permutationAdjacency τ) :=
    ⟨σ, rfl⟩
  rw [permValue, dite_eq_left h]
  exact congrArg _ (permutationAdjacency_injective (matrixLetter_injective h.choose_spec)).symm

private theorem exists_of_permValue_ne_zero {a : BitString (5 * 5)} (h : permValue a ≠ 0) :
    ∃ σ, a = matrixLetter (permutationAdjacency σ) := by
  by_contra hc
  exact h (dite_eq_right hc)

private theorem permValue_permLetter (m : WithZero (Equiv.Perm (Fin 5))) :
    permValue (permLetter m) = m := by
  induction m using WithZero.recZeroCoe with
  | zero =>
    refine dite_eq_right fun ⟨σ, h⟩ => ?_
    have := congrFun h (finProdFinEquiv (σ 0, 0))
    simp [permLetter, matrixLetter, permutationAdjacency] at this
  | coe σ => exact permValue_letter σ

private theorem ofFn_eq_permWord_iff {k : ℕ} (T : BitString (k * (5 * 5)))
    (τ : Fin k → Equiv.Perm (Fin 5)) :
    List.ofFn T = permWord (List.ofFn τ) ↔
      ∀ i, BitString.block T i = matrixLetter (permutationAdjacency (τ i)) := by
  rw [permWord, List.map_ofFn, matrixWord_ofFn, List.ofFn_inj, Equiv.eq_symm_apply,
    BitString.blocksEquiv_apply, funext_iff]
  rfl

private theorem chunkProd_permValue {k : ℕ} (T : BitString (k * (5 * 5)))
    (τ : Fin k → Equiv.Perm (Fin 5))
    (h : ∀ i, BitString.block T i = matrixLetter (permutationAdjacency (τ i))) :
    chunkProd permValue T = ((List.ofFn τ).prod : WithZero (Equiv.Perm (Fin 5))) := by
  have : (List.ofFn fun i => permValue (BitString.block T i)) =
      (List.ofFn τ).map WithZero.coeMonoidHom := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => by rw [h i, permValue_letter]; rfl)
  rw [chunkProd, this, ← map_list_prod]
  rfl

/-- A word of `k + 1` letters is in the word problem exactly when its first letter and the product
of the others are the same permutation. -/
private theorem append_mem_wordProblemS5_iff {k : ℕ} (a : BitString (5 * 5))
    (T : BitString (k * (5 * 5))) :
    List.ofFn (Fin.append a T) ∈ wordProblemS5 ↔
      permValue a ≠ 0 ∧ permValue a = chunkProd permValue T := by
  constructor
  · intro hmem
    obtain ⟨ms, h⟩ := mem_wordProblemS5_iff.1 hmem
    have hsplit : permWord (ms.prod :: ms) =
        List.ofFn (matrixLetter (permutationAdjacency ms.prod)) ++ permWord ms := rfl
    rw [List.ofFn_fin_append, hsplit] at h
    obtain ⟨ha, hT⟩ := List.append_inj h (by simp)
    have hlen : ms.length = k := by
      have := congrArg List.length hT
      simp only [List.length_ofFn, permWord, length_matrixWord, List.length_map] at this
      omega
    subst hlen
    have hblocks :=
      (ofFn_eq_permWord_iff T ms.get).1 (hT.trans (congrArg permWord (List.ofFn_get ms).symm))
    rw [List.ofFn_injective ha, permValue_letter, chunkProd_permValue T ms.get hblocks,
      List.ofFn_get]
    exact ⟨WithZero.coe_ne_zero, rfl⟩
  · rintro ⟨h₀, h₁⟩
    obtain ⟨σ, rfl⟩ := exists_of_permValue_ne_zero h₀
    rw [permValue_letter] at h₁
    have hblock (i : Fin k) : ∃ τ, BitString.block T i = matrixLetter (permutationAdjacency τ) := by
      refine exists_of_permValue_ne_zero fun h => ?_
      have : chunkProd permValue T = 0 := List.prod_eq_zero (List.mem_ofFn.2 ⟨i, h⟩)
      exact WithZero.coe_ne_zero (h₁.trans this)
    choose τ hτ using hblock
    rw [chunkProd_permValue T τ hτ, WithZero.coe_inj] at h₁
    refine mem_wordProblemS5_iff.2 ⟨List.ofFn τ, ?_⟩
    rw [List.ofFn_fin_append, (ofFn_eq_permWord_iff T τ).2 hτ, h₁]
    rfl

private theorem exists_pureReduction_wordProblemS5 :
    ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ n : ℕ, ∃ c : Circuit oracleSignature n 1,
      c.depth ≤ ⌊(A : ℝ) / ε⌋₊ ∧
      (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
      (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
      c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
      ∀ x, c.eval (oracleInterpretation (productBits permValue permLetter)) x 0 =
        wordProblemS5.slice n x := by
  obtain ⟨A, hA⟩ := exists_pureReduction_chunkProd permValue permLetter permValue_permLetter
  -- The De Morgan circuit comparing the first letter with the code of the product of the others.
  obtain ⟨e, he⟩ := Interpretation.IsComplete.exists_computes (I := interpretation)
    fun z : BitString (5 * 5 + 5 * 5) => fun _ : Fin 1 =>
      decide (permValue (z ∘ Fin.castAdd _) ≠ 0 ∧
        permValue (z ∘ Fin.castAdd _) = permValue (z ∘ Fin.natAdd _))
  refine ⟨A + e.depth + 1, fun ε hε hε1 => ?_⟩
  obtain ⟨C, hC⟩ := hA ε hε hε1
  refine ⟨max C 0 + (e.mapOp toOracle).program.cost OracleOp.arity, fun n => ?_⟩
  by_cases hn : ∃ k, n = 5 * 5 + k * (5 * 5)
  swap
  · refine exists_circuit_of_forall_notMem (Nat.le_floor ?_) (fun x hx => hn ?_) (by positivity)
    · rw [Nat.cast_one, le_div_iff₀ hε]
      push_cast
      have : (0 : ℝ) ≤ A + e.depth := by positivity
      linarith
    · obtain ⟨ms, h⟩ := mem_wordProblemS5_iff.1 hx
      refine ⟨ms.length, ?_⟩
      have := congrArg List.length h
      simp only [List.length_ofFn, permWord, length_matrixWord, List.length_map,
        List.length_cons] at this
      omega
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨c, hd, hw, hq, ha, hc⟩ := hC k
  obtain ⟨d, hdef⟩ : ∃ d : Circuit oracleSignature (5 * 5 + k * (5 * 5)) 1,
      d = (e.mapOp toOracle).comp
        ((Circuit.wiring oracleSignature (Fin.castAdd (k * (5 * 5)))).append
          (c.comp (Circuit.wiring oracleSignature (Fin.natAdd (5 * 5))))) := ⟨_, rfl⟩
  have hcost (f : OracleOp → ℕ) :
      d.program.cost f = c.program.cost f + (e.mapOp toOracle).program.cost f := by
    rw [hdef]
    simp only [Circuit.cost_program_comp, Circuit.cost_program_append,
      Circuit.cost_program_wiring, Nat.zero_add]
  have h0 (f : OracleOp → ℕ) (hf : ∀ op, f (.base op) = 0) :
      d.program.cost f = c.program.cost f := by
    rw [hcost, cost_mapOp_toOracle_eq_zero _ hf, Nat.add_zero]
  have hk : ((k * (5 * 5) : ℕ) : ℝ) ≤ ((5 * 5 + k * (5 * 5) : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.le_add_left _ _)
  have hn1 : (1 : ℝ) ≤ ((5 * 5 + k * (5 * 5) : ℕ) : ℝ) := Nat.one_le_cast.2 (by omega)
  refine ⟨d, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · have hd' : d.depth ≤ e.depth + ⌊(A : ℝ) / ε⌋₊ := by
      rw [hdef]
      refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add (Circuit.depth_mapOp _).le
        ((Circuit.depth_append_le _ _).trans (max_le ?_ ?_)))
      · rw [Circuit.depth_wiring]
        exact Nat.zero_le _
      · exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, add_zero]; exact hd)
    refine hd'.trans (Nat.le_floor ?_)
    have h₁ := Nat.floor_le (show 0 ≤ (A : ℝ) / ε by positivity)
    have h₂ : (e.depth : ℝ) ≤ (e.depth + 1) / ε := by
      rw [le_div_iff₀ hε]
      have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) e.depth) hε1.le
      linarith
    push_cast
    rw [add_assoc, add_div]
    linarith
  · rw [hcost, Nat.cast_add, add_mul]
    refine add_le_add (hw.trans ?_) (le_mul_of_one_le_right (Nat.cast_nonneg _) hn1)
    exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hk (le_max_right C 0))
  · rw [h0 _ fun _ => rfl]
    refine hq.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (mul_le_mul (le_add_of_nonneg_right
        (Nat.cast_nonneg _)) (Real.rpow_le_rpow (Nat.cast_nonneg _) hk (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)))
  · refine (Program.queryArityAtMost_iff_cost_eq_zero _ _).2 ?_
    rw [h0 _ fun _ => ite_eq_left (Nat.zero_le _)]
    exact (Program.queryArityAtMost_iff_cost_eq_zero _ _).1
      (ha.mono (Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) hk hε.le)))
  · have heval : d.eval (oracleInterpretation (productBits permValue permLetter)) x 0 =
        decide (permValue (x ∘ Fin.castAdd _) ≠ 0 ∧
          permValue (x ∘ Fin.castAdd _) = chunkProd permValue (x ∘ Fin.natAdd (5 * 5))) := by
      have hl : (Fin.append (x ∘ Fin.castAdd (k * (5 * 5)))
          (permLetter (chunkProd permValue (x ∘ Fin.natAdd (5 * 5))))) ∘ Fin.castAdd (5 * 5) =
          x ∘ Fin.castAdd _ := funext fun i => Fin.append_left _ _ i
      have hr : (Fin.append (x ∘ Fin.castAdd (k * (5 * 5)))
          (permLetter (chunkProd permValue (x ∘ Fin.natAdd (5 * 5))))) ∘ Fin.natAdd (5 * 5) =
          permLetter (chunkProd permValue (x ∘ Fin.natAdd (5 * 5))) :=
        funext fun i => Fin.append_right _ _ i
      rw [hdef, Circuit.eval_comp, Circuit.eval_mapOp (I := interpretation), he,
        Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_wiring, hc]
      dsimp only
      rw [hl, hr, permValue_permLetter]
    rw [heval, Bool.eq_iff_iff, decide_eq_true_iff, Language.slice_eq_true_iff,
      ← append_mem_wordProblemS5_iff]
    rw [show Fin.append (x ∘ Fin.castAdd (k * (5 * 5))) (x ∘ Fin.natAdd (5 * 5)) = x from
      Fin.append_castAdd_natAdd]

/-- **The word problem over `S₅`**, the `WS5` item of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet, Appendix A.2,
p. 52; Section 2.5, Definition 11, p. 13], after [AllenderKoucky2010, Proposition 7]. There is an
`A` such that for every `β` in `(0, 1)` there is a `C` such that `wordProblemS5` is in
`[C n ^ (1 - β), n ^ β, A / β]` for pure oracle circuits of depth at most `A / β` with at most
`C n` wires, all bounds rounded down. Pure circuits use AND and OR of fan-in two, NOT and oracle
gates; they are particular constant-depth threshold circuits, the source's `TC⁰`. -/
theorem localPureClass_wordProblemS5 :
    ∃ A : ℕ, ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ,
      LocalPureClass ⌊(A : ℝ) / β⌋₊
        (fun n => ⌊C * (n : ℝ) ^ (1 - β)⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)
        (fun _ => ⌊(A : ℝ) / β⌋₊) (fun n => ⌊C * n⌋₊) wordProblemS5 wordProblemS5ᶜ := by
  obtain ⟨A, hA⟩ := exists_pureReduction_wordProblemS5
  exact ⟨A, localPureClass_of_exists_circuit hA⟩

/-! ### Connectivity in graphs of width five -/

/-- The `5 × 5` Boolean matrices, to be multiplied over `(OR, AND)`. -/
private structure Layer where
  adj : Matrix (Fin 5) (Fin 5) Bool

private instance : Monoid Layer where
  mul A B := ⟨boolMul A.adj B.adj⟩
  one := ⟨Matrix.of fun i j => decide (i = j)⟩
  mul_assoc A B C := congrArg Layer.mk <| Matrix.ext fun i j => by
    change boolMul (boolMul A.adj B.adj) C.adj i j = boolMul A.adj (boolMul B.adj C.adj) i j
    rw [Bool.eq_iff_iff]
    simp only [boolMul_apply]
    exact ⟨fun ⟨k, ⟨l, h₁, h₂⟩, h₃⟩ => ⟨l, h₁, k, h₂, h₃⟩,
      fun ⟨l, h₁, k, h₂, h₃⟩ => ⟨k, ⟨l, h₁, h₂⟩, h₃⟩⟩
  one_mul A := congrArg Layer.mk <| Matrix.ext fun i j => by
    change boolMul (Matrix.of fun i j => decide (i = j)) A.adj i j = A.adj i j
    rw [Bool.eq_iff_iff, boolMul_apply]
    simp
  mul_one A := congrArg Layer.mk <| Matrix.ext fun i j => by
    change boolMul A.adj (Matrix.of fun i j => decide (i = j)) i j = A.adj i j
    rw [Bool.eq_iff_iff, boolMul_apply]
    simp

/-- The matrix a letter writes. -/
private def layerValue (a : BitString (5 * 5)) : Layer :=
  ⟨Matrix.of fun i j => a (finProdFinEquiv (i, j))⟩

private def layerLetter (A : Layer) : BitString (5 * 5) := matrixLetter A.adj

private theorem layerValue_layerLetter (A : Layer) : layerValue (layerLetter A) = A :=
  congrArg Layer.mk <| Matrix.ext fun i j => by simp [matrixLetter, layerLetter]

private theorem matrixLetter_layerValue (a : BitString (5 * 5)) :
    matrixLetter (layerValue a).adj = a := by
  funext p
  simp [matrixLetter, layerValue]

private theorem adj_prod (As : List Layer) :
    As.prod.adj = (As.map Layer.adj).foldr boolMul (Matrix.of fun i j => decide (i = j)) := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    rw [List.prod_cons, List.map_cons, List.foldr_cons, ← ih]
    rfl

private theorem ofFn_mem_w5STConn_iff (s t : Fin 5) {k : ℕ} (x : BitString (k * (5 * 5))) :
    List.ofFn x ∈ w5STConn s t ↔ (chunkProd layerValue x).adj s t = true := by
  have h : List.ofFn x =
      matrixWord (List.ofFn fun i => (layerValue (BitString.block x i)).adj) := by
    rw [matrixWord_ofFn]
    simp only [matrixLetter_layerValue, BitString.blocksEquiv_symm_block]
  rw [h, matrixWord_mem_w5STConn_iff, chunkProd, adj_prod, List.map_ofFn]
  rfl

private theorem exists_pureReduction_w5STConn (s t : Fin 5) :
    ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ n : ℕ, ∃ c : Circuit oracleSignature n 1,
      c.depth ≤ ⌊(A : ℝ) / ε⌋₊ ∧
      (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
      (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
      c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
      ∀ x, c.eval (oracleInterpretation (productBits layerValue layerLetter)) x 0 =
        (w5STConn s t).slice n x := by
  obtain ⟨A, hA⟩ := exists_pureReduction_chunkProd layerValue layerLetter layerValue_layerLetter
  refine ⟨A + 1, fun ε hε hε1 => ?_⟩
  obtain ⟨C, hC⟩ := hA ε hε hε1
  refine ⟨max C 0, fun n => ?_⟩
  by_cases hn : ∃ k, n = k * (5 * 5)
  swap
  · refine exists_circuit_of_forall_notMem (Nat.le_floor ?_) (fun x hx => hn ?_)
      (le_max_right C 0)
    · rw [Nat.cast_one, le_div_iff₀ hε]
      push_cast
      have : (0 : ℝ) ≤ A := by positivity
      linarith
    · obtain ⟨As, h, -⟩ := mem_w5STConn_iff.1 hx
      refine ⟨As.length, ?_⟩
      simpa using congrArg List.length h
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨c, hd, hw, hq, ha, hc⟩ := hC k
  have hcost (f : OracleOp → ℕ) :
      ((Circuit.wiring oracleSignature fun _ : Fin 1 => finProdFinEquiv (s, t)).comp c).program.cost
        f = c.program.cost f := by
    simp only [Circuit.cost_program_comp, Circuit.cost_program_wiring, Nat.add_zero]
  refine ⟨(Circuit.wiring oracleSignature fun _ => finProdFinEquiv (s, t)).comp c, ?_, ?_, ?_, ?_,
    fun x => ?_⟩
  · refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, zero_add]
    refine hd.trans (Nat.floor_mono (div_le_div_of_nonneg_right ?_ hε.le))
    exact Nat.cast_le.2 (Nat.le_succ A)
  · rw [hcost]
    exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _))
  · rw [hcost]
    exact hq.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · refine (Program.queryArityAtMost_iff_cost_eq_zero _ _).2 ?_
    rw [hcost]
    exact (Program.queryArityAtMost_iff_cost_eq_zero _ _).1 ha
  · rw [Circuit.eval_comp, Circuit.eval_wiring, Bool.eq_iff_iff, Language.slice_eq_true_iff,
      ofFn_mem_w5STConn_iff, hc]
    simp [layerLetter, matrixLetter]

/-- **Connectivity in graphs of width five**, the `W5-STCONN` item of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet, Appendix A.2,
p. 52; Section 2.5, Definition 11, p. 13], after [AllenderKoucky2010, Proposition 9]. There is an
`A` such that for every `β` in `(0, 1)` there is a `C` such that `w5STConn s t` is in
`[C n ^ (1 - β), n ^ β, A / β]` for pure oracle circuits of depth at most `A / β` with at most
`C n` wires, all bounds rounded down. -/
theorem localPureClass_w5STConn (s t : Fin 5) :
    ∃ A : ℕ, ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ,
      LocalPureClass ⌊(A : ℝ) / β⌋₊
        (fun n => ⌊C * (n : ℝ) ^ (1 - β)⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)
        (fun _ => ⌊(A : ℝ) / β⌋₊) (fun n => ⌊C * n⌋₊) (w5STConn s t) (w5STConn s t)ᶜ := by
  obtain ⟨A, hA⟩ := exists_pureReduction_w5STConn s t
  exact ⟨A, localPureClass_of_exists_circuit hA⟩

end Cslib.Circuits.Boolean
