/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalPure
public import CslibFrontier.Computability.Complexity.Problems.WordProblem
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Computability.Circuit.ReplicationDepth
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
* The reductions are stated for `0 < ε < 1`, the range of Allender and Koucký. The local classes for
  `β ≥ 1` need no reduction: one oracle gate reads the whole input. At `β = 1` this meets the
  printed bounds. For `β > 1` the printed `O(n ^ (1 - β))` oracle gates are below one for large `n`
  and the printed depth `O(1/β)` is below one for large `β`; both, and the adaptivity, are read as
  at least one. Read literally, no oracle gate would be left, which would put these `NC¹`-complete
  problems in constant depth with `O(n)` wires. The circuit for the whole matrix product is stated
  for `0 < ε < 1` only.

## Main definitions

* `Cslib.Circuits.Boolean.chunkProd`: the product of the letters of a word.
* `Cslib.Circuits.Boolean.productBits`: the oracle answering the bits of such products.
* `Cslib.Circuits.Boolean.w5STConnBits`: that oracle for products of `5 × 5` Boolean matrices over
  `(OR, AND)`, the bits of the functional version of `W5-STCONN`.

## Main results

* `Cslib.Circuits.Boolean.exists_pureReduction_chunkProd`: Proposition 7 of Allender and Koucký,
  nonuniformly, with the number of oracle gates.
* `Cslib.Circuits.Boolean.localPureClass_wordProblemS5`,
  `Cslib.Circuits.Boolean.localPureClass_w5STConn`: the word problem over `S₅` and `s`–`t`
  connectivity in graphs of width five are in these local classes, for `β` in `(0, 1)`.
* `Cslib.Circuits.Boolean.localPureClass_wordProblemS5_of_one_le`,
  `Cslib.Circuits.Boolean.localPureClass_w5STConn_of_one_le`: the same for `β ≥ 1`.
* `Cslib.Circuits.Boolean.exists_pureReduction_w5STConnProduct`: Proposition 9 of Allender and
  Koucký, nonuniformly: the whole product of a sequence of `5 × 5` Boolean matrices, within the
  same bounds.
* `Cslib.Circuits.Boolean.ofFn_append_mem_w5STConnBits_iff`: a query to `w5STConnBits` for entry
  `(s, t)` asks for membership in `w5STConn s t`.

## References

* [E. Allender and M. Koucký, *Amplifying lower bounds by means of
  self-reducibility*][AllenderKoucky2010]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity
open Cslib.Circuits.Linear (boolMul boolMul_assoc one_boolMul boolMul_one)

section Monoid

variable {M : Type*} [Monoid M] {n b k w : ℕ}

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

private theorem ofFn_val_eq_map_range {α : Type*} (F : ℕ → α) (k : ℕ) :
    (List.ofFn fun i : Fin k => F i) = (List.range k).map F :=
  List.ext_getElem (by simp) fun i _ _ => by simp

/-- The sources of block `i` of `b` letters of a word of `L` letters padded with the letter `e`. -/
private def blockSource (e : BitString w) (L b i : ℕ) : Fin (b * w) → Fin (L * w) ⊕ Bool :=
  fun p => paddedSource e L (i * b + (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

private theorem chunkProd_substitute_blockSource (val : BitString w → M) (e : BitString w)
    (L b i : ℕ) (x : BitString (L * w)) :
    chunkProd val (substitute (blockSource e L b i) x) =
      ((List.range b).map fun j => val (substitute (paddedSource e L (i * b + j)) x)).prod := by
  have : substitute (blockSource e L b i) x =
      BitString.blocksEquiv.symm fun j : Fin b => substitute (paddedSource e L (i * b + j)) x :=
    rfl
  rw [this, chunkProd, BitString.block_blocksEquiv_symm,
    ofFn_val_eq_map_range fun j => val (substitute (paddedSource e L (i * b + j)) x)]

/-- Padding with a letter for `1` keeps the product. -/
private theorem prod_range_padded (val : BitString w → M) {e : BitString w} (he : val e = 1)
    {L K : ℕ} (x : BitString (L * w)) (hK : L ≤ K) :
    ((List.range K).map fun m => val (substitute (paddedSource e L m) x)).prod =
      chunkProd val x := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [chunkProd, ← ofFn_val_eq_map_range fun m => val (substitute (paddedSource e L m) x)]
    simp only [substitute_paddedSource_of_lt, Fin.is_lt]
  | succ K hK ih => rw [List.prod_range_succ, ih, substitute_paddedSource_of_le e hK, he, mul_one]

/-- Multiplying `k` blocks of `b` letters multiplies the `k b` letters. -/
private theorem prod_range_mul (q : ℕ → M) (k b : ℕ) :
    ((List.range k).map fun i => ((List.range b).map fun j => q (i * b + j)).prod).prod =
      ((List.range (k * b)).map q).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.prod_range_succ, ih, Nat.succ_mul, List.range_add, List.map_append, List.prod_append,
      List.map_map]
    rfl

/-- **Copies of a block circuit on sources.** Some oracle circuit runs `k` disjoint copies of `B`,
the `i`-th on the inputs and constants selected by `ρ i`. It is at most one level deeper than `B`
and, under every weight that vanishes on the constant gates, costs `k` times what `B` costs. -/
private theorem exists_copiesCircuit (B : Circuit oracleSignature b w)
    (ρ : Fin k → Fin b → Fin n ⊕ Bool) :
    ∃ c : Circuit oracleSignature n (k * w),
      (∀ O x i, BitString.block (c.eval (oracleInterpretation O) x) i =
        B.eval (oracleInterpretation O) (substitute (ρ i) x)) ∧
      c.depth ≤ B.depth + 1 ∧
        ∀ f : OracleOp → ℕ, (∀ v, f (.base (.const v)) = 0) →
          c.program.cost f = k * B.program.cost f := by
  obtain ⟨s, hs, hsd, hsc⟩ := exists_sourceCircuit fun t : Fin (k * b) =>
    ρ (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  refine ⟨(B.replicate k).comp s, fun O x i => ?_, ?_, fun f hf => ?_⟩
  · funext j
    rw [BitString.block_apply, Circuit.eval_comp, Circuit.eval_replicate_apply, hs]
    refine congrFun (congrArg _ (funext fun t => ?_)) j
    simp [BitString.block, substitute]
  · exact (Circuit.depth_comp_le _ _).trans (Nat.add_le_add (Circuit.depth_replicate_le B k) hsd)
  · rw [Circuit.cost_program_comp, hsc f hf, Circuit.cost_program_replicate, Nat.zero_add]

/-- **A tree of block circuits.** If `B` computes the product of `b ≥ 2` letters under the oracle,
then the product of `L ≤ b ^ (t + 1)` letters is computed by `t + 1` levels made of `N` copies of
`B`, where `b N ≤ 2 L + (2 t + 1) b`. -/
private theorem exists_blockTree (val : BitString w → M) {code : M → BitString w}
    (hcode : ∀ m, val (code m) = m) (hb : 2 ≤ b) (O : Language Bool)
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
    obtain ⟨s, hs, hsd, hsc⟩ := exists_sourceCircuit (blockSource (code 1) L b 0)
    refine ⟨B.comp s, fun x => ?_, (Circuit.depth_comp_le _ _).trans (by omega), 1, by omega,
      fun f hf => by rw [Circuit.cost_program_comp, hsc f hf, Nat.zero_add, Nat.one_mul]⟩
    rw [Circuit.eval_comp, hB, hs, chunkProd_substitute_blockSource]
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [prod_range_padded val (hcode 1) x hL]
  | succ t ih =>
    intro L hL
    obtain ⟨k, hk, hLk, hkL⟩ : ∃ k, k ≤ b ^ (t + 1) ∧ L ≤ k * b ∧ b * k ≤ L + b := by
      refine ⟨min (L / b + 1) (b ^ (t + 1)), min_le_right _ _, ?_,
        (Nat.mul_le_mul_left b (min_le_left _ _)).trans
          (Nat.add_le_add_right (Nat.mul_div_le _ _) _)⟩
      rcases min_choice (L / b + 1) (b ^ (t + 1)) with h | h <;> rw [h]
      · rw [Nat.mul_comm]
        exact (Nat.lt_mul_div_succ L (by omega)).le
      · rwa [← pow_succ]
    obtain ⟨s, hs, hsd, hsc⟩ :=
      exists_copiesCircuit B fun i : Fin k => blockSource (code 1) L b i
    obtain ⟨c, hc, hcd, N, hN, hcc⟩ := ih k hk
    refine ⟨c.comp s, fun x => ?_, ?_, N + k, ?_, fun f hf => ?_⟩
    · have hblock (i : Fin k) : val (BitString.block (s.eval (oracleInterpretation O) x) i) =
          ((List.range b).map fun j =>
            val (substitute (paddedSource (code 1) L (i * b + j)) x)).prod := by
        rw [hs, hB, hcode, chunkProd_substitute_blockSource]
      rw [Circuit.eval_comp, hc]
      refine congrArg code ?_
      rw [chunkProd, funext hblock, ofFn_val_eq_map_range fun i => ((List.range b).map fun j =>
          val (substitute (paddedSource (code 1) L (i * b + j)) x)).prod,
        prod_range_mul fun m => val (substitute (paddedSource (code 1) L m) x),
        prod_range_padded val (hcode 1) x hLk]
    · exact (Circuit.depth_comp_le _ _).trans
        ((Nat.add_le_add hcd hsd).trans_eq (Nat.succ_mul _ _).symm)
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
  -- a block of height `r` multiplies `2 ^ r` letters, with one oracle gate for each bit
  obtain ⟨A, hA⟩ := exists_pureCircuit_of_blocks (O := productBits val code) (s := 2 * w) (K := 2)
    (m := fun r => 2 ^ r * w) (q := fun r => w + 2 ^ r * w) (fun _ y => code (chunkProd val y))
    (fun _ j => Fin.append (fun i => .inr (decide (i = j))) Sum.inl)
    (fun r y j => by
      refine (congrArg _ (funext fun p => ?_)).trans (slice_productBits val code j y)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) p <;> simp [substitute])
    (fun r => by
      have := Nat.le_mul_of_pos_left w (Nat.two_pow_pos r)
      rw [show 2 * w * 2 ^ r = 2 ^ r * w + 2 ^ r * w by ring]
      omega)
    (fun _ => 0) fun _ _ => rfl
  refine ⟨A, fun ε hε hε1 => ?_⟩
  obtain ⟨hA1, C, hC0, hC⟩ := hA ε hε hε1
  refine ⟨C, fun L => ?_⟩
  rcases Nat.eq_zero_or_pos (L * w) with hn | hn
  · obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := exists_pureCircuit_const (n := L * w) (productBits val code)
      hA1 (code 1) (ε := ε) hC0
    refine ⟨c, h₁, h₂, h₃, h₄, fun x => ?_⟩
    rcases Nat.mul_eq_zero.1 hn with rfl | rfl
    · simp [h₅, chunkProd]
    · exact funext fun j => j.elim0
  have hw : 0 < w := Nat.pos_of_mul_pos_left hn
  refine hC _ _ (fun c => ∀ x, c.eval (oracleInterpretation (productBits val code)) x =
    code (chunkProd val x)) hn fun h t hh hnt B hB D hBD => ?_
  have hL : L ≤ (2 ^ h) ^ (t + 1) := by
    refine (Nat.le_mul_of_pos_right L hw).trans (hnt.trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ t.le_succ)
  obtain ⟨c, hc, hcd, N, hN, hcc⟩ := exists_blockTree val hcode
    (Nat.le_self_pow hh.ne' 2) _ (B h) (hB h) t L hL
  refine ⟨c, hc, (hcd.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hBD h le_rfl) 1))).trans
    (Nat.le_add_right _ _), N, hN.trans ?_, fun f hf M hM => ?_⟩
  · rw [Nat.mul_add, show 2 * ((t + 1) * 2 ^ h) = (2 * t + 1) * 2 ^ h + 2 ^ h by ring]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right L hw))
      (Nat.le_add_right _ _)
  · rw [hcc f hf, Nat.mul_zero, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (hM h le_rfl)

/-- **Languages read off a product.** Suppose the words of `L` have `p + k w` bits, and membership
of such a word is a De Morgan function `G` of its first `p` bits and of the product of its `k`
letters. Then `L` reduces to the product oracle within the bounds of the pure reductions. -/
private theorem exists_pureReduction_of_readOff (val : BitString w → M) (code : M → BitString w)
    (hcode : ∀ m, val (code m) = m) {p : ℕ} (G : BitString (p + w) → Bool) (L : Language Bool)
    (hlen : ∀ z ∈ L, ∃ k, z.length = p + k * w)
    (hG : ∀ k (x : BitString (p + k * w)), L.slice _ x =
      G (Fin.append (x ∘ Fin.castAdd (k * w)) (code (chunkProd val (x ∘ Fin.natAdd p))))) :
    ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ n : ℕ, ∃ c : Circuit oracleSignature n 1,
      c.depth ≤ ⌊(A : ℝ) / ε⌋₊ ∧
      (c.program.cost OracleOp.arity : ℝ) ≤ C * n ∧
      (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
      c.QueryArityAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
      ∀ x, c.eval (oracleInterpretation (productBits val code)) x 0 = L.slice n x := by
  obtain ⟨A, hA⟩ := exists_pureReduction_chunkProd val code hcode
  obtain ⟨E, hE, hE0⟩ := exists_deMorganCircuit fun (z : BitString (p + w)) (_ : Fin 1) => G z
  refine ⟨A + E.depth + 1, fun ε hε hε1 => ?_⟩
  obtain ⟨C, hC⟩ := hA ε hε hε1
  have hA1 : 1 ≤ ⌊((A + E.depth + 1 : ℕ) : ℝ) / ε⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ hε]
    push_cast
    linarith [(A.cast_nonneg : (0 : ℝ) ≤ A), (E.depth.cast_nonneg : (0 : ℝ) ≤ E.depth)]
  have hC0 : 0 ≤ max C 0 + (E.program.cost OracleOp.arity : ℝ) := by positivity
  refine ⟨max C 0 + E.program.cost OracleOp.arity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := exists_pureCircuit_const (n := 0) (productBits val code)
      hA1 (fun _ : Fin 1 => L.slice 0 Fin.elim0) (ε := ε) hC0
    exact ⟨c, h₁, h₂, h₃, h₄, fun x => by rw [h₅, Subsingleton.elim x Fin.elim0]⟩
  by_cases hk : ∃ k, n = p + k * w
  swap
  · exact exists_circuit_of_forall_notMem hA1 (fun x hx => hk (by simpa using hlen _ hx)) hC0
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨c, hd, hw, hq, ha, hc⟩ := hC k
  obtain ⟨d, hdef⟩ : ∃ d : Circuit oracleSignature (p + k * w) 1,
      d = E.comp ((Circuit.wiring oracleSignature (Fin.castAdd (k * w))).append
        (c.comp (Circuit.wiring oracleSignature (Fin.natAdd p)))) := ⟨_, rfl⟩
  have hcost (f : OracleOp → ℕ) : d.program.cost f = c.program.cost f + E.program.cost f := by
    rw [hdef]
    simp only [Circuit.cost_program_comp, Circuit.cost_program_append,
      Circuit.cost_program_wiring, Nat.zero_add]
  have h0 (f : OracleOp → ℕ) (hf : ∀ op, f (.base op) = 0) :
      d.program.cost f = c.program.cost f := by rw [hcost, hE0 f hf, Nat.add_zero]
  have hkn : ((k * w : ℕ) : ℝ) ≤ ((p + k * w : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_add_left _ _)
  refine ⟨d, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · have hd' : d.depth ≤ E.depth + ⌊(A : ℝ) / ε⌋₊ := by
      rw [hdef]
      refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left
        ((Circuit.depth_append_le _ _).trans (max_le (by simp [Circuit.depth_wiring])
          ((Circuit.depth_comp_le _ _).trans (by simpa [Circuit.depth_wiring] using hd)))) _)
    refine hd'.trans (Nat.le_floor ?_)
    have h₁ := (le_div_iff₀ hε).1 (Nat.floor_le (show 0 ≤ (A : ℝ) / ε by positivity))
    have h₂ := mul_le_of_le_one_right (E.depth.cast_nonneg : (0 : ℝ) ≤ E.depth) hε1.le
    rw [le_div_iff₀ hε]
    push_cast
    linarith
  · rw [hcost, Nat.cast_add, add_mul]
    exact add_le_add (hw.trans (mul_le_mul (le_max_left _ _) hkn (Nat.cast_nonneg _)
      (le_max_right _ _))) (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 hn))
  · rw [h0 _ fun _ => rfl]
    exact hq.trans (mul_le_mul
      ((le_max_left C 0).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hkn (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hC0)
  · refine (Program.queryArityAtMost_iff_cost_eq_zero _ _).2 ?_
    rw [h0 _ fun _ => ite_eq_left (Nat.zero_le _)]
    exact (Program.queryArityAtMost_iff_cost_eq_zero _ _).1
      (ha.mono (Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) hkn hε.le)))
  · rw [hG, hdef, Circuit.eval_comp, hE, Circuit.eval_append, Circuit.eval_comp,
      Circuit.eval_wiring, Circuit.eval_wiring, hc]

end Monoid

/-! ### The word problem over `S₅` -/

/-- The permutation whose matrix a letter writes, and zero for the other letters. -/
private noncomputable def permValue : BitString (5 * 5) → WithZero (Equiv.Perm (Fin 5)) :=
  Function.extend (fun σ => matrixLetter (permutationAdjacency σ)) (fun σ => σ) 0

/-- The letter of a permutation, and the letter without any set bit for zero. -/
private def permLetter : WithZero (Equiv.Perm (Fin 5)) → BitString (5 * 5) :=
  WithZero.recZeroCoe (fun _ => false) fun σ => matrixLetter (permutationAdjacency σ)

private theorem permValue_letter (σ : Equiv.Perm (Fin 5)) :
    permValue (matrixLetter (permutationAdjacency σ)) = σ :=
  (matrixLetter_injective.comp permutationAdjacency_injective).extend_apply _ _ σ

private theorem exists_of_permValue_ne_zero {a : BitString (5 * 5)} (h : permValue a ≠ 0) :
    ∃ σ, a = matrixLetter (permutationAdjacency σ) := by
  by_contra hc
  exact h (Function.extend_apply' _ _ _ fun ⟨σ, hσ⟩ => hc ⟨σ, hσ.symm⟩)

private theorem permValue_permLetter (m : WithZero (Equiv.Perm (Fin 5))) :
    permValue (permLetter m) = m := by
  induction m using WithZero.recZeroCoe with
  | zero =>
    refine Function.extend_apply' _ _ _ fun ⟨σ, h⟩ => ?_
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

/-- **The word problem over `S₅`**, the `WS5` item of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet, Appendix A.2,
p. 52; Section 2.5, Definition 11, pp. 13–14], after [AllenderKoucky2010, Proposition 7]. There
is an `A` such that for every `β` in `(0, 1)` there is a `C` such that `wordProblemS5`
is in `[C n ^ (1 - β), n ^ β, A / β]` for pure oracle circuits of depth at most `A / β` with at
most `C n` wires, all bounds rounded down. Pure circuits use AND and OR of fan-in two, NOT and
oracle gates; they are particular constant-depth threshold circuits, the source's `TC⁰`. The
proposition prints every `β > 0`; `localPureClass_wordProblemS5_of_one_le` has `β ≥ 1`. -/
theorem localPureClass_wordProblemS5 :
    ∃ A : ℕ, ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ,
      LocalPureClass ⌊(A : ℝ) / β⌋₊
        (fun n => ⌊C * (n : ℝ) ^ (1 - β)⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)
        (fun _ => ⌊(A : ℝ) / β⌋₊) (fun n => ⌊C * n⌋₊) wordProblemS5 wordProblemS5ᶜ := by
  -- compare the first letter with the code of the product of the others
  obtain ⟨A, hA⟩ := exists_pureReduction_of_readOff permValue permLetter permValue_permLetter
    (p := 5 * 5) (fun z => decide (permValue (z ∘ Fin.castAdd _) ≠ 0 ∧
      permValue (z ∘ Fin.castAdd _) = permValue (z ∘ Fin.natAdd _))) wordProblemS5
    (fun z hz => by
      obtain ⟨ms, rfl⟩ := mem_wordProblemS5_iff.1 hz
      refine ⟨ms.length, ?_⟩
      simp only [permWord, length_matrixWord, List.length_map, List.length_cons]
      omega)
    fun k x => by
      have hl (a b : BitString (5 * 5)) : Fin.append a b ∘ Fin.castAdd (5 * 5) = a :=
        funext (Fin.append_left a b)
      have hr (a b : BitString (5 * 5)) : Fin.append a b ∘ Fin.natAdd (5 * 5) = b :=
        funext (Fin.append_right a b)
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, decide_eq_true_iff, hl, hr,
        permValue_permLetter, ← append_mem_wordProblemS5_iff,
        show Fin.append (x ∘ Fin.castAdd (k * (5 * 5))) (x ∘ Fin.natAdd (5 * 5)) = x from
          Fin.append_castAdd_natAdd]
  exact ⟨A, localPureClass_of_exists_circuit hA⟩

/-- **The word problem over `S₅` for `β ≥ 1`**, the rest of the range `β > 0` printed in
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet].
The language `wordProblemS5` is in `[1, n ^ β, 1]` for pure oracle circuits of depth at most one
with at most `n` wires, by one oracle gate on the whole input. At `β = 1` this meets the printed
bounds. For `β > 1` the printed number of oracle gates `O(n ^ (1 - β))`, and for large `β` the
printed depth and adaptivity `O(1/β)`, are below one and are read as at least one. -/
theorem localPureClass_wordProblemS5_of_one_le {β : ℝ} (hβ : 1 ≤ β) :
    LocalPureClass 1 (fun _ => 1) (fun n => ⌊(n : ℝ) ^ β⌋₊) (fun _ => 1) (fun n => n)
      wordProblemS5 wordProblemS5ᶜ :=
  localPureClass_of_one_le _ hβ

/-! ### Connectivity in graphs of width five -/

/-- The `5 × 5` Boolean matrices, to be multiplied over `(OR, AND)`. -/
private structure Layer where
  adj : Matrix (Fin 5) (Fin 5) Bool

private instance : Monoid Layer where
  mul A B := ⟨boolMul A.adj B.adj⟩
  one := ⟨Matrix.of fun i j => decide (i = j)⟩
  mul_assoc A B C := congrArg Layer.mk (boolMul_assoc A.adj B.adj C.adj)
  one_mul A := congrArg Layer.mk (one_boolMul A.adj)
  mul_one A := congrArg Layer.mk (boolMul_one A.adj)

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

/-- **Connectivity in graphs of width five**, the `W5-STCONN` item of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet, Appendix A.2,
p. 52; Section 2.5, Definition 11, pp. 13–14], after [AllenderKoucky2010, Proposition 9]. There
is an `A` such that for every `β` in `(0, 1)` there is a `C` such that `w5STConn s t`
is in `[C n ^ (1 - β), n ^ β, A / β]` for pure oracle circuits of depth at most `A / β` with at
most `C n` wires, all bounds rounded down. The source's problem outputs the whole
product; this is one language for each entry `(s, t)`, and `exists_pureReduction_w5STConnProduct`
computes the whole product. The proposition prints every `β > 0`;
`localPureClass_w5STConn_of_one_le` has `β ≥ 1`. -/
theorem localPureClass_w5STConn (s t : Fin 5) :
    ∃ A : ℕ, ∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ,
      LocalPureClass ⌊(A : ℝ) / β⌋₊
        (fun n => ⌊C * (n : ℝ) ^ (1 - β)⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)
        (fun _ => ⌊(A : ℝ) / β⌋₊) (fun n => ⌊C * n⌋₊) (w5STConn s t) (w5STConn s t)ᶜ := by
  -- read bit `(s, t)` of the code of the product
  obtain ⟨A, hA⟩ := exists_pureReduction_of_readOff layerValue layerLetter layerValue_layerLetter
    (p := 0) (fun z => z (Fin.natAdd 0 (finProdFinEquiv (s, t)))) (w5STConn s t)
    (fun z hz => by
      obtain ⟨As, rfl, -⟩ := mem_w5STConn_iff.1 hz
      exact ⟨As.length, by simp⟩)
    fun k x => by
      have hx : List.ofFn x = List.ofFn (x ∘ Fin.natAdd 0) := by
        rw [Fin.natAdd_zero, List.ofFn_congr (Nat.zero_add _)]
        rfl
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hx, ofFn_mem_w5STConn_iff, Fin.append_right]
      simp [layerLetter, matrixLetter]
  exact ⟨A, localPureClass_of_exists_circuit hA⟩

/-- **Connectivity in graphs of width five for `β ≥ 1`**, the rest of the range `β > 0` printed in
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet].
Each language `w5STConn s t` is in `[1, n ^ β, 1]` for pure oracle circuits of depth at most one
with at most `n` wires, by one oracle gate on the whole input. At `β = 1` this meets the printed
bounds. For `β > 1` the printed number of oracle gates `O(n ^ (1 - β))`, and for large `β` the
printed depth and adaptivity `O(1/β)`, are below one and are read as at least one. -/
theorem localPureClass_w5STConn_of_one_le (s t : Fin 5) {β : ℝ} (hβ : 1 ≤ β) :
    LocalPureClass 1 (fun _ => 1) (fun n => ⌊(n : ℝ) ^ β⌋₊) (fun _ => 1) (fun n => n)
      (w5STConn s t) (w5STConn s t)ᶜ :=
  localPureClass_of_one_le _ hβ

/-- **The bits of the functional version of `W5-STCONN`**
[AllenderKoucky2010, Section 2.2, pp. 7–8], as the oracle of its reduction: the product oracle for
matrix letters. A query is `25` bits of which only one is set, selecting an entry `(s, t)`, followed
by the word of a sequence of matrices; the answer is that entry of their product. -/
def w5STConnBits : Language Bool :=
  productBits layerValue layerLetter

/-- The query for entry `(s, t)` of a word is a member exactly when the word is in
`w5STConn s t`. -/
theorem ofFn_append_mem_w5STConnBits_iff (s t : Fin 5) (w : List Bool) :
    List.ofFn (fun i => decide (i = finProdFinEquiv (s, t))) ++ w ∈ w5STConnBits ↔
      w ∈ w5STConn s t := by
  by_cases hw : ∃ (L : ℕ) (x : BitString (L * (5 * 5))), w = List.ofFn x
  · obtain ⟨L, x, rfl⟩ := hw
    rw [w5STConnBits, ← List.ofFn_fin_append, ← Language.slice_eq_true_iff, slice_productBits,
      ofFn_mem_w5STConn_iff]
    simp [layerLetter, matrixLetter]
  · refine iff_of_false (fun h => hw ?_) (fun h => hw ?_)
    · rw [w5STConnBits] at h
      obtain ⟨j, L, x, hq, -⟩ := h
      exact ⟨L, x, (List.append_inj hq (by simp)).2⟩
    · obtain ⟨As, rfl, -⟩ := mem_w5STConn_iff.1 h
      exact ⟨As.length, BitString.blocksEquiv.symm fun i => matrixLetter (As.get i),
        by rw [← matrixWord_ofFn, List.ofFn_get]⟩

/-- **The product of `5 × 5` Boolean matrices over `(OR, AND)` reduces to itself on `n ^ ε`
bits** [AllenderKoucky2010, Proposition 9, ECCC TR08-038 Revision 2, p. 12], nonuniformly and with
the number of oracle gates: the `W5-STCONN` item of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 63, \[AK10\] bullet] with the whole
product as output. There is an `A` such that for every `ε` in `(0, 1)` there is a `C` such that for
every number `k` of matrices, with `n = 25 k` input bits, a pure oracle circuit with `25` outputs
and the oracle `w5STConnBits`, which answers one bit of a product,
- has depth at most `⌊A / ε⌋`,
- has at most `C n` wires,
- has at most `C n ^ (1 - ε)` oracle gates,
- each of fan-in at most `⌊n ^ ε⌋`,
- and writes the letter of the product of the `k` matrices. -/
theorem exists_pureReduction_w5STConnProduct :
    ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ k : ℕ,
      ∃ c : Circuit oracleSignature (k * (5 * 5)) (5 * 5),
        c.depth ≤ ⌊(A : ℝ) / ε⌋₊ ∧
        (c.program.cost OracleOp.arity : ℝ) ≤ C * (k * (5 * 5) : ℕ) ∧
        (c.program.cost OracleOp.queryWeight : ℝ) ≤ C * ((k * (5 * 5) : ℕ) : ℝ) ^ (1 - ε) ∧
        c.QueryArityAtMost ⌊((k * (5 * 5) : ℕ) : ℝ) ^ ε⌋₊ ∧
        ∀ As : Fin k → Matrix (Fin 5) (Fin 5) Bool,
          c.eval (oracleInterpretation w5STConnBits)
              (BitString.blocksEquiv.symm fun i => matrixLetter (As i)) =
            matrixLetter ((List.ofFn As).foldr boolMul (Matrix.of fun i j => decide (i = j))) := by
  obtain ⟨A, hA⟩ := exists_pureReduction_chunkProd layerValue layerLetter layerValue_layerLetter
  refine ⟨A, fun ε hε hε1 => ?_⟩
  obtain ⟨C, hC⟩ := hA ε hε hε1
  refine ⟨C, fun k => ?_⟩
  obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := hC k
  refine ⟨c, h₁, h₂, h₃, h₄, fun As => (h₅ _).trans ?_⟩
  have hadj (M : Matrix (Fin 5) (Fin 5) Bool) : (layerValue (matrixLetter M)).adj = M :=
    congrArg Layer.adj (layerValue_layerLetter ⟨M⟩)
  rw [layerLetter, chunkProd, adj_prod, List.map_ofFn, BitString.block_blocksEquiv_symm]
  simp only [Function.comp_def, hadj]

end Cslib.Circuits.Boolean
