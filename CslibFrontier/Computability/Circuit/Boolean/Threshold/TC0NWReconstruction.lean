/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.WorstCase
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.XorLemma
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth.Closure
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTellBootstrapping
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-depth threshold-circuit Nisan–Wigderson reconstruction

This module gives an original library formalization of a constant-depth (`+18`) `TC⁰`
Nisan–Wigderson reconstruction pipeline for the multilinear low-degree extension + Hadamard +
`k`-fold XOR hardness encoding, built after the techniques of
Babai–Fortnow–Nisan–Wigderson [BabaiFortnowNisanWigderson1993], Yao [Yao1982],
Nisan–Wigderson [NisanWigderson1994], Impagliazzo [Impagliazzo1995],
Shaltiel–Viola [ShaltielViola2010], and Chen–Tell [ChenTell2019] (see also [AroraBarak09],
Chapters 19–20). The specific 4-stage composition, exact additive depth constants (`+6`, `+5`,
`+3`, `+4`, `+18`), and explicit polynomial wire bounds are original to this library rather than
verbatim bounds from those references.

Instead of list-decoding Reed–Muller codes via Berlekamp–Welch linear algebra (which requires
logarithmic depth), we amplify the inner Hadamard-of-LDE encoding with a `k`-fold XOR
(`Cslib.Circuits.Boolean.xorPower`), so every reconstruction stage stays in constant depth:

1. **Stage 1 — Multilinear LDE Lagrange line self-correction
   (`thrComputable_of_approx_truthTableExtension`):** from a `1 / (16 * (ℓ₀ + 1))`-approximate
   evaluator `G` of `truthTableExtension` over `BinaryField w`, line interpolation
   (`Cslib.Code.lagrangeDecode`) with `2 * (ℓ₀ + 1)` fixed directions recovers `f` everywhere on
   the Boolean hypercube at `+6` depth.
2. **Stage 2 — Hadamard unique decoder
   (`exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode`):** from a
   `1 - 1 / (1024 * (ℓ₀ + 1))`-approximate evaluator of `hardnessEncode`, Markov's inequality,
   two-query Hadamard self-correction (`Cslib.BitString.card_filter_selfCorrect_ne_le`), and a
   flat `strictMajority (2 * k_H)` gate recover `G` at `+5` depth and `O(k_H * W + k_H)` wires.
3. **Stage 3 — Threshold-circuit Impagliazzo hard-core + Yao XOR lemma
   (`exists_thrComputable_of_approx_xorPower`):** instantiates the library's abstract
   `exists_hardCoreMeasure_of_strictMajority_closed` and
   `IsHardCoreMeasureFor.card_eq_xorPower_div_le` for `ThrComputable`, turning a distinguisher for
   `xorPower f k` into a `(1 - δ)`-approximator of `f` at `+3` depth.
4. **Stage 4 — Threshold-circuit Nisan–Wigderson reconstruction
   (`exists_thrComputable_of_nw_distinguisher`):** compiling each `a`-junta from
   `NisanWigderson.exists_dependsOn_half_add_div_le_card_nextBitGuess_eq` as a depth-`≤ 3` DNF
   with shared input negations adds `+4` depth and `≤ M * ((a + 1) * 2 ^ a + a) + 2` wires.
5. **Combined `TC⁰` reconstruction (`exists_thrCircuit_of_nw_distinguisher_multilinearXor`):**
   chaining Stages 4 → 3 → 2 → 1 turns any depth-`d₀`, wire-`W` threshold distinguisher with
   advantage `≥ 1 / 6` against `NisanWigderson.generator D (multilinearXorFun f M)` into an exact
   threshold circuit for `f` of depth `≤ d₀ + 18` and explicit polynomial wire count.

## Main definitions

* `Cslib.Circuits.Boolean.Threshold.ThrComputable`: computability by a `Threshold.signature`
  circuit with explicit depth and `totalFanIn` bounds.
* `Cslib.Circuits.Boolean.Threshold.asUnitBlocks`,
  `Cslib.Circuits.Boolean.Threshold.MultilinearXorParams`,
  `Cslib.Circuits.Boolean.Threshold.multilinearXorParams`,
  `Cslib.Circuits.Boolean.Threshold.multilinearXorInputLen`,
  `Cslib.Circuits.Boolean.Threshold.multilinearXorFun`: parameters and Boolean function of the
  multilinear-LDE + Hadamard + XOR encoding.
* `Cslib.Circuits.Boolean.Threshold.multilinearHardnessBlock`,
  `Cslib.Circuits.Boolean.Threshold.multilinearXorProgram`: explicit bit-list evaluator for
  `multilinearXorFun`.

## Main results

* `Cslib.Circuits.Boolean.Threshold.thrComputable_of_approx_truthTableExtension`
* `Threshold.exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode`
* `Cslib.Circuits.Boolean.Threshold.exists_thrComputable_of_approx_xorPower`
* `Cslib.Circuits.Boolean.Threshold.exists_thrComputable_of_nw_distinguisher`
* `Cslib.Circuits.Boolean.Threshold.exists_thrCircuit_of_nw_distinguisher_multilinearXor`
* `Cslib.Circuits.Boolean.Threshold.multilinearXorProgram_eq`

## References

* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [R. Shaltiel, E. Viola, *Hardness Amplification Proofs Require Majority*][ShaltielViola2010]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*][ChenTell2019]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapters 19–20
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Finset Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Code
open Cslib.Crypto.PRG

/-! ### Threshold-circuit computability and elementary combinators -/

/-- A Boolean function on `n` bits is computable by a `Threshold.signature` circuit of depth at
most `d` and wire count (`totalFanIn`) at most `W`. -/
@[expose] def ThrComputable (n d W : ℕ) (f : BooleanFunction n) : Prop :=
  ∃ C : Circuit Threshold.signature n 1,
    C.Computes Threshold.interpretation (single f) ∧ C.depth ≤ d ∧ C.totalFanIn ≤ W

private theorem ThrComputable.mono {n d d' W W' : ℕ} {f : BooleanFunction n}
    (hf : ThrComputable n d W f) (hd : d ≤ d') (hW : W ≤ W') :
    ThrComputable n d' W' f :=
  let ⟨C, hC, hCd, hCW⟩ := hf
  ⟨C, hC, hCd.trans hd, hCW.trans hW⟩

/-- Constant gate in `Threshold.signature`: depth `1`, `0` wires. -/
private def thrConst (n : ℕ) (b : Bool) : Circuit Threshold.signature n 1 :=
  Circuit.oneGate (σ := Threshold.signature) (.threshold 0 (if b then 0 else 1)) Fin.elim0

private theorem eval_thrConst {n : ℕ} (b : Bool) (x : BitString n) (o : Fin 1) :
    (thrConst n b).eval Threshold.interpretation x o = b := by
  rw [Subsingleton.elim o 0]
  cases b <;>
    simp [thrConst, Threshold.interpretation_threshold, threshold_apply,
      BitString.weight_eq_sum_toNat]

private theorem depth_thrConst (n : ℕ) (b : Bool) : (thrConst n b).depth = 1 :=
  Circuit.depth_oneGate _ _

private theorem totalFanIn_thrConst (n : ℕ) (b : Bool) : (thrConst n b).totalFanIn = 0 := by
  cases b
  · exact Circuit.cost_program_oneGate (σ := Threshold.signature) (.threshold 0 1) Fin.elim0 _
  · exact Circuit.cost_program_oneGate (σ := Threshold.signature) (.threshold 0 0) Fin.elim0 _

/-- `Threshold.negIf b` has `totalFanIn` at most `1`. -/
private theorem totalFanIn_negIf_le (b : Bool) : (Threshold.negIf b).totalFanIn ≤ 1 := by
  cases b
  · exact (Circuit.cost_program_wiring (σ := Threshold.signature) _ _).le.trans zero_le_one
  · exact (Circuit.cost_program_oneGate (σ := Threshold.signature) .not id _).le

/-- Optional negation of a `Threshold.signature` circuit costs `+1` depth and `+1` wire. -/
private theorem thrComputable_xor_const {n d W : ℕ} {f : BooleanFunction n}
    (hf : ThrComputable n d W f) (b : Bool) :
    ThrComputable n (d + 1) (W + 1) (fun x => f x ^^ b) := by
  obtain ⟨C, hC, hCd, hCW⟩ := hf
  refine ⟨(Threshold.negIf b).comp C, fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, Threshold.eval_negIf, congrFun (hC x) 0,
      single_apply, single_apply, Bool.xor_comm]
  · have := Circuit.depth_comp_le (Threshold.negIf b) C
    have := Threshold.depth_negIf_le b
    omega
  · change ((Threshold.negIf b).comp C).program.cost Threshold.signature.Arity ≤ W + 1
    rw [Circuit.cost_program_comp]
    exact Nat.add_le_add hCW (totalFanIn_negIf_le b)

/-- Single `strictMajority m` threshold gate: depth `1`, `m` wires. -/
private def thrStrictMajority (m : ℕ) : Circuit Threshold.signature m 1 :=
  Circuit.oneGate (σ := Threshold.signature) (.threshold m (m / 2 + 1)) id

private theorem eval_thrStrictMajority {m : ℕ} (x : BitString m) (o : Fin 1) :
    (thrStrictMajority m).eval Threshold.interpretation x o = strictMajority m x := by
  rw [Subsingleton.elim o 0]
  rfl

private theorem depth_thrStrictMajority (m : ℕ) : (thrStrictMajority m).depth = 1 :=
  Circuit.depth_oneGate _ _

private theorem totalFanIn_thrStrictMajority (m : ℕ) : (thrStrictMajority m).totalFanIn = m :=
  Circuit.cost_program_oneGate (σ := Threshold.signature) (.threshold m (m / 2 + 1)) id
    Threshold.signature.Arity

/-- Taking `strictMajority m` of `m` threshold-computable functions costs `+1` depth and
`m * W + m` wires. -/
private theorem thrComputable_strictMajority {n m d W : ℕ} {fs : Fin m → BooleanFunction n}
    (hfs : ∀ i, ThrComputable n d W (fs i)) :
    ThrComputable n (d + 1) (m * W + m) (fun x => strictMajority m (fun i => fs i x)) := by
  classical
  choose Cs hCs using hfs
  refine ⟨(thrStrictMajority m).comp (Circuit.pi Cs), fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, eval_thrStrictMajority, Circuit.eval_pi,
      single_apply]
    exact congrArg (strictMajority m) (funext fun i => congrFun ((hCs i).1 x) 0)
  · have := Circuit.depth_comp_le (thrStrictMajority m) (Circuit.pi Cs)
    have := depth_thrStrictMajority m
    have := Circuit.depth_pi_le Cs fun i => (hCs i).2.1
    omega
  · change ((thrStrictMajority m).comp (Circuit.pi Cs)).program.cost
        Threshold.signature.Arity ≤ m * W + m
    rw [Circuit.cost_program_comp, Circuit.cost_program_pi]
    have hsum : ∑ i : Fin m, (Cs i).program.cost Threshold.signature.Arity ≤ m * W :=
      (sum_le_sum fun i _ => (hCs i).2.2).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    exact Nat.add_le_add hsum (totalFanIn_thrStrictMajority m).le

/-- Source substitution for `ThrComputable` via `Unbounded.exists_comp_sources`: `+1` depth and
`+0` wires. -/
private theorem thrComputable_substitute {n N d W : ℕ} {f : BooleanFunction N}
    (hf : ThrComputable N d W f) (ρ : Fin N → Fin n ⊕ Bool) :
    ThrComputable n (d + 1) W (fun x => f (substitute ρ x)) := by
  obtain ⟨C, hC, hCd, hCW⟩ := hf
  obtain ⟨D, hDeval, hDd, _, hDw⟩ :=
    Unbounded.exists_comp_sources (I := Threshold.interpretation) Threshold.ofUnbounded C ρ
  refine ⟨D, fun x => funext fun o => ?_, by omega, by omega⟩
  rw [Subsingleton.elim o 0, hDeval x, congrFun (hC (substitute ρ x)) 0, single_apply, single_apply]

/-- XOR of two threshold-computable functions via `Threshold.parityCircuit 2`: `+3` depth and
`W₁ + W₂ + 8` wires. -/
private theorem thrComputable_xor {n d W₁ W₂ : ℕ} {f₁ f₂ : BooleanFunction n}
    (hf₁ : ThrComputable n d W₁ f₁) (hf₂ : ThrComputable n d W₂ f₂) :
    ThrComputable n (d + 3) (W₁ + W₂ + 8) (fun x => f₁ x ^^ f₂ x) := by
  obtain ⟨C₁, hC₁, hC₁d, hC₁W⟩ := hf₁
  obtain ⟨C₂, hC₂, hC₂d, hC₂W⟩ := hf₂
  let pairC : Circuit Threshold.signature n 2 := Circuit.pi ![C₁, C₂]
  refine ⟨(Threshold.parityCircuit 2).comp pairC, fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp,
      congrFun (Threshold.computes_parityCircuit (pairC.eval Threshold.interpretation x)) 0,
      single_apply, single_apply, parity, parityOn_eq_sum, Fin.sum_univ_two]
    simp only [pairC, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.add_eq_xor]
    rw [congrFun (hC₁ x) 0, congrFun (hC₂ x) 0, single_apply, single_apply]
  · have := Circuit.depth_comp_le (Threshold.parityCircuit 2) pairC
    have := Threshold.depth_parityCircuit_le (n := 2)
    have : pairC.depth ≤ d := Circuit.depth_pi_le ![C₁, C₂] fun i => by fin_cases i <;> assumption
    omega
  · change ((Threshold.parityCircuit 2).comp pairC).program.cost
        Threshold.signature.Arity ≤ W₁ + W₂ + 8
    rw [Circuit.cost_program_comp]
    have hpar : (Threshold.parityCircuit 2).totalFanIn ≤ 8 :=
      (Threshold.totalFanIn_parityCircuit_le 2).trans (by norm_num)
    have hpair : pairC.program.cost Threshold.signature.Arity ≤ W₁ + W₂ := by
      dsimp only [pairC]
      rw [Circuit.cost_program_pi, Fin.sum_univ_two]
      exact Nat.add_le_add hC₁W hC₂W
    exact Nat.add_le_add hpair hpar

/-- Layer exposing all `n` inputs together with their negations: depth `≤ 1`, `n` wires. -/
private def withNegsLayer (n : ℕ) : Circuit Threshold.signature n (n + n) :=
  (Circuit.id Threshold.signature n).append
    (Circuit.pi fun t : Fin n => Circuit.oneGate (σ := Threshold.signature) .not fun _ => t)

private theorem eval_withNegsLayer_castAdd {n : ℕ} (x : BitString n) (t : Fin n) :
    (withNegsLayer n).eval Threshold.interpretation x (Fin.castAdd n t) = x t := by
  simp only [withNegsLayer, Circuit.eval_append, Fin.append_left, Circuit.id, Circuit.eval_wiring]
  rfl

private theorem eval_withNegsLayer_natAdd {n : ℕ} (x : BitString n) (t : Fin n) :
    (withNegsLayer n).eval Threshold.interpretation x (Fin.natAdd n t) = !x t := by
  simp only [withNegsLayer, Circuit.eval_append, Fin.append_right, Circuit.eval_pi,
    Circuit.eval_oneGate, Threshold.interpretation_not]

private theorem depth_withNegsLayer_le (n : ℕ) : (withNegsLayer n).depth ≤ 1 := by
  circuit_bound [withNegsLayer]

private theorem totalFanIn_withNegsLayer (n : ℕ) : (withNegsLayer n).totalFanIn = n := by
  change (withNegsLayer n).program.cost Threshold.signature.Arity = n
  dsimp only [withNegsLayer]
  rw [Circuit.cost_program_append, Circuit.cost_program_wiring, Nat.zero_add,
    Circuit.cost_program_pi]
  simp only [Circuit.cost_program_oneGate, Threshold.signature, Threshold.Op.arity,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-! ### Piece 1: Pure-`ℕ` flat-`MAJ` amplification -/

/-- Pure-`ℕ` flat-`MAJ` amplification: if `B ⊆ V` has density at most `1 / 16`
(`16 * #B ≤ Fintype.card V`), then the fraction of `2 * k`-tuples hitting `B` at least `k` times
is at most `4 ^ (-k)`. -/
private theorem four_pow_mul_card_strictMajority_bad_le {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : 16 * #B ≤ Fintype.card V) (k : ℕ) :
    4 ^ k * #{vs : Fin (2 * k) → V | k ≤ #{s : Fin (2 * k) | vs s ∈ B}} ≤
      (Fintype.card V) ^ (2 * k) := by
  classical
  let sets : Finset (Finset (Fin (2 * k))) := powersetCard k (univ : Finset (Fin (2 * k)))
  have hsub : (univ.filter fun vs : Fin (2 * k) → V => k ≤ #{s | vs s ∈ B}) ⊆ sets.biUnion fun S =>
      Fintype.piFinset fun s : Fin (2 * k) => if s ∈ S then B else univ := by
    intro vs hvs
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (mem_filter.1 hvs).2
    refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ S, hScard⟩, Fintype.mem_piFinset.2
      fun s => ?_⟩
    split_ifs with hs
    · exact (mem_filter.1 (hSsub hs)).2
    · exact mem_univ _
  have hpi_card (S : Finset (Fin (2 * k))) (hS : S ∈ sets) :
      #(Fintype.piFinset fun s : Fin (2 * k) => if s ∈ S then B else univ) =
        (#B) ^ k * (Fintype.card V) ^ k := by
    have hScard : #S = k := (mem_powersetCard.1 hS).2
    rw [Fintype.card_piFinset, ← prod_mul_prod_compl S]
    have h1 : ∏ s ∈ S, #(if s ∈ S then B else (univ : Finset V)) = (#B) ^ k :=
      calc ∏ s ∈ S, #(if s ∈ S then B else (univ : Finset V))
          = ∏ _s ∈ S, #B := prod_congr rfl fun s hs => by simp only [hs, ↓reduceIte]
        _ = (#B) ^ k := by rw [prod_const, hScard]
    have h2 : ∏ s ∈ Sᶜ, #(if s ∈ S then B else (univ : Finset V)) = (Fintype.card V) ^ k :=
      calc ∏ s ∈ Sᶜ, #(if s ∈ S then B else (univ : Finset V))
          = ∏ _s ∈ Sᶜ, Fintype.card V :=
            prod_congr rfl fun s hs => by simp only [mem_compl.1 hs, ↓reduceIte, card_univ]
        _ = (Fintype.card V) ^ k := by
            rw [prod_const, card_compl, Fintype.card_fin, hScard, show 2 * k - k = k by omega]
    rw [h1, h2]
  have hsets_card : #sets ≤ 4 ^ k :=
    ((card_le_card fun _ ht => mem_powerset.2 (mem_powersetCard.1 ht).1).trans_eq
      (by rw [card_powerset, card_univ, Fintype.card_fin, pow_mul]; norm_num))
  have hBad : #{vs : Fin (2 * k) → V | k ≤ #{s | vs s ∈ B}} ≤
      4 ^ k * ((#B) ^ k * (Fintype.card V) ^ k) :=
    ((card_le_card hsub).trans card_biUnion_le).trans
      ((sum_congr rfl hpi_card).trans_le <| by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hsets_card)
  calc 4 ^ k * #{vs : Fin (2 * k) → V | k ≤ #{s | vs s ∈ B}}
      ≤ 4 ^ k * (4 ^ k * ((#B) ^ k * (Fintype.card V) ^ k)) := Nat.mul_le_mul_left _ hBad
    _ = (16 * #B) ^ k * (Fintype.card V) ^ k := by
        rw [mul_pow, show (16 : ℕ) ^ k = 4 ^ k * 4 ^ k by rw [← mul_pow]; norm_num]
        ring
    _ ≤ (Fintype.card V) ^ k * (Fintype.card V) ^ k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB k)
    _ = (Fintype.card V) ^ (2 * k) := by rw [← pow_add, two_mul]

/-! ### Piece 2: Stage 1 — Multilinear LDE Lagrange line self-correction in `Threshold.signature` -/

/-- Bit `0` of `BinaryField.equivBits hw` distinguishes `1 : BinaryField w` (`true`) from
`0 : BinaryField w` (`false`). -/
private theorem equivBits_ite_one_zero {w : ℕ} (hw : w ≠ 0) (b : Bool) :
    BinaryField.equivBits hw (if b then (1 : BinaryField w) else 0) ⟨0, Nat.pos_of_ne_zero hw⟩ =
      b := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
    rfl
  · simp only [↓reduceIte]
    have hdeg : (1 : Polynomial (ZMod 2)).degree < w := by
      rw [Polynomial.degree_one]
      exact_mod_cast Nat.pos_of_ne_zero hw
    rw [show (1 : BinaryField w) = AdjoinRoot.mk (leastIrreducible w) 1 from rfl,
      BinaryField.equivBits_mk hw hdeg ⟨0, Nat.pos_of_ne_zero hw⟩]
    simp only [Polynomial.coeff_one, ↓reduceIte, map_one, Bool.one_eq_true]

/-- Multiplication by a fixed scalar in `BinaryField w` expresses bit `j₀` of the product as a
Boolean-ring dot product of the input bits. -/
private theorem equivBits_mul_eq_sum {w : ℕ} (hw : w ≠ 0) (c a : BinaryField w) (j₀ : Fin w) :
    BinaryField.equivBits hw (c * a) j₀ =
      ∑ b : Fin w, (BinaryField.equivBits hw (c * BinaryField.basis hw b) j₀ &&
        BinaryField.equivBits hw a b) := by
  have ha : a = ∑ b : Fin w,
      bitEquiv.symm (BinaryField.equivBits hw a b) • BinaryField.basis hw b := by
    rw [← BinaryField.equivBits_symm_apply hw, AddEquiv.symm_apply_apply]
  conv_lhs => rw [ha, mul_sum, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  cases hbit : BinaryField.equivBits hw a b
  · simp only [bitEquiv_symm_false, zero_smul, mul_zero, map_zero, Bool.and_false]
    rfl
  · simp only [bitEquiv_symm_true, one_smul, Bool.and_true]

/-- Bit `j₀` of a fixed `BinaryField w`-linear combination `∑ i, lam i * g i` equals `parityOn S`
applied to the flattened bits of `g`. -/
private theorem equivBits_sum_mul_eq_parityOn {w m : ℕ} (hw : w ≠ 0)
    (lam g : Fin m → BinaryField w) (j₀ : Fin w) :
    BinaryField.equivBits hw (∑ i, lam i * g i) j₀ =
      parityOn (univ.filter fun p : Fin m × Fin w =>
          BinaryField.equivBits hw (lam p.1 * BinaryField.basis hw p.2) j₀ = true)
        (fun p : Fin m × Fin w => BinaryField.equivBits hw (g p.1) p.2) := by
  rw [map_sum, Finset.sum_apply, parityOn_eq_sum, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [equivBits_mul_eq_sum hw (lam i) (g i) j₀]
  refine sum_congr rfl fun b _ => ?_
  cases BinaryField.equivBits hw (lam i * BinaryField.basis hw b) j₀ <;> rfl

/-- Stage 1 (original library constant-depth bound, after [BabaiFortnowNisanWigderson1993]):
multilinear LDE Lagrange line self-correction in `Threshold.signature`. If
`G : (Fin ℓ₀ → BinaryField w) → BinaryField w` has each of its `w` output bits computable by a
depth-`≤ d`, wire-`≤ W` threshold circuit and disagrees with `truthTableExtension h f` on at most a
`1 / (16 * (ℓ₀ + 1))` fraction of `F ^ ℓ₀`, then `f` is computed exactly on all of
`BitString (ℓ₀ * 1)` by a threshold circuit of depth `≤ d + 6` and explicit wire count
`2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀`. -/
theorem thrComputable_of_approx_truthTableExtension {ℓ₀ w d W : ℕ}
    (hw : w ≠ 0) (h1w : 1 ≤ w) (hq : ℓ₀ + 2 ≤ 2 ^ w)
    (f : BooleanFunction (ℓ₀ * 1))
    (G : (Fin ℓ₀ → BinaryField w) → BinaryField w)
    (hG_thr : ∀ j : Fin w, ThrComputable (ℓ₀ * w) d W
      (fun y => BinaryField.equivBits hw
        (G ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm y)) j))
    (hG_err : 16 * (ℓ₀ + 1) *
      #{x : Fin ℓ₀ → BinaryField w | G x ≠ truthTableExtension (BinaryField.embed hw h1w) f x} ≤
        (2 ^ w) ^ ℓ₀) :
    ThrComputable (ℓ₀ * 1) (d + 6)
      (2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀) f := by
  classical
  let F := BinaryField w
  let encAdd := BinaryField.equivBits hw
  let enc : F ≃ BitString w := encAdd.toEquiv
  let h : BitString 1 ↪ F := BinaryField.embed hw h1w
  let p : (Fin ℓ₀ → F) → F := truthTableExtension h f
  let j₀ : Fin w := ⟨0, Nat.pos_of_ne_zero hw⟩
  have hp_rm : p ∈ reedMuller F ℓ₀ ℓ₀ := by
    simpa only [show ℓ₀ * (2 ^ 1 - 1) = ℓ₀ by omega] using truthTableExtension_mem_reedMuller h f
  have hcardV : Fintype.card (Fin ℓ₀ → F) = (2 ^ w) ^ ℓ₀ := by
    rw [Fintype.card_fun, BinaryField.card hw, Fintype.card_fin]
  have hcard_nodes : ℓ₀ + 2 ≤ Fintype.card F := (BinaryField.card hw).symm ▸ hq
  let ν : Fin (ℓ₀ + 1) ↪ F := Code.nonzeroNodes hcard_nodes
  let gridPt : BitString (ℓ₀ * 1) → (Fin ℓ₀ → F) := fun x t => h (BitString.block x t)
  -- Step 1: Existence of `2 * (ℓ₀ + 1)` fixed directions `vs` recovering `f` at every `x`.
  have hex_vs : ∃ vs : Fin (2 * (ℓ₀ + 1)) → (Fin ℓ₀ → F),
      ∀ x : BitString (ℓ₀ * 1),
        strictMajority (2 * (ℓ₀ + 1))
          (fun s => encAdd (lagrangeDecode ν G (gridPt x) (vs s)) j₀) = f x := by
    let B (x : BitString (ℓ₀ * 1)) : Finset (Fin ℓ₀ → F) :=
      univ.filter fun v => lagrangeDecode ν G (gridPt x) v ≠ p (gridPt x)
    let badFor (x : BitString (ℓ₀ * 1)) : Finset (Fin (2 * (ℓ₀ + 1)) → (Fin ℓ₀ → F)) :=
      univ.filter fun vs => ℓ₀ + 1 ≤ #{s : Fin (2 * (ℓ₀ + 1)) | vs s ∈ B x}
    have hBx (x : BitString (ℓ₀ * 1)) : 16 * #(B x) ≤ Fintype.card (Fin ℓ₀ → F) := by
      rw [hcardV]
      have hline := card_lagrangeDecode_ne_le ν (Code.nonzeroNodes_ne_zero hcard_nodes) hp_rm G
        (gridPt x)
      exact (Nat.mul_le_mul_left 16 hline).trans (by rw [← mul_assoc]; exact hG_err)
    let BadAll := (univ : Finset (BitString (ℓ₀ * 1))).biUnion badFor
    have hBadAll_mul :
        4 ^ (ℓ₀ + 1) * #BadAll ≤ 2 ^ ℓ₀ * (Fintype.card (Fin ℓ₀ → F)) ^ (2 * (ℓ₀ + 1)) := by
      calc 4 ^ (ℓ₀ + 1) * #BadAll
          ≤ ∑ x : BitString (ℓ₀ * 1), 4 ^ (ℓ₀ + 1) * #(badFor x) := by
            rw [← mul_sum]
            exact Nat.mul_le_mul_left _ card_biUnion_le
        _ ≤ ∑ _x : BitString (ℓ₀ * 1), (Fintype.card (Fin ℓ₀ → F)) ^ (2 * (ℓ₀ + 1)) :=
            sum_le_sum fun x _ => four_pow_mul_card_strictMajority_bad_le (B x) (hBx x) (ℓ₀ + 1)
        _ = 2 ^ ℓ₀ * (Fintype.card (Fin ℓ₀ → F)) ^ (2 * (ℓ₀ + 1)) := by
            rw [sum_const, card_univ, BitString.card, Nat.mul_one, smul_eq_mul]
    have h2lt4 : 2 ^ ℓ₀ < 4 ^ (ℓ₀ + 1) := by
      have h4 : 4 ^ (ℓ₀ + 1) = 4 * 2 ^ (2 * ℓ₀) := by
        rw [pow_succ', pow_mul]
        norm_num
      have : 2 ^ ℓ₀ ≤ 2 ^ (2 * ℓ₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 2 ^ ℓ₀ := Nat.two_pow_pos ℓ₀
      omega
    have hlt : #BadAll < Fintype.card (Fin (2 * (ℓ₀ + 1)) → (Fin ℓ₀ → F)) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.lt_of_mul_lt_mul_left <| hBadAll_mul.trans_lt
        (Nat.mul_lt_mul_of_pos_right h2lt4 (by rw [hcardV]; positivity))
    obtain ⟨vs, hvs⟩ : (univ \ BadAll).Nonempty := by
      rw [← card_pos, card_sdiff, inter_univ, card_univ]
      omega
    refine ⟨vs, fun x => ?_⟩
    have hnotbad : #{s : Fin (2 * (ℓ₀ + 1)) | vs s ∈ B x} < ℓ₀ + 1 := by
      have hnb : vs ∉ badFor x := fun hmem =>
        (mem_sdiff.1 hvs).2 (mem_biUnion.2 ⟨x, mem_univ x, hmem⟩)
      simpa only [badFor, mem_filter, mem_univ, true_and, not_le] using hnb
    by_contra hne_fx
    have hcount := le_card_ne_of_strictMajority_ne hne_fx
    have hle := card_le_card (show (univ.filter fun s : Fin (2 * (ℓ₀ + 1)) =>
        encAdd (lagrangeDecode ν G (gridPt x) (vs s)) j₀ ≠ f x) ⊆
        univ.filter fun s : Fin (2 * (ℓ₀ + 1)) => vs s ∈ B x from fun s hs => by
      simp only [mem_filter, mem_univ, true_and, B] at hs ⊢
      intro heq
      exact hs (by
        rw [heq, show p (gridPt x) = if f x then 1 else 0 from truthTableExtension_block h f x,
          equivBits_ite_one_zero hw]))
    omega
  obtain ⟨vs, hvs⟩ := hex_vs
  -- Step 2: Compile `strictMajority (2 * (ℓ₀ + 1))` of the parity circuits over `withNegsLayer`.
  choose CG hCG using hG_thr
  let S : Finset (Fin (ℓ₀ + 1) × Fin w) :=
    univ.filter fun q => encAdd (lagrangeWeight ν q.1 * BinaryField.basis hw q.2) j₀ = true
  let mS : ℕ := #S
  have hmS_le : mS ≤ (ℓ₀ + 1) * w :=
    (card_le_card (subset_univ _)).trans_eq
      (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  let eS : Fin mS ≃ S := S.equivFin.symm
  let lineSub (s : Fin (2 * (ℓ₀ + 1))) (i : Fin (ℓ₀ + 1)) :
      Fin (ℓ₀ * w) → Fin (ℓ₀ * 1 + ℓ₀ * 1) ⊕ Bool := fun idx =>
    let q := finProdFinEquiv.symm idx
    let c := encAdd (ν i * vs s q.1) q.2
    if (q.2 : ℕ) = 0 then
      let pos : Fin (ℓ₀ * 1) := finProdFinEquiv (q.1, (0 : Fin 1))
      if c then .inl (Fin.natAdd (ℓ₀ * 1) pos) else .inl (Fin.castAdd (ℓ₀ * 1) pos)
    else .inr c
  have hlineSub_eval (s : Fin (2 * (ℓ₀ + 1))) (i : Fin (ℓ₀ + 1)) (x : BitString (ℓ₀ * 1)) :
      substitute (lineSub s i) ((withNegsLayer (ℓ₀ * 1)).eval Threshold.interpretation x) =
      BitString.pointBits enc (gridPt x + ν i • vs s) := by
    funext idx
    set q := finProdFinEquiv.symm idx with hq_def
    have hright : BitString.pointBits enc (gridPt x + ν i • vs s) idx =
        ((if (q.2 : ℕ) < 1 then x (finProdFinEquiv (q.1, (0 : Fin 1))) else false) ^^
          encAdd (ν i * vs s q.1) q.2) := by
      simp only [BitString.pointBits, BitString.blocksEquiv_symm_apply, Function.comp_apply,
        ← hq_def, enc, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, Pi.add_apply, Bool.add_eq_xor]
      refine congrArg (· ^^ _) ?_
      dsimp only [gridPt, h, encAdd]
      rw [BinaryField.embed_apply, AddEquiv.apply_symm_apply]
      split_ifs with hlt
      · rw [BitString.block_apply]
        exact congrArg x (congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (by omega))))
      · rfl
    rw [hright]
    dsimp only [substitute, lineSub]
    rw [← hq_def]
    by_cases hb0 : (q.2 : ℕ) = 0
    · rw [ite_eq_left (by omega : (q.2 : ℕ) < 1), ite_eq_left hb0]
      cases encAdd (ν i * vs s q.1) q.2
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, eval_withNegsLayer_castAdd,
          Bool.xor_false]
      · simp only [↓reduceIte, Sum.elim_inl, eval_withNegsLayer_natAdd, Bool.xor_true]
    · simp only [hb0, show ¬(q.2 : ℕ) < 1 by omega, ↓reduceIte, Sum.elim_inr, id_eq, Bool.false_xor]
  have hquery (s : Fin (2 * (ℓ₀ + 1))) (t : Fin mS) :
      ∃ D : Circuit Threshold.signature (ℓ₀ * 1 + ℓ₀ * 1) 1,
        (∀ z, D.eval Threshold.interpretation z =
          (CG (eS t).val.2).eval Threshold.interpretation
            (substitute (lineSub s (eS t).val.1) z)) ∧
        D.depth ≤ d + 1 ∧ D.totalFanIn ≤ W := by
    obtain ⟨D, hDeval, hDd, _, hDw⟩ := Unbounded.exists_comp_sources (I := Threshold.interpretation)
      Threshold.ofUnbounded (CG (eS t).val.2) (lineSub s (eS t).val.1)
    exact ⟨D, hDeval, hDd.trans (Nat.add_le_add_right (hCG (eS t).val.2).2.1 1),
      hDw.trans_le (hCG (eS t).val.2).2.2⟩
  choose D hD using hquery
  let lineCirc (s : Fin (2 * (ℓ₀ + 1))) : Circuit Threshold.signature (ℓ₀ * 1 + ℓ₀ * 1) 1 :=
    (Threshold.parityCircuit mS).comp (Circuit.pi (D s))
  let topCirc : Circuit Threshold.signature (ℓ₀ * 1 + ℓ₀ * 1) 1 :=
    (thrStrictMajority (2 * (ℓ₀ + 1))).comp (Circuit.pi lineCirc)
  refine ⟨topCirc.comp (withNegsLayer (ℓ₀ * 1)), fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, single_apply]
    simp only [topCirc, Circuit.eval_comp, eval_thrStrictMajority, Circuit.eval_pi]
    rw [← hvs x]
    refine congrArg (strictMajority _) (funext fun s => ?_)
    simp only [lineCirc, Circuit.eval_comp, congrFun (Threshold.computes_parityCircuit _) 0,
      single_apply, Circuit.eval_pi]
    rw [lagrangeDecode, equivBits_sum_mul_eq_parityOn hw, parity, parityOn_eq_sum,
      parityOn_eq_sum, ← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv eS _ _ fun t => ?_
    rw [(hD s t).1, hlineSub_eval s (eS t).val.1 x, congrFun ((hCG (eS t).val.2).1 _) 0,
      single_apply, BitString.pointEquiv_symm_pointBits]
  · have hpar_d : (Threshold.parityCircuit mS).depth ≤ 3 := Threshold.depth_parityCircuit_le
    have hD_d (s : Fin (2 * (ℓ₀ + 1))) (t : Fin mS) : (D s t).depth ≤ d + 1 := (hD s t).2.1
    have hline_d (s : Fin (2 * (ℓ₀ + 1))) : (lineCirc s).depth ≤ d + 4 := by
      circuit_bound [lineCirc]
    have hmaj_d : (thrStrictMajority (2 * (ℓ₀ + 1))).depth ≤ 1 := (depth_thrStrictMajority _).le
    have hneg_d : (withNegsLayer (ℓ₀ * 1)).depth ≤ 1 := depth_withNegsLayer_le _
    circuit_bound [topCirc]
  · have hline_w (s : Fin (2 * (ℓ₀ + 1))) :
        (lineCirc s).program.cost Threshold.signature.Arity ≤
          (ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w) ^ 2 + 2 * ((ℓ₀ + 1) * w) := by
      dsimp only [lineCirc]
      rw [Circuit.cost_program_comp, Circuit.cost_program_pi]
      have hpi : ∑ t : Fin mS, (D s t).program.cost Threshold.signature.Arity ≤ mS * W :=
        (sum_le_sum fun t _ => (hD s t).2.2).trans_eq
          (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
      have hpar := Threshold.totalFanIn_parityCircuit_le mS
      have h1 : mS * W ≤ (ℓ₀ + 1) * w * W := Nat.mul_le_mul_right W hmS_le
      have h2 : mS ^ 2 ≤ ((ℓ₀ + 1) * w) ^ 2 := Nat.pow_le_pow_left hmS_le 2
      have h3 : 2 * mS ≤ 2 * ((ℓ₀ + 1) * w) := Nat.mul_le_mul_left 2 hmS_le
      change (∑ t : Fin mS, (D s t).program.cost Threshold.signature.Arity) +
          (Threshold.parityCircuit mS).totalFanIn ≤ _
      omega
    change (topCirc.comp (withNegsLayer (ℓ₀ * 1))).program.cost Threshold.signature.Arity ≤ _
    rw [Circuit.cost_program_comp]
    have hneg_w : (withNegsLayer (ℓ₀ * 1)).program.cost Threshold.signature.Arity = ℓ₀ := by
      change (withNegsLayer (ℓ₀ * 1)).totalFanIn = ℓ₀
      rw [totalFanIn_withNegsLayer, Nat.mul_one]
    dsimp only [topCirc]
    rw [hneg_w, Circuit.cost_program_comp, Circuit.cost_program_pi]
    have hmaj : (thrStrictMajority (2 * (ℓ₀ + 1))).program.cost Threshold.signature.Arity =
        2 * (ℓ₀ + 1) := totalFanIn_thrStrictMajority (2 * (ℓ₀ + 1))
    have hsum : ∑ s : Fin (2 * (ℓ₀ + 1)), (lineCirc s).program.cost Threshold.signature.Arity ≤
        2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w) ^ 2 + 2 * ((ℓ₀ + 1) * w)) :=
      (sum_le_sum fun s _ => hline_w s).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    rw [hmaj]
    nlinarith

/-! ### Piece 3: Stage 2 — Hadamard unique decoder in `Threshold.signature` -/

/-- Stage 2 (original library constant-depth bound, after [BabaiFortnowNisanWigderson1993]):
Hadamard unique decoder in `Threshold.signature`. From a depth-`≤ d`, wire-`≤ W` threshold circuit
`H_circ` agreeing with `hardnessEncode enc h f` on at least a `1 - 1 / (1024 * (ℓ₀ + 1))` fraction
of its inputs, Markov's inequality, two-query Hadamard self-correction, and a single
`strictMajority (2 * k_H)` gate produce `G : (Fin ℓ₀ → BinaryField w) → BinaryField w` whose `w`
bits each lie in `ThrComputable (ℓ₀ * w) (d + 5) (4 * k_H * W + 18 * k_H)` and which errs on at
most a `1 / (16 * (ℓ₀ + 1))` fraction of `F ^ ℓ₀`. -/
theorem exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode
    {ℓ₀ w b d W : ℕ} (hw : w ≠ 0) (hbw : b ≤ w)
    (f : BooleanFunction (ℓ₀ * b))
    (H_circ : BooleanFunction (ℓ₀ * w + w))
    (hH_thr : ThrComputable (ℓ₀ * w + w) d W H_circ)
    (hH_agree : 1 - 1 / (1024 * ((ℓ₀ : ℝ) + 1)) ≤
      (#{y | H_circ y = hardnessEncode (BinaryField.equivBits hw).toEquiv
        (BinaryField.embed hw hbw) f y} : ℝ) / 2 ^ (ℓ₀ * w + w)) :
    let kH := Nat.log 2 (32 * w * (ℓ₀ + 1)) + 1
    ∃ G : (Fin ℓ₀ → BinaryField w) → BinaryField w,
      (∀ j : Fin w, ThrComputable (ℓ₀ * w) (d + 5) (4 * kH * W + 18 * kH)
        (fun y => BinaryField.equivBits hw
          (G ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm y)) j)) ∧
      16 * (ℓ₀ + 1) *
        #{x : Fin ℓ₀ → BinaryField w | G x ≠ truthTableExtension (BinaryField.embed hw hbw) f x} ≤
          (2 ^ w) ^ ℓ₀ := by
  classical
  intro kH
  let F := BinaryField w
  let encAdd := BinaryField.equivBits hw
  let enc : F ≃ BitString w := encAdd.toEquiv
  let h : BitString b ↪ F := BinaryField.embed hw hbw
  let p : (Fin ℓ₀ → F) → F := truthTableExtension h f
  let Hx (x : Fin ℓ₀ → F) (r : BitString w) : Bool :=
    H_circ (Fin.append (BitString.pointBits enc x) r)
  let err (x : Fin ℓ₀ → F) : ℕ := hammingDist (Hx x) (BitString.hadamardCode (enc (p x)))
  -- Step 1: Total error `E_all = ∑ x, err x` satisfies `1024 * (ℓ₀ + 1) * E_all ≤ 2^(ℓ₀*w+w)`.
  have hE_all_bound : 1024 * (ℓ₀ + 1) * ∑ x : Fin ℓ₀ → F, err x ≤ (2 ^ w) ^ ℓ₀ * 2 ^ w := by
    let E_all := #{y : BitString (ℓ₀ * w + w) | H_circ y ≠ hardnessEncode enc h f y}
    have hE_eq_sum : E_all = ∑ x : Fin ℓ₀ → F, err x := by
      let eProd : (Fin ℓ₀ → F) × BitString w ≃ BitString (ℓ₀ * w + w) :=
        (Equiv.prodCongr (BitString.pointEquiv enc) (Equiv.refl (BitString w))).trans
          (Fin.appendEquiv (ℓ₀ * w) w)
      have hcard_prod : E_all =
          #{xr : (Fin ℓ₀ → F) × BitString w |
            Hx xr.1 xr.2 ≠ BitString.hadamardCode (enc (p xr.1)) xr.2} :=
        (card_equiv eProd fun xr => by
          have he : eProd xr = Fin.append (BitString.pointBits enc xr.1) xr.2 := rfl
          rw [mem_filter, mem_filter]
          simp only [mem_univ, true_and, he, hardnessEncode_append,
            BitString.pointEquiv_symm_pointBits, Hx, BitString.hadamardCode_apply]
          exact Iff.rfl).symm
      rw [hcard_prod, card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => (card_filter _ _).symm
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (BitString (ℓ₀ * w + w))))
      fun y => H_circ y = hardnessEncode enc h f y
    simp only [card_univ, BitString.card] at hsplit
    have hsplitR : (#{y | H_circ y = hardnessEncode enc h f y} : ℝ) + (E_all : ℝ) =
        (2 : ℝ) ^ (ℓ₀ * w + w) := by exact_mod_cast hsplit
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (ℓ₀ * w + w))] at hH_agree
    have hER : (E_all : ℝ) ≤ (2 : ℝ) ^ (ℓ₀ * w + w) / (1024 * ((ℓ₀ : ℝ) + 1)) := by
      have : (1 - 1 / (1024 * ((ℓ₀ : ℝ) + 1))) * (2 : ℝ) ^ (ℓ₀ * w + w) =
          (2 : ℝ) ^ (ℓ₀ * w + w) - (2 : ℝ) ^ (ℓ₀ * w + w) / (1024 * ((ℓ₀ : ℝ) + 1)) := by ring
      linarith
    have hER2 : (1024 * ((ℓ₀ : ℝ) + 1)) * (E_all : ℝ) ≤ (2 : ℝ) ^ (ℓ₀ * w + w) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * ((ℓ₀ : ℝ) + 1))).1 hER
      linarith
    have hNat : 1024 * (ℓ₀ + 1) * E_all ≤ 2 ^ (ℓ₀ * w + w) := by exact_mod_cast hER2
    rw [← hE_eq_sum]
    exact hNat.trans_eq (by rw [pow_add, mul_comm ℓ₀ w, pow_mul])
  -- Step 2: Markov inequality on `BadX = {x | 2 ^ w < 32 * err x}`.
  let BadX : Finset (Fin ℓ₀ → F) := univ.filter fun x => 2 ^ w < 32 * err x
  have hBadX : 32 * (ℓ₀ + 1) * #BadX ≤ (2 ^ w) ^ ℓ₀ := by
    have hmarkov : #BadX * 2 ^ w ≤ 32 * ∑ x : Fin ℓ₀ → F, err x := by
      calc #BadX * 2 ^ w = ∑ _x ∈ BadX, 2 ^ w := by rw [sum_const, smul_eq_mul]
        _ ≤ 32 * ∑ x ∈ BadX, err x := by
            rw [mul_sum]
            exact sum_le_sum fun x hx => (mem_filter.1 hx).2.le
        _ ≤ 32 * ∑ x : Fin ℓ₀ → F, err x :=
            Nat.mul_le_mul_left 32 (sum_le_sum_of_subset (subset_univ BadX))
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos w)
    calc 32 * (ℓ₀ + 1) * #BadX * 2 ^ w = 32 * (ℓ₀ + 1) * (#BadX * 2 ^ w) := by ring
      _ ≤ 32 * (ℓ₀ + 1) * (32 * ∑ x : Fin ℓ₀ → F, err x) := Nat.mul_le_mul_left _ hmarkov
      _ = 1024 * (ℓ₀ + 1) * ∑ x : Fin ℓ₀ → F, err x := by ring
      _ ≤ (2 ^ w) ^ ℓ₀ * 2 ^ w := hE_all_bound
  -- Step 3: For every good `x ∉ BadX` and `j : Fin w`, self-correction has error `≤ 1 / 16`.
  let decBit (ys : Fin (2 * kH) → BitString w) (x : Fin ℓ₀ → F) (j : Fin w) : Bool :=
    strictMajority (2 * kH) fun t => BitString.selfCorrect (Hx x) (Pi.single j true) (ys t)
  let Gys (ys : Fin (2 * kH) → BitString w) (x : Fin ℓ₀ → F) : F := enc.symm (decBit ys x)
  have hgood_x (x : Fin ℓ₀ → F) (hx : x ∉ BadX) :
      4 ^ kH * #{ys : Fin (2 * kH) → BitString w | Gys ys x ≠ p x} ≤
        w * (2 ^ w) ^ (2 * kH) := by
    have herr_x : 32 * err x ≤ 2 ^ w := by
      simpa only [BadX, mem_filter, mem_univ, true_and, not_lt] using hx
    let BH (j : Fin w) : Finset (BitString w) :=
      univ.filter fun y => BitString.selfCorrect (Hx x) (Pi.single j true) y ≠ enc (p x) j
    have hBH_card (j : Fin w) : 16 * #(BH j) ≤ Fintype.card (BitString w) := by
      have hsc : #(BH j) ≤ 2 * err x := by
        have h1 := BitString.card_filter_selfCorrect_ne_le (Hx x)
          ({i | enc (p x) i = true} : Finset (Fin w)) (Pi.single j true)
        rwa [← BitString.hadamardCode_eq_parityOn, BitString.hadamardCode_single] at h1
      rw [BitString.card]
      linarith
    have hsub : (univ.filter fun ys : Fin (2 * kH) → BitString w => Gys ys x ≠ p x) ⊆
        (univ : Finset (Fin w)).biUnion fun j =>
          univ.filter fun ys : Fin (2 * kH) → BitString w =>
            kH ≤ #{t : Fin (2 * kH) | ys t ∈ BH j} := by
      intro ys hys
      have hne_bits : decBit ys x ≠ enc (p x) := fun heq =>
        (mem_filter.1 hys).2 (by simp only [Gys, heq, enc.symm_apply_apply])
      obtain ⟨j, hj⟩ : ∃ j : Fin w, decBit ys x j ≠ enc (p x) j := by
        by_contra! hall
        exact hne_bits (funext hall)
      refine mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨mem_univ ys, ?_⟩⟩
      have hmaj := le_card_ne_of_strictMajority_ne hj
      rw [show 2 * kH - (2 * kH) / 2 = kH by omega] at hmaj
      simpa only [BH, mem_filter, mem_univ, true_and] using hmaj
    calc 4 ^ kH * #{ys : Fin (2 * kH) → BitString w | Gys ys x ≠ p x}
        ≤ ∑ j : Fin w, 4 ^ kH * #{ys : Fin (2 * kH) → BitString w |
            kH ≤ #{t : Fin (2 * kH) | ys t ∈ BH j}} := by
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
      _ ≤ ∑ _j : Fin w, (Fintype.card (BitString w)) ^ (2 * kH) :=
          sum_le_sum fun j _ => four_pow_mul_card_strictMajority_bad_le (BH j) (hBH_card j) kH
      _ = w * (2 ^ w) ^ (2 * kH) := by
          rw [sum_const, card_univ, Fintype.card_fin, BitString.card, smul_eq_mul]
  -- Step 4: Average over `ys` to find a tuple with `≤ 1 / (32 * (ℓ₀ + 1))` error on good `x`.
  have h4kH : 32 * w * (ℓ₀ + 1) ≤ 4 ^ kH :=
    (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.pow_le_pow_left (by norm_num) kH)
  have hsum_ys :
      32 * (ℓ₀ + 1) * ∑ ys : Fin (2 * kH) → BitString w, #{x ∈ univ \ BadX | Gys ys x ≠ p x} ≤
        ∑ _ys : Fin (2 * kH) → BitString w, (2 ^ w) ^ ℓ₀ := by
    have hswap : ∑ ys : Fin (2 * kH) → BitString w, #{x ∈ univ \ BadX | Gys ys x ≠ p x} =
        ∑ x ∈ univ \ BadX, #{ys : Fin (2 * kH) → BitString w | Gys ys x ≠ p x} := by
      simp only [card_filter]
      exact sum_comm
    have hcard_good : #(univ \ BadX) ≤ (2 ^ w) ^ ℓ₀ :=
      (card_le_card (subset_univ _)).trans_eq
        (by rw [card_univ, Fintype.card_fun, BinaryField.card hw, Fintype.card_fin])
    have hw_mul : w * (32 * (ℓ₀ + 1) * ∑ ys : Fin (2 * kH) → BitString w,
        #{x ∈ univ \ BadX | Gys ys x ≠ p x}) ≤ w * ((2 ^ w) ^ ℓ₀ * (2 ^ w) ^ (2 * kH)) := by
      calc w * (32 * (ℓ₀ + 1) * ∑ ys, #{x ∈ univ \ BadX | Gys ys x ≠ p x})
          = 32 * w * (ℓ₀ + 1) * ∑ ys, #{x ∈ univ \ BadX | Gys ys x ≠ p x} := by ring
        _ ≤ 4 ^ kH * ∑ ys, #{x ∈ univ \ BadX | Gys ys x ≠ p x} := Nat.mul_le_mul_right _ h4kH
        _ = ∑ x ∈ univ \ BadX, 4 ^ kH * #{ys | Gys ys x ≠ p x} := by rw [hswap, mul_sum]
        _ ≤ ∑ _x ∈ univ \ BadX, w * (2 ^ w) ^ (2 * kH) :=
            sum_le_sum fun x hx => hgood_x x (mem_sdiff.1 hx).2
        _ ≤ (2 ^ w) ^ ℓ₀ * (w * (2 ^ w) ^ (2 * kH)) := by
            rw [sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ hcard_good
        _ = w * ((2 ^ w) ^ ℓ₀ * (2 ^ w) ^ (2 * kH)) := by ring
    exact (Nat.le_of_mul_le_mul_left hw_mul (Nat.pos_of_ne_zero hw)).trans_eq <| by
      rw [sum_const, card_univ, Fintype.card_fun, BitString.card, Fintype.card_fin, smul_eq_mul,
        mul_comm]
  have hex_ys : ∃ ys : Fin (2 * kH) → BitString w,
      32 * (ℓ₀ + 1) * #{x ∈ univ \ BadX | Gys ys x ≠ p x} ≤ (2 ^ w) ^ ℓ₀ := by
    by_contra! hall
    have hstrict := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset _).Nonempty)
      fun ys _ => hall ys
    rw [← mul_sum] at hstrict
    omega
  obtain ⟨ys, hys_good⟩ := hex_ys
  refine ⟨Gys ys, fun j => ?_, ?_⟩
  · -- Step 5: Compile bit `j` of `Gys ys` in depth `≤ d + 5` and `≤ 4 * kH * W + 18 * kH` wires.
    have hbit_eq : (fun y : BitString (ℓ₀ * w) =>
          encAdd (Gys ys ((BitString.pointEquiv enc).symm y)) j) =
        (fun y : BitString (ℓ₀ * w) =>
          strictMajority (2 * kH) fun t =>
            H_circ (substitute (appendInputs (ys t)) y) ^^
              H_circ (substitute (appendInputs (Pi.single j true + ys t)) y)) := by
      funext y
      change enc (enc.symm (decBit ys ((BitString.pointEquiv enc).symm y))) j = _
      simp only [Equiv.apply_symm_apply, decBit, BitString.selfCorrect, Hx,
        BitString.pointBits_pointEquiv_symm, substitute_appendInputs]
    rw [hbit_eq]
    have hvote (t : Fin (2 * kH)) :
        ThrComputable (ℓ₀ * w) (d + 4) (2 * W + 8)
          (fun y => H_circ (substitute (appendInputs (ys t)) y) ^^
            H_circ (substitute (appendInputs (Pi.single j true + ys t)) y)) := by
      simpa only [show W + W + 8 = 2 * W + 8 by omega] using
        thrComputable_xor (thrComputable_substitute hH_thr (appendInputs (ys t)))
          (thrComputable_substitute hH_thr (appendInputs (Pi.single j true + ys t)))
    exact (thrComputable_strictMajority hvote).mono (by omega) (by ring_nf; omega)
  · -- Step 6: Combine errors on `BadX` and `univ \ BadX`.
    have hcard_all : #{x : Fin ℓ₀ → F | Gys ys x ≠ p x} ≤
        #BadX + #{x ∈ univ \ BadX | Gys ys x ≠ p x} :=
      (card_le_card fun x hx => by
        by_cases hb : x ∈ BadX
        · exact mem_union_left _ hb
        · exact mem_union_right _
            (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ x, hb⟩, (mem_filter.1 hx).2⟩)).trans
        (card_union_le _ _)
    have h32 : 32 * (ℓ₀ + 1) * #{x : Fin ℓ₀ → F | Gys ys x ≠ p x} ≤ 2 * (2 ^ w) ^ ℓ₀ := by
      calc 32 * (ℓ₀ + 1) * #{x : Fin ℓ₀ → F | Gys ys x ≠ p x}
          ≤ 32 * (ℓ₀ + 1) * (#BadX + #{x ∈ univ \ BadX | Gys ys x ≠ p x}) :=
            Nat.mul_le_mul_left _ hcard_all
        _ = 32 * (ℓ₀ + 1) * #BadX + 32 * (ℓ₀ + 1) * #{x ∈ univ \ BadX | Gys ys x ≠ p x} := by ring
        _ ≤ (2 ^ w) ^ ℓ₀ + (2 ^ w) ^ ℓ₀ := Nat.add_le_add hBadX hys_good
        _ = 2 * (2 ^ w) ^ ℓ₀ := by ring
    exact Nat.le_of_mul_le_mul_left
      ((show 2 * (16 * (ℓ₀ + 1) * #{x : Fin ℓ₀ → F | Gys ys x ≠ p x}) =
        32 * (ℓ₀ + 1) * #{x : Fin ℓ₀ → F | Gys ys x ≠ p x} by ring).trans_le h32) two_pos

/-! ### Piece 4: Stage 3 — Threshold-circuit Impagliazzo hard-core + Yao XOR lemma -/

/-- Stage 3 (original library threshold-circuit instantiation of Yao's XOR lemma and Impagliazzo's
hard-core lemma, after [Yao1982] and [Impagliazzo1995]): instantiates
`exists_hardCoreMeasure_of_strictMajority_closed` and
`IsHardCoreMeasureFor.card_eq_xorPower_div_le` for `ThrComputable`. If a `ThrComputable (k * n) d W`
function `g` agrees with `xorPower f k` on strictly more than a
`1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ k` fraction of inputs (with `1 ≤ 3 * ε ^ 2 * δ ^ 2 * T`),
then there exists a `ThrComputable n (d + 3) (T * (W + 1) + T)` function `h'` agreeing with `f`
on strictly more than a `1 - δ` fraction of inputs. -/
theorem exists_thrComputable_of_approx_xorPower {n k d W T : ℕ} {f : BooleanFunction n}
    {g : BooleanFunction (k * n)} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hg : ThrComputable (k * n) d W g)
    (hagree : 1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ k <
      (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n)) :
    ∃ h' : BooleanFunction n, ThrComputable n (d + 3) (T * (W + 1) + T) h' ∧
      1 - δ < (#{x | h' x = f x} : ℝ) / 2 ^ n := by
  by_contra! hall
  obtain ⟨M, hIcc, hdens, hhard⟩ := exists_hardCoreMeasure_of_strictMajority_closed (f := f)
    (Small := ThrComputable n (d + 2) (W + 1)) (Large := ThrComputable n (d + 3) (T * (W + 1) + T))
    hδ hε hT
    (fun _ _ hjT _ hgs =>
      (thrComputable_strictMajority hgs).mono le_rfl
        (Nat.add_le_add (Nat.mul_le_mul_right _ hjT.le) hjT.le))
    hall
  have hM : IsHardCoreMeasureFor f (ThrComputable n (d + 2) (W + 1)) δ ε M :=
    ⟨hIcc, hdens, hhard⟩
  have hbound := hM.card_eq_xorPower_div_le hε' k (g := g) fun i t b => by
    let ρ : Fin (k * n) → Fin n ⊕ Bool := fun p =>
      let q := finProdFinEquiv.symm p
      if q.1 = i then .inl q.2 else .inr (t q.1 q.2)
    have hsub_eq : (fun y : BitString n => g (BitString.blocksEquiv.symm (Function.update t i y)) ^^
        b) = fun y => g (substitute ρ y) ^^ b := by
      funext y
      congr 2
      funext p
      rw [BitString.blocksEquiv_symm_apply]
      dsimp only [substitute, ρ]
      set q := finProdFinEquiv.symm p
      by_cases hq : q.1 = i
      · subst hq
        simp only [↓reduceIte, Function.update_self, Sum.elim_inl]
      · rw [Function.update_of_ne hq]
        simp only [hq, ↓reduceIte, Sum.elim_inr, id_eq]
    rw [hsub_eq]
    exact thrComputable_xor_const (thrComputable_substitute hg ρ) b
  exact not_lt_of_ge hbound hagree

/-! ### Piece 5: Stage 4 — Threshold-circuit Nisan–Wigderson reconstruction -/

/-- Any `a`-junta (`DependsOn h S` with `#S ≤ a`) is computed by a depth-`≤ 3` DNF threshold
circuit using at most `(a + 1) * 2 ^ a + a` wires (sharing the `≤ a` variable negations). -/
private theorem thrComputable_junta {n a : ℕ} {h : BooleanFunction n} {S : Finset (Fin n)}
    (hS : #S ≤ a) (hdep : DependsOn h S) :
    ThrComputable n 3 ((a + 1) * 2 ^ a + a) h := by
  classical
  let k := #S
  let e : Fin k ≃ S := S.equivFin.symm
  let pos : Fin k → Fin n := fun t => (e t).val
  let hRed : BitString k → Bool := fun v =>
    h fun q => if hq : q ∈ S then v (e.symm ⟨q, hq⟩) else false
  have h_eq_red (x : BitString n) : h x = hRed (fun t => x (pos t)) :=
    hdep fun q hq => by
      have hqS : q ∈ S := Finset.mem_coe.1 hq
      simp only [hqS, ↓reduceDIte, pos]
      exact congrArg x (congrArg Subtype.val (e.apply_symm_apply ⟨q, hqS⟩).symm)
  let Tset : Finset (BitString k) := univ.filter fun v => hRed v = true
  let mT := #Tset
  let eT : Fin mT ≃ Tset := Tset.equivFin.symm
  have hmT_le : mT ≤ 2 ^ k := (card_le_card (subset_univ _)).trans_eq BitString.card
  let litLayer : Circuit Threshold.signature n (k + k) :=
    (Circuit.wiring Threshold.signature pos).append
      (Circuit.pi fun t : Fin k => Circuit.oneGate (σ := Threshold.signature) .not fun _ => pos t)
  let minterm (idx : Fin mT) : Circuit Threshold.signature (k + k) 1 :=
    Circuit.oneGate (σ := Threshold.signature) (.threshold k k)
      fun t : Fin k => if (eT idx).val t then Fin.castAdd k t else Fin.natAdd k t
  let topOr : Circuit Threshold.signature mT 1 :=
    Circuit.oneGate (σ := Threshold.signature) (.threshold mT 1) id
  refine ⟨topOr.comp ((Circuit.pi minterm).comp litLayer), fun x => funext fun o => ?_,
    by circuit_bound [litLayer, minterm, topOr], ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, Circuit.eval_comp, single_apply, h_eq_red x]
    simp only [topOr, Circuit.eval_oneGate, Threshold.interpretation_threshold, id_eq,
      threshold_one_right, Circuit.eval_pi, minterm, threshold_self]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨idx, hidx⟩
      rw [decide_eq_true_iff] at hidx
      have hv : (fun t => x (pos t)) = (eT idx).val := funext fun t => by
        have ht := hidx t
        cases he : (eT idx).val t <;>
          simpa only [he, Bool.false_eq_true, ↓reduceIte, litLayer, Circuit.eval_append,
            Fin.append_left, Fin.append_right, Circuit.eval_wiring, Circuit.eval_pi,
            Circuit.eval_oneGate, Threshold.interpretation_not, Bool.not_eq_true',
            Function.comp_apply] using ht
      exact hv ▸ (mem_filter.1 (eT idx).property).2
    · intro htrue
      refine ⟨eT.symm ⟨fun t => x (pos t), mem_filter.2 ⟨mem_univ _, htrue⟩⟩, ?_⟩
      rw [decide_eq_true_iff]
      intro t
      simp only [Equiv.apply_symm_apply]
      cases hxt : x (pos t)
      · simp only [hxt, Bool.false_eq_true, ↓reduceIte, litLayer, Circuit.eval_append,
          Fin.append_right, Circuit.eval_pi, Circuit.eval_oneGate, Threshold.interpretation_not,
          Bool.not_false]
      · simp only [↓reduceIte, litLayer, Circuit.eval_append, Fin.append_left,
          Circuit.eval_wiring, Function.comp_apply, hxt]
  · change (topOr.comp ((Circuit.pi minterm).comp litLayer)).program.cost
        Threshold.signature.Arity ≤ (a + 1) * 2 ^ a + a
    rw [Circuit.cost_program_comp, Circuit.cost_program_comp, Circuit.cost_program_pi]
    have hlit_w : litLayer.program.cost Threshold.signature.Arity = k := by
      dsimp only [litLayer]
      rw [Circuit.cost_program_append, Circuit.cost_program_wiring, Nat.zero_add,
        Circuit.cost_program_pi]
      simp only [Circuit.cost_program_oneGate, Threshold.signature, Threshold.Op.arity,
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hmin_w :
        ∑ idx : Fin mT, (minterm idx).program.cost Threshold.signature.Arity = mT * k := by
      simp only [minterm, Circuit.cost_program_oneGate, Threshold.signature, Threshold.Op.arity,
        sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hor_w : topOr.program.cost Threshold.signature.Arity = mT :=
      Circuit.cost_program_oneGate (σ := Threshold.signature) (.threshold mT 1) id _
    rw [hlit_w, hmin_w, hor_w]
    have hmT_a : mT ≤ 2 ^ a := hmT_le.trans (Nat.pow_le_pow_right (by norm_num) hS)
    have : (k + 1) * mT ≤ (a + 1) * 2 ^ a := Nat.mul_le_mul (Nat.add_le_add_right hS 1) hmT_a
    nlinarith

/-- Negating a deterministic Boolean test complements its acceptance probability on any `PMF`. -/
private theorem toReal_bind_pure_not {α : Type*} (μ : PMF α) (q : α → Bool) :
    ((μ.bind fun y => PMF.pure (!q y)) true).toReal =
      1 - ((μ.bind fun y => PMF.pure (q y)) true).toReal := by
  have hflip : (μ.bind fun y => PMF.pure (!q y)) true = (μ.bind fun y => PMF.pure (q y)) false := by
    simp only [PMF.bind_apply, PMF.pure_apply]
    exact tsum_congr fun y => by cases q y <;> simp
  have hsum : (μ.bind fun y => PMF.pure (q y)) false +
      (μ.bind fun y => PMF.pure (q y)) true = 1 := by
    have htsum := (μ.bind fun y => PMF.pure (q y)).tsum_coe
    rwa [tsum_bool] at htsum
  ennreal_to_real at hsum
  rw [hflip]
  linarith

/-- Stage 4 (original library threshold-circuit bound, after [NisanWigderson1994] and
[AroraBarak09, Chapter 20]): any depth-`≤ d₀`, wire-`≤ W` threshold distinguisher with advantage
`≥ ε` (of either sign) against `NisanWigderson.generator D g` yields a
`ThrComputable n_xor (d₀ + 4) (W + M * ((a + 1) * 2 ^ a + a) + 2)` predictor agreeing with `g`
on at least a `1 / 2 + ε / M` fraction of inputs. -/
theorem exists_thrComputable_of_nw_distinguisher {ℓ_seed n_xor a M d₀ W : ℕ}
    (D : NisanWigderson.Design ℓ_seed n_xor a M) (hM : 0 < M)
    (g : BooleanFunction n_xor)
    (T : Circuit Threshold.signature M 1) (hd₀ : T.depth ≤ d₀) (hW : T.totalFanIn ≤ W)
    {ε : ℝ}
    (hε : ε ≤ (NisanWigderson.generator D g).advantage
      (fun y => PMF.pure (T.eval Threshold.interpretation y 0))) :
    ∃ g' : BooleanFunction n_xor,
      ThrComputable n_xor (d₀ + 4) (W + M * ((a + 1) * 2 ^ a + a) + 2) g' ∧
      1 / 2 + ε / M ≤ (#{x | g' x = g x} : ℝ) / 2 ^ n_xor := by
  classical
  let test : (Fin M → Bool) → Bool := fun y => T.eval Threshold.interpretation y 0
  have hsign : ∃ flipT : Bool,
      ε ≤ ((NisanWigderson.generator D g).realExperiment
            (fun y => PMF.pure (test y ^^ flipT)) true).toReal -
          (Generator.idealExperiment
            (fun y => PMF.pure (test y ^^ flipT)) true).toReal := by
    rw [Generator.advantage] at hε
    rcases le_abs.1 hε with hpos | hneg
    · exact ⟨false, by simpa only [Bool.xor_false] using hpos⟩
    · refine ⟨true, ?_⟩
      simp only [Bool.xor_true, Generator.realExperiment, Generator.idealExperiment] at hneg ⊢
      rw [toReal_bind_pure_not, toReal_bind_pure_not]
      linarith
  obtain ⟨flipT, hsigned⟩ := hsign
  obtain ⟨i, s, bit, r, u, hscard, hdep, hagree⟩ :=
    NisanWigderson.exists_dependsOn_half_add_div_le_card_nextBitGuess_eq
      D g (fun y => test y ^^ flipT) hM hsigned
  choose inC hinC using fun j : Fin M =>
    show ∃ Cj : Circuit Threshold.signature n_xor 1,
        (∀ x, Cj.eval Threshold.interpretation x 0 =
          if hji : (j : ℕ) < i then bit ⟨j, hji⟩ x else if j = i then r else u j) ∧
        Cj.depth ≤ 3 ∧ Cj.totalFanIn ≤ (a + 1) * 2 ^ a + a by
      by_cases hji : (j : ℕ) < i
      · obtain ⟨Cj, hCj, hCjd, hCjW⟩ := thrComputable_junta (hscard ⟨j, hji⟩) (hdep ⟨j, hji⟩)
        exact ⟨Cj, fun x => by rw [congrFun (hCj x) 0, single_apply, dite_eq_left hji], hCjd, hCjW⟩
      · exact ⟨thrConst n_xor (if j = i then r else u j),
          fun x => by rw [eval_thrConst, dite_eq_right hji],
          by rw [depth_thrConst]; omega, by rw [totalFanIn_thrConst]; exact Nat.zero_le _⟩
  let topNeg : Circuit Threshold.signature 1 1 := Threshold.negIf (flipT ^^ !r)
  refine ⟨fun x => nextBitGuess (fun y => test y ^^ flipT) i r u (fun j => bit j x),
    ⟨topNeg.comp (T.comp (Circuit.pi inC)), fun x => funext fun o => ?_, ?_, ?_⟩, hagree⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, Circuit.eval_comp, single_apply]
    simp only [topNeg, Threshold.eval_negIf, nextBitGuess, test]
    have hin_eq : (Circuit.pi inC).eval Threshold.interpretation x =
        fun j : Fin M =>
          if hji : (j : ℕ) < i then bit ⟨j, hji⟩ x else if j = i then r else u j :=
      funext fun j => (congrFun (Circuit.eval_pi inC x) j).trans ((hinC j).1 x)
    rw [hin_eq]
    cases T.eval Threshold.interpretation _ 0 <;> cases flipT <;> cases r <;> rfl
  · have hin_d (j : Fin M) : (inC j).depth ≤ 3 := (hinC j).2.1
    circuit_bound [topNeg]
  · change (topNeg.comp (T.comp (Circuit.pi inC))).program.cost Threshold.signature.Arity ≤ _
    rw [Circuit.cost_program_comp, Circuit.cost_program_comp, Circuit.cost_program_pi]
    have hpi : ∑ j : Fin M, (inC j).program.cost Threshold.signature.Arity ≤
        M * ((a + 1) * 2 ^ a + a) :=
      (sum_le_sum fun j _ => (hinC j).2.2).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    have hneg : topNeg.program.cost Threshold.signature.Arity ≤ 1 := totalFanIn_negIf_le _
    change (∑ j : Fin M, (inC j).program.cost Threshold.signature.Arity) + T.totalFanIn +
        topNeg.program.cost Threshold.signature.Arity ≤ _
    omega

/-! ### Piece 6: Multilinear-LDE + Hadamard + XOR parameters and reconstruction -/

/-- Reindex a Boolean function on `ℓ₀` bits to `ℓ₀ * 1` bits for multilinear LDE encoding. -/
@[expose] def asUnitBlocks {ℓ₀ : ℕ} (f : BooleanFunction ℓ₀) : BooleanFunction (ℓ₀ * 1) :=
  fun x => f (x ∘ Fin.cast (Nat.mul_one ℓ₀).symm)

/-- Parameters of the multilinear-LDE + Hadamard + XOR hardness encoding on `ℓ₀`-bit functions for
an `M`-bit Nisan–Wigderson generator. -/
structure MultilinearXorParams where
  /-- Degree of the explicit binary field `BinaryField w`. -/
  w : ℕ
  /-- Number of XOR repetitions. -/
  k : ℕ
  /-- Input length `ℓ₀ * w + w` of a single LDE+Hadamard block. -/
  nH : ℕ

/-- Explicit parameter choice for `multilinearXorFun` on `ℓ₀`-bit truth-table inputs and an
`M`-bit Nisan–Wigderson generator. -/
@[expose] def multilinearXorParams (ℓ₀ M : ℕ) : MultilinearXorParams :=
  let w := max 2 (Nat.log 2 (ℓ₀ + 2) + 1)
  let k := 1024 * (ℓ₀ + 1) * (Nat.log 2 (12 * M) + 1)
  { w := w, k := k, nH := ℓ₀ * w + w }

/-- Total input length of `multilinearXorFun f M`. -/
abbrev multilinearXorInputLen (ℓ₀ M : ℕ) : ℕ :=
  (multilinearXorParams ℓ₀ M).k *
    (ℓ₀ * (multilinearXorParams ℓ₀ M).w + (multilinearXorParams ℓ₀ M).w)

/-- Elementary bounds on the field degree `w = (multilinearXorParams ℓ₀ M).w`. -/
theorem multilinearXorParams_w_bounds (ℓ₀ M : ℕ) :
    2 ≤ (multilinearXorParams ℓ₀ M).w ∧
    ℓ₀ + 2 ≤ 2 ^ (multilinearXorParams ℓ₀ M).w ∧
    2 ^ (multilinearXorParams ℓ₀ M).w ≤ 4 * (ℓ₀ + 2) ∧
    (multilinearXorParams ℓ₀ M).w ≤ ℓ₀ + 2 := by
  dsimp only [multilinearXorParams]
  refine ⟨le_max_left _ _,
    (Nat.lt_pow_succ_log_self one_lt_two (ℓ₀ + 2)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)), ?_, ?_⟩
  · rcases le_total (Nat.log 2 (ℓ₀ + 2) + 1) 2 with hle | hge
    · rw [max_eq_left hle]
      omega
    · rw [max_eq_right hge, pow_succ']
      have := Nat.pow_log_le_self 2 (show ℓ₀ + 2 ≠ 0 by omega)
      omega
  · refine max_le (by omega) ?_
    have := Nat.log_lt_self 2 (show ℓ₀ + 2 ≠ 0 by omega)
    omega

/-- The multilinear-LDE + Hadamard + `k`-fold XOR encoding of `f : BooleanFunction ℓ₀` for an
`M`-bit Nisan–Wigderson generator. -/
@[expose] noncomputable def multilinearXorFun {ℓ₀ : ℕ} (f : BooleanFunction ℓ₀) (M : ℕ) :
    BooleanFunction (multilinearXorInputLen ℓ₀ M) :=
  have hw : (multilinearXorParams ℓ₀ M).w ≠ 0 := by
    have := (multilinearXorParams_w_bounds ℓ₀ M).1
    omega
  have h1w : 1 ≤ (multilinearXorParams ℓ₀ M).w := by
    have := (multilinearXorParams_w_bounds ℓ₀ M).1
    omega
  xorPower (hardnessEncode (BinaryField.equivBits hw).toEquiv (BinaryField.embed hw h1w)
    (asUnitBlocks f)) (multilinearXorParams ℓ₀ M).k

/-- Elementary Bernoulli bound: `(1 - 1 / N) ^ N ≤ 1 / 2` for every `N ≥ 2`. -/
private theorem one_sub_inv_pow_le_half {N : ℕ} (hN : 2 ≤ N) :
    (1 - 1 / (N : ℝ)) ^ N ≤ 1 / 2 := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  set x : ℝ := 1 / ((N : ℝ) - 1) with hx_def
  have hbern : 1 + (N : ℝ) * x ≤ (1 + x) ^ N :=
    one_add_mul_le_pow (by linarith [show 0 < x by positivity]) N
  have hNx : (1 : ℝ) ≤ (N : ℝ) * x := by
    rw [hx_def, mul_one_div, one_le_div hN1pos]
    linarith
  have hpow_prod : (1 - 1 / (N : ℝ)) ^ N * (1 + x) ^ N = 1 := by
    rw [← mul_pow, show (1 - 1 / (N : ℝ)) * (1 + x) = 1 by rw [hx_def]; field_simp; ring, one_pow]
  have hnn : (0 : ℝ) ≤ (1 - 1 / (N : ℝ)) ^ N :=
    pow_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) N
  nlinarith

/-- Pure-`ℕ` polynomial wire-count bound assembling Stages 4 → 3 → 2 → 1. -/
private theorem multilinearXor_wire_bound {ℓ₀ M a W w : ℕ} (hM : 1 ≤ M) (hw_le : w ≤ ℓ₀ + 2) :
    let W4 := W + M * ((a + 1) * 2 ^ a + a) + 2
    let Thc := 48 * 1024 ^ 2 * M ^ 2 * (ℓ₀ + 1) ^ 2
    let W3 := Thc * (W4 + 1) + Thc
    let kH := Nat.log 2 (32 * w * (ℓ₀ + 1)) + 1
    let W2 := 4 * kH * W3 + 18 * kH
    2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W2 + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀ ≤
      2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (a + 1) * 2 ^ a + 2) := by
  intro W4 Thc W3 kH W2
  let B : ℕ := W + M * (a + 1) * 2 ^ a + 2
  have hW4_le : W4 ≤ 2 * B := by
    have ha : a ≤ (a + 1) * 2 ^ a := le_mul_of_le_of_one_le (Nat.le_succ a) Nat.one_le_two_pow
    have hMa : M * ((a + 1) * 2 ^ a + a) ≤ 2 * (M * (a + 1) * 2 ^ a) := by nlinarith
    dsimp only [W4, B]
    omega
  have hThc_le : Thc ≤ 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 := by
    have hconst : 48 * 1024 ^ 2 ≤ 2 ^ 26 := by norm_num
    have hMle : M ≤ M + 2 := by omega
    have hℓle : ℓ₀ + 1 ≤ ℓ₀ + 2 := by omega
    dsimp only [Thc]
    gcongr
  have hW3_le : W3 ≤ 3 * 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 * B := by
    have h1 : W4 + 2 ≤ 3 * B := by dsimp only [B] at hW4_le ⊢; omega
    calc W3 = Thc * (W4 + 2) := by dsimp only [W3]; ring
      _ ≤ (2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2) * (3 * B) := Nat.mul_le_mul hThc_le h1
      _ = 3 * 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 * B := by ring
  have hkH_le : kH ≤ 5 * (ℓ₀ + 2) := by
    have harg : 32 * w * (ℓ₀ + 1) < 2 ^ (5 + 2 * (ℓ₀ + 2)) := by
      have h1 : w * (ℓ₀ + 1) ≤ (ℓ₀ + 2) ^ 2 := by nlinarith
      have h2 : ℓ₀ + 2 < 2 ^ (ℓ₀ + 2) := Nat.lt_two_pow_self
      have h3 : (ℓ₀ + 2) ^ 2 < 2 ^ (2 * (ℓ₀ + 2)) := by
        rw [sq, two_mul, pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt h2 h2
      rw [pow_add]
      nlinarith [show (2 : ℕ) ^ 5 = 32 by norm_num]
    have hlog : Nat.log 2 (32 * w * (ℓ₀ + 1)) < 5 + 2 * (ℓ₀ + 2) := by
      by_cases h0 : 32 * w * (ℓ₀ + 1) = 0
      · rw [h0, Nat.log_zero_right]
        omega
      · exact Nat.log_lt_of_lt_pow h0 harg
    dsimp only [kH]
    omega
  have hW2_le : W2 ≤ 330 * 2 ^ 26 * (ℓ₀ + 2) ^ 3 * (M + 2) ^ 2 * B := by
    have hW3_ge1 : 1 ≤ W3 := by
      have : 1 ≤ Thc := Nat.succ_le_of_lt (by dsimp only [Thc]; positivity)
      dsimp only [W3]
      omega
    have hW2_mul : W2 ≤ 22 * kH * W3 := by
      have : 18 * kH ≤ 18 * kH * W3 := Nat.le_mul_of_pos_right _ hW3_ge1
      dsimp only [W2]
      linarith
    calc W2 ≤ 22 * kH * W3 := hW2_mul
      _ ≤ 22 * (5 * (ℓ₀ + 2)) * (3 * 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 * B) := by gcongr
      _ = 330 * 2 ^ 26 * (ℓ₀ + 2) ^ 3 * (M + 2) ^ 2 * B := by ring
  have hpw_le : (ℓ₀ + 1) * w ≤ (ℓ₀ + 2) ^ 2 := by nlinarith
  have hsq_le : ((ℓ₀ + 1) * w + 1) ^ 2 ≤ 4 * (ℓ₀ + 2) ^ 4 := by
    have h1 : (ℓ₀ + 1) * w + 1 ≤ 2 * (ℓ₀ + 2) ^ 2 := by
      have := Nat.one_le_pow 2 (ℓ₀ + 2) (by omega)
      omega
    exact (Nat.pow_le_pow_left h1 2).trans_eq (by ring)
  have hℓ5_le : (ℓ₀ + 2) ^ 5 ≤ (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B := by
    have h1 : (ℓ₀ + 2) ^ 5 ≤ (ℓ₀ + 2) ^ 6 := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 1 ≤ (M + 2) ^ 2 * B := Nat.succ_le_of_lt (by dsimp only [B]; positivity)
    calc (ℓ₀ + 2) ^ 5 ≤ (ℓ₀ + 2) ^ 6 := h1
      _ ≤ (ℓ₀ + 2) ^ 6 * ((M + 2) ^ 2 * B) := Nat.le_mul_of_pos_right _ h2
      _ = (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B := by ring
  have hℓ1_le : ℓ₀ + 2 ≤ (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B :=
    (Nat.le_self_pow (by omega : 5 ≠ 0) (ℓ₀ + 2)).trans hℓ5_le
  have hC1_le : 2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W2 + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀ ≤
      2 * (ℓ₀ + 2) ^ 3 * W2 + 8 * (ℓ₀ + 2) ^ 5 + (ℓ₀ + 2) := by
    have hstep : 2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W2 + ((ℓ₀ + 1) * w + 1) ^ 2) ≤
        2 * (ℓ₀ + 2) * ((ℓ₀ + 2) ^ 2 * W2 + 4 * (ℓ₀ + 2) ^ 4) := by gcongr; omega
    linarith [show 2 * (ℓ₀ + 2) * ((ℓ₀ + 2) ^ 2 * W2 + 4 * (ℓ₀ + 2) ^ 4) =
      2 * (ℓ₀ + 2) ^ 3 * W2 + 8 * (ℓ₀ + 2) ^ 5 by ring]
  calc 2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W2 + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀
      ≤ 2 * (ℓ₀ + 2) ^ 3 * W2 + 8 * (ℓ₀ + 2) ^ 5 + (ℓ₀ + 2) := hC1_le
    _ ≤ 2 * (ℓ₀ + 2) ^ 3 * (330 * 2 ^ 26 * (ℓ₀ + 2) ^ 3 * (M + 2) ^ 2 * B) +
          8 * ((ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B) + ((ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B) := by gcongr
    _ = (660 * 2 ^ 26 + 9) * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B := by ring
    _ ≤ 2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B := by
        have : 660 * 2 ^ 26 + 9 ≤ 2 ^ 36 := by norm_num
        gcongr

/-- Combined constant-depth `TC⁰` Nisan–Wigderson reconstruction (original library composition and
explicit wire/depth constants, built after [BabaiFortnowNisanWigderson1993], [Yao1982],
[NisanWigderson1994], [Impagliazzo1995], [ShaltielViola2010], and [ChenTell2019]).

If a threshold circuit `T` of depth `≤ d₀` and wire count `≤ W` distinguishes
`NisanWigderson.generator D (multilinearXorFun f M)` from uniform with advantage at least `1 / 6`,
then `f` is computed exactly by a threshold circuit of depth at most `d₀ + 18` and wire count at
most `2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (a + 1) * 2 ^ a + 2)`.

**Regime note:** relative to the brute-force `O(ℓ₀ * 2 ^ ℓ₀)` DNF circuit bound on `ℓ₀`-bit
functions, the wire bound is nontrivial in the standard NW parameter regime where
`W + M * (a + 1) * 2 ^ a ≪ 2 ^ ℓ₀ / (2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2)` (for example,
`a = O(log M)` and polynomial `M, W` vs. superpolynomial `2 ^ ℓ₀`, or `2 ^ ℓ₀ = n ^ (1 + Ω(1))`
with small-overlap designs). -/
theorem exists_thrCircuit_of_nw_distinguisher_multilinearXor
    {ℓ₀ M ℓ_seed a d₀ W : ℕ} (hM : 1 ≤ M)
    (f : BooleanFunction ℓ₀)
    (D : NisanWigderson.Design ℓ_seed (multilinearXorInputLen ℓ₀ M) a M)
    (T : Circuit Threshold.signature M 1) (hd₀ : T.depth ≤ d₀) (hW : T.totalFanIn ≤ W)
    (hadv : (1 / 6 : ℝ) ≤ (NisanWigderson.generator D (multilinearXorFun f M)).advantage
      (fun y => PMF.pure (T.eval Threshold.interpretation y 0))) :
    ∃ C : Circuit Threshold.signature ℓ₀ 1,
      C.Computes Threshold.interpretation (single f) ∧
      C.depth ≤ d₀ + 18 ∧
      C.totalFanIn ≤ 2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (a + 1) * 2 ^ a + 2) := by
  classical
  set p := multilinearXorParams ℓ₀ M with hp_def
  obtain ⟨hw2, hq, _, hw_le⟩ := multilinearXorParams_w_bounds ℓ₀ M
  rw [← hp_def] at hw2 hq hw_le
  have hw0 : p.w ≠ 0 := by omega
  have h1w : 1 ≤ p.w := by omega
  -- Stage 4: NW reconstruction gives `g'` agreeing with `multilinearXorFun f M` on `≥ 1/2+1/(6M)`.
  obtain ⟨g', hg'_thr, hg'_agree⟩ := exists_thrComputable_of_nw_distinguisher
    D (by omega : 0 < M) (multilinearXorFun f M) T hd₀ hW hadv
  -- Stage 3: Yao XOR lemma + Impagliazzo hard-core gives `H_circ` with agreement `> 1 - δ`.
  let N : ℕ := 1024 * (ℓ₀ + 1)
  let t : ℕ := Nat.log 2 (12 * M) + 1
  let δ : ℝ := 1 / (N : ℝ)
  let ε : ℝ := 1 / (12 * (M : ℝ))
  let Thc : ℕ := 48 * 1024 ^ 2 * M ^ 2 * (ℓ₀ + 1) ^ 2
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hε' : ε ≤ 1 / 2 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hThc : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * (Thc : ℝ) := by
    have hcalc : 3 * ε ^ 2 * δ ^ 2 * (Thc : ℝ) = 1 := by
      dsimp only [ε, δ, N, Thc]
      push_cast
      field_simp
      ring
    linarith
  have hpow_le : (1 - δ) ^ p.k ≤ 1 / (12 * (M : ℝ)) := by
    rw [show p.k = N * t from rfl, pow_mul]
    have hstep : ((1 - δ) ^ N) ^ t ≤ (1 / 2 : ℝ) ^ t :=
      pow_le_pow_left₀ (pow_nonneg (by
        rw [sub_nonneg]
        refine (div_le_one (by dsimp only [N]; positivity)).2 ?_
        exact_mod_cast (show 1 ≤ N by dsimp only [N]; omega)) N)
        (one_sub_inv_pow_le_half (show 2 ≤ N by dsimp only [N]; omega)) t
    have hhalf_t : (1 / 2 : ℝ) ^ t ≤ 1 / (12 * (M : ℝ)) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (12 * M)).le
    exact hstep.trans hhalf_t
  let innerH : BooleanFunction (ℓ₀ * p.w + p.w) :=
    hardnessEncode (BinaryField.equivBits hw0).toEquiv (BinaryField.embed hw0 h1w) (asUnitBlocks f)
  have hstrict_agree : 1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ p.k <
      (#{x | g' x = xorPower innerH p.k x} : ℝ) / 2 ^ (p.k * (ℓ₀ * p.w + p.w)) := by
    have h1 : (1 / 2 - ε) * (1 - δ) ^ p.k ≤ (1 / 2) * (1 / (12 * (M : ℝ))) :=
      (mul_le_mul_of_nonneg_left hpow_le (by linarith)).trans
        (by nlinarith [show (0 : ℝ) < ε by dsimp only [ε]; positivity,
          show (0 : ℝ) ≤ 1 / (12 * (M : ℝ)) by positivity])
    have h2 : 1 / 2 + ε + (1 / 2) * (1 / (12 * (M : ℝ))) < 1 / 2 + (1 / 6 : ℝ) / (M : ℝ) := by
      dsimp only [ε]
      have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
      linarith [show 1 / (12 * (M : ℝ)) = (1 / 12) * (1 / (M : ℝ)) by ring,
        show (1 / 6 : ℝ) / (M : ℝ) = (1 / 6) * (1 / (M : ℝ)) by ring]
    exact lt_of_le_of_lt (by linarith) (lt_of_lt_of_le h2 hg'_agree)
  obtain ⟨H_circ, hH_thr, hH_agree⟩ := exists_thrComputable_of_approx_xorPower
    (by dsimp only [δ, N]; positivity) (by dsimp only [ε]; positivity)
    hε' hThc hg'_thr hstrict_agree
  -- Stage 2: Hadamard unique decoder recovers `G` approximating `truthTableExtension`.
  have hH_agree' : 1 - 1 / (1024 * ((ℓ₀ : ℝ) + 1)) ≤
      (#{y | H_circ y = innerH y} : ℝ) / 2 ^ (ℓ₀ * p.w + p.w) := by
    have : δ = 1 / (1024 * ((ℓ₀ : ℝ) + 1)) := by
      dsimp only [δ, N]
      push_cast
      rfl
    linarith
  obtain ⟨G, hG_thr, hG_err⟩ :=
    exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode
      hw0 h1w (asUnitBlocks f) H_circ hH_thr hH_agree'
  -- Stage 1: Multilinear LDE Lagrange line self-correction recovers `asUnitBlocks f`.
  obtain ⟨C1, hC1_comp, hC1_d, hC1_w⟩ :=
    thrComputable_of_approx_truthTableExtension hw0 h1w hq (asUnitBlocks f) G hG_thr hG_err
  let castWire : Circuit Threshold.signature ℓ₀ (ℓ₀ * 1) :=
    Circuit.wiring Threshold.signature (Fin.cast (Nat.mul_one ℓ₀))
  refine ⟨C1.comp castWire, fun x => funext fun o => ?_, by circuit_bound [castWire], ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, congrFun (hC1_comp _) 0,
      single_apply, single_apply, asUnitBlocks]
    congr 1
  · change (C1.comp castWire).program.cost Threshold.signature.Arity ≤ _
    rw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Nat.zero_add]
    exact hC1_w.trans (multilinearXor_wire_bound hM hw_le)

/-! ### Piece 7: Explicit bit-list evaluator for `multilinearXorFun` -/

/-- One Hadamard-of-multilinear-LDE block of `multilinearXorProgram`, given a precomputed binary
field multiplication table `tab`, field degree `w`, dimension `ℓ₀`, and accepted `ℓ₀`-bit inputs
`pts`. -/
@[expose] def multilinearHardnessBlock (tab : List (List (List Bool))) (w ℓ₀ : ℕ)
    (pts : List (List Bool)) (blk : List Bool) : Bool :=
  Cslib.BitString.listDot ((blk.drop (ℓ₀ * w)).take w)
    (Cslib.HardnessEncoding.ldeVal tab w 1 ℓ₀ (BitString.enumList 1) pts
      ((List.range ℓ₀).map fun i => (blk.drop (i * w)).take w))

/-- Explicit bit-list program for `multilinearXorFun (L.slice ℓ₀) M`, given a decider `gL` of
`L`. Precomputes `BinaryField.fieldTable w` and the accepted `ℓ₀`-bit inputs once, then folds
`xor` over the `k` blocks of length `nH`. -/
@[expose] def multilinearXorProgram (gL : List Bool → Bool) (ℓ₀ M : ℕ) (y : List Bool) : Bool :=
  let p := multilinearXorParams ℓ₀ M
  let tab := BinaryField.fieldTable p.w
  let pts := (BitString.enumList ℓ₀).filter gL
  (List.range p.k).foldl (fun acc j =>
    xor acc (multilinearHardnessBlock tab p.w ℓ₀ pts ((y.drop (j * p.nH)).take p.nH))) false

/-- Left-folding `xor` over `List.range k` computes `parity k`. -/
private theorem foldl_xor_range (k : ℕ) (F : ℕ → Bool) :
    (List.range k).foldl (fun acc j => xor acc (F j)) false =
      parity k (fun j : Fin k => F j.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      parity, parityOn_eq_sum, parity, parityOn_eq_sum, Fin.sum_univ_castSucc, Bool.add_eq_xor]
    rfl

/-- Reindexing `L.slice (ℓ₀ * 1)` agrees with `asUnitBlocks (L.slice ℓ₀)`. -/
private theorem slice_mul_one_eq_asUnitBlocks (L : Language Bool) (ℓ₀ : ℕ) :
    L.slice (ℓ₀ * 1) = asUnitBlocks (L.slice ℓ₀) := by
  funext z
  simp only [asUnitBlocks, Language.slice, decide_eq_decide]
  suffices h : List.ofFn z = List.ofFn (z ∘ Fin.cast (Nat.mul_one ℓ₀).symm) by rw [h]
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]

/-- Reading the `i`-th `w`-bit coordinate block of `List.ofFn x` decodes coordinate `i` of
`(BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm`. -/
private theorem fieldOfBits_drop_take_ofFn {w ℓ₀ : ℕ} (hw : w ≠ 0)
    (x : BitString (ℓ₀ * w + w)) (i : Fin ℓ₀) :
    BinaryField.fieldOfBits (BinaryField.basis hw)
        (((List.ofFn x).drop (i * w)).take w) =
      (BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
        (fun k => x (Fin.castAdd w k)) i := by
  rw [BinaryField.fieldOfBits_basis, BitString.pointEquiv_symm_apply]
  apply congrArg (BinaryField.equivBits hw).symm
  funext j
  have hlt : i.val * w + j.val < ℓ₀ * w + w := by
    have hi : (i.val + 1) * w ≤ ℓ₀ * w := Nat.mul_le_mul_right w i.isLt
    have hj := j.isLt
    nlinarith
  rw [BitString.block_apply, List.getD_take_drop (List.ofFn x) (i * w) j.isLt false,
    List.getD_ofFn_of_lt x hlt false]
  congr 1
  ext
  simp only [Fin.val_castAdd, finProdFinEquiv_apply_val]
  ring

/-- The last `w` bits of `List.ofFn x` equal `List.ofFn (fun j => x (Fin.natAdd (ℓ₀ * w) j))`. -/
private theorem drop_take_tail_ofFn {w ℓ₀ : ℕ} (x : BitString (ℓ₀ * w + w)) :
    ((List.ofFn x).drop (ℓ₀ * w)).take w =
      List.ofFn fun j : Fin w => x (Fin.natAdd (ℓ₀ * w) j) := by
  refine List.ext_getElem (by
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega) fun j h₁ h₂ => ?_
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  rfl

/-- `BitString.listDot` computes the Boolean dot product of the field element's bits with
the mask `r`. -/
private theorem listDot_ofFn_eq {w : ℕ} (hw : w ≠ 0) {a : List Bool} (ha : a.length = w)
    (r : BitString w) :
    Cslib.BitString.listDot (List.ofFn r) a =
      BinaryField.equivBits hw (BinaryField.fieldOfBits (BinaryField.basis hw) a) ⬝ᵥ r := by
  have ha_eq : a =
      List.ofFn (BinaryField.equivBits hw (BinaryField.fieldOfBits (BinaryField.basis hw) a)) := by
    refine List.ext_getElem (by simp [ha]) fun j h₁ h₂ => ?_
    rw [List.getElem_ofFn, BinaryField.equivBits_fieldOfBits, List.getD_eq_getElem a false h₁]
  conv_lhs => rw [ha_eq]
  rw [Cslib.BitString.listDot_ofFn, dotProduct_comm]

/-- On a single block `List.ofFn x`, `multilinearHardnessBlock` computes `hardnessEncode` of
`asUnitBlocks (L.slice ℓ₀)`. -/
private theorem multilinearHardnessBlock_eq {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) {w : ℕ} (hw2 : 2 ≤ w) (ℓ₀ : ℕ)
    (x : BitString (ℓ₀ * w + w)) :
    multilinearHardnessBlock (BinaryField.fieldTable w) w ℓ₀
        ((BitString.enumList ℓ₀).filter gL) (List.ofFn x) =
      hardnessEncode (BinaryField.equivBits (by omega : w ≠ 0)).toEquiv
        (BinaryField.embed (by omega : w ≠ 0) (by omega : 1 ≤ w))
        (asUnitBlocks (L.slice ℓ₀)) x := by
  have hw0 : w ≠ 0 := by omega
  have h1w : 1 ≤ w := by omega
  have hpts_eq : (BitString.enumList ℓ₀).filter gL =
      (BitString.enumList ℓ₀).filter fun z => gL (z.take ℓ₀) :=
    List.filter_congr fun z hz => by
      rw [List.take_of_length_le (BitString.length_of_mem_enumList hz).le]
  let xs : List (List Bool) :=
    (List.range ℓ₀).map fun i => ((List.ofFn x).drop (i * w)).take w
  have hlen : (Cslib.HardnessEncoding.ldeVal (BinaryField.fieldTable w) w 1 ℓ₀
      (BitString.enumList 1) ((BitString.enumList ℓ₀).filter gL) xs).length = w := by
    rw [Cslib.HardnessEncoding.ldeVal, BitString.length_listXor]
  have hlde : BinaryField.fieldOfBits (BinaryField.basis hw0)
      (Cslib.HardnessEncoding.ldeVal (BinaryField.fieldTable w) w 1 ℓ₀ (BitString.enumList 1)
        ((BitString.enumList ℓ₀).filter gL) xs) =
      truthTableExtension (BinaryField.embed hw0 h1w) (L.slice (ℓ₀ * 1))
        fun i => BinaryField.fieldOfBits (BinaryField.basis hw0) (xs.getD i []) := by
    rw [hpts_eq]
    simpa only [Nat.mul_one] using
      Cslib.HardnessEncoding.fieldOfBits_ldeVal (w := w) hw2 (M := ℓ₀) (b := 1) h1w hgL xs
  rw [multilinearHardnessBlock, drop_take_tail_ofFn, listDot_ofFn_eq hw0 hlen, hlde,
    slice_mul_one_eq_asUnitBlocks, hardnessEncode]
  apply congrArg (· ⬝ᵥ _)
  apply congrArg (BinaryField.equivBits hw0)
  apply congrArg (truthTableExtension (BinaryField.embed hw0 h1w) (asUnitBlocks (L.slice ℓ₀)))
  funext i
  rw [List.getD_map_range _ [] i.isLt, fieldOfBits_drop_take_ofFn hw0 x i]

/-- Correctness of `multilinearXorProgram`: for any decider `gL` of `L` and any bitstring
`y : BitString (multilinearXorInputLen ℓ₀ M)`, `multilinearXorProgram gL ℓ₀ M (List.ofFn y)`
equals `multilinearXorFun (L.slice ℓ₀) M y`. -/
theorem multilinearXorProgram_eq {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (ℓ₀ M : ℕ)
    (y : BitString (multilinearXorInputLen ℓ₀ M)) :
    multilinearXorProgram gL ℓ₀ M (List.ofFn y) = multilinearXorFun (L.slice ℓ₀) M y := by
  set p := multilinearXorParams ℓ₀ M with hp_def
  have hw2 : 2 ≤ p.w := (multilinearXorParams_w_bounds ℓ₀ M).1
  rw [multilinearXorProgram, multilinearXorFun, xorPower, foldl_xor_range]
  congr 1
  funext j
  have hblk : ((List.ofFn y).drop ((j : ℕ) * p.nH)).take p.nH =
      List.ofFn (BitString.block y j) := by
    change BitString.listBlock p.nH (List.ofFn y) (j : ℕ) = _
    rw [show p.nH = ℓ₀ * p.w + p.w from rfl]
    exact BitString.listBlock_ofFn y j
  rw [hblk, multilinearHardnessBlock_eq hgL hw2 ℓ₀]

end Cslib.Circuits.Boolean.Threshold
