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
import Cslib.Crypto.Primitives.PRG.Basic
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth.Closure
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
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
   with shared input negations adds `+4` depth and `≤ M * ((a + 1) * 2 ^ a + a) + 1` wires.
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

In `Cslib.Circuits.Boolean.Threshold`:

* `Threshold.thrComputable_of_approx_truthTableExtension`
* `Threshold.exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode`
* `Threshold.exists_thrComputable_of_approx_xorPower`
* `Threshold.exists_thrComputable_of_nw_distinguisher`
* `Threshold.exists_thrCircuit_of_nw_distinguisher_multilinearXor`
* `Threshold.multilinearXorProgram_eq`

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

/-- Optional negation of a `Threshold.signature` circuit costs `+1` depth and `+1` wire. -/
private theorem thrComputable_xor_const {n d W : ℕ} {f : BooleanFunction n}
    (hf : ThrComputable n d W f) (b : Bool) :
    ThrComputable n (d + 1) (W + 1) (fun x => f x ^^ b) := by
  obtain ⟨C, hC, hCd, hCW⟩ := hf
  refine ⟨(Threshold.negIf b).comp C, fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, Threshold.eval_negIf, congrFun (hC x) 0,
      single_apply, single_apply, Bool.xor_comm]
  · circuit_bound
  · simp only [Circuit.totalFanIn_comp, Threshold.totalFanIn_negIf]
    exact Nat.add_le_add hCW (Bool.toNat_le b)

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
  Circuit.totalFanIn_oneGate (σ := Threshold.signature) (.threshold m (m / 2 + 1)) id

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
  · have hCs_d (i : Fin m) : (Cs i).depth ≤ d := (hCs i).2.1
    have hmaj_d : (thrStrictMajority m).depth ≤ 1 := (depth_thrStrictMajority m).le
    circuit_bound
  · simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_pi, totalFanIn_thrStrictMajority]
    have hsum : ∑ i : Fin m, (Cs i).totalFanIn ≤ m * W :=
      (sum_le_sum fun i _ => (hCs i).2.2).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    omega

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
  refine ⟨(Threshold.parityCircuit 2).comp (Circuit.pi ![C₁, C₂]), fun x => funext fun o => ?_,
    ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, congrFun (Threshold.computes_parityCircuit _) 0,
      single_apply, single_apply, parity, parityOn_eq_sum, Fin.sum_univ_two]
    simp only [Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.add_eq_xor]
    rw [congrFun (hC₁ x) 0, congrFun (hC₂ x) 0, single_apply, single_apply]
  · have : (Threshold.parityCircuit 2).depth ≤ 3 := Threshold.depth_parityCircuit_le
    have (i : Fin 2) : (![C₁, C₂] i).depth ≤ d := by fin_cases i <;> assumption
    circuit_bound
  · simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_pi, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [Threshold.totalFanIn_parityCircuit_le 2]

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
  simp only [withNegsLayer, Circuit.totalFanIn_append, Circuit.totalFanIn_wiring,
    Circuit.totalFanIn_pi, Circuit.totalFanIn_oneGate, Threshold.signature, Threshold.Op.arity,
    zero_add, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-! ### Piece 1: Pure-`ℕ` flat-`MAJ` error amplification -/

/-- Pure-`ℕ` flat-`MAJ` error amplification: if `g : V → Bool` disagrees with `b` on at most a
`1 / 16` fraction of `V`, then `strictMajority (2 * k)` over `2 * k` samples disagrees with `b` on
at most a `4 ^ (-k)` fraction of `V ^ (2 * k)`. -/
private theorem four_pow_mul_card_strictMajority_ne_le {V : Type*} [Fintype V]
    (g : V → Bool) (b : Bool) (hg : 16 * #{v | g v ≠ b} ≤ Fintype.card V) (k : ℕ) :
    4 ^ k * #{vs : Fin (2 * k) → V | strictMajority (2 * k) (fun s => g (vs s)) ≠ b} ≤
      (Fintype.card V) ^ (2 * k) := by
  classical
  let B : Finset V := univ.filter fun v => g v ≠ b
  let sets : Finset (Finset (Fin (2 * k))) := powersetCard k (univ : Finset (Fin (2 * k)))
  have hsub : (univ.filter fun vs : Fin (2 * k) → V =>
        strictMajority (2 * k) (fun s => g (vs s)) ≠ b) ⊆
      sets.biUnion fun S =>
        Fintype.piFinset fun s : Fin (2 * k) => if s ∈ S then B else univ := by
    intro vs hvs
    have hmaj : k ≤ #{s : Fin (2 * k) | vs s ∈ B} := by
      have h := le_card_ne_of_strictMajority_ne (mem_filter.1 hvs).2
      rw [show 2 * k - (2 * k) / 2 = k by omega] at h
      simpa only [B, mem_filter, mem_univ, true_and] using h
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hmaj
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
      (prod_congr (g := fun _ => #B) rfl fun s hs => by simp only [hs, ↓reduceIte]).trans
        (by rw [prod_const, hScard])
    have h2 : ∏ s ∈ Sᶜ, #(if s ∈ S then B else (univ : Finset V)) = (Fintype.card V) ^ k :=
      (prod_congr (g := fun _ => Fintype.card V) rfl fun s hs => by
          simp only [mem_compl.1 hs, ↓reduceIte, card_univ]).trans <| by
        rw [prod_const, card_compl, Fintype.card_fin, hScard, show 2 * k - k = k by omega]
    rw [h1, h2]
  have hsets_card : #sets ≤ 4 ^ k :=
    (card_le_card fun _ ht => mem_powerset.2 (mem_powersetCard.1 ht).1).trans_eq
      (by rw [card_powerset, card_univ, Fintype.card_fin, pow_mul]; norm_num)
  have hBad : #{vs : Fin (2 * k) → V | strictMajority (2 * k) (fun s => g (vs s)) ≠ b} ≤
      4 ^ k * ((#B) ^ k * (Fintype.card V) ^ k) :=
    ((card_le_card hsub).trans card_biUnion_le).trans
      ((sum_congr rfl hpi_card).trans_le <| by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hsets_card)
  calc 4 ^ k * #{vs : Fin (2 * k) → V | strictMajority (2 * k) (fun s => g (vs s)) ≠ b}
      ≤ 4 ^ k * (4 ^ k * ((#B) ^ k * (Fintype.card V) ^ k)) := Nat.mul_le_mul_left _ hBad
    _ = (16 * #B) ^ k * (Fintype.card V) ^ k := by
        rw [mul_pow, show (16 : ℕ) ^ k = 4 ^ k * 4 ^ k by rw [← mul_pow]; norm_num]
        ring
    _ ≤ (Fintype.card V) ^ k * (Fintype.card V) ^ k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg k)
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

/-- Combinatorial flat-`strictMajority` Reed–Muller line self-correction: if `G` disagrees with
`truthTableExtension (BinaryField.embed hw _) f` on at most a `1 / (16 * (ℓ₀ + 1))` fraction of
`F ^ ℓ₀`, then there exist `2 * (ℓ₀ + 1)` fixed line directions whose `strictMajority` of Lagrange
line decodings recovers `f` on every Boolean input. -/
private theorem exists_directions_strictMajority_lagrangeDecode {ℓ₀ w : ℕ}
    (hw : w ≠ 0) (hq : ℓ₀ + 2 ≤ 2 ^ w) (f : BooleanFunction (ℓ₀ * 1))
    (G : (Fin ℓ₀ → BinaryField w) → BinaryField w)
    (hG_err : 16 * (ℓ₀ + 1) *
      #{x : Fin ℓ₀ → BinaryField w |
        G x ≠ truthTableExtension (BinaryField.embed hw (Nat.pos_of_ne_zero hw)) f x} ≤
        (2 ^ w) ^ ℓ₀) :
    let ν := Code.nonzeroNodes ((BinaryField.card hw).symm ▸ hq)
    ∃ vs : Fin (2 * (ℓ₀ + 1)) → (Fin ℓ₀ → BinaryField w),
      ∀ x : BitString (ℓ₀ * 1),
        strictMajority (2 * (ℓ₀ + 1))
          (fun s => BinaryField.equivBits hw
            (lagrangeDecode ν G
              (fun t => BinaryField.embed hw (Nat.pos_of_ne_zero hw) (BitString.block x t)) (vs s))
            ⟨0, Nat.pos_of_ne_zero hw⟩) = f x := by
  intro ν
  let h := BinaryField.embed hw (Nat.pos_of_ne_zero hw)
  let gridPt (x : BitString (ℓ₀ * 1)) : Fin ℓ₀ → BinaryField w := fun t => h (BitString.block x t)
  have hcardV : Fintype.card (Fin ℓ₀ → BinaryField w) = (2 ^ w) ^ ℓ₀ := by
    simp only [Fintype.card_fun, BinaryField.card hw, Fintype.card_fin]
  let BadAll : Finset (Fin (2 * (ℓ₀ + 1)) → (Fin ℓ₀ → BinaryField w)) :=
    (univ : Finset (BitString (ℓ₀ * 1))).biUnion fun x => univ.filter fun vs =>
      strictMajority (2 * (ℓ₀ + 1)) (fun s => BinaryField.equivBits hw
        (lagrangeDecode ν G (gridPt x) (vs s)) ⟨0, Nat.pos_of_ne_zero hw⟩) ≠ f x
  have hBadAll : 4 ^ (ℓ₀ + 1) * #BadAll ≤
      2 ^ ℓ₀ * (Fintype.card (Fin ℓ₀ → BinaryField w)) ^ (2 * (ℓ₀ + 1)) := by
    refine ((Nat.mul_le_mul_left _ card_biUnion_le).trans_eq (mul_sum ..)).trans <|
      (sum_le_sum fun x _ => four_pow_mul_card_strictMajority_ne_le
        (fun v => BinaryField.equivBits hw (lagrangeDecode ν G (gridPt x) v)
          ⟨0, Nat.pos_of_ne_zero hw⟩) (f x) ?_ (ℓ₀ + 1)).trans_eq
        (by rw [sum_const, card_univ, BitString.card, Nat.mul_one, smul_eq_mul])
    have hsub : #{v | BinaryField.equivBits hw (lagrangeDecode ν G (gridPt x) v)
          ⟨0, Nat.pos_of_ne_zero hw⟩ ≠ f x} ≤
        #{v | lagrangeDecode ν G (gridPt x) v ≠ truthTableExtension h f (gridPt x)} :=
      card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, fun heq => (mem_filter.1 hv).2 <| by
        rw [heq, truthTableExtension_block, equivBits_ite_one_zero hw]⟩
    have hline := card_lagrangeDecode_ne_le ν
      (Code.nonzeroNodes_ne_zero ((BinaryField.card hw).symm ▸ hq))
      (by simpa only [Nat.mul_one, show 2 ^ 1 - 1 = 1 by decide] using
        truthTableExtension_mem_reedMuller h f) G (gridPt x)
    rw [hcardV]
    exact (Nat.mul_le_mul_left 16 (hsub.trans hline)).trans (by rw [← mul_assoc]; exact hG_err)
  obtain ⟨vs, _, hvs⟩ := exists_mem_notMem_of_card_lt_card (s := BadAll) (t := univ) <| by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_left <| hBadAll.trans_lt <| Nat.mul_lt_mul_of_pos_right
      ((Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self ℓ₀)).trans_le
        (Nat.pow_le_pow_left (by decide) (ℓ₀ + 1))) (by rw [hcardV]; positivity)
  exact ⟨vs, fun x => by_contra fun hne => hvs <|
    mem_biUnion.2 ⟨x, mem_univ x, mem_filter.2 ⟨mem_univ vs, hne⟩⟩⟩

/-- Stage 1 (original library constant-depth bound, after [BabaiFortnowNisanWigderson1993]):
multilinear LDE Lagrange line self-correction in `Threshold.signature`. If
`G : (Fin ℓ₀ → BinaryField w) → BinaryField w` has each of its `w` output bits computable by a
depth-`≤ d`, wire-`≤ W` threshold circuit and disagrees with `truthTableExtension h f` on at most a
`1 / (16 * (ℓ₀ + 1))` fraction of `F ^ ℓ₀`, then `f` is computed exactly on all of
`BitString (ℓ₀ * 1)` by a threshold circuit of depth `≤ d + 6` and explicit wire count
`2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀`. -/
theorem thrComputable_of_approx_truthTableExtension {ℓ₀ w d W : ℕ}
    (hw : w ≠ 0) (hq : ℓ₀ + 2 ≤ 2 ^ w)
    (f : BooleanFunction (ℓ₀ * 1))
    (G : (Fin ℓ₀ → BinaryField w) → BinaryField w)
    (hG_thr : ∀ j : Fin w, ThrComputable (ℓ₀ * w) d W
      (fun y => BinaryField.equivBits hw
        (G ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm y)) j))
    (hG_err : 16 * (ℓ₀ + 1) *
      #{x : Fin ℓ₀ → BinaryField w |
        G x ≠ truthTableExtension (BinaryField.embed hw (Nat.pos_of_ne_zero hw)) f x} ≤
        (2 ^ w) ^ ℓ₀) :
    ThrComputable (ℓ₀ * 1) (d + 6)
      (2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀) f := by
  classical
  let enc := (BinaryField.equivBits hw).toEquiv
  let ν := Code.nonzeroNodes ((BinaryField.card hw).symm ▸ hq)
  obtain ⟨vs, hvs⟩ := exists_directions_strictMajority_lagrangeDecode hw hq f G hG_err
  let S : Finset (Fin (ℓ₀ + 1) × Fin w) := univ.filter fun q =>
    BinaryField.equivBits hw (lagrangeWeight ν q.1 * BinaryField.basis hw q.2)
      ⟨0, Nat.pos_of_ne_zero hw⟩ = true
  have hmS_le : #S ≤ (ℓ₀ + 1) * w := (card_le_card (subset_univ S)).trans_eq (by simp)
  let eS : Fin #S ≃ S := S.equivFin.symm
  let lineSub (s : Fin (2 * (ℓ₀ + 1))) (i : Fin (ℓ₀ + 1)) :
      Fin (ℓ₀ * w) → Fin (ℓ₀ * 1 + ℓ₀ * 1) ⊕ Bool := fun idx =>
    let q := finProdFinEquiv.symm idx
    let c := BinaryField.equivBits hw (ν i * vs s q.1) q.2
    if (q.2 : ℕ) = 0 then .inl (if c then Fin.natAdd (ℓ₀ * 1) (finProdFinEquiv (q.1, (0 : Fin 1)))
      else Fin.castAdd (ℓ₀ * 1) (finProdFinEquiv (q.1, (0 : Fin 1)))) else .inr c
  have hlineSub_eval (s : Fin (2 * (ℓ₀ + 1))) (i : Fin (ℓ₀ + 1)) (x : BitString (ℓ₀ * 1)) :
      substitute (lineSub s i) ((withNegsLayer (ℓ₀ * 1)).eval Threshold.interpretation x) =
      BitString.pointBits enc ((fun t => BinaryField.embed hw (Nat.pos_of_ne_zero hw)
        (BitString.block x t)) + ν i • vs s) := by
    funext idx
    set q := finProdFinEquiv.symm idx with hq_def
    simp only [substitute, lineSub, BitString.pointBits, BitString.blocksEquiv_symm_apply,
      Function.comp_apply, ← hq_def, enc, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_add, Bool.add_eq_xor, BinaryField.embed_apply,
      AddEquiv.apply_symm_apply]
    by_cases hb0 : (q.2 : ℕ) = 0
    · rw [ite_eq_left hb0, dite_eq_left (by omega : (q.2 : ℕ) < 1), Sum.elim_inl,
        BitString.block_apply, Subsingleton.elim (⟨(q.2 : ℕ), by omega⟩ : Fin 1) 0]
      cases BinaryField.equivBits hw (ν i * vs s q.1) q.2
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_withNegsLayer_castAdd, Bool.xor_false]
      · simp only [↓reduceIte, eval_withNegsLayer_natAdd, Bool.xor_true]
    · simp only [hb0, show ¬(q.2 : ℕ) < 1 by omega, ↓reduceIte, ↓reduceDIte, Sum.elim_inr, id_eq,
        Bool.false_xor]
  obtain ⟨topC, htop_c, htop_d, htop_w⟩ := thrComputable_strictMajority (d := d + 4)
      (W := (ℓ₀ + 1) * w * W + ((ℓ₀ + 1) * w) ^ 2 + 2 * ((ℓ₀ + 1) * w)) fun s => by
      choose D hD using fun t : Fin #S =>
        thrComputable_substitute (hG_thr (eS t).val.2) (lineSub s (eS t).val.1)
      refine ⟨(Threshold.parityCircuit #S).comp (Circuit.pi D), fun z => funext fun o => ?_, ?_, ?_⟩
      · rw [Subsingleton.elim o 0, Circuit.eval_comp,
          congrFun (Threshold.computes_parityCircuit _) 0, single_apply, single_apply]
        exact congrArg (parity #S) (funext fun t =>
          (congrFun (Circuit.eval_pi D z) t).trans (congrFun ((hD t).1 z) 0))
      · have : (Threshold.parityCircuit #S).depth ≤ 3 := Threshold.depth_parityCircuit_le
        have (t : Fin #S) : (D t).depth ≤ d + 1 := (hD t).2.1
        circuit_bound
      · simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_pi]
        have hsum := sum_le_card_nsmul (univ : Finset (Fin #S)) _ W fun t _ => (hD t).2.2
        simp only [card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        nlinarith [Threshold.totalFanIn_parityCircuit_le #S, Nat.mul_le_mul_right W hmS_le,
          Nat.pow_le_pow_left hmS_le 2]
  refine ⟨topC.comp (withNegsLayer (ℓ₀ * 1)), fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, congrFun (htop_c _) 0, single_apply, single_apply,
      ← hvs x]
    refine congrArg (strictMajority _) (funext fun s => ?_)
    rw [lagrangeDecode, equivBits_sum_mul_eq_parityOn hw, parity, parityOn_eq_sum,
      parityOn_eq_sum, ← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv eS _ _ fun t => by
      rw [single_apply, hlineSub_eval s (eS t).val.1 x, BitString.pointEquiv_symm_pointBits]
  · have := depth_withNegsLayer_le (ℓ₀ * 1)
    circuit_bound
  · simp only [Circuit.totalFanIn_comp, totalFanIn_withNegsLayer, Nat.mul_one]
    nlinarith

/-! ### Piece 3: Stage 2 — Hadamard unique decoder in `Threshold.signature` -/

/-- Combinatorial Hadamard unique decoding with flat-`strictMajority` amplification: from a Boolean
function `H_circ` agreeing with `hardnessEncode enc h f` on at least a `1 - 1 / (1024 * (ℓ₀ + 1))`
fraction of inputs, there exist `2 * k_H` fixed Hadamard query masks `ys` whose `strictMajority` of
two-query self-corrections recovers `truthTableExtension h f` on all but at most a
`1 / (16 * (ℓ₀ + 1))` fraction of `F ^ ℓ₀`. -/
private theorem exists_hadamard_selfCorrect_tuple {ℓ₀ w b : ℕ} (hw : w ≠ 0) (hbw : b ≤ w)
    (f : BooleanFunction (ℓ₀ * b)) (H_circ : BooleanFunction (ℓ₀ * w + w))
    (hH_agree : 1 - 1 / (1024 * ((ℓ₀ : ℝ) + 1)) ≤
      (#{y | H_circ y = hardnessEncode (BinaryField.equivBits hw).toEquiv
        (BinaryField.embed hw hbw) f y} : ℝ) / 2 ^ (ℓ₀ * w + w)) :
    let kH := Nat.log 2 (32 * w * (ℓ₀ + 1)) + 1
    let enc := (BinaryField.equivBits hw).toEquiv
    ∃ ys : Fin (2 * kH) → BitString w,
      16 * (ℓ₀ + 1) * #{x : Fin ℓ₀ → BinaryField w |
        enc.symm (fun j : Fin w => strictMajority (2 * kH) fun t =>
          BitString.selfCorrect (fun r => H_circ (Fin.append (BitString.pointBits enc x) r))
            (Pi.single j true) (ys t)) ≠
          truthTableExtension (BinaryField.embed hw hbw) f x} ≤ (2 ^ w) ^ ℓ₀ := by
  classical
  intro kH enc
  let F := BinaryField w
  let p : (Fin ℓ₀ → F) → F := truthTableExtension (BinaryField.embed hw hbw) f
  let Hx (x : Fin ℓ₀ → F) (r : BitString w) := H_circ (Fin.append (BitString.pointBits enc x) r)
  let err (x : Fin ℓ₀ → F) : ℕ := hammingDist (Hx x) (BitString.hadamardCode (enc (p x)))
  have hE_all_bound : 1024 * (ℓ₀ + 1) * ∑ x : Fin ℓ₀ → F, err x ≤ (2 ^ w) ^ ℓ₀ * 2 ^ w := by
    have hE_eq_sum : #{y | H_circ y ≠ hardnessEncode enc (BinaryField.embed hw hbw) f y} =
        ∑ x : Fin ℓ₀ → F, err x := by
      let e := (Equiv.prodCongr (BitString.pointEquiv enc) (Equiv.refl (BitString w))).trans
        (Fin.appendEquiv (ℓ₀ * w) w)
      simp only [card_filter, err, hammingDist]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => sum_congr rfl fun r _ => by
        simp only [show e (x, r) = Fin.append (BitString.pointBits enc x) r from rfl,
          hardnessEncode_append, BitString.pointEquiv_symm_pointBits, Hx,
          BitString.hadamardCode_apply, p]
        exact if_congr Iff.rfl rfl rfl
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (BitString (ℓ₀ * w + w))))
      fun y => H_circ y = hardnessEncode enc (BinaryField.embed hw hbw) f y
    rw [card_univ, BitString.card, hE_eq_sum] at hsplit
    field_simp at hH_agree
    rw [← pow_mul, mul_comm w ℓ₀, ← pow_add]
    exact Nat.cast_le (α := ℝ).1 (by cast_nlinarith)
  let BadX : Finset (Fin ℓ₀ → F) := univ.filter fun x => 2 ^ w < 32 * err x
  have hBadX : 32 * (ℓ₀ + 1) * #BadX ≤ (2 ^ w) ^ ℓ₀ := Nat.le_of_mul_le_mul_right (by
    have hmarkov : #BadX * 2 ^ w ≤ 32 * ∑ x : Fin ℓ₀ → F, err x := by
      rw [← smul_eq_mul, ← sum_const, mul_sum]
      exact (sum_le_sum fun x hx => (mem_filter.1 hx).2.le).trans
        (sum_le_sum_of_subset (subset_univ _))
    nlinarith [Nat.mul_le_mul_left (32 * (ℓ₀ + 1)) hmarkov]) (Nat.two_pow_pos w)
  let Gys (ys : Fin (2 * kH) → BitString w) (x : Fin ℓ₀ → F) : F :=
    enc.symm fun j : Fin w =>
      strictMajority (2 * kH) fun t => BitString.selfCorrect (Hx x) (Pi.single j true) (ys t)
  have hgood_x (x : Fin ℓ₀ → F) (hx : x ∉ BadX) :
      4 ^ kH * #{ys : Fin (2 * kH) → BitString w | Gys ys x ≠ p x} ≤ w * (2 ^ w) ^ (2 * kH) := by
    have herr_x : 32 * err x ≤ 2 ^ w := not_lt.1 fun h => hx (mem_filter.2 ⟨mem_univ x, h⟩)
    have hsub : (univ.filter fun ys => Gys ys x ≠ p x) ⊆ univ.biUnion fun j : Fin w =>
        univ.filter fun ys => strictMajority (2 * kH) (fun t =>
          BitString.selfCorrect (Hx x) (Pi.single j true) (ys t)) ≠ enc (p x) j := fun ys hys =>
      by_contra fun hnot => (mem_filter.1 hys).2 <| enc.injective <| funext fun j => by_contra
        fun hj => hnot (mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨mem_univ ys, by
          simpa only [Gys, Equiv.apply_symm_apply] using hj⟩⟩)
    refine ((Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)).trans_eq
      (mul_sum ..)).trans <| (sum_le_sum fun j _ =>
        four_pow_mul_card_strictMajority_ne_le _ (enc (p x) j) ?_ kH).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, BitString.card, smul_eq_mul])
    have h1 := BitString.card_filter_selfCorrect_ne_le (Hx x) {i | enc (p x) i = true}
      (Pi.single j true)
    rw [← BitString.hadamardCode_eq_parityOn, BitString.hadamardCode_single] at h1
    linarith [BitString.card (n := w)]
  have havg : ∑ ys : Fin (2 * kH) → BitString w,
      32 * w * (ℓ₀ + 1) * #{x ∈ univ \ BadX | Gys ys x ≠ p x} ≤
      ∑ _ : Fin (2 * kH) → BitString w, w * (2 ^ w) ^ ℓ₀ :=
    calc _ = 32 * w * (ℓ₀ + 1) * ∑ ys, #{x ∈ univ \ BadX | Gys ys x ≠ p x} := (mul_sum ..).symm
      _ ≤ 4 ^ kH * ∑ ys, #{x ∈ univ \ BadX | Gys ys x ≠ p x} :=
          Nat.mul_le_mul_right _ ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans
            (Nat.pow_le_pow_left (by decide) kH))
      _ = ∑ x ∈ univ \ BadX, 4 ^ kH * #{ys | Gys ys x ≠ p x} := by
          simp only [card_filter]
          rw [sum_comm, mul_sum]
      _ ≤ #(univ \ BadX) * (w * (2 ^ w) ^ (2 * kH)) :=
          (sum_le_sum fun x hx => hgood_x x (mem_sdiff.1 hx).2).trans_eq
            (by rw [sum_const, smul_eq_mul])
      _ ≤ _ := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
            smul_eq_mul]
          have hcg : #(univ \ BadX) ≤ (2 ^ w) ^ ℓ₀ := (card_le_card (subset_univ _)).trans_eq
            (by rw [card_univ, Fintype.card_fun, BinaryField.card hw, Fintype.card_fin])
          nlinarith [Nat.mul_le_mul_right (w * (2 ^ w) ^ (2 * kH)) hcg]
  obtain ⟨ys, _, hys_w⟩ := exists_le_of_sum_le univ_nonempty havg
  have hys_good : 32 * (ℓ₀ + 1) * #{x ∈ univ \ BadX | Gys ys x ≠ p x} ≤ (2 ^ w) ^ ℓ₀ :=
    Nat.le_of_mul_le_mul_left (by nlinarith) (Nat.pos_of_ne_zero hw)
  refine ⟨ys, ?_⟩
  have hsub : (univ.filter fun x => Gys ys x ≠ p x) ⊆
      BadX ∪ (univ \ BadX).filter fun x => Gys ys x ≠ p x := fun x hx =>
    if hB : x ∈ BadX then mem_union_left _ hB
    else mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ x, hB⟩, (mem_filter.1 hx).2⟩)
  nlinarith [(card_le_card hsub).trans (card_union_le _ _)]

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
  let enc := (BinaryField.equivBits hw).toEquiv
  obtain ⟨ys, hys_err⟩ := exists_hadamard_selfCorrect_tuple hw hbw f H_circ hH_agree
  let G (x : Fin ℓ₀ → BinaryField w) : BinaryField w := enc.symm fun j : Fin w =>
    strictMajority (2 * kH) fun t => BitString.selfCorrect
      (fun r => H_circ (Fin.append (BitString.pointBits enc x) r)) (Pi.single j true) (ys t)
  refine ⟨G, fun j => ?_, hys_err⟩
  have hbit_eq : (fun y : BitString (ℓ₀ * w) =>
        BinaryField.equivBits hw (G ((BitString.pointEquiv enc).symm y)) j) =
      fun y => strictMajority (2 * kH) fun t => H_circ (substitute (appendInputs (ys t)) y) ^^
        H_circ (substitute (appendInputs (Pi.single j true + ys t)) y) := funext fun y =>
    (congrFun (enc.apply_symm_apply _) j).trans (by
      simp only [BitString.selfCorrect, BitString.pointBits_pointEquiv_symm,
        substitute_appendInputs])
  rw [hbit_eq]
  refine (thrComputable_strictMajority (d := d + 4) (W := 2 * W + 8) fun t => ?_).mono
    (by omega) (by nlinarith)
  simpa only [show W + W + 8 = 2 * W + 8 by omega] using
    thrComputable_xor (thrComputable_substitute hH_thr (appendInputs (ys t)))
      (thrComputable_substitute hH_thr (appendInputs (Pi.single j true + ys t)))

/-! ### Piece 4: Stage 3 — Threshold-circuit Impagliazzo hard-core + Yao XOR lemma -/

/-- Stage 3 (original library threshold-circuit instantiation of Yao's XOR lemma and Impagliazzo's
hard-core lemma, after [Yao1982] and [Impagliazzo1995]): instantiates
`exists_hardCoreMeasure_of_strictMajority_closed` and
`IsHardCoreMeasureFor.card_eq_xorPower_div_le` for `ThrComputable`. If a `ThrComputable (k * n) d W`
function `g` agrees with `xorPower f k` on strictly more than a
`1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ k` fraction of inputs (for any `δ > 0`, `ε > 0` with
`1 ≤ 3 * ε ^ 2 * δ ^ 2 * T`), then there exists a `ThrComputable n (d + 3) (T * (W + 1) + T)`
function `h'` agreeing with `f` on strictly more than a `1 - δ` fraction of inputs. -/
theorem exists_thrComputable_of_approx_xorPower {n k d W T : ℕ} {f : BooleanFunction n}
    {g : BooleanFunction (k * n)} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hg : ThrComputable (k * n) d W g)
    (hagree : 1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ k <
      (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n)) :
    ∃ h' : BooleanFunction n, ThrComputable n (d + 3) (T * (W + 1) + T) h' ∧
      1 - δ < (#{x | h' x = f x} : ℝ) / 2 ^ n := by
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · refine ⟨fun _ => false, ⟨Unbounded.constCircuit Threshold.ofUnbounded false,
      fun x => funext fun o => by
        rw [Subsingleton.elim o 0, Unbounded.eval_constCircuit, single_apply],
      (Unbounded.depth_constCircuit_le (φ := Threshold.ofUnbounded) false).trans (by omega),
      by simp [Unbounded.constCircuit, Unbounded.signature]⟩, ?_⟩
    linarith [show (0 : ℝ) ≤ (#{x | false = f x} : ℝ) / 2 ^ n by positivity]
  rcases le_or_gt ε (1 / 2) with hε' | hε'
  · by_contra! hall
    obtain ⟨M, hM⟩ := exists_hardCoreMeasure_of_strictMajority_closed (f := f)
      (Small := ThrComputable n (d + 2) (W + 1))
      (Large := ThrComputable n (d + 3) (T * (W + 1) + T))
      hδ hε hT
      (fun _ _ hjT _ hgs =>
        (thrComputable_strictMajority hgs).mono le_rfl
          (Nat.add_le_add (Nat.mul_le_mul_right _ hjT.le) hjT.le))
      hall
    have hbound := hM.card_eq_xorPower_div_le hε' k (g := g) fun i t b => by
      let ρ : Fin (k * n) → Fin n ⊕ Bool := fun p =>
        let q := finProdFinEquiv.symm p
        if q.1 = i then .inl q.2 else .inr (t q.1 q.2)
      have hsub_eq : (fun y : BitString n =>
            g (BitString.blocksEquiv.symm (Function.update t i y)) ^^ b) =
          fun y => g (substitute ρ y) ^^ b := by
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
  · have hpow : (1 - δ) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hcard : #{x | g x = xorPower f k x} ≤ 2 ^ (k * n) :=
      (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, BitString.card])
    have hfrac : (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hcard) (by positivity)
    nlinarith

/-! ### Piece 5: Stage 4 — Threshold-circuit Nisan–Wigderson reconstruction -/

/-- Any `a`-junta (`DependsOn h S` with `#S ≤ a`) is computed by a depth-`≤ 3` DNF threshold
circuit using at most `(a + 1) * 2 ^ a + a` wires (sharing the `≤ a` variable negations). -/
private theorem thrComputable_junta {n a : ℕ} {h : BooleanFunction n} {S : Finset (Fin n)}
    (hS : #S ≤ a) (hdep : DependsOn h S) :
    ThrComputable n 3 ((a + 1) * 2 ^ a + a) h := by
  classical
  let e : Fin #S ≃ S := S.equivFin.symm
  let pos : Fin #S → Fin n := fun t => (e t).val
  let hRed : BitString #S → Bool := fun v =>
    h fun q => if hq : q ∈ S then v (e.symm ⟨q, hq⟩) else false
  have h_eq_red (x : BitString n) : h x = hRed (fun t => x (pos t)) :=
    hdep fun q hq => by
      simp only [Finset.mem_coe.1 hq, ↓reduceDIte, pos]
      exact congrArg x (congrArg Subtype.val (e.apply_symm_apply ⟨q, Finset.mem_coe.1 hq⟩).symm)
  let Tset : Finset (BitString #S) := univ.filter fun v => hRed v = true
  let eT : Fin #Tset ≃ Tset := Tset.equivFin.symm
  let litLayer : Circuit Threshold.signature n (#S + #S) :=
    (Circuit.wiring Threshold.signature pos).append
      (Circuit.pi fun t : Fin #S => Circuit.oneGate (σ := Threshold.signature) .not fun _ => pos t)
  let minterm (idx : Fin #Tset) : Circuit Threshold.signature (#S + #S) 1 :=
    Circuit.oneGate (σ := Threshold.signature) (.threshold #S #S)
      fun t : Fin #S => if (eT idx).val t then Fin.castAdd #S t else Fin.natAdd #S t
  refine ⟨(Circuit.oneGate (σ := Threshold.signature) (.threshold #Tset 1) id).comp
      ((Circuit.pi minterm).comp litLayer), fun x => funext fun o => ?_,
    by circuit_bound [litLayer, minterm], ?_⟩
  · have hmin_iff (idx : Fin #Tset) :
        (∀ t : Fin #S, litLayer.eval Threshold.interpretation x
          (if (eT idx).val t then Fin.castAdd #S t else Fin.natAdd #S t) = true) ↔
          (fun t => x (pos t)) = (eT idx).val := by
      rw [funext_iff]
      refine forall_congr' fun t => ?_
      cases (eT idx).val t <;> cases hxt : x (pos t) <;>
        simp only [litLayer, Circuit.eval_append, Fin.append_left, Fin.append_right,
          Circuit.eval_wiring, Circuit.eval_pi, Circuit.eval_oneGate, Threshold.interpretation_not,
          Function.comp_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, hxt,
          Bool.not_false, Bool.not_true]
    rw [Subsingleton.elim o 0, Circuit.eval_comp, Circuit.eval_comp, single_apply, h_eq_red x]
    simp only [Circuit.eval_oneGate, Threshold.interpretation_threshold, id_eq,
      threshold_one_right, Circuit.eval_pi, minterm, threshold_self]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [decide_eq_true_iff, hmin_iff]
    exact ⟨fun ⟨idx, hidx⟩ => hidx ▸ (mem_filter.1 (eT idx).property).2,
      fun htrue => ⟨eT.symm ⟨fun t => x (pos t), mem_filter.2 ⟨mem_univ _, htrue⟩⟩, by simp⟩⟩
  · simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_pi, Circuit.totalFanIn_append,
      Circuit.totalFanIn_wiring, Circuit.totalFanIn_oneGate, litLayer, minterm,
      Threshold.signature, Threshold.Op.arity, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, zero_add]
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right hS 1)
      (((card_le_card (subset_univ Tset)).trans_eq BitString.card).trans
        (Nat.pow_le_pow_right (by decide) hS))]

/-- Stage 4 (original library threshold-circuit bound, after [NisanWigderson1994] and
[AroraBarak09, Chapter 20]): any depth-`≤ d₀`, wire-`≤ W` threshold distinguisher with advantage
`≥ ε` (of either sign) against `NisanWigderson.generator D g` yields a
`ThrComputable n_xor (d₀ + 4) (W + M * ((a + 1) * 2 ^ a + a) + 1)` predictor agreeing with `g`
on at least a `1 / 2 + ε / M` fraction of inputs. -/
theorem exists_thrComputable_of_nw_distinguisher {ℓ_seed n_xor a M d₀ W : ℕ}
    (D : NisanWigderson.Design ℓ_seed n_xor a M) (hM : 0 < M)
    (g : BooleanFunction n_xor)
    (T : Circuit Threshold.signature M 1) (hd₀ : T.depth ≤ d₀) (hW : T.totalFanIn ≤ W)
    {ε : ℝ}
    (hε : ε ≤ (NisanWigderson.generator D g).advantage
      (fun y => PMF.pure (T.eval Threshold.interpretation y 0))) :
    ∃ g' : BooleanFunction n_xor,
      ThrComputable n_xor (d₀ + 4) (W + M * ((a + 1) * 2 ^ a + a) + 1) g' ∧
      1 / 2 + ε / M ≤ (#{x | g' x = g x} : ℝ) / 2 ^ n_xor := by
  classical
  let test : (Fin M → Bool) → Bool := fun y => T.eval Threshold.interpretation y 0
  obtain ⟨flipT, hsigned⟩ : ∃ flipT : Bool,
      ε ≤ ((NisanWigderson.generator D g).realExperiment
            (fun y => PMF.pure (test y ^^ flipT)) true).toReal -
          (Generator.idealExperiment (fun y => PMF.pure (test y ^^ flipT)) true).toReal := by
    rw [Generator.advantage] at hε
    rcases le_abs.1 hε with hpos | hneg
    · exact ⟨false, by simpa only [Bool.xor_false] using hpos⟩
    · refine ⟨true, ?_⟩
      have hflip (μ : PMF (Fin M → Bool)) :
          ((μ.bind fun y => PMF.pure (!test y)) true).toReal =
            1 - ((μ.bind fun y => PMF.pure (test y)) true).toReal := by
        have hsum : (μ.map (fun y => !test y)) true + (μ.map test) true = 1 := by
          rw [Cslib.Probability.PMF.map_not_true, tsub_add_cancel_of_le (PMF.coe_le_one _ _)]
        ennreal_to_real at hsum
        rw [show (μ.bind fun y => PMF.pure (!test y)) = μ.map (fun y => !test y) from
              PMF.bind_pure_comp _ _,
            show (μ.bind fun y => PMF.pure (test y)) = μ.map test from PMF.bind_pure_comp _ _]
        linarith
      simp only [Bool.xor_true, Generator.realExperiment, Generator.idealExperiment] at hneg ⊢
      rw [hflip, hflip]
      linarith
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
      · refine ⟨Unbounded.constCircuit Threshold.ofUnbounded (if j = i then r else u j),
          fun x => by rw [Unbounded.eval_constCircuit, dite_eq_right hji],
          (Unbounded.depth_constCircuit_le (φ := Threshold.ofUnbounded) _).trans (by decide), ?_⟩
        cases (if j = i then r else u j) <;> simp [Unbounded.constCircuit, Unbounded.signature]
  refine ⟨fun x => nextBitGuess (fun y => test y ^^ flipT) i r u (fun j => bit j x),
    ⟨(Threshold.negIf (flipT ^^ !r)).comp (T.comp (Circuit.pi inC)),
      fun x => funext fun o => ?_, ?_, ?_⟩, hagree⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, Circuit.eval_comp, single_apply]
    simp only [Threshold.eval_negIf, nextBitGuess, test]
    rw [show (Circuit.pi inC).eval Threshold.interpretation x =
        fun j : Fin M => if hji : (j : ℕ) < i then bit ⟨j, hji⟩ x else if j = i then r else u j
      from funext fun j => (congrFun (Circuit.eval_pi inC x) j).trans ((hinC j).1 x)]
    cases T.eval Threshold.interpretation _ 0 <;> cases flipT <;> cases r <;> rfl
  · have hin_d (j : Fin M) : (inC j).depth ≤ 3 := (hinC j).2.1
    circuit_bound
  · simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_pi, Threshold.totalFanIn_negIf]
    have := (sum_le_sum fun j (_ : j ∈ univ) => (hinC j).2.2).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    have := Bool.toNat_le (flipT ^^ !r)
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

/-- Pure-`ℕ` polynomial wire-count bound assembling Stages 4 → 3 → 2 → 1. -/
private theorem multilinearXor_wire_bound {ℓ₀ M a W w : ℕ} (hM : 1 ≤ M) (hw_le : w ≤ ℓ₀ + 2) :
    let W4 := W + M * ((a + 1) * 2 ^ a + a) + 1
    let Thc := 48 * 1024 ^ 2 * M ^ 2 * (ℓ₀ + 1) ^ 2
    let W3 := Thc * (W4 + 1) + Thc
    let kH := Nat.log 2 (32 * w * (ℓ₀ + 1)) + 1
    let W2 := 4 * kH * W3 + 18 * kH
    2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W2 + ((ℓ₀ + 1) * w + 1) ^ 2) + ℓ₀ ≤
      2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (a + 1) * 2 ^ a + 2) := by
  intro W4 Thc W3 kH W2
  set B : ℕ := W + M * (a + 1) * 2 ^ a + 2
  have hW4 : W4 + 2 ≤ 3 * B := by
    dsimp only [W4, B]
    nlinarith [le_mul_of_le_of_one_le (Nat.le_succ a) (Nat.one_le_two_pow (n := a))]
  have hThc : Thc ≤ 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 := by
    have : 48 * 1024 ^ 2 ≤ 2 ^ 26 := by norm_num
    dsimp only [Thc]
    gcongr <;> omega
  have hW3 : W3 ≤ 3 * 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 * B := by
    nlinarith [Nat.mul_le_mul hThc hW4, show W3 = Thc * (W4 + 2) by ring]
  have hkH : kH ≤ 5 * (ℓ₀ + 2) := by
    have hpow : 32 * w * (ℓ₀ + 1) ≤ 2 ^ (5 + 2 * (ℓ₀ + 2)) := by
      rw [pow_add, show (2 : ℕ) ^ 5 = 32 by norm_num, two_mul, pow_add]
      nlinarith [Nat.mul_le_mul (Nat.lt_two_pow_self.le : ℓ₀ + 2 ≤ 2 ^ (ℓ₀ + 2))
        (Nat.lt_two_pow_self.le : ℓ₀ + 2 ≤ 2 ^ (ℓ₀ + 2))]
    have := (Nat.log_mono_right hpow).trans_eq (Nat.log_pow one_lt_two _)
    omega
  have hW2 : W2 ≤ 330 * 2 ^ 26 * (ℓ₀ + 2) ^ 3 * (M + 2) ^ 2 * B := by
    have hpos : 1 ≤ W3 := Nat.succ_le_of_lt (by positivity)
    have h22 : W2 ≤ 22 * kH * W3 := by
      dsimp only [W2]
      nlinarith [Nat.le_mul_of_pos_right (18 * kH) hpos]
    exact (h22.trans (by gcongr : 22 * kH * W3 ≤
      22 * (5 * (ℓ₀ + 2)) * (3 * 2 ^ 26 * (M + 2) ^ 2 * (ℓ₀ + 2) ^ 2 * B))).trans_eq (by ring)
  have hpw : (ℓ₀ + 1) * w ≤ (ℓ₀ + 2) ^ 2 := by nlinarith
  have hsq : ((ℓ₀ + 1) * w + 1) ^ 2 ≤ 4 * (ℓ₀ + 2) ^ 4 :=
    (Nat.pow_le_pow_left (by nlinarith [Nat.one_le_pow 2 (ℓ₀ + 2) (by omega)] :
      (ℓ₀ + 1) * w + 1 ≤ 2 * (ℓ₀ + 2) ^ 2) 2).trans_eq (by ring)
  have htail : (ℓ₀ + 2) ^ 5 ≤ (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B :=
    (Nat.pow_le_pow_right (by omega) (show 5 ≤ 6 by decide)).trans <| by
      have hMB : 1 ≤ (M + 2) ^ 2 * B := Nat.succ_le_of_lt (by positivity)
      nlinarith [Nat.le_mul_of_pos_right ((ℓ₀ + 2) ^ 6) hMB]
  have hstep : 2 * (ℓ₀ + 1) * ((ℓ₀ + 1) * w * W2 + ((ℓ₀ + 1) * w + 1) ^ 2) ≤
      2 * (ℓ₀ + 2) * ((ℓ₀ + 2) ^ 2 * W2 + 4 * (ℓ₀ + 2) ^ 4) := by
    gcongr
    omega
  have hconst : 660 * 2 ^ 26 + 9 ≤ 2 ^ 36 := by norm_num
  nlinarith [Nat.mul_le_mul_left (2 * (ℓ₀ + 2) ^ 3) hW2,
    Nat.mul_le_mul_right ((ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * B) hconst,
    (Nat.le_self_pow (by decide : 5 ≠ 0) (ℓ₀ + 2)).trans htail]

/-- Combined constant-depth `TC⁰` Nisan–Wigderson reconstruction (original library composition and
explicit wire/depth constants, built after [BabaiFortnowNisanWigderson1993], [Yao1982],
[NisanWigderson1994], [Impagliazzo1995], [ShaltielViola2010], and [ChenTell2019]).

If a threshold circuit `T` of depth `≤ d₀` and wire count `≤ W` distinguishes
`NisanWigderson.generator D (multilinearXorFun f M)` from uniform with advantage at least `1 / 6`
(which automatically implies `1 ≤ M`), then `f` is computed exactly by a threshold circuit of depth
at most `d₀ + 18` and wire count at most
`2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (a + 1) * 2 ^ a + 2)`.

**Regime note:** relative to the brute-force `O(ℓ₀ * 2 ^ ℓ₀)` DNF circuit bound on `ℓ₀`-bit
functions, the wire bound is nontrivial in the standard NW parameter regime where
`W + M * (a + 1) * 2 ^ a ≪ 2 ^ ℓ₀ / (2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2)` (for example,
`a = O(log M)` and polynomial `M, W` vs. superpolynomial `2 ^ ℓ₀`, or `2 ^ ℓ₀ = n ^ (1 + Ω(1))`
with small-overlap designs). -/
theorem exists_thrCircuit_of_nw_distinguisher_multilinearXor
    {ℓ₀ M ℓ_seed a d₀ W : ℕ}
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
  have hM : 1 ≤ M := Nat.pos_of_ne_zero fun hM0 => by
    subst hM0
    rw [show (fun y => PMF.pure (T.eval Threshold.interpretation y 0)) =
        fun _ => PMF.pure (T.eval Threshold.interpretation Fin.elim0 0) from
      funext fun y => by rw [Subsingleton.elim y Fin.elim0], Generator.advantage_const] at hadv
    norm_num at hadv
  let p := multilinearXorParams ℓ₀ M
  obtain ⟨hw2, hq, _, hw_le⟩ := multilinearXorParams_w_bounds ℓ₀ M
  have hw0 : p.w ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) hw2)
  obtain ⟨g', hg'_thr, hg'_agree⟩ := exists_thrComputable_of_nw_distinguisher
    D (by omega : 0 < M) (multilinearXorFun f M) T hd₀ hW hadv
  let N : ℕ := 1024 * (ℓ₀ + 1)
  let t : ℕ := Nat.log 2 (12 * M) + 1
  let δ : ℝ := 1 / (N : ℝ)
  let ε : ℝ := 1 / (12 * (M : ℝ))
  let Thc : ℕ := 48 * 1024 ^ 2 * M ^ 2 * (ℓ₀ + 1) ^ 2
  have hThc : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * (Thc : ℝ) := by
    suffices 3 * ε ^ 2 * δ ^ 2 * (Thc : ℝ) = 1 from this.ge
    dsimp only [ε, δ, N, Thc]
    push_cast
    field_simp
    ring
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h1sub : 0 ≤ 1 - δ := sub_nonneg.2 (div_le_one_of_le₀ hN1 (by positivity))
  have hpow_le : (1 - δ) ^ p.k ≤ ε := by
    rw [show p.k = N * t from rfl, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg h1sub N)
      ((Real.one_sub_div_pow_le_exp_neg hN1).trans Real.exp_neg_one_lt_half.le) t).trans ?_
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (12 * M)).le
  let innerH := hardnessEncode (BinaryField.equivBits hw0).toEquiv
    (BinaryField.embed hw0 (Nat.pos_of_ne_zero hw0)) (asUnitBlocks f)
  have hstrict_agree : 1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ p.k <
      (#{x | g' x = xorPower innerH p.k x} : ℝ) / 2 ^ (p.k * (ℓ₀ * p.w + p.w)) := by
    have hε_pos : (0 : ℝ) < ε := one_div_pos.2 (by positivity)
    have h2ε : (1 / 6 : ℝ) / (M : ℝ) = 2 * ε := by
      dsimp only [ε]
      ring
    exact lt_of_lt_of_le (by nlinarith [pow_nonneg h1sub p.k]) hg'_agree
  obtain ⟨H_circ, hH_thr, hH_agree⟩ := exists_thrComputable_of_approx_xorPower
    (one_div_pos.2 (by positivity)) (one_div_pos.2 (by positivity))
    hThc hg'_thr hstrict_agree
  obtain ⟨G, hG_thr, hG_err⟩ :=
    exists_thrComputable_approx_truthTableExtension_of_approx_hardnessEncode
      hw0 (Nat.pos_of_ne_zero hw0) (asUnitBlocks f) H_circ hH_thr (by
        simpa only [δ, N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
          hH_agree.le)
  obtain ⟨C1, hC1_comp, hC1_d, hC1_w⟩ :=
    thrComputable_of_approx_truthTableExtension hw0 hq (asUnitBlocks f) G hG_thr hG_err
  refine ⟨C1.comp (Circuit.wiring Threshold.signature (Fin.cast (Nat.mul_one ℓ₀))),
    fun x => funext fun o => ?_, by circuit_bound, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, congrFun (hC1_comp _) 0,
      single_apply, single_apply, asUnitBlocks]
    congr 1
  · simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_wiring, zero_add]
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

/-- Reindexing `L.slice (ℓ₀ * 1)` agrees with `asUnitBlocks (L.slice ℓ₀)`. -/
private theorem slice_mul_one_eq_asUnitBlocks (L : Language Bool) (ℓ₀ : ℕ) :
    L.slice (ℓ₀ * 1) = asUnitBlocks (L.slice ℓ₀) := by
  funext z
  simp only [asUnitBlocks, Language.slice, decide_eq_decide]
  suffices h : List.ofFn z = List.ofFn (z ∘ Fin.cast (Nat.mul_one ℓ₀).symm) by rw [h]
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]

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
  have hY : ∀ k, x k = (List.ofFn x).getD k false := fun k => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, ↓reduceDIte,
      Option.getD_some]
  have hle : ℓ₀ * w + w ≤ (List.ofFn x).length := by rw [List.length_ofFn]
  have hlde : BinaryField.fieldOfBits (BinaryField.basis hw0)
      (Cslib.HardnessEncoding.ldeVal (BinaryField.fieldTable w) w 1 ℓ₀ (BitString.enumList 1)
        ((BitString.enumList ℓ₀).filter gL) xs) =
      truthTableExtension (BinaryField.embed hw0 h1w) (L.slice (ℓ₀ * 1))
        fun i => BinaryField.fieldOfBits (BinaryField.basis hw0) (xs.getD i []) := by
    rw [hpts_eq]
    simpa only [Nat.mul_one] using
      Cslib.HardnessEncoding.fieldOfBits_ldeVal (w := w) hw2 (M := ℓ₀) (b := 1) h1w hgL xs
  rw [multilinearHardnessBlock, Cslib.HardnessEncoding.drop_take_eq_ofFn hY hle,
    Cslib.HardnessEncoding.listDot_fieldOfBits hw0, hlde, slice_mul_one_eq_asUnitBlocks,
    hardnessEncode]
  apply congrArg (· ⬝ᵥ _)
  apply congrArg (BinaryField.equivBits hw0)
  apply congrArg (truthTableExtension (BinaryField.embed hw0 h1w) (asUnitBlocks (L.slice ℓ₀)))
  funext i
  rw [List.getD_map_range _ [] i.isLt, Cslib.HardnessEncoding.fieldOfBits_drop_take hw0 hY i]

/-- Correctness of `multilinearXorProgram`: for any decider `gL` of `L` and any bitstring
`y : BitString (multilinearXorInputLen ℓ₀ M)`, `multilinearXorProgram gL ℓ₀ M (List.ofFn y)`
equals `multilinearXorFun (L.slice ℓ₀) M y`. -/
theorem multilinearXorProgram_eq {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (ℓ₀ M : ℕ)
    (y : BitString (multilinearXorInputLen ℓ₀ M)) :
    multilinearXorProgram gL ℓ₀ M (List.ofFn y) = multilinearXorFun (L.slice ℓ₀) M y := by
  set p := multilinearXorParams ℓ₀ M with hp_def
  have hw2 : 2 ≤ p.w := (multilinearXorParams_w_bounds ℓ₀ M).1
  rw [multilinearXorProgram, multilinearXorFun, xorPower, BitString.foldl_xor_range,
    Bool.add_eq_xor, Bool.false_xor, parity, parityOn_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hblk : ((List.ofFn y).drop ((j : ℕ) * p.nH)).take p.nH =
      List.ofFn (BitString.block y j) := by
    change BitString.listBlock p.nH (List.ofFn y) (j : ℕ) = _
    rw [show p.nH = ℓ₀ * p.w + p.w from rfl]
    exact BitString.listBlock_ofFn y j
  rw [hblk, multilinearHardnessBlock_eq hgL hw2 ℓ₀]

end Cslib.Circuits.Boolean.Threshold
