/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CorrelationRobust
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Concrete security, finite counting lower bounds, and batch separations for correlation robustness

Complements `Cslib.Crypto.CorrelationRobust` with concrete resource-indexed security and
information-theoretic / polynomial-time impossibility results:

* `WithinLevelTime` and `correlationRobust_of_indistinguishableWithin`: concrete Turing-machine
  runtime bounds on `CorrelationRobust.Input m` and their lift to asymptotic `CorrelationRobust`.
* `bruteForceAdversary` and `sub_le_advantage_bruteForceAdversary`: universal finite counting
  attack against arbitrary `H : Fin m → K → L`, achieving advantage at least `1 - |K| / |L| ^ m`
  and `1 - 2 ^ k / 2 ^ m` on `atLevel hash k m`.
* `bruteForceDistinguisher` and `exists_ppt_distinguisher_twoPow_ge`: explicit PPT realization at
  exponential batch size `m k = 2 ^ k` (using `ComputableInPolyTime.bitsEnumList_of_polyBounded`),
  establishing the impossibility of batch correlation robustness at `m k = 2 ^ k` for every
  polynomial-time hash.
* `shiftCoherentDistinguisher`, `sub_le_advantage_shiftCoherentDistinguisher`, and
  `not_correlationRobust_of_shiftCoherent`: polynomial-time `IsPPT` attack breaking
  `𝔽₂`-affine / shift-coherent hashes (and length-invariant hashes as a special case) with
  advantage at least `1 - 2 / 2 ^ (m k)`.
-/

public section

namespace Cslib.Crypto.CorrelationRobust

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete TM runtime bounds and asymptotic bridge -/

/-- Uniform TM runtime bound `t` across all inputs of level `k` for a `Distinguisher m`. -/
@[expose] def WithinLevelTime (m : ℕ → ℕ) (k t : ℕ) (D : Distinguisher m) : Prop :=
  ∃ T : Input m → ℕ, (∀ x : Input m, x.level = k → T x ≤ t) ∧
    ComputesInTimeOn (encInput m) encBool T (fun x => D x.level (x.inputs, x.outputs))

private theorem length_encInput_le (m : ℕ → ℕ) (x : Input m) :
    (encInput m x).length ≤ 2 * x.level + 4 * m x.level * x.level + 3 * m x.level + 2 := by
  have hin : (inputsWord x.level (m x.level) x.inputs).length =
      2 * (m x.level * x.level) + m x.level := by
    simp [inputsWord, Cslib.Encoding.length_encList, encBits_apply, List.map_ofFn,
      Function.comp_def]
  have hout : ((encBitString (m x.level)) x.outputs).length = m x.level := by
    simp [encBitString]
  have htop : (encInput m x).length =
      2 * x.level + 1 + (2 * (inputsWord x.level (m x.level) x.inputs).length + 1 +
        ((encBitString (m x.level)) x.outputs).length) := by
    simp [encInput, encInputFields, encUnary_apply, encBits_apply]
  rw [htop, hin, hout, mul_assoc 4 (m x.level) x.level]
  omega

/-- **Concrete-to-asymptotic correlation robustness bridge**: if `hash` is polynomial-time and, for
every polynomially bounded batch size `m`, admits a concrete `WithinLevelTime` advantage bound
`ε` that stays negligible under every polynomially bounded schedule, then `hash` is
`CorrelationRobust`. -/
theorem correlationRobust_of_indistinguishableWithin {hash : List Bool → Bool}
    (hpoly : ComputableInPolyTime hash encBits encBool)
    (hsec : ∀ m : ℕ → ℕ, PolynomiallyBounded m →
      ∃ ε : ℕ → ℕ → ℝ≥0,
        Game.IndistinguishableWithin
          (fun D k => realGame (atLevel hash k (m k)) (D k))
          (fun D k => idealGame (D k)) (WithinLevelTime m) ε ∧
        ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun k => ε k (T k))) :
    CorrelationRobust hash where
  polyTime := hpoly
  secure m hm D hD := by
    obtain ⟨ε, hind, hneg⟩ := hsec m hm
    obtain ⟨T, hTpoly, hTrun⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
    obtain ⟨c, d, hbound⟩ := hTpoly.exists_le
    let sizeBound : ℕ → ℕ := fun k => 2 * k + 4 * m k * k + 3 * m k + 3
    let timeSched : ℕ → ℕ := fun k => c * (sizeBound k) ^ d
    have hSizePoly : PolynomiallyBounded sizeBound := by
      have hm_mul : PolynomiallyBounded (fun k => m k * k) := hm.mul .id
      fun_prop
    have hTimePoly : PolynomiallyBounded timeSched := by
      have hpow : PolynomiallyBounded (fun k => (sizeBound k) ^ d) := hSizePoly.pow d
      exact (PolynomiallyBounded.const c).mul hpow
    have hwithin (k : ℕ) : WithinLevelTime m k (timeSched k) D := by
      refine ⟨T, fun x hx => ?_, hTrun⟩
      have hlen : (encInput m x).length + 1 ≤ sizeBound k := by
        have hle := length_encInput_le m x
        rw [hx] at hle
        dsimp only [sizeBound]
        omega
      exact (hbound x).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d))
    have hmono : Negligible fun k => advantage (atLevel hash k (m k)) (D k) := fun deg =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hneg timeSched hTimePoly deg)
        (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr (hind k (timeSched k) D (hwithin k))) (by positivity))
    exact hmono

/-! ### Universal finite counting lower bound (`1 - |K| / |L| ^ m`) -/

/-- Universal brute-force correlation-robustness adversary: given `(t, u)`, searches `K` for a
key `s` matching `u = fun j => H j (t j + s)`. -/
@[expose] noncomputable def bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Add K]
    [DecidableEq L] (H : Fin m → K → L) : Adversary m K L :=
  fun p => pure (decide (∃ s : K, (fun j => H j (p.1 j + s)) = p.2))

/-- In `realGame H`, `bruteForceAdversary H` always finds the planted key and accepts with
probability `1`. -/
theorem realGame_bruteForceAdversary_true {m : ℕ} {K L : Type} [Fintype K] [Nonempty K] [Add K]
    [DecidableEq L] (H : Fin m → K → L) :
    realGame H (bruteForceAdversary H) true = 1 := by
  have heq : realGame H (bruteForceAdversary H) = PMF.pure true := by
    simp only [realGame, bruteForceAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
    have hinner (t : Fin m → K) :
        PMF.pure (decide (∃ s' : K, (fun j => H j (t j + s')) = fun j => H j (t j + s))) =
          PMF.pure true := by
      rw [decide_eq_true ⟨s, rfl⟩]
    simp only [hinner]
    exact PMF.bind_const _ _
  rw [heq]
  simp

/-- In `idealGame`, for each fixed `t`, at most `|K|` outputs of `H (t + ·)` lie in `Fin m → L`,
so `bruteForceAdversary H` accepts with probability at most `|K| / |L| ^ m`. -/
theorem idealGame_bruteForceAdversary_true_le {m : ℕ} {K L : Type} [Fintype K] [Nonempty K]
    [Add K] [Fintype L] [Nonempty L] [DecidableEq L] (H : Fin m → K → L) :
    idealGame (bruteForceAdversary H) true ≤
      (Fintype.card K : ℝ≥0∞) / (Fintype.card L : ℝ≥0∞) ^ m := by
  classical
  simp only [idealGame, bruteForceAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin]
  have hinner (t : Fin m → K) :
      (∑' u : Fin m → L, ((Fintype.card L ^ m : ℕ) : ℝ≥0∞)⁻¹ *
        (PMF.pure (decide (∃ s : K, (fun j => H j (t j + s)) = u))) true) ≤
        (Fintype.card K : ℝ≥0∞) / (Fintype.card L : ℝ≥0∞) ^ m := by
    let img : Finset (Fin m → L) := Finset.univ.image fun s : K => fun j => H j (t j + s)
    have hfilter :
        (∑ u : Fin m → L,
          (PMF.pure (decide (∃ s : K, (fun j => H j (t j + s)) = u))) true) =
          (img.card : ℝ≥0∞) := by
      have himg : img = Finset.univ.filter fun u : Fin m → L =>
          ∃ s : K, (fun j => H j (t j + s)) = u := by
        ext u
        simp [img]
      rw [himg, Finset.card_filter, Nat.cast_sum]
      refine (Finset.sum_congr rfl fun u _ => ?_).symm
      by_cases hu : ∃ s : K, (fun j => H j (t j + s)) = u <;> simp [hu, PMF.pure_apply]
    rw [tsum_fintype, ← Finset.mul_sum, hfilter, mul_comm, Nat.cast_pow, div_eq_mul_inv]
    exact mul_le_mul_left (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))) _
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun t _ => mul_le_mul_right (hinner t) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, Nat.cast_pow,
    ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)), one_mul]

private theorem sub_le_advantage_of_real_eq_one_ideal_le {real ideal : Game} {c : ℝ≥0}
    (hreal : real true = 1) (hideal : ideal true ≤ (c : ℝ≥0∞)) :
    1 - c ≤ Game.advantage real ideal := by
  have hsucc : Game.succProbability real = 1 := by simp [Game.succProbability, hreal]
  have hideal' : Game.succProbability ideal ≤ c := by
    simpa [Game.succProbability] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hideal
  rw [Game.advantage, NNReal.nndist_eq, hsucc]
  exact (tsub_le_tsub_left hideal' 1).trans (le_max_left _ _)

/-- **Universal information-theoretic correlation-robustness lower bound**: every hash `H` has
advantage at least `1 - |K| / |L| ^ m` against `bruteForceAdversary H`. -/
theorem sub_le_advantage_bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Nonempty K]
    [Add K] [Fintype L] [Nonempty L] [DecidableEq L] (H : Fin m → K → L) :
    1 - (Fintype.card K : ℝ≥0) / (Fintype.card L : ℝ≥0) ^ m ≤
      advantage H (bruteForceAdversary H) := by
  refine sub_le_advantage_of_real_eq_one_ideal_le
    (realGame_bruteForceAdversary_true H) ?_
  rw [ENNReal.coe_div (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_natCast]
  exact idealGame_bruteForceAdversary_true_le H

/-- Specialization of `sub_le_advantage_bruteForceAdversary` to bit-valued hashes
`atLevel hash k m`: advantage at least `1 - 2 ^ k / 2 ^ m` (`≥ 3 / 4` once `m = k + 2`). -/
theorem sub_le_advantage_atLevel_bruteForce (hash : List Bool → Bool) (k m : ℕ) :
    1 - (2 : ℝ≥0) ^ k / (2 : ℝ≥0) ^ m ≤
      advantage (atLevel hash k m) (bruteForceAdversary (atLevel hash k m)) := by
  simpa [BitString.card] using sub_le_advantage_bruteForceAdversary (atLevel hash k m)

/-! ### PPT realization at exponential batch size (`m k = 2 ^ k`) -/

/-- Executable list-enumeration version of `bruteForceAdversary` over `BitString.enumList k`. -/
@[expose] noncomputable def bruteForceDistinguisher (hash : List Bool → Bool) (m : ℕ → ℕ) :
    Distinguisher m := fun k p =>
  pure ((BitString.enumList k).any fun s =>
    List.ofFn p.2 ==
      (List.ofFn fun j => List.ofFn (p.1 j)).map fun tj => hash (List.zipWith xor tj s))

/-- `bruteForceDistinguisher hash m k` computes `bruteForceAdversary (atLevel hash k (m k))`. -/
theorem bruteForceDistinguisher_eq_bruteForceAdversary (hash : List Bool → Bool)
    (m : ℕ → ℕ) (k : ℕ) :
    bruteForceDistinguisher hash m k = bruteForceAdversary (atLevel hash k (m k)) := by
  funext ⟨t, u⟩
  simp only [bruteForceDistinguisher, bruteForceAdversary]
  refine congrArg pure (Bool.eq_iff_iff.mpr ?_)
  simp only [List.any_eq_true, BitString.mem_enumList, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, hEq⟩
    refine ⟨BitString.ofList k s, funext fun j => ?_⟩
    have hmap := congrArg (fun l => l.getD j false) hEq
    have hj : (j : ℕ) < (List.ofFn u).length := by simp
    have hsEq : List.ofFn (BitString.ofList k s) = s := by
      refine List.ext_getElem (by simp [hs]) fun i h₁ h₂ => ?_
      simp [BitString.ofList, h₂]
    have hgetL : (List.ofFn u).getD j false = u j := by simp
    have hgetR : ((List.ofFn fun i => List.ofFn (t i)).map fun tj =>
        hash (List.zipWith xor tj s)).getD j false =
        atLevel hash k (m k) j (t j + BitString.ofList k s) := by
      simp [List.getD_eq_getElem?_getD, atLevel, BitString.ofFn_add, hsEq]
    rw [hgetL, hgetR] at hmap
    exact hmap.symm
  · rintro ⟨s, hs⟩
    refine ⟨List.ofFn s, by simp, ?_⟩
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have hi : i < m k := by simpa using h₁
    simp only [List.getElem_ofFn, List.getElem_map, ← hs]
    rw [← BitString.ofFn_add]
    rfl

private theorem encInput_inputsList_polyTime (m : ℕ → ℕ) :
    ComputableInPolyTime (fun x : Input m => List.ofFn fun j => List.ofFn (x.inputs j))
      (encInput m) (encList encBits) :=
  (encInput_inputs_polyTime m .id').of_enc_eq fun _ => rfl

private theorem encInput_outputsBits_polyTime (m : ℕ → ℕ) :
    ComputableInPolyTime (fun x : Input m => List.ofFn x.outputs) (encInput m) encBits :=
  (encInput_outputs_polyTime m .id').of_enc_eq fun _ => rfl

/-- At exponential batch size `m k = 2 ^ k`, `bruteForceDistinguisher hash (fun k => 2 ^ k)` runs
in polynomial time in its input length `(encInput (fun k => 2 ^ k) x).length` whenever `hash` is
computable in polynomial time. -/
theorem isPPT_bruteForceDistinguisher_twoPow {hash : List Bool → Bool}
    (hhash : ComputableInPolyTime hash encBits encBool) :
    (bruteForceDistinguisher hash (fun k => 2 ^ k)).IsPPT := by
  let m : ℕ → ℕ := fun k => 2 ^ k
  have hlevel : ComputableInPolyTime (fun x : Input m => x.level) (encInput m) encUnary :=
    encInput_level_polyTime m .id'
  have hinputs := encInput_inputsList_polyTime m
  have hout := encInput_outputsBits_polyTime m
  have hbudget : PolyBounded (fun x : Input m => (encInput m x).length) (fun x => 2 ^ x.level) := by
    refine ⟨id, .id, fun x => ?_⟩
    have hle : ((encBitString (m x.level)) x.outputs).length ≤ (encInput m x).length := by
      simp [encInput, encInputFields, encBits_apply]
      omega
    simpa [m, encBitString] using hle
  have henum : ComputableInPolyTime (fun x : Input m => BitString.enumList x.level)
      (encInput m) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hlevel hbudget
  have htest : ComputableInPolyTime
      (fun p : Input m × List Bool =>
        List.ofFn p.1.outputs ==
          (List.ofFn fun j => List.ofFn (p.1.inputs j)).map
            fun tj => hash (List.zipWith xor tj p.2))
      (encProd (encInput m) encBits) encBool := by
    have hf1 : ComputableInPolyTime (fun p : Input m × List Bool => List.ofFn p.1.outputs)
        (encProd (encInput m) encBits) encBits := hout.comp (ComputableInPolyTime.fst _ _)
    have hf2 : ComputableInPolyTime
        (fun p : Input m × List Bool => List.ofFn fun j => List.ofFn (p.1.inputs j))
        (encProd (encInput m) encBits) (encList encBits) :=
      hinputs.comp (ComputableInPolyTime.fst _ _)
    have hs : ComputableInPolyTime (fun p : Input m × List Bool => p.2)
        (encProd (encInput m) encBits) encBits := ComputableInPolyTime.snd _ _
    have hmap : ComputableInPolyTime
        (fun p : Input m × List Bool =>
          (List.ofFn fun j => List.ofFn (p.1.inputs j)).map
            fun tj => hash (List.zipWith xor tj p.2))
        (encProd (encInput m) encBits) (encList encBool) := by
      refine ComputableInPolyTime.mapWithInput hf2 ?_
      let E := encProd (encProd (encInput m) encBits) encBits
      have harg : ComputableInPolyTime
          (fun q : (Input m × List Bool) × List Bool => List.zipWith xor q.2 q.1.2) E encBits := by
        have htj : ComputableInPolyTime (fun q : (Input m × List Bool) × List Bool => q.2)
            E encBits := ComputableInPolyTime.snd _ _
        have hsk : ComputableInPolyTime (fun q : (Input m × List Bool) × List Bool => q.1.2)
            E encBits := (ComputableInPolyTime.fst _ _).snd'
        polytime
      exact hhash.comp harg
    have hmapBits : ComputableInPolyTime
        (fun p : Input m × List Bool =>
          (List.ofFn fun j => List.ofFn (p.1.inputs j)).map
            fun tj => hash (List.zipWith xor tj p.2))
        (encProd (encInput m) encBits) encBits :=
      ComputableInPolyTime.listToBits.comp hmap
    exact hf1.beq hmapBits
  have hcomp : ComputableInPolyTime
      (fun x : Input m => (BitString.enumList x.level).any fun s =>
        List.ofFn x.outputs ==
          (List.ofFn fun j => List.ofFn (x.inputs j)).map fun tj => hash (List.zipWith xor tj s))
      (encInput m) encBool :=
    ComputableInPolyTime.anyWithInput henum htest
  simpa only [Distinguisher.IsPPT, bruteForceDistinguisher] using hcomp.isPPTOn

/-- **Impossibility of exponential-batch correlation robustness (`m k = 2 ^ k`)**: every
polynomial-time hash is broken by a polynomial-in-input-length `IsPPT` distinguisher at
`m k = 2 ^ k` with advantage at least `1 - 2 ^ k / 2 ^ (2 ^ k)`. -/
theorem exists_ppt_distinguisher_twoPow_ge {hash : List Bool → Bool}
    (hhash : ComputableInPolyTime hash encBits encBool) :
    ∃ D : Distinguisher (fun k => 2 ^ k), D.IsPPT ∧
      ∀ k : ℕ, 1 - (2 : ℝ≥0) ^ k / (2 : ℝ≥0) ^ (2 ^ k) ≤
        advantage (atLevel hash k (2 ^ k)) (D k) := by
  refine ⟨bruteForceDistinguisher hash (fun k => 2 ^ k),
    isPPT_bruteForceDistinguisher_twoPow hhash, fun k => ?_⟩
  rw [bruteForceDistinguisher_eq_bruteForceAdversary]
  exact sub_le_advantage_atLevel_bruteForce hash k (2 ^ k)

/-! ### Polynomial-time attack against shift-coherent hashes -/

private theorem realGame_eq_pure_true_of_all {hash : List Bool → Bool} {m : ℕ → ℕ} {k : ℕ}
    (D : Distinguisher m)
    (hD : ∀ s (t : Fin (m k) → BitString k),
      ProbComp.eval (D k (t, fun j => atLevel hash k (m k) j (t j + s))) = PMF.pure true) :
    realGame (atLevel hash k (m k)) (D k) true = 1 := by
  have heq : realGame (atLevel hash k (m k)) (D k) = PMF.pure true := by
    simp only [realGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
    simp only [hD s, PMF.bind_const]
  rw [heq]
  simp

/-- Distinguisher checking whether `u` equals either `(hash (t j))_j` or its bitwise complement. -/
@[expose] noncomputable def shiftCoherentDistinguisher (hash : List Bool → Bool) (m : ℕ → ℕ) :
    Distinguisher m := fun k p =>
  let expected := List.ofFn fun j => atLevel hash k (m k) j (p.1 j)
  pure ((List.ofFn p.2 == expected) || (List.ofFn p.2 == expected.map Bool.not))

private theorem isPPT_shiftCoherentDistinguisher {hash : List Bool → Bool}
    (hhash : ComputableInPolyTime hash encBits encBool) (m : ℕ → ℕ) :
    (shiftCoherentDistinguisher hash m).IsPPT := by
  have hinputs := encInput_inputsList_polyTime m
  have hout := encInput_outputsBits_polyTime m
  have hexp : ComputableInPolyTime
      (fun x : Input m => List.ofFn fun j => atLevel hash x.level (m x.level) j (x.inputs j))
      (encInput m) encBits := by
    have hmap : ComputableInPolyTime
        (fun x : Input m => (List.ofFn fun j => List.ofFn (x.inputs j)).map hash)
        (encInput m) (encList encBool) :=
      (ComputableInPolyTime.map hhash).comp hinputs
    simpa only [List.map_ofFn, Function.comp_def, atLevel] using
      ComputableInPolyTime.listToBits.comp hmap
  have hflip : ComputableInPolyTime
      (fun x : Input m =>
        (List.ofFn fun j => atLevel hash x.level (m x.level) j (x.inputs j)).map Bool.not)
      (encInput m) encBits := by polytime
  have hres : ComputableInPolyTime
      (fun x : Input m =>
        (List.ofFn x.outputs ==
            List.ofFn fun j => atLevel hash x.level (m x.level) j (x.inputs j)) ||
          (List.ofFn x.outputs ==
            (List.ofFn fun j => atLevel hash x.level (m x.level) j (x.inputs j)).map Bool.not))
      (encInput m) encBool := by polytime
  exact hres.isPPTOn

private theorem idealGame_shiftCoherentDistinguisher_le (hash : List Bool → Bool) (m : ℕ → ℕ)
    (k : ℕ) :
    idealGame (shiftCoherentDistinguisher hash m k) true ≤ (2 : ℝ≥0∞) / 2 ^ (m k) := by
  classical
  simp only [idealGame, shiftCoherentDistinguisher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  have hinner (t : Fin (m k) → BitString k) :
      (∑' u : BitString (m k), (2 ^ m k : ℝ≥0∞)⁻¹ *
        (PMF.pure ((List.ofFn u == List.ofFn fun j => atLevel hash k (m k) j (t j)) ||
          (List.ofFn u ==
            (List.ofFn fun j => atLevel hash k (m k) j (t j)).map Bool.not))) true) ≤
        (2 : ℝ≥0∞) / 2 ^ m k := by
    let u₀ : BitString (m k) := fun j => atLevel hash k (m k) j (t j)
    let u₁ : BitString (m k) := fun j => !(atLevel hash k (m k) j (t j))
    have hfilter :
        (∑ u : BitString (m k),
          (PMF.pure ((List.ofFn u == List.ofFn u₀) ||
            (List.ofFn u == (List.ofFn u₀).map Bool.not))) true) ≤
          (({u₀, u₁} : Finset (BitString (m k))).card : ℝ≥0∞) := by
      have hsum :
          (∑ u : BitString (m k),
            (PMF.pure ((List.ofFn u == List.ofFn u₀) ||
              (List.ofFn u == (List.ofFn u₀).map Bool.not))) true) ≤
            ∑ u : BitString (m k),
              if u ∈ ({u₀, u₁} : Finset (BitString (m k))) then 1 else 0 := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : u ∈ ({u₀, u₁} : Finset (BitString (m k)))
        · simp only [PMF.pure_apply, hu, ↓reduceIte]
          split_ifs <;> simp
        · simp only [PMF.pure_apply, hu, ↓reduceIte]
          split_ifs with hEq
          · exfalso
            apply hu
            have hEq' : (List.ofFn u == List.ofFn u₀) ||
                (List.ofFn u == (List.ofFn u₀).map Bool.not) = true := hEq.symm
            simp only [Bool.or_eq_true, beq_iff_eq] at hEq'
            rcases hEq' with h0 | h1
            · simp [List.ofFn_injective h0]
            · have h1' := of_decide_eq_true h1
              rw [List.map_ofFn] at h1'
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (List.ofFn_injective h1'))
          · rfl
      refine hsum.trans_eq ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      refine congrArg Nat.cast (congrArg Finset.card ?_)
      ext u
      simp
    rw [tsum_fintype, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_left (hfilter.trans (Nat.cast_le.mpr Finset.card_le_two)) _
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun t _ => mul_le_mul_right (hinner t) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-- **Affine / shift-coherent hashes fail correlation robustness in PPT**: whenever shifting the
input by `s` flips or preserves `hash` uniformly across all `t`, `shiftCoherentDistinguisher`
achieves advantage at least `1 - 2 / 2 ^ (m k)`, refuting `CorrelationRobust hash` whenever `hash`
is polynomial time (`m k = 2` gives constant advantage `1 / 2`). -/
theorem sub_le_advantage_shiftCoherentDistinguisher {hash : List Bool → Bool}
    (hshift : ∀ (k : ℕ) (s : BitString k), ∃ b : Bool,
      ∀ t : BitString k, hash (List.ofFn (t + s)) = xor (hash (List.ofFn t)) b)
    (m : ℕ → ℕ) (k : ℕ) :
    1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ (m k) ≤
      advantage (atLevel hash k (m k)) (shiftCoherentDistinguisher hash m k) := by
  have hreal : realGame (atLevel hash k (m k)) (shiftCoherentDistinguisher hash m k) true = 1 := by
    refine realGame_eq_pure_true_of_all (shiftCoherentDistinguisher hash m) fun s t => ?_
    obtain ⟨b, hb⟩ := hshift k s
    simp only [shiftCoherentDistinguisher, ProbComp.eval_pure]
    cases b
    · have hl : (List.ofFn fun j => atLevel hash k (m k) j (t j + s)) =
          List.ofFn fun j => atLevel hash k (m k) j (t j) := by
        refine List.ext_getElem (by simp) fun i h₁ _ => ?_
        simp [atLevel, hb]
      simp [hl]
    · have hr : (List.ofFn fun j => atLevel hash k (m k) j (t j + s)) =
          (List.ofFn fun j => atLevel hash k (m k) j (t j)).map Bool.not := by
        refine List.ext_getElem (by simp) fun i h₁ _ => ?_
        simp [atLevel, hb]
      simp [hr]
  refine sub_le_advantage_of_real_eq_one_ideal_le hreal ?_
  rw [ENNReal.coe_div (by positivity), ENNReal.coe_ofNat, ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact idealGame_shiftCoherentDistinguisher_le hash m k

/-- Any polynomial-time hash whose outputs transform coherently under additive input shifts fails
`CorrelationRobust`. -/
theorem not_correlationRobust_of_shiftCoherent {hash : List Bool → Bool}
    (hshift : ∀ (k : ℕ) (s : BitString k), ∃ b : Bool,
      ∀ t : BitString k, hash (List.ofFn (t + s)) = xor (hash (List.ofFn t)) b) :
    ¬ CorrelationRobust hash := by
  intro hcr
  have hneg := hcr.secure (fun _ => 2) (PolynomiallyBounded.const 2)
    (shiftCoherentDistinguisher hash (fun _ => 2))
    (isPPT_shiftCoherentDistinguisher hcr.polyTime (fun _ => 2))
  have hhalf (k : ℕ) : (1 / 2 : ℝ≥0) ≤
      advantage (atLevel hash k 2) (shiftCoherentDistinguisher hash (fun _ => 2) k) := by
    have hsub := sub_le_advantage_shiftCoherentDistinguisher hshift (fun _ => 2) k
    have hhalfEq : (1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ 2) = (1 / 2 : ℝ≥0) := by
      rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
      norm_num
    simpa only [hhalfEq] using hsub
  have hconst : Negligible fun _ : ℕ => (1 / 2 : ℝ≥0) := fun deg =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hneg deg)
      (fun _ => by positivity)
      (fun k => mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hhalf k)) (by positivity))
  have h0 := hconst 0
  simp only [pow_zero, one_mul] at h0
  exact absurd (tendsto_const_nhds_iff.mp h0) (by norm_num)

end Cslib.Crypto.CorrelationRobust
