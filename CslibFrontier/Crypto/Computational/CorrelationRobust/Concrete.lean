/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CorrelationRobust
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Concrete security, finite counting lower bounds, and batch separations for correlation robustness

Complements `Cslib.Crypto.CorrelationRobust` with information-theoretic and polynomial-time
impossibility results:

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
  advantage at least `1 - 2 / 2 ^ (m k)` at every level `k` where `hash` is shift-coherent; shift
  coherence at infinitely many levels refutes `CorrelationRobust`.
-/

public section

namespace Cslib.Crypto.CorrelationRobust

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Universal finite counting lower bound (`1 - |K| / |L| ^ m`) -/

/-- Universal brute-force correlation-robustness adversary: given `(t, u)`, searches `K` for a
key `s` matching `u = fun j => H j (t j + s)`. -/
noncomputable def bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Add K]
    [DecidableEq L] (H : Fin m → K → L) : Adversary m K L :=
  fun p => pure (decide (∃ s : K, (fun j => H j (p.1 j + s)) = p.2))

/-- In `realGame H`, `bruteForceAdversary H` always finds the planted key. -/
private theorem realGame_bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Nonempty K]
    [Add K] [DecidableEq L] (H : Fin m → K → L) :
    realGame H (bruteForceAdversary H) = PMF.pure true := by
  simp only [realGame, bruteForceAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
  have hinner (t : Fin m → K) :
      PMF.pure (decide (∃ s' : K, (fun j => H j (t j + s')) = fun j => H j (t j + s))) =
        PMF.pure true := by
    rw [decide_eq_true ⟨s, rfl⟩]
  simp only [hinner]
  exact PMF.bind_const _ _

/-- In `idealGame`, for each fixed `t`, at most `|K|` outputs of `H (t + ·)` lie in `Fin m → L`,
so `bruteForceAdversary H` accepts with probability at most `|K| / |L| ^ m`. -/
private theorem idealGame_bruteForceAdversary_true_le {m : ℕ} {K L : Type} [Fintype K]
    [Nonempty K] [Add K] [Fintype L] [Nonempty L] [DecidableEq L] (H : Fin m → K → L) :
    idealGame (bruteForceAdversary H) true ≤
      (Fintype.card K : ℝ≥0∞) / (Fintype.card L : ℝ≥0∞) ^ m := by
  classical
  simp only [idealGame, bruteForceAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  refine PMF.bind_apply_le_on_support _ fun t _ => ?_
  rw [PMF.bind_pure_decide_apply_true]
  refine (PMF.toOuterMeasure_uniformOfFintype_le_div (A := Fintype.card K)
    (B := Fintype.card L ^ m) (pow_pos Fintype.card_pos _) ?_).trans_eq (by simp)
  rw [Fintype.card_fun, Fintype.card_fin, mul_comm]
  refine Nat.mul_le_mul_right _ ((Finset.card_le_card
    (t := Finset.univ.image fun s : K => fun j => H j (t j + s)) fun u hu => ?_).trans
    (Finset.card_image_le.trans_eq (Finset.card_univ (α := K))))
  obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hu).2
  exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩

/-- A real game that always accepts and an ideal game accepting with probability at most `c` have
advantage at least `1 - c`. -/
private theorem sub_le_advantage_of_real_eq_pure_true {real ideal : Game} {c : ℝ≥0}
    (hreal : real = PMF.pure true) (hideal : ideal true ≤ (c : ℝ≥0∞)) :
    1 - c ≤ Game.advantage real ideal := by
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left
    (by simpa [Game.succProbability] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hideal) 1

/-- **Universal information-theoretic correlation-robustness lower bound**: every hash `H` has
advantage at least `1 - |K| / |L| ^ m` against `bruteForceAdversary H`. -/
theorem sub_le_advantage_bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Nonempty K]
    [Add K] [Fintype L] [Nonempty L] [DecidableEq L] (H : Fin m → K → L) :
    1 - (Fintype.card K : ℝ≥0) / (Fintype.card L : ℝ≥0) ^ m ≤
      advantage H (bruteForceAdversary H) := by
  refine sub_le_advantage_of_real_eq_pure_true (realGame_bruteForceAdversary H) ?_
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

/-- List-enumeration formulation of `bruteForceAdversary` over `BitString.enumList k`, realized in
polynomial time at `m k = 2 ^ k` by `isPPT_bruteForceDistinguisher_twoPow`. -/
noncomputable def bruteForceDistinguisher (hash : List Bool → Bool) (m : ℕ → ℕ) :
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
    realGame (atLevel hash k (m k)) (D k) = PMF.pure true := by
  simp only [realGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
  simp only [hD s, PMF.bind_const]

/-- Distinguisher checking whether `u` equals either `(hash (t j))_j` or its bitwise complement. -/
noncomputable def shiftCoherentDistinguisher (hash : List Bool → Bool) (m : ℕ → ℕ) :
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
    ProbComp.eval_uniform, ProbComp.eval_pure]
  refine PMF.bind_apply_le_on_support _ fun t _ => ?_
  let u₀ : BitString (m k) := fun j => atLevel hash k (m k) j (t j)
  let u₁ : BitString (m k) := fun j => !(atLevel hash k (m k) j (t j))
  have h := PMF.bind_pure_decide_apply_true (PMF.uniformOfFintype (BitString (m k)))
    fun u => ((List.ofFn u == List.ofFn u₀) || (List.ofFn u == (List.ofFn u₀).map Bool.not)) =
      true
  simp only [Bool.decide_eq_true] at h
  rw [h]
  refine (PMF.toOuterMeasure_uniformOfFintype_le_div (A := 2) (B := 2 ^ m k) (by positivity)
    ?_).trans_eq (by simp)
  rw [BitString.card, mul_comm 2]
  refine Nat.mul_le_mul_left _ ((Finset.card_le_card (t := {u₀, u₁}) fun u hu => ?_).trans
    Finset.card_le_two)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, beq_iff_eq,
    List.map_ofFn] at hu
  rcases hu with h0 | h1
  · exact Finset.mem_insert.mpr (Or.inl (List.ofFn_injective h0))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (List.ofFn_injective h1))

/-- **Affine / shift-coherent hashes fail correlation robustness in PPT**: whenever shifting a
level-`k` input by `s` flips or preserves `hash` uniformly across all `t`,
`shiftCoherentDistinguisher` achieves advantage at least `1 - 2 / 2 ^ (m k)` at level `k`
(`m k = 2` gives advantage `1 / 2`). -/
theorem sub_le_advantage_shiftCoherentDistinguisher {hash : List Bool → Bool} (m : ℕ → ℕ)
    (k : ℕ) (hshift : ∀ s : BitString k, ∃ b : Bool,
      ∀ t : BitString k, hash (List.ofFn (t + s)) = xor (hash (List.ofFn t)) b) :
    1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ (m k) ≤
      advantage (atLevel hash k (m k)) (shiftCoherentDistinguisher hash m k) := by
  have hreal :
      realGame (atLevel hash k (m k)) (shiftCoherentDistinguisher hash m k) = PMF.pure true := by
    refine realGame_eq_pure_true_of_all (shiftCoherentDistinguisher hash m) fun s t => ?_
    obtain ⟨b, hb⟩ := hshift s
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
  refine sub_le_advantage_of_real_eq_pure_true hreal ?_
  rw [ENNReal.coe_div (by positivity), ENNReal.coe_ofNat, ENNReal.coe_pow, ENNReal.coe_ofNat]
  exact idealGame_shiftCoherentDistinguisher_le hash m k

/-- Any polynomial-time hash whose outputs transform coherently under additive input shifts at
infinitely many levels fails `CorrelationRobust`: at batch size `2` the advantage of
`shiftCoherentDistinguisher` is at least `1 / 2` at each such level. -/
theorem not_correlationRobust_of_shiftCoherent {hash : List Bool → Bool}
    (hshift : ∃ᶠ k in Filter.atTop, ∀ s : BitString k, ∃ b : Bool,
      ∀ t : BitString k, hash (List.ofFn (t + s)) = xor (hash (List.ofFn t)) b) :
    ¬ CorrelationRobust hash := by
  intro hcr
  refine not_negligible_of_frequently_ge (c := 1 / 2) (by norm_num) ?_
    (hcr.secure (fun _ => 2) (PolynomiallyBounded.const 2) (shiftCoherentDistinguisher hash _)
      (isPPT_shiftCoherentDistinguisher hcr.polyTime _))
  refine hshift.mono fun k hk => ?_
  have hhalfEq : (1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ 2) = (1 / 2 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
    norm_num
  simpa only [hhalfEq] using sub_le_advantage_shiftCoherentDistinguisher (fun _ => 2) k hk

end Cslib.Crypto.CorrelationRobust
