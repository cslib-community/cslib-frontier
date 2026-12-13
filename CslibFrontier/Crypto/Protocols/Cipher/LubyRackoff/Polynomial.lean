/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import CslibFrontier.Probability.HashFamily.Polynomial
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Crypto.Primitives.PRF.KWiseIndependent
import CslibFrontier.Crypto.Primitives.PRF.ToPRG
import CslibFrontier.Languages.Probabilistic.RandomPermutation.UniformEmbedding
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tuple distance for iterated polynomial Feistel permutations

Apply the three-round PRP bound with independent polynomial round functions. The
distinguisher queries a prescribed tuple and tests the event attaining statistical
distance. Uniform embeddings are stationary under every permutation, so the common
kernel bound amplifies the estimate under independent composition.
-/

public section

namespace Cslib.Crypto.LubyRackoff

open Cslib.Probability Cslib.RandomPermutation Finset
open scoped NNReal ENNReal Cslib.Probability.PMF

open Classical in
private noncomputable def tupleDistinguisher {D : Type} {k : ℕ} (x : Fin k ↪ D)
    (S : Finset (Fin k → D)) : ProbOracleComp (fun _ : D => D) Bool := do
  let ys ← PRF.queryPoints (R := D) x
  pure (decide (ys ∈ S))

private theorem isQueryBounded_tupleDistinguisher {D : Type} {k : ℕ} (x : Fin k ↪ D)
    (S : Finset (Fin k → D)) :
    (tupleDistinguisher x S).IsQueryBounded k :=
  OracleComp.IsCostBounded.bind (PRF.isQueryBounded_queryPoints (R := D) x) fun _ => .pure _ 0

open Classical in
private theorem eval_tupleDistinguisher {D : Type} {k : ℕ} (x : Fin k ↪ D)
    (S : Finset (Fin k → D)) (π : D → D) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (π q))
        (tupleDistinguisher x S) =
      PMF.pure (decide ((fun i : Fin k => π (x i)) ∈ S)) := by
  unfold tupleDistinguisher
  rw [OracleComp.interpret_bind, ProbOracleComp.interpret_pure_eq_eval_run _ π,
    PRF.run_queryPoints, ProbComp.eval_pure, Probability.PMF.monad_bind_eq_bind,
    PMF.pure_bind, OracleComp.interpret_pure]
  rfl

/-- **3-round Luby–Rackoff with `r`-wise independent polynomial round functions (`ZMod p`):**
every adaptive `Q`-query PRP adversary (`3 * Q ≤ r`) has distinguishing advantage at most
`2 * Q.choose 2 / p + Q.choose 2 / p ^ 2`. -/
theorem feistel3_polyHash_prpAdvantage_le (p r : ℕ) [Fact p.Prime]
    {A : PRF.Adversary (ZMod p × ZMod p) (ZMod p × ZMod p)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) (h3Q : 3 * Q ≤ r) :
    (PRP.advantage
        (LubyRackoff.feistel3Cipher (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p)) A : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * (p : ℝ)⁻¹ + (Q.choose 2 : ℝ) * ((p : ℝ)⁻¹) ^ 2 := by
  have hprp := LubyRackoff.prpAdvantage_feistel3Cipher_le
    (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) hQ
  have hzero : ∀ j : ℕ, (PRF.advantage (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p)
      (LubyRackoff.feistel3Reduction _ j A) : ℝ) = 0 := fun j => by
    have hb := LubyRackoff.isQueryBounded_feistel3Reduction
      (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) j hQ
    simpa using congrArg NNReal.toReal
      (PRF.prfAdvantage_eq_zero_of_isKWiseIndependentHash
        (isKWiseIndependentHash_polynomialHash r) hb h3Q)
  simp only [hzero, Finset.sum_const_zero, zero_add, ZMod.card] at hprp
  exact hprp

open Classical in
private theorem map_perm_toOuterMeasure_toReal {ι D : Type} [Finite ι] [Finite D]
    {k : ℕ} (μ : PMF ι) (permOf : ι → Equiv.Perm D) (x : Fin k ↪ D)
    (E : Finset (Fin k ↪ D)) :
    let S : Finset (Fin k → D) := E.image fun y : Fin k ↪ D => (y : Fin k → D)
    ((μ.bind fun i => OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (permOf i q))
        (tupleDistinguisher x S)) true).toReal =
      ((μ.map fun i => x.trans (permOf i).toEmbedding).toOuterMeasure
        (E : Set (Fin k ↪ D))).toReal := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite D
  intro S
  simp_rw [eval_tupleDistinguisher]
  rw [Probability.PMF.bind_apply_toReal, PMF.toOuterMeasure_map_apply,
    Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have him : (fun j : Fin k => permOf i (x j)) ∈ S ↔ x.trans (permOf i).toEmbedding ∈ E := by
    simp only [S, mem_image]
    constructor
    · rintro ⟨y, hy, hyEq⟩
      convert hy using 1
      ext j
      exact (congrFun hyEq j).symm
    · intro hy
      exact ⟨x.trans (permOf i).toEmbedding, hy, rfl⟩
  by_cases hi : x.trans (permOf i).toEmbedding ∈ E
  · simp [him.mpr hi, PMF.pure_apply, hi]
  · simp [mt him.mp hi, PMF.pure_apply, hi]

open Classical in
private theorem tuple_dist_le_prpAdvantage {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] {k : ℕ} (cipher : Key → Equiv.Perm D) (x : Fin k ↪ D) :
    let _ : Nonempty (Fin k ↪ D) := ⟨x⟩
    let μ := (PMF.uniformOfFintype Key).map fun key => x.trans (cipher key).toEmbedding
    let q := PMF.uniformOfFintype (Fin k ↪ D)
    let E : Finset (Fin k ↪ D) := Finset.univ.filter fun y => (q y).toReal < (μ y).toReal
    let S : Finset (Fin k → D) := E.image fun y : Fin k ↪ D => ⇑y
    dist μ q ≤ (PRP.advantage cipher (tupleDistinguisher x S) : ℝ) := by
  intro _ μ q E S
  have hreal : (ProbComp.eval (PRP.realExperiment cipher (tupleDistinguisher x S)) true).toReal =
      (μ.toOuterMeasure (E : Set _)).toReal := by
    rw [PRP.realExperiment, PRF.eval_realExperiment]
    convert map_perm_toOuterMeasure_toReal (PMF.uniformOfFintype Key) cipher x E
  have hideal : (ProbComp.eval (PRP.idealExperiment (tupleDistinguisher x S)) true).toReal =
      (q.toOuterMeasure (E : Set _)).toReal := by
    rw [PRP.eval_idealExperiment]
    have hq := map_perm_toOuterMeasure_toReal (PMF.uniformOfFintype (Equiv.Perm D)) id x E
    have hmap_q : (PMF.uniformOfFintype (Equiv.Perm D)).map
        (fun i : Equiv.Perm D => x.trans (id i).toEmbedding) = q :=
      by
        convert uniformPerm_map_embedding_eq_uniform x using 1
        congr 3 <;> exact Subsingleton.elim _ _
    rw [hmap_q] at hq
    convert hq
    rfl
  have hE_eq : {a | (q a).toReal < (μ a).toReal} = (E : Set _) := by
    ext a
    simp [E]
  have hsub_le : dist μ q ≤
      |(ProbComp.eval (PRP.realExperiment cipher (tupleDistinguisher x S)) true).toReal -
        (ProbComp.eval (PRP.idealExperiment (tupleDistinguisher x S)) true).toReal| := by
    rw [Probability.PMF.dist_eq_toOuterMeasure_toReal_sub, hE_eq, ← hreal, ← hideal]
    exact le_abs_self _
  rw [PRP.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact hsub_le

open Classical in
/-- **Single 3-round Feistel `k`-tuple distance bound:** over `ZMod p × ZMod p`, mapping a
`k`-tuple of distinct inputs (`3 * k ≤ r`) through 3-round Feistel with degree-`< r` polynomial
round functions yields a distribution within statistical distance
`2 * k.choose 2 / p + k.choose 2 / p ^ 2` of a uniform `k`-tuple of distinct elements. -/
theorem feistel3_polyHash_tuple_dist_le (p r k : ℕ) [Fact p.Prime] (h3k : 3 * k ≤ r)
    (x : Fin k ↪ ZMod p × ZMod p) :
    let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x⟩
    let F := (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p)
    dist ((PMF.uniformOfFintype (Fin 3 → Fin r → ZMod p)).map fun keys =>
        x.trans (LubyRackoff.feistel3Cipher F keys).toEmbedding)
      (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤
      2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2 := by
  intro _ F
  let cipher := LubyRackoff.feistel3Cipher F
  let μ := (PMF.uniformOfFintype (Fin 3 → Fin r → ZMod p)).map fun keys =>
    x.trans (cipher keys).toEmbedding
  let q := PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)
  let S : Finset (Fin k → ZMod p × ZMod p) :=
    (Finset.univ.filter fun y => (q y).toReal < (μ y).toReal).image fun y : Fin k ↪ _ => ⇑y
  have hdist := tuple_dist_le_prpAdvantage cipher x
  have hadv := feistel3_polyHash_prpAdvantage_le p r (isQueryBounded_tupleDistinguisher x S) h3k
  simpa only [div_eq_mul_inv, inv_pow] using hdist.trans hadv

/-- Composing `t` independent 3-round Feistel networks over `ZMod p × ZMod p`, each driven by
`3` degree-`< r` polynomials over `ZMod p`. -/
def feistel3IterPerm (p r : ℕ) [Fact p.Prime] :
    (t : ℕ) → (Fin t → Fin 3 → Fin r → ZMod p) → Equiv.Perm (ZMod p × ZMod p)
  | 0, _ => 1
  | t + 1, ks =>
    LubyRackoff.feistel3Cipher (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) (ks 0) *
      feistel3IterPerm p r t (Fin.tail ks)

private theorem dist_bind_stationary_le_two_mul {Ω : Type*} [Fintype Ω] (μ q : PMF Ω)
    (K : Ω → PMF Ω) (hq : q.bind K = q) {δ : ℝ} (hK : ∀ y : Ω, dist (K y) q ≤ δ) :
    dist (μ.bind K) q ≤ 2 * dist μ q * δ := by
  have h := Probability.PMF.dist_bind_le_mul μ q K (D := 2 * δ) fun x y =>
    (dist_triangle_right _ _ q).trans (by linarith [hK x, hK y])
  rw [hq] at h
  linarith

open Classical in
private theorem uniformOfFintype_embedding_bind_permMap {D ι : Type} [Fintype D]
    {k : ℕ} (ν : PMF ι) (f : ι → Equiv.Perm D) (x : Fin k ↪ D) :
    let _ : Nonempty (Fin k ↪ D) := ⟨x⟩
    (PMF.uniformOfFintype (Fin k ↪ D)).bind
        (fun y => ν.map fun i => y.trans (f i).toEmbedding) =
      PMF.uniformOfFintype (Fin k ↪ D) := by
  let _ : Nonempty (Fin k ↪ D) := ⟨x⟩
  intro _
  have key : ∀ i : ι, (PMF.uniformOfFintype (Fin k ↪ D)).map
      (fun y => y.trans (f i).toEmbedding) = PMF.uniformOfFintype (Fin k ↪ D) := fun i => by
    let e : (Fin k ↪ D) ≃ (Fin k ↪ D) :=
      { toFun := fun y => y.trans (f i).toEmbedding
        invFun := fun y => y.trans (f i).symm.toEmbedding
        left_inv := fun y => by
          ext j
          simp
        right_inv := fun y => by
          ext j
          simp }
    exact Probability.PMF.uniformOfFintype_map_equiv e
  have hcomm : (PMF.uniformOfFintype (Fin k ↪ D)).bind
      (fun y => ν.map fun i => y.trans (f i).toEmbedding) =
      ν.bind fun i => (PMF.uniformOfFintype (Fin k ↪ D)).map
        fun y => y.trans (f i).toEmbedding :=
    PMF.bind_comm _ _ _
  rw [hcomm]
  simp_rw [key, PMF.bind_const]

open Classical in
private theorem feistel3IterPerm_map_succ {p r t k : ℕ} [Fact p.Prime]
    (x : Fin k ↪ ZMod p × ZMod p) :
    (PMF.uniformOfFintype (Fin (t + 1) → Fin 3 → Fin r → ZMod p)).map
        (fun ks => x.trans (feistel3IterPerm p r (t + 1) ks).toEmbedding) =
      ((PMF.uniformOfFintype (Fin t → Fin 3 → Fin r → ZMod p)).map
        (fun ks => x.trans (feistel3IterPerm p r t ks).toEmbedding)).bind
          (fun y => (PMF.uniformOfFintype (Fin 3 → Fin r → ZMod p)).map
            fun k0 => y.trans (LubyRackoff.feistel3Cipher
              (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) k0).toEmbedding) := by
  let K3 := Fin 3 → Fin r → ZMod p
  let e := (Equiv.prodComm (Fin t → K3) K3).trans (Fin.consEquiv (fun _ => K3))
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  rw [Probability.PMF.uniformOfFintype_bind_map]
  relabel_uniform ← e

open Classical in
/-- **Iterated Luby–Rackoff `k`-tuple distance bound:** composing `t ≥ 1` independent 3-round
Feistel permutations (`3 * k ≤ r`) reduces the statistical distance of any `k`-tuple from uniform
to `(1 / 2) * (2 * δ) ^ t`, where `δ = 2 * k.choose 2 / p + k.choose 2 / p ^ 2`. -/
theorem feistel3IterPerm_tuple_dist_le (p r t k : ℕ) [Fact p.Prime] (ht : 1 ≤ t) (h3k : 3 * k ≤ r)
    (x : Fin k ↪ ZMod p × ZMod p) :
    let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x⟩
    let δ : ℝ := 2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2
    dist ((PMF.uniformOfFintype (Fin t → Fin 3 → Fin r → ZMod p)).map fun ks =>
        x.trans (feistel3IterPerm p r t ks).toEmbedding)
      (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤
      (1 / 2 : ℝ) * (2 * δ) ^ t := by
  let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x⟩
  intro _ δ
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      let e1 : (Fin 3 → Fin r → ZMod p) ≃ (Fin 1 → Fin 3 → Fin r → ZMod p) :=
        (Equiv.funUnique (Fin 1) (Fin 3 → Fin r → ZMod p)).symm
      have he : (PMF.uniformOfFintype (Fin 1 → Fin 3 → Fin r → ZMod p)).map
          (fun ks => x.trans (feistel3IterPerm p r 1 ks).toEmbedding) =
          (PMF.uniformOfFintype (Fin 3 → Fin r → ZMod p)).map (fun ks =>
            x.trans (LubyRackoff.feistel3Cipher
              (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) ks).toEmbedding) := by
        relabel_uniform ← e1
      rw [he]
      exact (feistel3_polyHash_tuple_dist_le p r k h3k x).trans_eq (by ring)
    · have ih_t := ih (Nat.one_le_iff_ne_zero.mpr ht0)
      rw [feistel3IterPerm_map_succ x]
      let K : (Fin k ↪ ZMod p × ZMod p) → PMF (Fin k ↪ ZMod p × ZMod p) := fun y =>
        (PMF.uniformOfFintype (Fin 3 → Fin r → ZMod p)).map fun k0 =>
          y.trans (LubyRackoff.feistel3Cipher
            (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) k0).toEmbedding
      have hstep := dist_bind_stationary_le_two_mul
        ((PMF.uniformOfFintype (Fin t → Fin 3 → Fin r → ZMod p)).map fun ks =>
          x.trans (feistel3IterPerm p r t ks).toEmbedding)
        (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) K
        (uniformOfFintype_embedding_bind_permMap _ _ x)
        (fun y => feistel3_polyHash_tuple_dist_le p r k h3k y)
      calc
        dist _ (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p))
          ≤ 2 * dist _ (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) * δ := hstep
        _ ≤ 2 * ((1 / 2 : ℝ) * (2 * δ) ^ t) * δ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih_t (by norm_num))
              (by positivity)
        _ = (1 / 2 : ℝ) * (2 * δ) ^ (t + 1) := by
          rw [pow_succ]
          ring

end Cslib.Crypto.LubyRackoff
