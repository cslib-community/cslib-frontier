/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
public import Mathlib.Probability.ProductMeasure
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Random oracle separation `P^R ⊂ NP^R` almost surely

[Bennett and Gill, Theorem 1][BennettGill1981] prove that relative to a uniformly random oracle
`R ⊆ {0, 1}*` (sampled by flipping an independent fair coin for each binary word), `P^R ⊂ NP^R`
holds with probability `1`. **Scope note:** this module formalizes the almost-sure separation
`P^R ⊂ NP^R` (`Cslib.Complexity.ae_PWithOracle_ssubset_NPWithOracle`); it does not formalize the
second separation `NP^R ≠ co-NP^R` almost surely from [BennettGill1981].

We work over the canonical infinite product space `OracleSpace := List Bool → Bool` equipped with
the Kolmogorov product measure `randomOracleMeasure := Measure.infinitePi (fun _ =>
(PMF.uniformOfFintype Bool).toMeasure)` and the oracle map `oracleOf ω := {w | ω w = true}`.

1. **Length-tripling range language (`Cslib.Complexity.bennettGillLanguage`):**
   a word `z` belongs to `bennettGillLanguage A` when `|z| = 3 * n` for some `n` and there exists a
   seed `y` of length `n` whose `3 * n` bit-queries `true :: delimit y ++ encNat i` (`i < 3 * n`)
   in `A` spell out `z`. By `delimit_append_inj` and `encNat.injective`, distinct pairs `(y, i)`
   submit pairwise distinct oracle queries (`Cslib.Complexity.bennettGillQuery_injective`), and
   checking `y := w.take (|z| / 3)` via `3 * n` adaptive `queryBit` calls places
   `bennettGillLanguage A` in `NPWithOracle A encBits` for every oracle `A`
   (`Cslib.Complexity.bennettGillLanguage_mem_NPWithOracle`).
2. **Per-length cylinder agreement bound (`1 / 2 ^ (2 * n) + clock(3 * n) / 2 ^ n`):**
   for a fixed deterministic polynomial-time oracle machine candidate running in `clock(3 * n)`
   steps on inputs `z ∈ {0, 1}^{3n}`, both the `bennettGillQuery` words (`|q| ≤ 5 * n + 2`) and all
   queries made by the candidate (`|q| ≤ clock(3 * n)`) lie inside the finite set
   `I = BitString.shortWords M`. Pushing `randomOracleMeasure` forward to `I → Bool` via
   `Measure.infinitePi_map_restrict` reduces the event that the candidate agrees with
   `bennettGillLanguage` on all `z ∈ {0, 1}^{3n}` to uniform finite counting on `I → Bool`. Applying
   block-resampling involutions `setBlock y z` across `(y, z) ∈ {0, 1}ⁿ × {0, 1}^{3n}` together with
   Cauchy–Schwarz bounds the agreement fraction by `1 / 2 ^ (2 * n) + clock(3 * n) / 2 ^ n`, which
   tends to `0` along `n = 2 * k`.
3. **Almost-sure separation (`Cslib.Complexity.ae_PWithOracle_ssubset_NPWithOracle`):**
   monotonicity gives measure `0` for each candidate's global correctness event, and countable
   additivity over all finite-control oracle machines yields almost surely
   `PWithOracle (oracleOf ω) encBits ⊂ NPWithOracle (oracleOf ω) encBits`.

## Main definitions

* `Cslib.Complexity.OracleSpace`: the infinite product space `List Bool → Bool` of Boolean truth
  tables on binary words.
* `Cslib.Complexity.randomOracleMeasure`: the fair-coin product probability measure on
  `OracleSpace`.
* `Cslib.Complexity.oracleOf`: the oracle language `{w | ω w = true}` induced by `ω : OracleSpace`.
* `Cslib.Complexity.bennettGillQuery`, `Cslib.Complexity.bennettGillLanguage`: Bennett and Gill's
  length-tripling pseudorandom range language relative to an oracle.

## Main results

* `Cslib.Complexity.bennettGillQuery_injective`: distinct `(y, i)` pairs produce distinct oracle
  queries.
* `Cslib.Complexity.bennettGillLanguage_mem_NPWithOracle`: `bennettGillLanguage A ∈ NP^A` for every
  oracle `A`.
* `Cslib.Complexity.ae_bennettGillLanguage_notMem_PWithOracle`: almost surely,
  `bennettGillLanguage (oracleOf ω) ∉ P^(oracleOf ω)`.
* `Cslib.Complexity.ae_PWithOracle_ssubset_NPWithOracle`: almost surely under
  `randomOracleMeasure`, `P^(oracleOf ω) ⊂ NP^(oracleOf ω)`
  ([Bennett and Gill, Theorem 1][BennettGill1981]).

## References

* [C. H. Bennett, J. Gill, *Relative to a Random Oracle A, P^A ≠ NP^A ≠ co-NP^A with Probability
  1*][BennettGill1981]
-/

public section

namespace Cslib.Complexity

open scoped ENNReal MeasureTheory
open Finset _root_.Turing _root_.Turing.MultiTapeTM Probability

/-! ### The random oracle probability space -/

/-- Truth-table sample space of all oracle languages on binary words. -/
abbrev OracleSpace : Type := List Bool → Bool

/-- Fair-coin infinite product probability measure on `OracleSpace`. -/
@[expose]
noncomputable def randomOracleMeasure : MeasureTheory.Measure OracleSpace :=
  MeasureTheory.Measure.infinitePi (fun _ : List Bool => (PMF.uniformOfFintype Bool).toMeasure)

instance instIsProbabilityMeasureRandomOracleMeasure :
    MeasureTheory.IsProbabilityMeasure randomOracleMeasure := by
  unfold randomOracleMeasure
  infer_instance

/-- The oracle language `{w | ω w = true}` associated to a sample `ω : OracleSpace`. -/
@[expose]
def oracleOf (ω : OracleSpace) : Set (List Bool) :=
  {w | ω w = true}

@[simp]
theorem mem_oracleOf {ω : OracleSpace} {w : List Bool} :
    w ∈ oracleOf ω ↔ ω w = true :=
  Iff.rfl

instance instDecidableMemOracleOf (ω : OracleSpace) (w : List Bool) :
    Decidable (w ∈ oracleOf ω) :=
  inferInstanceAs (Decidable (ω w = true))

theorem decide_mem_oracleOf (ω : OracleSpace) (w : List Bool) :
    decide (w ∈ oracleOf ω) = ω w := by
  simp only [mem_oracleOf, Bool.decide_coe]

/-! ### Bennett and Gill's length-tripling range language -/

/-- Query word asking for bit `i` of the image of seed `y` in `bennettGillLanguage`. -/
@[expose]
def bennettGillQuery (y : List Bool) (i : ℕ) : List Bool :=
  true :: delimit y ++ encNat i

/-- Distinct `(y, i)` pairs map to distinct oracle query words. -/
theorem bennettGillQuery_injective :
    Function.Injective (fun p : List Bool × ℕ => bennettGillQuery p.1 p.2) := by
  rintro ⟨y₁, i₁⟩ ⟨y₂, i₂⟩ h
  simp only [bennettGillQuery, List.cons_append, List.cons.injEq, true_and] at h
  obtain ⟨hy, hi⟩ := delimit_append_inj h
  exact Prod.ext hy (encNat.injective hi)

private theorem length_bennettGillQuery_le {y : List Bool} {n i : ℕ} (hy : y.length = n)
    (hi : i < 3 * n) : (bennettGillQuery y i).length ≤ 5 * n + 2 := by
  have hisz : (encNat i).length ≤ 3 * n := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hi.le
  simp only [bennettGillQuery, List.length_cons, List.length_append, length_delimit, hy]
  omega

open Classical in
/-- **Bennett–Gill length-tripling range language** [BennettGill1981]: `z ∈ bennettGillLanguage A`
when `|z| = 3 * n` for some `n` and some seed `y` of length `n` satisfies
`z[i] = decide (true :: delimit y ++ encNat i ∈ A)` for all `i < |z|`. -/
@[expose]
noncomputable def bennettGillLanguage (A : Set (List Bool)) : Set (List Bool) :=
  {z | ∃ n, z.length = 3 * n ∧ ∃ y : List Bool, y.length = n ∧
    ∀ (i : ℕ) (hi : i < z.length), z[i] = decide (true :: delimit y ++ encNat i ∈ A)}

private def bennettGillVerifierStep (zw : List Bool × List Bool) (st : ℕ × List Bool) :
    WordQueryComp Unit (ℕ × List Bool) :=
  (fun b => (st.1 + 1, st.2 ++ [b])) <$>
    queryBit (true :: delimit (zw.2.take (zw.1.length / 3)) ++ encNat st.1)

private def bennettGillVerifierProg (zw : List Bool × List Bool) : WordQueryComp Unit Bool :=
  (fun st => decide (zw.1.length = 3 * (zw.1.length / 3)) && decide (zw.1 = st.2)) <$>
    OracleComp.iterate zw.1.length (bennettGillVerifierStep zw) (0, [])

private theorem isOraclePPTOn_bennettGillVerifierProg :
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun zw => OracleComp.interpret ProbOracleComp.query (bennettGillVerifierProg zw)) := by
  let inEnc := encProd encBits encBits
  let stEnc := encProd encUnary encBits
  have hlenZ : ComputableInPolyTime (fun zw : List Bool × List Bool => zw.1.length)
      inEnc encUnary := by
    have h := (ComputableInPolyTime.encoding_length encBits).comp (.fst encBits encBits)
    exact h
  have hseed : ComputableInPolyTime (fun zw : List Bool × List Bool => zw.2.take (zw.1.length / 3))
      inEnc encBits := by
    have hnOf : ComputableInPolyTime (fun zw : List Bool × List Bool => zw.1.length / 3)
        inEnc encUnary := by
      polytime
    exact ComputableInPolyTime.bitsTakeWithInput (by polytime) hnOf
  have hreq : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (ℕ × List Bool) =>
        true :: delimit (p.1.2.take (p.1.1.length / 3)) ++ encNat p.2.1)
      (encProd inEnc stEnc) encBits := by
    have hfr : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × (ℕ × List Bool) =>
          delimit (p.1.2.take (p.1.1.length / 3))) (encProd inEnc stEnc) encBits := by
      polytime
    have hi_bin : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × (ℕ × List Bool) => encNat p.2.1)
        (encProd inEnc stEnc) encBits := by
      have hbin : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × (ℕ × List Bool) => p.2.1)
          (encProd inEnc stEnc) encNat := by
        polytime
      exact (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) (f := encNat)
        fun _ => rfl).comp hbin
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (.const [true]) hfr) hi_bin
  have hstep : IsOraclePPTOn (encProd inEnc stEnc) stEnc
      (fun p => OracleComp.interpret ProbOracleComp.query
        (bennettGillVerifierStep p.1 p.2)) := by
    simp only [bennettGillVerifierStep, OracleComp.interpret_map]
    have hpost : ComputableInPolyTime
        (fun q : ((List Bool × List Bool) × (ℕ × List Bool)) × Bool =>
          (q.1.2.1 + 1, q.1.2.2 ++ [q.2]))
        (encProd (encProd inEnc stEnc) encBool) stEnc := by
      have hbit : ComputableInPolyTime
          (fun q : ((List Bool × List Bool) × (ℕ × List Bool)) × Bool => [q.2])
          (encProd (encProd inEnc stEnc) encBool) encBits :=
        (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits) (f := encBool)
          fun _ => rfl).comp (by polytime)
      polytime
    exact (isOraclePPTOn_queryBit hreq).map_with hpost
  have hloop : IsOraclePPTOn inEnc stEnc
      (fun zw => OracleComp.interpret ProbOracleComp.query
        (OracleComp.iterate zw.1.length (bennettGillVerifierStep zw) (0, []))) := by
    have hconv : ∀ zw, OracleComp.interpret ProbOracleComp.query
        (OracleComp.iterate zw.1.length (bennettGillVerifierStep zw) (0, [])) =
        OracleComp.iterate zw.1.length
          (fun st => OracleComp.interpret ProbOracleComp.query (bennettGillVerifierStep zw st))
          (0, []) := fun zw => by
      induction zw.1.length with
      | zero => rfl
      | succ k ih =>
        rw [OracleComp.iterate_succ, OracleComp.interpret_bind, ih, OracleComp.iterate_succ]
    simp only [hconv]
    refine IsOraclePPTOn.iterateWith_of_bounded_growth hlenZ (.const (0, [])) hstep
      (growth := fun _ => 3) (.const 3) fun zw st next hnext => ?_
    simp only [bennettGillVerifierStep, OracleComp.interpret_map] at hnext
    obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    simp only [stEnc, length_encProd, encUnary_apply, List.length_replicate, encBits,
      Function.Embedding.refl_apply, List.length_append, List.length_singleton]
    omega
  have hpostTest : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (ℕ × List Bool) =>
        decide (p.1.1.length = 3 * (p.1.1.length / 3)) && decide (p.1.1 = p.2.2))
      (encProd inEnc stEnc) encBool := by
    polytime
  simp only [bennettGillVerifierProg, OracleComp.interpret_map]
  exact hloop.map_with hpostTest

open Classical in
/-- **`bennettGillLanguage A ∈ NP^A` for every oracle `A`**: a certificate of length `|z|` supplies
a seed `y` in its first `|z| / 3` bits, verified by `|z|` adaptive bit-queries. -/
theorem bennettGillLanguage_mem_NPWithOracle (A : Set (List Bool)) :
    bennettGillLanguage A ∈ NPWithOracle A encBits := by
  let inEnc := encProd encBits encBits
  let seedOf (zw : List Bool × List Bool) : List Bool := zw.2.take (zw.1.length / 3)
  let V (zw : List Bool × List Bool) : Bool :=
    OracleComp.interpret (m := Id) (languageOracle A) (bennettGillVerifierProg zw)
  have hV_comp : ComputableInPolyTimeWithOracle A V inEnc encBool :=
    ⟨bennettGillVerifierProg, isOraclePPTOn_bennettGillVerifierProg, fun _ => rfl⟩
  have hiter_eval (zw : List Bool × List Bool) (k : ℕ) :
      OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate k (bennettGillVerifierStep zw) (0, [])) =
      (k, (List.range k).map fun i => decide (true :: delimit (seedOf zw) ++ encNat i ∈ A)) := by
    rw [OracleComp.interpret_id_iterate]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [bennettGillVerifierStep, OracleComp.interpret_map, interpret_queryBit, seedOf,
        List.range_succ, List.map_append, List.map_singleton]
      rfl
  have hV_eq (zw : List Bool × List Bool) :
      V zw = (decide (zw.1.length = 3 * (zw.1.length / 3)) &&
        decide (zw.1 = (List.range zw.1.length).map fun i =>
          decide (true :: delimit (seedOf zw) ++ encNat i ∈ A))) := by
    simp only [V, bennettGillVerifierProg, OracleComp.interpret_map, hiter_eval]
    rfl
  refine ⟨Polynomial.X, V, hV_comp, IsVerifier.of_padding (fun z w hwl hVz => ?_)
    fun z hz => ?_⟩
  · -- Soundness
    simp only [Polynomial.eval_X, encBits, Function.Embedding.refl_apply] at hwl
    rw [hV_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hVz
    obtain ⟨hdiv, hz_eq⟩ := hVz
    let n := z.length / 3
    have hy_len : (seedOf (z, w)).length = n := by
      simp only [seedOf, List.length_take]
      omega
    refine ⟨n, hdiv, seedOf (z, w), hy_len, fun i hi => ?_⟩
    have hget := congrArg (fun l : List Bool => l[i]?) hz_eq
    simp only [List.getElem?_eq_getElem hi, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.some.injEq] at hget
    exact hget
  · -- Completeness
    obtain ⟨n, hzn, y, hyn, hbits⟩ := hz
    simp only [Polynomial.eval_X, encBits, Function.Embedding.refl_apply]
    refine ⟨y, by omega, fun k => ?_⟩
    have hn_div : z.length / 3 = n := by omega
    have hseed_eq : seedOf (z, y ++ List.replicate k false) = y := by
      simp only [seedOf, hn_div]
      exact List.take_left' hyn
    rw [hV_eq, hseed_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    dsimp only
    refine ⟨by omega, List.ext_getElem (by simp only [List.length_map, List.length_range])
      fun i hi1 _ => ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    exact hbits i hi1

/-! ### Finite-cylinder uniform counting and Cauchy–Schwarz block resampling -/

namespace BennettGillBound

/-- Every query submitted along `fuel` steps of a deterministic machine run from initial storage has
length at most `fuel`. -/
private theorem length_query_of_mem_queriesWith_run {k st : ℕ}
    (machine : MultiTapePTM k Bool (Fin st) Unit) (answer : Unit × List Bool → List Bool)
    (fuel : ℕ) (inp : List Bool) :
    ∀ q ∈ OracleComp.queriesWith answer
      (machine.run (pure false) (fun op word => OracleComp.query (op, word)) fuel inp),
      q.2.length ≤ fuel := by
  suffices ∀ (f b : ℕ) (cfg : MultiTapeMachine.Config k Bool (Fin st) Unit inp),
      (cfg.channels ()).queryBuffer.length ≤ b →
      ∀ q ∈ OracleComp.queriesWith answer
        (machine.runConfigFrom (pure false) (fun op word => OracleComp.query (op, word)) f cfg),
        q.2.length ≤ b + f by
    intro q hq
    simp only [MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map] at hq
    simpa only [Nat.zero_add] using this fuel 0 (machine.initialConfig inp) le_rfl q hq
  intro f
  induction f with
  | zero =>
    intro _ _ _ _ hq
    simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom,
      OracleComp.queriesWith_pure, List.not_mem_nil] at hq
  | succ f ih =>
    intro b cfg hbuf q hq
    dsimp only [MultiTapePTM.runConfigFrom] at hq
    rw [MultiTapeMachine.runConfigFrom] at hq
    cases hs : cfg.tapes.state with
    | none =>
      simp only [hs, OracleComp.queriesWith_pure, List.not_mem_nil] at hq
    | some s =>
      simp only [hs, bind_map_left, pure_bind] at hq
      cases htr : machine.tr s cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with
      | step action symbol move =>
        rw [htr] at hq
        have hbuf' : ((cfg.step action symbol move).channels ()).queryBuffer.length ≤ b + 1 := by
          simp only [MultiTapeMachine.Config.step, List.length_append]
          have hl := (symbol ()).length_toList_le
          omega
        have hlen := ih (b + 1) _ hbuf' q hq
        omega
      | query op next =>
        cases op
        rw [htr, OracleComp.queriesWith_query_bind, List.mem_cons] at hq
        rcases hq with rfl | hrest
        · exact hbuf.trans (Nat.le_add_right _ _)
        · have hbuf' : ((cfg.receive () next (answer ((), (cfg.channels ()).queryBuffer))).channels
              ()).queryBuffer.length ≤ 0 := by
            simp only [MultiTapeMachine.Config.receive, Function.update_self, List.length_nil,
              le_refl]
          have hlen := ih 0 _ hbuf' q hrest
          omega

/-- Uniform cylinder measure formula: for any finite word set `I` and `S : Finset (I → Bool)`,
`randomOracleMeasure (I.restrict ⁻¹' S) = S.card * (2 ^ I.card)⁻¹`. -/
private theorem randomOracleMeasure_preimage_restrict (I : Finset (List Bool))
    (S : Finset (I → Bool)) :
    randomOracleMeasure (I.restrict ⁻¹' (↑S : Set (I → Bool))) =
      (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ := by
  let μBool := (PMF.uniformOfFintype Bool).toMeasure
  let μI := MeasureTheory.Measure.pi (fun _ : I => μBool)
  have hsingle_meas (f : I → Bool) : MeasurableSet ({f} : Set (I → Bool)) := by
    have heq : ({f} : Set (I → Bool)) = Set.univ.pi (fun i => {f i}) := by
      ext g
      simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const, funext_iff]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ => trivial
  have hS_eq : (↑S : Set (I → Bool)) = ⋃ f ∈ S, ({f} : Set (I → Bool)) := by
    ext g
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_right']
  have hS_meas : MeasurableSet (↑S : Set (I → Bool)) := by
    rw [hS_eq]
    exact MeasurableSet.biUnion S.countable_toSet fun f _ => hsingle_meas f
  have hmap : randomOracleMeasure (I.restrict ⁻¹' (↑S : Set (I → Bool))) =
      μI (↑S : Set (I → Bool)) := by
    rw [← MeasureTheory.Measure.map_apply (Finset.measurable_restrict I) hS_meas]
    unfold randomOracleMeasure
    rw [MeasureTheory.Measure.infinitePi_map_restrict]
  rw [hmap, hS_eq, MeasureTheory.measure_biUnion_finset
    (fun f _ g _ hfg => Set.disjoint_singleton.mpr hfg) (fun f _ => hsingle_meas f)]
  have hμBool (b : Bool) : μBool {b} = (2 : ℝ≥0∞)⁻¹ := by
    change (PMF.uniformOfFintype Bool).toMeasure {b} = (2 : ℝ≥0∞)⁻¹
    rw [PMF.toMeasure_apply_singleton _ b trivial, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_two]
  have hμI_single (f : I → Bool) : μI {f} = ((2 : ℝ≥0∞) ^ I.card)⁻¹ := by
    rw [MeasureTheory.Measure.pi_singleton]
    simp only [hμBool, prod_const, card_univ, Fintype.card_coe, ENNReal.inv_pow]
  simp only [hμI_single, sum_const, nsmul_eq_mul]

/-- A candidate `P` oracle decider on all binary words: finite-control oracle machine and clock
constants `c, d`. -/
private abbrev FullCandidate : Type :=
  Σ k st : ℕ, MultiTapePTM k Bool (Fin st) Unit × ℕ × ℕ

private def FullCandidate.clock (cand : FullCandidate) (m : ℕ) : ℕ :=
  cand.2.2.2.1 * (m + 1) ^ cand.2.2.2.2

private def FullCandidate.acceptProg (cand : FullCandidate) (z : List Bool) :
    WordQueryComp Unit Bool :=
  (fun out => decide (out = [true])) <$>
    cand.2.2.1.run (pure false) (fun op word => OracleComp.query (op, word))
      (cand.clock z.length) z

private theorem FullCandidate.length_queriesWith_le (cand : FullCandidate) (z : List Bool)
    (A : Set (List Bool)) :
    (OracleComp.queriesWith (languageOracle A) (cand.acceptProg z)).length ≤
      cand.clock z.length := by
  simp only [acceptProg, MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map]
  exact MultiTapeMachine.length_queriesWith_runConfigFrom_le cand.2.2.1
    (fun choices => choices false) _ _ _

private theorem FullCandidate.length_query_le (cand : FullCandidate) (z : List Bool)
    (A : Set (List Bool)) :
    ∀ q ∈ OracleComp.queriesWith (languageOracle A) (cand.acceptProg z),
      q.2.length ≤ cand.clock z.length := by
  intro q hq
  simp only [acceptProg, OracleComp.queriesWith_map] at hq
  exact length_query_of_mem_queriesWith_run cand.2.2.1 _ _ _ q hq

/-- Finite partial oracle induced by `f : I → Bool` on a finite set of words `I`. -/
private def oracleFin {I : Finset (List Bool)} (f : I → Bool) : Set (List Bool) :=
  {w | ∃ hw : w ∈ I, f ⟨w, hw⟩ = true}

open Classical in
/-- Partial oracles `f : I → Bool` on which `cand` decides `bennettGillLanguage` on all
`3 * n`-bit inputs. -/
private noncomputable def badFin (cand : FullCandidate) (n : ℕ) :
    Finset ((BitString.shortWords (max (5 * n + 2) (cand.clock (3 * n)))) → Bool) :=
  univ.filter fun f =>
    ∀ u : BitString (3 * n),
      OracleComp.interpret (m := Id) (languageOracle (oracleFin f))
        (cand.acceptProg (List.ofFn u)) =
      decide (List.ofFn u ∈ bennettGillLanguage (oracleFin f))

/-- Query word of `(y, j)` as an element of `BitString.shortWords M` when `5 * n + 2 ≤ M`. -/
private def bgQSub {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n) (j : Fin (3 * n)) :
    BitString.shortWords M :=
  ⟨bennettGillQuery (List.ofFn y) j.val,
    BitString.mem_shortWords.mpr ((length_bennettGillQuery_le List.length_ofFn j.isLt).trans hM)⟩

private theorem bgQSub_injective {n M : ℕ} (hM : 5 * n + 2 ≤ M) :
    Function.Injective (fun p : BitString n × Fin (3 * n) => bgQSub hM p.1 p.2) := by
  rintro ⟨y₁, j₁⟩ ⟨y₂, j₂⟩ h
  have hinj := @bennettGillQuery_injective (List.ofFn y₁, j₁.val) (List.ofFn y₂, j₂.val)
    (congrArg Subtype.val h)
  obtain ⟨hy, hj⟩ := Prod.mk.inj hinj
  exact Prod.ext (List.ofFn_injective hy) (Fin.ext hj)

private theorem bgQSub_injective_snd {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n) :
    Function.Injective (bgQSub hM y) := fun _ _ h =>
  (Prod.mk.inj (bgQSub_injective hM h)).2

/-- Read the `3 * n`-bit output block of seed `y` from a partial oracle `f`. -/
private def bgValOf {n M : ℕ} (hM : 5 * n + 2 ≤ M) (f : BitString.shortWords M → Bool)
    (y : BitString n) : BitString (3 * n) :=
  fun j => f (bgQSub hM y j)

/-- Overwrite the `3 * n` query positions of seed `y` with `z` using `Function.extend`. -/
private noncomputable def bgSetBlock {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (z : BitString (3 * n)) (f : BitString.shortWords M → Bool) :
    BitString.shortWords M → Bool :=
  Function.extend (bgQSub hM y) z f

private theorem bgValOf_setBlock {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (z : BitString (3 * n)) (f : BitString.shortWords M → Bool) :
    bgValOf hM (bgSetBlock hM y z f) y = z :=
  funext fun j => (bgQSub_injective_snd hM y).extend_apply z f j

private theorem bgSetBlock_idem {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (z₁ z₂ : BitString (3 * n)) (f : BitString.shortWords M → Bool) :
    bgSetBlock hM y z₁ (bgSetBlock hM y z₂ f) = bgSetBlock hM y z₁ f := by
  funext w
  by_cases hw : ∃ j, bgQSub hM y j = w
  · obtain ⟨j, rfl⟩ := hw
    simp only [bgSetBlock, (bgQSub_injective_snd hM y).extend_apply]
  · simp only [bgSetBlock, Function.extend_apply' _ _ _ hw]

private theorem bgSetBlock_valOf {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (f : BitString.shortWords M → Bool) :
    bgSetBlock hM y (bgValOf hM f y) f = f := by
  funext w
  by_cases hw : ∃ j, bgQSub hM y j = w
  · obtain ⟨j, rfl⟩ := hw
    simp only [bgSetBlock, (bgQSub_injective_snd hM y).extend_apply, bgValOf]
  · simp only [bgSetBlock, Function.extend_apply' _ _ _ hw]

/-- Involutive block-resampling equivalence `(g, z) ↔ (bgSetBlock y z g, bgValOf g y)`. -/
private noncomputable def bgSwapBlock {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n) :
    ((BitString.shortWords M → Bool) × BitString (3 * n)) ≃
      ((BitString.shortWords M → Bool) × BitString (3 * n)) :=
  Function.Involutive.toPerm (fun gz => (bgSetBlock hM y gz.2 gz.1, bgValOf hM gz.1 y))
    fun gz => Prod.ext (by dsimp only; rw [bgSetBlock_idem, bgSetBlock_valOf])
      (bgValOf_setBlock hM y gz.2 gz.1)

private theorem bgSwapBlock_apply {n M : ℕ} (hM : 5 * n + 2 ≤ M) (y : BitString n)
    (gz : (BitString.shortWords M → Bool) × BitString (3 * n)) :
    bgSwapBlock hM y gz = (bgSetBlock hM y gz.2 gz.1, bgValOf hM gz.1 y) := rfl

private theorem mem_bennettGillLanguage_oracleFin_iff {n M : ℕ} (hM : 5 * n + 2 ≤ M)
    (f : BitString.shortWords M → Bool) (u : BitString (3 * n)) :
    List.ofFn u ∈ bennettGillLanguage (oracleFin f) ↔ ∃ y : BitString n, bgValOf hM f y = u := by
  simp only [bennettGillLanguage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n', hn', yL, hyL, hbits⟩
    have hnn : n' = n := by rw [List.length_ofFn] at hn'; omega
    rw [hnn] at hyL
    let y := BitString.ofList n yL
    have hyw : List.ofFn y = yL := BitString.ofFn_ofList hyL
    refine ⟨y, funext fun j => ?_⟩
    have hb := hbits j.val (by simp only [List.length_ofFn]; exact j.isLt)
    rw [List.getElem_ofFn, ← hyw] at hb
    refine (Bool.eq_iff_iff.mpr ?_).trans hb.symm
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    exact ⟨fun hf => ⟨(bgQSub hM y j).property, hf⟩, fun ⟨_, hf⟩ => hf⟩
  · rintro ⟨y, rfl⟩
    refine ⟨n, List.length_ofFn, List.ofFn y, List.length_ofFn, fun i hi => ?_⟩
    let j : Fin (3 * n) := ⟨i, by simpa only [List.length_ofFn] using hi⟩
    rw [List.getElem_ofFn]
    refine Bool.eq_iff_iff.mpr ?_
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    exact ⟨fun hf => ⟨(bgQSub hM y j).property, hf⟩, fun ⟨_, hf⟩ => hf⟩

open Classical in
/-- For any fixed `f₁ ∈ badFin cand n`, the total number of `(y, z)` pairs keeping `f₁` inside
`badFin cand n` after overwriting block `y` with `z` is at most
`2 ^ (2 * n) + 2 ^ (3 * n) * fuel`. -/
private theorem sum_bgCountZ_le_of_mem_badFin (cand : FullCandidate) (n : ℕ)
    {f₁ : BitString.shortWords (max (5 * n + 2) (cand.clock (3 * n))) → Bool}
    (hf₁ : f₁ ∈ badFin cand n) :
    let hM : 5 * n + 2 ≤ max (5 * n + 2) (cand.clock (3 * n)) := le_max_left _ _
    (∑ y : BitString n,
      (univ.filter fun z : BitString (3 * n) =>
        bgSetBlock hM y z f₁ ∈ badFin cand n).card) ≤
      2 ^ (2 * n) + 2 ^ (3 * n) * cand.clock (3 * n) := by
  intro hM
  let fuel := cand.clock (3 * n)
  let M := max (5 * n + 2) fuel
  let I := BitString.shortWords M
  let BadFin := badFin cand n
  let P_pairs : Finset (BitString n × BitString (3 * n)) :=
    univ.filter fun yz => bgSetBlock hM yz.1 yz.2 f₁ ∈ BadFin
  have heq_card : (∑ y : BitString n,
      (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z f₁ ∈ BadFin).card) =
      P_pairs.card := by
    simp only [P_pairs, card_filter, Fintype.sum_prod_type]
  rw [heq_card]
  let RangePairs : Finset (BitString n × BitString (3 * n)) :=
    (univ : Finset (BitString n)) ×ˢ (univ.image (bgValOf hM f₁))
  let qWords (z : BitString (3 * n)) : List (List Bool) :=
    (OracleComp.queriesWith (languageOracle (oracleFin f₁))
      (cand.acceptProg (List.ofFn z))).map Prod.snd
  let HitPairs : Finset (BitString n × BitString (3 * n)) :=
    univ.filter fun yz => ∃ j : Fin (3 * n), (bgQSub hM yz.1 j).val ∈ qWords yz.2
  have hsub : P_pairs ⊆ RangePairs ∪ HitPairs := by
    intro ⟨y, z⟩ hyz
    have hfz : bgSetBlock hM y z f₁ ∈ BadFin := (mem_filter.mp hyz).2
    by_cases hrun1 : OracleComp.interpret (m := Id) (languageOracle (oracleFin f₁))
        (cand.acceptProg (List.ofFn z)) = true
    · apply mem_union_left
      have hf₁_spec := (mem_filter.mp hf₁).2 z
      rw [hrun1, eq_comm, decide_eq_true_eq, mem_bennettGillLanguage_oracleFin_iff hM] at hf₁_spec
      obtain ⟨y', hy'⟩ := hf₁_spec
      exact mem_product.mpr ⟨mem_univ y, mem_image.mpr ⟨y', mem_univ _, hy'⟩⟩
    · apply mem_union_right
      simp only [HitPairs, mem_filter, mem_univ, true_and]
      by_contra hno_hit
      have hagree : ∀ q ∈ OracleComp.queriesWith (languageOracle (oracleFin f₁))
          (cand.acceptProg (List.ofFn z)),
          q.2 ∈ oracleFin (bgSetBlock hM y z f₁) ↔ q.2 ∈ oracleFin f₁ := fun q hq => by
        simp only [oracleFin, Set.mem_ofPred_eq]
        refine exists_congr fun hw => ?_
        have hnot_qSub : ¬∃ j : Fin (3 * n), bgQSub hM y j = ⟨q.2, hw⟩ := by
          rintro ⟨j, hj⟩
          exact hno_hit ⟨j, (congrArg Subtype.val hj).symm ▸ List.mem_map_of_mem hq⟩
        simp only [bgSetBlock, Function.extend_apply' _ _ _ hnot_qSub]
      have hsame := (interpret_languageOracle_congr (cand.acceptProg (List.ofFn z)) hagree).1
      have hfz_spec := (mem_filter.mp hfz).2 z
      have hz_in : List.ofFn z ∈ bennettGillLanguage (oracleFin (bgSetBlock hM y z f₁)) :=
        (mem_bennettGillLanguage_oracleFin_iff hM _ _).mpr ⟨y, bgValOf_setBlock hM y z f₁⟩
      rw [decide_eq_true hz_in, hsame] at hfz_spec
      exact hrun1 hfz_spec
  have hRange_le : RangePairs.card ≤ 2 ^ (2 * n) := by
    rw [card_product]
    have himg : (univ.image (bgValOf hM f₁)).card ≤ 2 ^ n :=
      card_image_le.trans (by simp only [card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, le_refl])
    calc (univ : Finset (BitString n)).card * (univ.image (bgValOf hM f₁)).card
        ≤ 2 ^ n * 2 ^ n := by
          simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          exact Nat.mul_le_mul_left _ himg
      _ = 2 ^ (2 * n) := by rw [← Nat.pow_add]; ring_nf
  have hHit_le : HitPairs.card ≤ 2 ^ (3 * n) * fuel := by
    have hper_z (z : BitString (3 * n)) :
        (univ.filter fun y : BitString n =>
          ∃ j : Fin (3 * n), (bgQSub hM y j).val ∈ qWords z).card ≤ fuel := by
      let hitY := univ.filter fun y : BitString n =>
        ∃ j : Fin (3 * n), (bgQSub hM y j).val ∈ qWords z
      let pickW (y : BitString n) : List Bool :=
        if hy : y ∈ hitY then (bgQSub hM y (mem_filter.mp hy).2.choose).val else []
      have hsub_q : hitY.image pickW ⊆ (qWords z).toFinset := by
        intro w hw
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
        simp only [pickW, hy, ↓reduceDIte]
        exact List.mem_toFinset.mpr (mem_filter.mp hy).2.choose_spec
      have hinj_pick : Set.InjOn pickW hitY := fun y₁ hy₁ y₂ hy₂ heq => by
        have hy₁' : y₁ ∈ hitY := Finset.mem_coe.mp hy₁
        have hy₂' : y₂ ∈ hitY := Finset.mem_coe.mp hy₂
        simp only [pickW, hy₁', hy₂', ↓reduceDIte] at heq
        exact (Prod.mk.inj (bgQSub_injective hM (Subtype.ext heq))).1
      calc hitY.card = (hitY.image pickW).card := (card_image_of_injOn hinj_pick).symm
        _ ≤ (qWords z).toFinset.card := card_le_card hsub_q
        _ ≤ (qWords z).length := List.toFinset_card_le _
        _ ≤ fuel := by
            simp only [qWords, List.length_map]
            simpa only [List.length_ofFn] using
              cand.length_queriesWith_le (List.ofFn z) (oracleFin f₁)
    have hHit_sum : HitPairs.card = ∑ z : BitString (3 * n),
        (univ.filter fun y : BitString n =>
          ∃ j : Fin (3 * n), (bgQSub hM y j).val ∈ qWords z).card := by
      simp only [HitPairs, card_filter]
      exact Fintype.sum_prod_type_right _
    rw [hHit_sum]
    calc ∑ z : BitString (3 * n),
          (univ.filter fun y : BitString n =>
            ∃ j : Fin (3 * n), (bgQSub hM y j).val ∈ qWords z).card
        ≤ ∑ _z : BitString (3 * n), fuel := sum_le_sum fun z _ => hper_z z
      _ = 2 ^ (3 * n) * fuel := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
            smul_eq_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hRange_le hHit_le))

open Classical in
/-- Key combinatorial Bennett–Gill inequality on `I = BitString.shortWords M`: the number of partial
oracles `f : I → Bool` on which `cand` decides `bennettGillLanguage` across all `z ∈ {0, 1}^{3n}`
satisfies `(badFin cand n).card * 2 ^ (4 * n) ≤ 2 ^ I.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel)`. -/
private theorem card_badFin_bound (cand : FullCandidate) (n : ℕ) :
    let fuel := cand.clock (3 * n)
    let I := BitString.shortWords (max (5 * n + 2) fuel)
    (badFin cand n).card * 2 ^ (4 * n) ≤ 2 ^ I.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel) := by
  intro fuel I
  let hM : 5 * n + 2 ≤ max (5 * n + 2) fuel := le_max_left _ _
  let BadFin := badFin cand n
  by_cases hBad0 : BadFin.card = 0
  · rw [hBad0, Nat.zero_mul]
    exact Nat.zero_le _
  have hBad_pos : 0 < BadFin.card := Nat.pos_of_ne_zero hBad0
  let countZ (g : I → Bool) (y : BitString n) : ℕ :=
    (univ.filter fun z : BitString (3 * n) => bgSetBlock hM y z g ∈ BadFin).card
  have hcard_dom : (univ : Finset ((I → Bool) × BitString n)).card = 2 ^ I.card * 2 ^ n := by
    simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_bool, Fintype.card_fin]
  have hsum_countZ_y (y : BitString n) :
      (∑ g : I → Bool, countZ g y) = BadFin.card * 2 ^ (3 * n) := by
    have hsum_eq : (∑ g : I → Bool, countZ g y) =
        ∑ gz : (I → Bool) × BitString (3 * n),
          if bgSetBlock hM y gz.2 gz.1 ∈ BadFin then 1 else 0 := by
      simp only [countZ, card_filter, Fintype.sum_prod_type]
    rw [hsum_eq, Fintype.sum_equiv (bgSwapBlock hM y)
      (fun gz => if bgSetBlock hM y gz.2 gz.1 ∈ BadFin then 1 else 0)
      (fun fw => if fw.1 ∈ BadFin then 1 else 0) (fun _ => rfl), Fintype.sum_prod_type_right]
    simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    ring
  have hfirst_moment :
      (∑ gy : (I → Bool) × BitString n, countZ gy.1 gy.2) = BadFin.card * 2 ^ (4 * n) := by
    rw [Fintype.sum_prod_type_right]
    simp only [hsum_countZ_y, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    rw [show 4 * n = n + 3 * n by omega, Nat.pow_add]
    ring
  have hsum_sq_y (y : BitString n) :
      (∑ g : I → Bool, countZ g y ^ 2) = 2 ^ (3 * n) * ∑ f₁ ∈ BadFin, countZ f₁ y := by
    have hlhs : (∑ g : I → Bool, countZ g y ^ 2) =
        ∑ p : ((I → Bool) × BitString (3 * n)) × BitString (3 * n),
          if bgSetBlock hM y p.1.2 p.1.1 ∈ BadFin ∧ bgSetBlock hM y p.2 p.1.1 ∈ BadFin then
            1 else 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun g => ?_
      simp only [countZ, card_filter, sq, sum_mul, mul_sum]
      refine Fintype.sum_congr _ _ fun z₁ => Fintype.sum_congr _ _ fun z₂ => ?_
      by_cases h1 : bgSetBlock hM y z₁ g ∈ BadFin <;>
        by_cases h2 : bgSetBlock hM y z₂ g ∈ BadFin <;> simp [h1, h2]
    rw [hlhs, Fintype.sum_equiv ((bgSwapBlock hM y).prodCongr (Equiv.refl _))
      (fun p => if bgSetBlock hM y p.1.2 p.1.1 ∈ BadFin ∧
          bgSetBlock hM y p.2 p.1.1 ∈ BadFin then 1 else 0)
      (fun p => if p.1.1 ∈ BadFin ∧ bgSetBlock hM y p.2 p.1.1 ∈ BadFin then 1 else 0)
      (fun ⟨⟨g, z₁⟩, z₂⟩ => by
        simp only [Equiv.prodCongr_apply, Prod.map_apply, bgSwapBlock_apply, Equiv.refl_apply,
          bgSetBlock_idem])]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner (f₁ : I → Bool) :
        (∑ _w : BitString (3 * n), ∑ z₂ : BitString (3 * n),
          if f₁ ∈ BadFin ∧ bgSetBlock hM y z₂ f₁ ∈ BadFin then 1 else 0) =
        2 ^ (3 * n) * if f₁ ∈ BadFin then countZ f₁ y else 0 := by
      by_cases hf₁ : f₁ ∈ BadFin
      · simp only [hf₁, true_and, ↓reduceIte, ← card_filter, sum_const, card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, smul_eq_mul, countZ]
      · simp only [hf₁, false_and, ↓reduceIte, sum_const_zero, mul_zero]
    simp only [hinner, ← mul_sum, sum_ite_mem, univ_inter]
    rfl
  have hsecond_moment :
      (∑ gy : (I → Bool) × BitString n, countZ gy.1 gy.2 ^ 2) ≤
        2 ^ (3 * n) * BadFin.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel) := by
    rw [Fintype.sum_prod_type_right]
    simp only [hsum_sq_y, ← mul_sum]
    rw [sum_comm]
    have hsum_le : (∑ x ∈ BadFin, ∑ y : BitString n, countZ x y) ≤
        BadFin.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel) :=
      (sum_le_sum fun f₁ hf₁ => sum_bgCountZ_le_of_mem_badFin cand n hf₁).trans_eq
        (by rw [sum_const, smul_eq_mul])
    calc 2 ^ (3 * n) * ∑ x ∈ BadFin, ∑ y : BitString n, countZ x y
        ≤ 2 ^ (3 * n) * (BadFin.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel)) :=
          Nat.mul_le_mul_left _ hsum_le
      _ = 2 ^ (3 * n) * BadFin.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel) := by ring
  have hcs : (∑ gy : (I → Bool) × BitString n, countZ gy.1 gy.2) ^ 2 ≤
      (univ : Finset ((I → Bool) × BitString n)).card *
        ∑ gy : (I → Bool) × BitString n, countZ gy.1 gy.2 ^ 2 := by
    have h := _root_.sq_sum_le_card_mul_sum_sq
      (s := (univ : Finset ((I → Bool) × BitString n))) (f := fun gy => (countZ gy.1 gy.2 : ℤ))
    exact_mod_cast h
  rw [hfirst_moment, hcard_dom] at hcs
  have hcomb : (BadFin.card * 2 ^ (4 * n)) ^ 2 ≤
      (2 ^ I.card * 2 ^ n) * (2 ^ (3 * n) * BadFin.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel)) :=
    hcs.trans (Nat.mul_le_mul_left _ hsecond_moment)
  have hrew : (2 ^ I.card * 2 ^ n) *
      (2 ^ (3 * n) * BadFin.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel)) =
      (BadFin.card * 2 ^ (4 * n)) * (2 ^ I.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel)) := by
    have hp : 2 ^ n * 2 ^ (3 * n) = 2 ^ (4 * n) := by
      rw [← Nat.pow_add, show n + 3 * n = 4 * n by omega]
    calc (2 ^ I.card * 2 ^ n) * (2 ^ (3 * n) * BadFin.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel))
        = BadFin.card * (2 ^ n * 2 ^ (3 * n)) *
            (2 ^ I.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel)) := by ring
      _ = (BadFin.card * 2 ^ (4 * n)) * (2 ^ I.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel)) := by
            rw [hp]
  rw [sq, hrew] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos hBad_pos (Nat.two_pow_pos (4 * n)))

open Classical in
/-- Global correctness on all lengths `3 * n` (`n ≥ 1`) implies membership in the finite cylinder
event `badFin cand n`. -/
private theorem agreeAll_subset_badFin (cand : FullCandidate) {n : ℕ} (hn1 : 1 ≤ n) :
    let I := BitString.shortWords (max (5 * n + 2) (cand.clock (3 * n)))
    {ω : OracleSpace | ∀ m ≥ 1, ∀ u : BitString (3 * m),
      OracleComp.interpret (m := Id) (languageOracle (oracleOf ω))
        (cand.acceptProg (List.ofFn u)) =
      decide (List.ofFn u ∈ bennettGillLanguage (oracleOf ω))} ⊆
      I.restrict ⁻¹' (↑(badFin cand n) : Set (I → Bool)) := by
  intro I ω hω
  simp only [Set.mem_preimage, Finset.mem_coe, badFin, mem_filter, mem_univ, true_and]
  intro u
  have hω_u := hω n hn1 u
  have hrun_eq :
      OracleComp.interpret (m := Id) (languageOracle (oracleFin (I.restrict ω)))
        (cand.acceptProg (List.ofFn u)) =
      OracleComp.interpret (m := Id) (languageOracle (oracleOf ω))
        (cand.acceptProg (List.ofFn u)) := by
    refine (interpret_languageOracle_congr (cand.acceptProg (List.ofFn u)) fun q hq => ?_).1
    have hqlen : q.2.length ≤ cand.clock (3 * n) := by
      simpa only [List.length_ofFn] using cand.length_query_le (List.ofFn u) _ q hq
    have hqI : q.2 ∈ I := BitString.mem_shortWords.mpr (hqlen.trans (le_max_right _ _))
    simp only [oracleFin, oracleOf, Set.mem_ofPred_eq, hqI, exists_true_left]
    exact Iff.rfl
  have hbg_eq :
      (List.ofFn u ∈ bennettGillLanguage (oracleFin (I.restrict ω))) ↔
        (List.ofFn u ∈ bennettGillLanguage (oracleOf ω)) := by
    simp only [bennettGillLanguage, Set.mem_ofPred_eq]
    refine exists_congr fun n' => and_congr_right fun hn' => exists_congr fun y =>
      and_congr_right fun hy => forall_congr' fun i => forall_congr' fun hi => ?_
    have hi3n : i < 3 * n' := by simpa only [hn'] using hi
    have hnn : n' = n := by rw [List.length_ofFn] at hn'; omega
    rw [hnn] at hy hi3n
    have hqI : bennettGillQuery y i ∈ I :=
      BitString.mem_shortWords.mpr
        ((length_bennettGillQuery_le hy hi3n).trans (le_max_left _ _))
    have hdec_eq :
        @decide (true :: delimit y ++ encNat i ∈ oracleFin (I.restrict ω))
            (Classical.propDecidable _) =
          @decide (true :: delimit y ++ encNat i ∈ oracleOf ω)
            (Classical.propDecidable _) := by
      refine Bool.eq_iff_iff.mpr ?_
      rw [@decide_eq_true_eq _ (Classical.propDecidable _),
        @decide_eq_true_eq _ (Classical.propDecidable _)]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hqI, h⟩⟩
    exact Iff.of_eq (congrArg ((List.ofFn u)[i] = ·) hdec_eq)
  rw [hrun_eq, hω_u]
  exact decide_eq_decide.mpr hbg_eq.symm

open Classical in
/-- Each candidate `P` machine agrees with `bennettGillLanguage (oracleOf ω)` on all lengths `3 * n`
for at most a null set of random oracles `ω`. -/
private theorem measure_agreeAll_eq_zero (cand : FullCandidate) :
    randomOracleMeasure {ω : OracleSpace | ∀ n ≥ 1, ∀ u : BitString (3 * n),
      OracleComp.interpret (m := Id) (languageOracle (oracleOf ω))
        (cand.acceptProg (List.ofFn u)) =
      decide (List.ofFn u ∈ bennettGillLanguage (oracleOf ω))} = 0 := by
  set E := {ω : OracleSpace | ∀ n ≥ 1, ∀ u : BitString (3 * n),
    OracleComp.interpret (m := Id) (languageOracle (oracleOf ω))
      (cand.acceptProg (List.ofFn u)) =
    decide (List.ofFn u ∈ bennettGillLanguage (oracleOf ω))}
  have hpoly : PolynomiallyBounded (fun k => cand.clock (6 * k)) := by
    unfold FullCandidate.clock
    fun_prop
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hpoly.eventually_lt_two_pow
  have hle_two (k : ℕ) (hk : max K₀ 1 ≤ k) :
      randomOracleMeasure E * (2 : ℝ≥0∞) ^ k ≤ 2 := by
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    let n := 2 * k
    have hclk : cand.clock (3 * n) < 2 ^ k := by
      simpa only [n, show 3 * (2 * k) = 6 * k by ring] using hK₀ k ((le_max_left _ _).trans hk)
    let fuel := cand.clock (3 * n)
    let I := BitString.shortWords (max (5 * n + 2) fuel)
    have hcard_bnd := card_badFin_bound cand n
    have hcard_k : (badFin cand n).card * 2 ^ k ≤ 2 * 2 ^ I.card := by
      have hrhs : 2 ^ (2 * n) + 2 ^ (3 * n) * fuel ≤ 2 * 2 ^ (7 * k) := by
        have h1 : 2 ^ (2 * n) ≤ 2 ^ (7 * k) :=
          Nat.pow_le_pow_right (by omega) (by dsimp only [n]; omega)
        have h2 : 2 ^ (3 * n) * fuel ≤ 2 ^ (7 * k) := by
          calc 2 ^ (3 * n) * fuel
              ≤ 2 ^ (6 * k) * 2 ^ k := by
                rw [show 3 * n = 6 * k by dsimp only [n]; ring]
                exact Nat.mul_le_mul_left _ hclk.le
            _ = 2 ^ (7 * k) := by rw [← Nat.pow_add, show 6 * k + k = 7 * k by omega]
        omega
      have hlhs : (badFin cand n).card * 2 ^ k * 2 ^ (7 * k) ≤ 2 * 2 ^ I.card * 2 ^ (7 * k) := by
        calc (badFin cand n).card * 2 ^ k * 2 ^ (7 * k)
            = (badFin cand n).card * 2 ^ (4 * n) := by
              rw [mul_assoc, ← Nat.pow_add, show k + 7 * k = 4 * n by dsimp only [n]; omega]
          _ ≤ 2 ^ I.card * (2 ^ (2 * n) + 2 ^ (3 * n) * fuel) := hcard_bnd
          _ ≤ 2 ^ I.card * (2 * 2 ^ (7 * k)) := Nat.mul_le_mul_left _ hrhs
          _ = 2 * 2 ^ I.card * 2 ^ (7 * k) := by ring
      exact Nat.le_of_mul_le_mul_right hlhs (Nat.two_pow_pos (7 * k))
    have hmeas_le : randomOracleMeasure E ≤
        ((badFin cand n).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ :=
      (MeasureTheory.measure_mono (agreeAll_subset_badFin cand (by omega))).trans_eq
        (randomOracleMeasure_preimage_restrict I (badFin cand n))
    have hpow_ne_zero : (2 : ℝ≥0∞) ^ I.card ≠ 0 := by positivity
    have hpow_ne_top : (2 : ℝ≥0∞) ^ I.card ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    calc randomOracleMeasure E * (2 : ℝ≥0∞) ^ k
        ≤ ((badFin cand n).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ * (2 : ℝ≥0∞) ^ k :=
          mul_le_mul_of_nonneg_right hmeas_le zero_le
      _ = (((badFin cand n).card * 2 ^ k : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ := by
          push_cast
          ring
      _ ≤ ((2 * 2 ^ I.card : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ I.card)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_k) zero_le
      _ = 2 * ((2 : ℝ≥0∞) ^ I.card * ((2 : ℝ≥0∞) ^ I.card)⁻¹) := by
          push_cast
          ring
      _ = 2 := by rw [ENNReal.mul_inv_cancel hpow_ne_zero hpow_ne_top, mul_one]
  by_contra hne0
  have hle1 : randomOracleMeasure E ≤ 1 :=
    (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq MeasureTheory.measure_univ
  have hpos_real : 0 < (randomOracleMeasure E).toReal :=
    ENNReal.toReal_pos hne0 (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (2 / (randomOracleMeasure E).toReal)
  let k := max (max K₀ 1) k₁
  have hk_real := ENNReal.toReal_mono ENNReal.ofNat_ne_top (hle_two k (le_max_left _ _))
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hk_real
  have hk_gt : 2 / (randomOracleMeasure E).toReal < (2 : ℝ) ^ k := by
    have hk_ge : k₁ ≤ k := le_max_right _ _
    have hlt_pow : k < 2 ^ k := Nat.lt_two_pow_self
    cast_linarith
  have hmul_gt : 2 < (randomOracleMeasure E).toReal * (2 : ℝ) ^ k :=
    (div_lt_iff₀' hpos_real).mp hk_gt
  linarith

end BennettGillBound

open Classical BennettGillBound in
/-- **Bennett–Gill lower bound** [BennettGill1981]: almost surely under `randomOracleMeasure`,
`bennettGillLanguage (oracleOf ω)` does not belong to `P` relative to `oracleOf ω`. -/
theorem ae_bennettGillLanguage_notMem_PWithOracle :
    ∀ᵐ ω ∂randomOracleMeasure,
      bennettGillLanguage (oracleOf ω) ∉ PWithOracle (oracleOf ω) encBits := by
  let AgreeAll (cand : FullCandidate) : Set OracleSpace :=
    {ω : OracleSpace | ∀ n ≥ 1, ∀ u : BitString (3 * n),
      OracleComp.interpret (m := Id) (languageOracle (oracleOf ω))
        (cand.acceptProg (List.ofFn u)) =
      decide (List.ofFn u ∈ bennettGillLanguage (oracleOf ω))}
  have hunion_null : randomOracleMeasure (⋃ cand : FullCandidate, AgreeAll cand) = 0 :=
    MeasureTheory.measure_iUnion_null measure_agreeAll_eq_zero
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun ω hω => ?_) hunion_null
  simp only [Set.mem_ofPred_eq, not_not] at hω
  obtain ⟨f, ⟨program, hcert, hprogram⟩, hf⟩ := hω
  obtain ⟨k, st, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  refine Set.mem_iUnion.mpr ⟨⟨k, st, machine, c, d⟩, fun n _ u => ?_⟩
  have hout := hrun (List.ofFn u) (languageOracle (oracleOf ω))
  simp only [encBits, Function.Embedding.refl_apply, hprogram (List.ofFn u)] at hout
  simp only [FullCandidate.acceptProg, FullCandidate.clock, OracleComp.interpret_map, hout]
  change decide (encBool (f (List.ofFn u)) = [true]) =
    decide (List.ofFn u ∈ bennettGillLanguage (oracleOf ω))
  have hiff := hf (List.ofFn u)
  cases hfu : f (List.ofFn u)
  · change false = decide (List.ofFn u ∈ bennettGillLanguage (oracleOf ω))
    rw [eq_comm, decide_eq_false_iff_not]
    exact fun hmem => Bool.noConfusion ((hiff.mp hmem).symm.trans hfu)
  · change true = decide (List.ofFn u ∈ bennettGillLanguage (oracleOf ω))
    rw [eq_comm, decide_eq_true_eq]
    exact hiff.mpr hfu

/-- **Bennett–Gill, Theorem 1** [BennettGill1981]: relative to a uniformly random oracle `ω`,
`P^(oracleOf ω) ⊂ NP^(oracleOf ω)` almost surely. -/
theorem ae_PWithOracle_ssubset_NPWithOracle :
    ∀ᵐ ω ∂randomOracleMeasure,
      PWithOracle (oracleOf ω) encBits ⊂ NPWithOracle (oracleOf ω) encBits := by
  filter_upwards [ae_bennettGillLanguage_notMem_PWithOracle] with ω hnotP
  refine Set.ssubset_iff_subset_ne.mpr ⟨PWithOracle_subset_NPWithOracle (oracleOf ω) encBits, ?_⟩
  intro heq
  exact hnotP (heq ▸ bennettGillLanguage_mem_NPWithOracle (oracleOf ω))

end Cslib.Complexity
