/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Label
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security of `PRF.label` and point-and-permute garbling

Quantitative query-bounded security for the two-call label function `Cslib.Crypto.PRF.label` and
its point-and-permute garbling consumer `Cslib.Crypto.Garbling.PointPermute.scheme`:

* **Concrete label security (`PRF.indistinguishableWithin_label_queries`)**: if a keyed word
  function `family` is `ε m q`-indistinguishable from a random function for all distinguishers
  making at most `q` queries, then `PRF.label (PRF.atLevel family (n + 1))` read through
  `labelCodec n` is `ε (n + 1) (2 * q)`-indistinguishable from a random label table for all
  label distinguishers making at most `q` queries, recovering `PseudorandomFunction` security for
  any polynomially bounded `q` (`PRF.indistinguishable_label_of_withinQueries`).
* **Garbling consumer bound (`Garbling.PointPermute.prvSimAdvantage_simWord_le_of_withinQueries`)**:
  for a `prv.sim` adversary choosing valid circuits with at most `wireCap` wires and `gateCap`
  gates (`8 * wireCap ≤ 2 ^ k`), the reduction `prvSimReduction` adapts to at most `8 * gateCap`
  label queries and `2 * (8 * gateCap)` PRF queries, bounding the concrete privacy advantage by
  `dyadicSize wireCap * ε (k + 1) (16 * gateCap)`.
* **Exact boundary and concrete breaks**: `0`-query label distinguishers have `0` advantage
  (`PRF.label_zeroQueries_advantage_eq_zero`), whereas two uniform strict oracle-PPT `1`-query
  attacks (`labelZeroTweakDist`, achieving `1 - 2 ^ (-(n + 2))` against the all-zero family, and
  `labelColourBitDist`, achieving `1 / 2` whenever the `1 ‖ 0^n` colour bit is fixed to `false`)
  refute `Game.IndistinguishableWithin` over any resource class admitting them.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section QueryBound

/-- Answering each label query with `PRF.labelQuery` multiplies the external query budget by at
most `2`. -/
theorem PRF.isQueryBounded_simulate_labelQuery {n q : ℕ}
    (A : ProbOracleComp (fun _ : BitString n => BitString (n + 1) × Bool) Bool)
    (hA : A.IsQueryBounded q) :
    (ProbOracleComp.simulate PRF.labelQuery A).IsQueryBounded (2 * q) := by
  have h2 : OracleComp.IsCostBounded
      (Sum.elim (fun _ : ℕ => 0) (fun _ : BitString n => 2)) A (2 * q) := by
    simpa [Nat.two_mul] using (hA.add hA).of_le fun x => by cases x <;> simp
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => 2) (cost' := fun _ => 1)
    (fun t => ?_) h2
  unfold PRF.labelQuery
  refine OracleComp.IsCostBounded.bind (n := 1) (m := 1)
    (ProbOracleComp.isCostBounded_query (fun _ => 1) _) fun value => ?_
  exact OracleComp.IsCostBounded.bind (n := 1) (m := 0)
    (ProbOracleComp.isCostBounded_query (fun _ => 1) _) fun colour =>
    OracleComp.IsCostBounded.pure (value, colour 0) 0

/-- **Fixed-parameter query-bounded label bound.** If `family` has concrete PRF advantage at most
`ε (n + 1) (2 * q)` against word distinguishers making at most `2 * q` queries, then any label
distinguisher `W` with `(W n []).IsQueryBounded q` achieves label advantage at most
`ε (n + 1) (2 * q)` against `PRF.label (PRF.atLevel family (n + 1))`. -/
theorem PRF.advantage_label_atLevel_le_of_withinQueries
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (prfRealGame id family A m))
      (fun A m => ProbComp.eval (prfIdealGame id id A m))
      Game.WithinQueries ε)
    {W : OracleDistinguisher} {n q : ℕ} (hW : (W n []).IsQueryBounded q) :
    PRF.advantage (PRF.label (PRF.atLevel family (n + 1))) ((labelCodec n).adapt (W n [])) ≤
      ε (n + 1) (2 * q) := by
  rw [advantage_label_atLevel hlength W n]
  exact hF (n + 1) (2 * q) (labelReduction W)
    (by simpa [Game.WithinQueries] using isQueryBounded_labelReduction W (n + 1) q [] hW)

/-- **Concrete query-bounded security of `PRF.label`.** Concrete `Game.WithinQueries` security of
a length-preserving PRF `family` with bound `ε` transfers to
`PRF.label (PRF.atLevel family (n + 1))` read through `labelCodec n` with bound
`fun n q => ε (n + 1) (2 * q)`. -/
theorem PRF.indistinguishableWithin_label_queries
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (prfRealGame id family A m))
      (fun A m => ProbComp.eval (prfIdealGame id id A m))
      Game.WithinQueries ε) :
    Game.IndistinguishableWithin
      (fun W n => ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (W n []))))
      (fun W n => ProbComp.eval (PRF.idealExperiment ((labelCodec n).adapt (W n []))))
      Game.WithinQueries (fun n q => ε (n + 1) (2 * q)) := by
  intro n q W hW
  exact PRF.advantage_label_atLevel_le_of_withinQueries hlength hF hW

/-- **Asymptotic recovery from concrete query bounds.** If `family` is concretely
`Game.WithinQueries`-indistinguishable from random with a bound `ε m (q m)` that is negligible for
every polynomially bounded query budget `q`, then `PRF.label (PRF.atLevel family (n + 1))` is
indistinguishable against all uniform strict `IsOraclePPT` distinguishers. -/
theorem PRF.indistinguishable_label_of_withinQueries
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (prfRealGame id family A m))
      (fun A m => ProbComp.eval (prfIdealGame id id A m))
      Game.WithinQueries ε)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible fun m => ε m (q m)) :
    Game.Indistinguishable
      (fun W n => ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (W n []))))
      (fun W n => ProbComp.eval (PRF.idealExperiment ((labelCodec n).adapt (W n []))))
      (IsOraclePPT encBool) := by
  refine Game.Indistinguishable.of_queryBounded (fun n q => ε (n + 1) (2 * q))
    (fun n q W hW => PRF.advantage_label_atLevel_le_of_withinQueries hlength hF hW)
    fun q hq => ?_
  have h2q : PolynomiallyBounded fun m => 2 * q (m - 1) := by fun_prop
  simpa using (hneg (fun m => 2 * q (m - 1)) h2q).shift 1

end QueryBound

namespace Garbling.PointPermute

/-- Adapting `PointPermute.prvSimReduction` through `labelCodec k` uses at most `8 * gateCap`
label-oracle queries whenever every valid circuit chosen by `(B k).choose ()` has at most `gateCap`
gates. -/
theorem isQueryBounded_adapt_prvSimReduction_of_gateCap {σ : Type}
    (family : List Bool → List Bool → List Bool)
    (B : ℕ → PrvSimAdversary ValidCircuit σ) (P : ℕ → ℕ) (k gateCap : ℕ)
    (hgate : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.q ≤ gateCap) :
    ((labelCodec k).adapt (prvSimReduction family B P k [])).IsQueryBounded (8 * gateCap) :=
  (labelCodec k).isCostBounded_adapt (wordCost := fun _ => 1) (fun _ => le_rfl)
    (isQueryBounded_prvSimReduction_of_gateCap (family := family) B P k gateCap hgate)

/-- **Concrete `prv.sim` privacy bound for point-and-permute garbling.** Under a concrete
`Game.WithinQueries` PRF bound `ε` on the length-preserving family `family`, for any adversary
`B` whose valid chosen circuits satisfy `n + q ≤ wireCap` and `q ≤ gateCap` with
`8 * wireCap ≤ 2 ^ k`, the concrete `prv.sim` advantage of `B k` against
`PointPermute.scheme family` is at most `dyadicSize wireCap * ε (k + 1) (16 * gateCap)`. -/
theorem prvSimAdvantage_simWord_le_of_withinQueries {σ : Type}
    (family : List Bool → List Bool → List Bool)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (prfRealGame id family A m))
      (fun A m => ProbComp.eval (prfIdealGame id id A m))
      Game.WithinQueries ε)
    (B : ℕ → PrvSimAdversary ValidCircuit σ) (k wireCap gateCap : ℕ)
    (hP : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireCap)
    (hgate : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.q ≤ gateCap)
    (hk : 8 * wireCap ≤ 2 ^ k) :
    Garbling.prvSimAdvantage (PointPermute.scheme family) phiTopo k (simWord family k) (B k) ≤
      dyadicSize wireCap * ε (k + 1) (16 * gateCap) := by
  rw [prvSimAdvantage_simWord_eq family B (fun _ => wireCap) k hP hk]
  have hqb := isQueryBounded_prvSimReduction_of_gateCap (family := family) B (fun _ => wireCap) k
    gateCap hgate
  have hadv := PRF.advantage_label_atLevel_le_of_withinQueries hlength hF hqb
  rw [show 2 * (8 * gateCap) = 16 * gateCap by ring] at hadv
  exact mul_le_mul_right hadv _

end Garbling.PointPermute

section BoundaryAndRefutations

private theorem eval_run_eq_map_fst_runWith_pure {Query : Type} {spec : Query → Type}
    (f : (q : Query) → spec q) (A : ProbOracleComp spec Bool) :
    ProbComp.eval (A.run (fun q => pure (f q))) =
      (ProbOracleComp.runWith (fun q (s : Unit) => PMF.pure (f q, s)) A ()).map Prod.fst := by
  have hro := ProbOracleComp.runWith_readOnly (fun q (_ : Unit) => PMF.pure (f q)) A ()
  have hpure : (fun q (s : Unit) => (PMF.pure (f q)).map (·, s)) =
      (fun q (s : Unit) => PMF.pure (f q, s)) := by
    funext q s
    ext ⟨a, b⟩
    simp
  rw [hpure] at hro
  have hm := congrArg (PMF.map Prod.fst) hro
  rw [PMF.map_comp, show (Prod.fst ∘ fun x : Bool => (x, ())) = id from rfl, PMF.map_id] at hm
  simpa [ProbOracleComp.eval_run, OracleComp.evalWith_eq_interpret] using hm.symm

/-- **Zero-query boundary.** Every distinguisher `W` whose execution at parameter `n` makes `0`
queries has `0` advantage against `PRF.label (PRF.atLevel family (n + 1))`. -/
theorem PRF.label_zeroQueries_advantage_eq_zero (family : List Bool → List Bool → List Bool)
    (W : OracleDistinguisher) (n : ℕ) (hW : (W n []).IsQueryBounded 0) :
    PRF.advantage (PRF.label (PRF.atLevel family (n + 1))) ((labelCodec n).adapt (W n [])) = 0 := by
  have hadapt : ((labelCodec n).adapt (W n [])).IsQueryBounded 0 :=
    (labelCodec n).isCostBounded_adapt (wordCost := fun _ => 1) (fun _ => le_rfl) hW
  let o₀ : (t : BitString n) → StateT Unit PMF (BitString (n + 1) × Bool) :=
    fun _ s => PMF.pure (((fun _ => false, false) : BitString (n + 1) × Bool), s)
  let base : PMF Bool :=
    (ProbOracleComp.runWith o₀ ((labelCodec n).adapt (W n [])) ()).map Prod.fst
  have hconst (g : BitString n → BitString (n + 1) × Bool) :
      ProbComp.eval (((labelCodec n).adapt (W n [])).run (fun t => pure (g t))) = base := by
    rw [eval_run_eq_map_fst_runWith_pure]
    exact ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero
      (fun t s => PMF.pure (g t, s)) o₀ hadapt () ()
  have hreal : ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (n + 1)))
      ((labelCodec n).adapt (W n []))) = base := by
    simp only [PRF.realExperiment, ProbComp.eval_bind, hconst]
    exact PMF.bind_const _ _
  have hideal : ProbComp.eval (PRF.idealExperiment ((labelCodec n).adapt (W n []))) = base := by
    simp only [PRF.idealExperiment, ProbComp.eval_bind, hconst]
    exact PMF.bind_const _ _
  simp [PRF.advantage, hreal, hideal]

/-- Explicit `1`-query label distinguisher testing whether the `(n + 2)`-bit label of the zero
tweak `0^n` is all-zero. Achieves advantage `1 - 2 ^ (-(n + 2))` against the constant-zero
family. -/
def labelZeroTweakDist : OracleDistinguisher :=
  fun n _ => do
    let y ← List.take (n + 2) <$> ProbOracleComp.query ((), List.replicate n false)
    return (y == List.replicate (n + 2) false)

/-- `labelZeroTweakDist` makes at most `1` external query. -/
theorem isQueryBounded_labelZeroTweakDist (n : ℕ) (aux : List Bool) :
    (labelZeroTweakDist n aux).IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.bind (n := 1) (m := 0)
    ((OracleComp.isCostBounded_map_iff (cost := Sum.elim (fun _ => 0) (fun _ => 1)) _ _ 1).mpr
      (ProbOracleComp.isCostBounded_query (fun _ => 1) _)) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- `labelZeroTweakDist` is uniform strict oracle PPT. -/
theorem isOraclePPT_labelZeroTweakDist :
    IsOraclePPT (Operation := Unit) encBool labelZeroTweakDist := by
  refine IsOraclePPTOn.isOraclePPT ?_
  realize_ppt [labelZeroTweakDist]

/-- Explicit `1`-query label distinguisher reading the colour bit (`y[n + 1]`) of the label of the
zero tweak `0^n`. Achieves advantage `1 / 2` against any length-preserving family whose `1 ‖ 0^n`
output starts with `false`. -/
def labelColourBitDist : OracleDistinguisher :=
  fun n _ => do
    let y ← List.take (n + 2) <$> ProbOracleComp.query ((), List.replicate n false)
    return (y.getD (n + 1) false)

/-- `labelColourBitDist` makes at most `1` external query. -/
theorem isQueryBounded_labelColourBitDist (n : ℕ) (aux : List Bool) :
    (labelColourBitDist n aux).IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.bind (n := 1) (m := 0)
    ((OracleComp.isCostBounded_map_iff (cost := Sum.elim (fun _ => 0) (fun _ => 1)) _ _ 1).mpr
      (ProbOracleComp.isCostBounded_query (fun _ => 1) _)) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- `labelColourBitDist` is uniform strict oracle PPT. -/
theorem isOraclePPT_labelColourBitDist :
    IsOraclePPT (Operation := Unit) encBool labelColourBitDist := by
  refine IsOraclePPTOn.isOraclePPT ?_
  realize_ppt [labelColourBitDist]

private theorem bitString_ofList_replicate_false (n : ℕ) :
    BitString.ofList n (List.replicate n false) = fun _ => false := by
  funext i
  simp [BitString.ofList]

private theorem encodeReply_eq_replicate_iff (n : ℕ) (y : BitString (n + 1) × Bool) :
    (List.ofFn y.1 ++ [y.2] == List.replicate (n + 2) false) =
      decide (y = (fun _ => false, false)) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  have hrep : List.replicate (n + 2) false =
      List.ofFn (fun _ : Fin (n + 1) => false) ++ [false] := by
    rw [List.ofFn_const, show n + 2 = (n + 1) + 1 by omega, List.replicate_succ']
  rw [hrep]
  constructor
  · intro h
    obtain ⟨hk, hc⟩ := List.append_inj h (by simp)
    exact Prod.ext (List.ofFn_injective hk) (List.singleton_inj.mp hc)
  · rintro rfl
    rfl

private theorem eval_ideal_singleZeroTweak {n : ℕ} {W : OracleDistinguisher}
    {g : BitString (n + 1) × Bool → Bool}
    (hrun : ∀ f : BitString n → BitString (n + 1) × Bool,
      ProbComp.eval (((labelCodec n).adapt (W n [])).run (fun t => pure (f t))) =
        PMF.pure (g (f (fun _ => false)))) :
    ProbComp.eval (PRF.idealExperiment ((labelCodec n).adapt (W n []))) =
      (PMF.uniformOfFintype (BitString (n + 1) × Bool)).map g := by
  rw [PRF.idealExperiment, ProbComp.eval_bind]
  simp_rw [hrun, ProbComp.eval_uniform]
  have hm := PMF.uniformOfFintype_pi_map_eval
    (π := fun _ : BitString n => BitString (n + 1) × Bool) (fun _ : Fin n => false)
  change PMF.map (g ∘ fun f : BitString n → BitString (n + 1) × Bool => f (fun _ => false))
      (PMF.uniformOfFintype (BitString n → BitString (n + 1) × Bool)) =
    (PMF.uniformOfFintype (BitString (n + 1) × Bool)).map g
  rw [← PMF.map_comp, hm]

/-- Against the all-zero family `fun key _ => List.replicate key.length false`,
`labelZeroTweakDist` achieves exact label distinguishing advantage `1 - ((2 : ℝ≥0) ^ (n + 2))⁻¹`
(at least `3 / 4` for every `n`). -/
theorem advantage_labelZeroTweakDist_zeroFamily (n : ℕ) :
    PRF.advantage
        (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) (n + 1)))
        ((labelCodec n).adapt (labelZeroTweakDist n [])) =
      1 - ((2 : ℝ≥0) ^ (n + 2))⁻¹ := by
  have hreal :
      ProbComp.eval (PRF.realExperiment
        (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) (n + 1)))
        ((labelCodec n).adapt (labelZeroTweakDist n []))) true = 1 := by
    have hrun (key : BitString (n + 1)) :
        ProbComp.eval (((labelCodec n).adapt (labelZeroTweakDist n [])).run
          (fun t => pure (PRF.label
            (PRF.atLevel (fun key _ => List.replicate key.length false) (n + 1)) key t))) =
          PMF.pure true := by
      rw [OracleCodec.run_adapt, labelZeroTweakDist]
      simp [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, bind_pure_comp,
        OracleCodec.functionOracle, PRF.label, PRF.atLevel, bitString_ofList_replicate_false,
        labelCodec, OracleCodec.bitString, List.take_of_length_le]
      simp [← List.replicate_succ', ← List.replicate_succ]
    simp [PRF.realExperiment, ProbComp.eval_bind, hrun]
  have hideal :
      ProbComp.eval (PRF.idealExperiment ((labelCodec n).adapt (labelZeroTweakDist n []))) true =
        ((2 : ℝ≥0∞) ^ (n + 2))⁻¹ := by
    rw [eval_ideal_singleZeroTweak (g := fun y =>
        (List.ofFn y.1 ++ [y.2]) == List.replicate (n + 2) false) (fun f => by
      rw [OracleCodec.run_adapt, labelZeroTweakDist]
      simp [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, bind_pure_comp,
        OracleCodec.functionOracle, labelCodec, OracleCodec.bitString,
        bitString_ofList_replicate_false, List.take_of_length_le])]
    rw [PMF.map_apply]
    simp_rw [encodeReply_eq_replicate_iff]
    rw [tsum_eq_single ((fun _ => false, false) : BitString (n + 1) × Bool)
      fun y hy => by simp [hy]]
    simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      pow_succ]
  have hreal_nn : Game.succProbability (ProbComp.eval (PRF.realExperiment
      (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) (n + 1)))
      ((labelCodec n).adapt (labelZeroTweakDist n [])))) = 1 := by
    rw [Game.succProbability, hreal]
    rfl
  have hideal_nn : Game.succProbability (ProbComp.eval (PRF.idealExperiment
      ((labelCodec n).adapt (labelZeroTweakDist n [])))) = ((2 : ℝ≥0) ^ (n + 2))⁻¹ := by
    rw [Game.succProbability, hideal]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  rw [PRF.advantage, ← NNReal.coe_inj, Game.coe_advantage, hreal_nn, hideal_nn, NNReal.coe_sub_def,
    abs_of_nonneg (sub_nonneg.mpr (by
      exact_mod_cast inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)))),
    max_eq_left (sub_nonneg.mpr (by
      exact_mod_cast inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))))]

/-- **Concrete `0^n`-tweak break refutes `Game.IndistinguishableWithin`** over any arbitrary
resource class `Within` containing `labelZeroTweakDist` whenever
`ε n r < 1 - ((2 : ℝ≥0) ^ (n + 2))⁻¹`. -/
theorem not_label_indistinguishableWithin_zeroFamily
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r labelZeroTweakDist) (hlt : ε n r < 1 - ((2 : ℝ≥0) ^ (n + 2))⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun W m => ProbComp.eval (PRF.realExperiment
          (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) (m + 1)))
          ((labelCodec m).adapt (W m []))))
        (fun W m => ProbComp.eval (PRF.idealExperiment ((labelCodec m).adapt (W m []))))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    simpa [PRF.advantage] using
      hlt.trans_eq (advantage_labelZeroTweakDist_zeroFamily n).symm)

/-- For any family whose `1 ‖ 0^n` output starts with `false` on every `(n + 1)`-bit key,
`labelColourBitDist` achieves exact label distinguishing advantage `1 / 2`. -/
theorem advantage_labelColourBitDist_eq_half {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hfalse : ∀ key : List Bool, key.length = n + 1 →
      (family key (true :: List.replicate n false)).headD false = false) :
    PRF.advantage (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (labelColourBitDist n [])) =
      1 / 2 := by
  have hreal :
      ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (n + 1)))
        ((labelCodec n).adapt (labelColourBitDist n []))) true = 0 := by
    have hrun (key : BitString (n + 1)) :
        ProbComp.eval (((labelCodec n).adapt (labelColourBitDist n [])).run
          (fun t => pure (PRF.label (PRF.atLevel family (n + 1)) key t))) =
          PMF.pure false := by
      have hbit :
          (PRF.atLevel family (n + 1) key (Fin.cons true fun _ => false)) 0 = false := by
        have hcons :
            List.ofFn (Fin.cons true fun _ : Fin n => false) = true :: List.replicate n false := by
          simp [List.ofFn_succ, List.ofFn_const]
        have hhead := hfalse (List.ofFn key) List.length_ofFn
        rw [← hcons] at hhead
        change (family (List.ofFn key)
          (List.ofFn (Fin.cons true fun _ : Fin n => false))).getD 0 false = false
        cases hres : family (List.ofFn key)
            (List.ofFn (Fin.cons true fun _ : Fin n => false)) with
        | nil => rfl
        | cons b bs => rw [hres] at hhead; exact hhead
      rw [OracleCodec.run_adapt, labelColourBitDist]
      simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, bind_pure_comp,
        OracleCodec.functionOracle]
      simp [PRF.label, labelCodec, OracleCodec.bitString, bitString_ofList_replicate_false,
        List.getD_eq_getElem?_getD, hbit]
    simp [PRF.realExperiment, ProbComp.eval_bind, hrun]
  have hideal :
      ProbComp.eval (PRF.idealExperiment ((labelCodec n).adapt (labelColourBitDist n []))) true =
        1 / 2 := by
    rw [eval_ideal_singleZeroTweak (g := Prod.snd) (fun f => by
      rw [OracleCodec.run_adapt, labelColourBitDist]
      simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, bind_pure_comp,
        OracleCodec.functionOracle]
      simp [labelCodec, OracleCodec.bitString, bitString_ofList_replicate_false,
        List.getD_eq_getElem?_getD]),
      PMF.uniformOfFintype_prod_map_snd, PMF.uniformOfFintype_apply]
    simp [one_div]
  have hreal_nn : Game.succProbability (ProbComp.eval (PRF.realExperiment
      (PRF.label (PRF.atLevel family (n + 1)))
      ((labelCodec n).adapt (labelColourBitDist n [])))) = 0 := by
    rw [Game.succProbability, hreal]
    rfl
  have hideal_nn : Game.succProbability (ProbComp.eval (PRF.idealExperiment
      ((labelCodec n).adapt (labelColourBitDist n [])))) = 1 / 2 := by
    rw [Game.succProbability, hideal]
    simp [ENNReal.toNNReal_ofNat, one_div]
  rw [PRF.advantage, ← NNReal.coe_inj, Game.coe_advantage, hreal_nn, hideal_nn]
  norm_num

/-- **Concrete colour-bit break refutes `Game.IndistinguishableWithin`** over any arbitrary
resource class `Within` containing `labelColourBitDist` whenever the `1 ‖ 0^n` output starts with
`false` and `ε n r < 1 / 2`. -/
theorem not_label_indistinguishableWithin_colourBit
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {family : List Bool → List Bool → List Bool} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource}
    (hfalse : ∀ key : List Bool, key.length = n + 1 →
      (family key (true :: List.replicate n false)).headD false = false)
    (hw : Within n r labelColourBitDist) (hlt : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun W m => ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (m + 1)))
          ((labelCodec m).adapt (W m []))))
        (fun W m => ProbComp.eval (PRF.idealExperiment ((labelCodec m).adapt (W m []))))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    simpa [PRF.advantage] using
      hlt.trans_eq (advantage_labelColourBitDist_eq_half hfalse).symm)

end BoundaryAndRefutations

end Cslib.Crypto
