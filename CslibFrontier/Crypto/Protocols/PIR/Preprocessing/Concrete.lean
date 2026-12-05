/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Piano
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Plinko
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete adaptive privacy bounds and seed reductions for preprocessing PIR

This module proves concrete statistical-distance (`CloseTo`) adaptive privacy bounds and
seed-replacement reductions for `Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme` in the
`Game.IndistinguishableWithin` framework:

* **Multi-step adaptive statistical privacy:** Whereas `Preprocessing.Basic` proves only exact
  zero-error (`=`) adaptive privacy (`Scheme.isPerfectlyPrivateWith_of_invariant`), we prove by
  induction over `k` online queries that a preprocessing closeness `ε₀` and per-step closeness `ε₁`
  accumulate to `ε₀ + k * ε₁` (`closeTo_realAdaptiveView_of_closeTo`,
  `indistinguishableWithin_adaptiveRealGame_of_closeTo`).
* **Approximate-hint Plinko stability (#5736):** Applying the multi-step bound with
  `eval_buildQuery_conditioned_eq_plinkoSim` shows that any regular-hint sampler within statistical
  distance `ε₁` of conditioned-uniform yields `(q : ℝ≥0) * ε₁` adaptive privacy over `q` queries
  (`indistinguishableWithin_plinkoApproxScheme_of_closeTo`).
* **Seed-replacement and PRF-table step transfers (#6041, Theorems 3.2 and C.1; #5285, #11120):**
  `adaptiveServerToSeedDistinguisher` converts any adaptive server into a distinguisher on a
  scheme's preprocessing seed (`eval_adaptiveServerToSeedDistinguisher`), yielding both an
  unconditional TV transfer (`indistinguishableWithin_ofSeed_closeTo`) and a concrete step helper
  (`indistinguishableWithin_ofSeed_of_reduction_le`) specialized to pseudorandom Piano tables
  (`pianoWithTables`, `pianoWithTables_privacyAdvantage_le_of_reduction_le`). Asymptotic
  `PseudorandomFunction` key-schedule packaging and Piano's Theorem 3.3 failure-rate analysis
  remain outside this module.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Query-bounded adaptive server games -/

/-- An adaptive malicious-server instance targeting a preprocessing PIR scheme with query domain
`ι`, query type `Q`, and server answer type `A`. -/
structure AdaptivePrivacyAdversary (ι Q A : Type) where
  /-- Server internal state type. -/
  St : Type
  /-- Adaptive server choosing query indices and answering client queries. -/
  adv : AdaptiveServer ι Q A St
  /-- Boolean distinguisher applied to the final server state. -/
  finalize : St → Bool
  /-- Target database fixed for the experiment. -/
  db : ι → Bool
  /-- Number of adaptive online queries made by the server. -/
  k : ℕ
  /-- Initial server state. -/
  st₀ : St

namespace AdaptivePrivacyAdversary

/-- Concrete query-count predicate restricting `A.k ≤ q` at parameter `n`. -/
def WithinQueries {ι Q A : Type} (_ : ℕ) (q : ℕ)
    (advBundle : AdaptivePrivacyAdversary ι Q A) : Prop :=
  advBundle.k ≤ q

end AdaptivePrivacyAdversary

/-- Real adaptive privacy experiment for scheme family `P` packaged as a `Game` for
`Game.IndistinguishableWithin`. -/
noncomputable def adaptiveRealGame {ι H R Q A : Type}
    (P : ℕ → Scheme ι H R Q A) (advBundle : AdaptivePrivacyAdversary ι Q A) (n : ℕ) : Game :=
  (ProbComp.eval ((P n).realAdaptiveView advBundle.adv advBundle.db advBundle.k advBundle.st₀)).map
    advBundle.finalize

/-- Ideal adaptive privacy experiment for simulator family `sim` packaged as a `Game` for
`Game.IndistinguishableWithin`. -/
noncomputable def adaptiveIdealGame {ι Q A : Type} (sim : ℕ → ProbComp Q)
    (advBundle : AdaptivePrivacyAdversary ι Q A) (n : ℕ) : Game :=
  (ProbComp.eval (idealAdaptiveView (sim n) advBundle.adv advBundle.k advBundle.st₀)).map
    advBundle.finalize

/-- `Game.advantage` between `adaptiveRealGame` and `adaptiveIdealGame` equals
`Scheme.privacyAdvantage`. -/
theorem advantage_adaptiveRealGame_adaptiveIdealGame_eq {ι H R Q A : Type}
    (P : ℕ → Scheme ι H R Q A) (sim : ℕ → ProbComp Q)
    (advBundle : AdaptivePrivacyAdversary ι Q A) (n : ℕ) :
    Game.advantage (adaptiveRealGame P advBundle n) (adaptiveIdealGame sim advBundle n) =
      (P n).privacyAdvantage (sim n) advBundle.adv advBundle.finalize advBundle.db advBundle.k
        advBundle.st₀ :=
  rfl

/-! ### Multi-step adaptive statistical closeness -/

/-- If two schemes' single online adaptive steps stay within statistical distance `ε₁`, then their
`k`-step adaptive server views stay within `(k : ℝ≥0∞) * ε₁`. -/
theorem closeTo_realAdaptiveFrom_of_closeTo {ι H R Q A St : Type}
    (P₁ P₂ : Scheme ι H R Q A) (adv : AdaptiveServer ι Q A St) {ε₁ : ℝ≥0∞}
    (hstep : ∀ h st,
      CloseTo (ProbComp.eval (P₁.realAdaptiveStep adv h st))
        (ProbComp.eval (P₂.realAdaptiveStep adv h st)) ε₁)
    (k : ℕ) (h : H) (st : St) :
    CloseTo (ProbComp.eval (P₁.realAdaptiveFrom adv k h st))
      (ProbComp.eval (P₂.realAdaptiveFrom adv k h st)) ((k : ℝ≥0∞) * ε₁) := by
  induction k generalizing h st with
  | zero =>
    simp only [Scheme.realAdaptiveFrom, ProbComp.eval_pure, Nat.cast_zero, zero_mul]
    exact CloseTo.refl _
  | succ k ih =>
    simp only [Scheme.realAdaptiveFrom, ProbComp.eval_bind]
    have hbind := CloseTo.bind (hstep h st) (fun p _ => ih p.1 p.2)
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using hbind

/-- Pointwise query closeness and shared reconstruction/refresh imply one-step adaptive view
closeness. -/
theorem closeTo_realAdaptiveStep_of_query {ι H R Q A St : Type}
    (P₁ P₂ : Scheme ι H R Q A) (adv : AdaptiveServer ι Q A St) {ε₁ : ℝ≥0∞}
    (hquery : ∀ h i, CloseTo (ProbComp.eval (P₁.query h i)) (ProbComp.eval (P₂.query h i)) ε₁)
    (hrec : P₁.reconstruct = P₂.reconstruct) (href : P₁.refresh = P₂.refresh)
    (h : H) (st : St) :
    CloseTo (ProbComp.eval (P₁.realAdaptiveStep adv h st))
      (ProbComp.eval (P₂.realAdaptiveStep adv h st)) ε₁ := by
  simp only [Scheme.realAdaptiveStep, ProbComp.eval_bind, ProbComp.eval_pure]
  refine CloseTo.bind_right _ fun p _ => ?_
  rw [hrec, href]
  exact CloseTo.bind_left (hquery h p.2) _

/-- Combining preprocessing statistical closeness `ε₀` and per-step adaptive closeness `ε₁` gives
overall `(ε₀ + k * ε₁)` closeness of `realAdaptiveView`. -/
theorem closeTo_realAdaptiveView_of_closeTo {ι H R Q A St : Type}
    (P₁ P₂ : Scheme ι H R Q A) (adv : AdaptiveServer ι Q A St)
    (db : ι → Bool) (k : ℕ) (st₀ : St) {ε₀ ε₁ : ℝ≥0∞}
    (hpre : CloseTo (ProbComp.eval (P₁.preprocess db)) (ProbComp.eval (P₂.preprocess db)) ε₀)
    (hstep : ∀ h st,
      CloseTo (ProbComp.eval (P₁.realAdaptiveStep adv h st))
        (ProbComp.eval (P₂.realAdaptiveStep adv h st)) ε₁) :
    CloseTo (ProbComp.eval (P₁.realAdaptiveView adv db k st₀))
      (ProbComp.eval (P₂.realAdaptiveView adv db k st₀)) (ε₀ + (k : ℝ≥0∞) * ε₁) := by
  simp only [Scheme.realAdaptiveView, ProbComp.eval_bind]
  exact CloseTo.bind hpre fun h _ => closeTo_realAdaptiveFrom_of_closeTo P₁ P₂ adv hstep k h st₀

/-- Quantitative `Game.IndistinguishableWithin` transfer for a scheme family `P₁` close to a
perfectly private ideal family `P₂`: `q` adaptive queries accumulate at most `ε₀ n + q * ε₁ n`
distinguishing advantage. -/
theorem indistinguishableWithin_adaptiveRealGame_of_closeTo {ι H R Q A : Type}
    (P₁ P₂ : ℕ → Scheme ι H R Q A) (sim : ℕ → ProbComp Q)
    (ε₀ ε₁ : ℕ → ℝ≥0)
    (hpriv : ∀ n, (P₂ n).IsPerfectlyPrivateWith (sim n))
    (hpre : ∀ n db,
      CloseTo (ProbComp.eval ((P₁ n).preprocess db)) (ProbComp.eval ((P₂ n).preprocess db))
        (ε₀ n))
    (hquery : ∀ n h i,
      CloseTo (ProbComp.eval ((P₁ n).query h i)) (ProbComp.eval ((P₂ n).query h i)) (ε₁ n))
    (hrec : ∀ n, (P₁ n).reconstruct = (P₂ n).reconstruct)
    (href : ∀ n, (P₁ n).refresh = (P₂ n).refresh) :
    Game.IndistinguishableWithin (adaptiveRealGame P₁) (adaptiveIdealGame sim)
      AdaptivePrivacyAdversary.WithinQueries (fun n q => ε₀ n + (q : ℝ≥0) * ε₁ n) := by
  intro n q advBundle hq
  rw [adaptiveRealGame, adaptiveIdealGame, ← hpriv n advBundle.St advBundle.adv advBundle.db
    advBundle.k advBundle.st₀]
  have hclose := closeTo_realAdaptiveView_of_closeTo (P₁ n) (P₂ n) advBundle.adv advBundle.db
    advBundle.k advBundle.st₀ (hpre n advBundle.db)
    (closeTo_realAdaptiveStep_of_query (P₁ n) (P₂ n) advBundle.adv (hquery n) (hrec n) (href n))
  have hadv : Game.advantage ((ProbComp.eval ((P₁ n).realAdaptiveView advBundle.adv advBundle.db
      advBundle.k advBundle.st₀)).map advBundle.finalize)
      ((ProbComp.eval ((P₂ n).realAdaptiveView advBundle.adv advBundle.db advBundle.k
        advBundle.st₀)).map advBundle.finalize) ≤ ε₀ n + (advBundle.k : ℝ≥0) * ε₁ n := by
    exact Game.advantage_map_le_of_closeTo (by simpa only [← ENNReal.coe_natCast,
      ← ENNReal.coe_mul, ← ENNReal.coe_add] using hclose) advBundle.finalize
  exact hadv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq)
    bot_le))

/-! ### Approximate-hint Plinko adaptive privacy -/

section PlinkoApprox

open Plinko

/-- Plinko-style scheme using an arbitrary `db`-independent regular-hint distribution `hintDist x`
in place of conditioned-uniform sampling, matching `plinkoHybridScheme` in all other operations. -/
noncomputable def plinkoApproxScheme (c w : ℕ) [NeZero w]
    (hintDist : (x : Fin c × Fin w) →
      ProbComp (RegBlocksContaining c x.1 × OffsetsContaining c w x)) :
    Scheme (Fin c × Fin w) (Fin c × Fin w → Bool) (Bool × Bool) (PlinkoQuery c w)
      (Bool × Bool) where
  preprocess db := pure db
  query db x := do
    let po ← hintDist x
    let b ← ProbComp.uniform Bool
    let r ← ProbComp.uniform (Fin w)
    pure ((blockParity db po.1.val po.2.val, b), buildQuery x po.1.val po.2.val b r)
  answer db q := plinkoAnswer db q
  reconstruct rec ans := plinkoReconstruct rec.1 rec.2 ans
  refresh db _ _ _ := pure db

/-- If each query's regular-hint distribution is within statistical distance `ε₁ n` of
conditioned-uniform `RegBlocksContaining c x.1 × OffsetsContaining c w x`, then `q` adaptive
queries against `plinkoApproxScheme` stay within `(q : ℝ≥0) * ε₁ n` of `plinkoSim c w`. -/
theorem indistinguishableWithin_plinkoApproxScheme_of_closeTo (c w : ℕ) [Fact (Even c)] [NeZero w]
    (hintDist : ℕ → (x : Fin c × Fin w) →
      ProbComp (RegBlocksContaining c x.1 × OffsetsContaining c w x))
    (ε₁ : ℕ → ℝ≥0)
    (hdist : ∀ n x,
      CloseTo (ProbComp.eval (hintDist n x))
        (PMF.uniformOfFintype (RegBlocksContaining c x.1 × OffsetsContaining c w x)) (ε₁ n)) :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun n => plinkoApproxScheme c w (hintDist n))
      (adaptiveIdealGame fun _ => plinkoSim c w)
      AdaptivePrivacyAdversary.WithinQueries (fun n q => (q : ℝ≥0) * ε₁ n) := by
  have hzero : (fun n (q : ℕ) => (0 : ℝ≥0) + (q : ℝ≥0) * ε₁ n) =
      fun n (q : ℕ) => (q : ℝ≥0) * ε₁ n :=
    funext fun _ => funext fun _ => zero_add _
  rw [← hzero]
  refine indistinguishableWithin_adaptiveRealGame_of_closeTo
    (fun n => plinkoApproxScheme c w (hintDist n)) (fun _ => plinkoHybridScheme c w)
    (fun _ => plinkoSim c w) (fun _ => 0) ε₁ (fun _ => isPerfectlyPrivateWith_plinkoHybridScheme)
    (fun _ _ => CloseTo.refl _) (fun n db x => ?_) (fun _ => rfl) (fun _ => rfl)
  simp only [plinkoApproxScheme, plinkoHybridScheme, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  have hprod :
      ((PMF.uniformOfFintype (RegBlocksContaining c x.1 × OffsetsContaining c w x)).bind
        fun po => (PMF.uniformOfFintype Bool).bind fun b => (PMF.uniformOfFintype (Fin w)).bind
          fun r => PMF.pure ((blockParity db po.1.val po.2.val, b),
            buildQuery x po.1.val po.2.val b r)) =
      ((PMF.uniformOfFintype (RegBlocksContaining c x.1)).bind fun P =>
        (PMF.uniformOfFintype (OffsetsContaining c w x)).bind fun o =>
          (PMF.uniformOfFintype Bool).bind fun b => (PMF.uniformOfFintype (Fin w)).bind fun r =>
            PMF.pure ((blockParity db P.val o.val, b), buildQuery x P.val o.val b r)) :=
    (Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _) _).symm
  rw [← hprod]
  exact CloseTo.bind_left (hdist n x) _

end PlinkoApprox

/-! ### Seed replacement and pseudorandom Piano privacy reduction -/

/-- Replaces `P.preprocess` with a deterministic state builder `build db` applied to a fresh seed
drawn from `seed : ProbComp S`. -/
def Scheme.ofSeed {ι S H R Q A : Type} (base : Scheme ι H R Q A)
    (seed : ProbComp S) (build : (ι → Bool) → S → H) : Scheme ι H R Q A :=
  { base with preprocess := fun db => build db <$> seed }

/-- `realAdaptiveStep` only depends on `query` and `answer`, so replacing `preprocess` via
`Scheme.ofSeed` leaves `realAdaptiveStep` unchanged. -/
@[simp] theorem Scheme.realAdaptiveStep_ofSeed {ι S H R Q A St : Type}
    (base : Scheme ι H R Q A) (seed : ProbComp S) (build : (ι → Bool) → S → H)
    (adv : AdaptiveServer ι Q A St) (h : H) (st : St) :
    (base.ofSeed seed build).realAdaptiveStep adv h st = base.realAdaptiveStep adv h st :=
  rfl

/-- `realAdaptiveFrom` only depends on `query` and `answer`, so replacing `preprocess` via
`Scheme.ofSeed` leaves `realAdaptiveFrom` unchanged. -/
@[simp] theorem Scheme.realAdaptiveFrom_ofSeed {ι S H R Q A St : Type}
    (base : Scheme ι H R Q A) (seed : ProbComp S) (build : (ι → Bool) → S → H)
    (adv : AdaptiveServer ι Q A St) (k : ℕ) (h : H) (st : St) :
    (base.ofSeed seed build).realAdaptiveFrom adv k h st =
      base.realAdaptiveFrom adv k h st := by
  induction k generalizing h st with
  | zero => rfl
  | succ k ih =>
    simp only [Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep_ofSeed, ih]

/-- Concrete distinguisher reduction converting an adaptive PIR server `advBundle` into a Boolean
test over a preprocessing seed/table `s : S`. -/
noncomputable def adaptiveServerToSeedDistinguisher {ι S H R Q A : Type}
    (base : Scheme ι H R Q A) (build : (ι → Bool) → S → H)
    (advBundle : AdaptivePrivacyAdversary ι Q A) (s : S) : Game :=
  (ProbComp.eval (base.realAdaptiveFrom advBundle.adv advBundle.k (build advBundle.db s)
    advBundle.st₀)).map advBundle.finalize

/-- Running `adaptiveServerToSeedDistinguisher` on a seed drawn from `seed` equals
`adaptiveRealGame` for `base.ofSeed seed build`. -/
theorem eval_adaptiveServerToSeedDistinguisher {ι S H R Q A : Type}
    (base : ℕ → Scheme ι H R Q A) (seed : ℕ → ProbComp S)
    (build : ℕ → (ι → Bool) → S → H) (advBundle : AdaptivePrivacyAdversary ι Q A) (n : ℕ) :
    (ProbComp.eval (seed n)).bind
        (adaptiveServerToSeedDistinguisher (base n) (build n) advBundle) =
      adaptiveRealGame (fun m => (base m).ofSeed (seed m) (build m)) advBundle n := by
  dsimp only [adaptiveServerToSeedDistinguisher, adaptiveRealGame, Scheme.realAdaptiveView]
  simp_rw [Scheme.realAdaptiveFrom_ofSeed]
  simp only [Scheme.ofSeed, ProbComp.eval_map, ProbComp.eval_bind, PMF.bind_map, PMF.map_bind,
    Function.comp_def]
  rfl

/-- Unconditional TV transfer: if `realSeed n` is within statistical distance `ε₀ n` of an
ideal-seed distribution `idealSeed n` for which `ofSeed` is perfectly private with `sim n`, then
`ofSeed realSeed` satisfies `Game.IndistinguishableWithin` at error `ε₀ n` for any query count. -/
theorem indistinguishableWithin_ofSeed_closeTo {ι S H R Q A : Type}
    (base : ℕ → Scheme ι H R Q A) (realSeed idealSeed : ℕ → ProbComp S)
    (build : ℕ → (ι → Bool) → S → H) (sim : ℕ → ProbComp Q) (ε₀ : ℕ → ℝ≥0)
    (hpriv : ∀ n, ((base n).ofSeed (idealSeed n) (build n)).IsPerfectlyPrivateWith (sim n))
    (hclose : ∀ n, CloseTo (ProbComp.eval (realSeed n)) (ProbComp.eval (idealSeed n)) (ε₀ n)) :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun n => (base n).ofSeed (realSeed n) (build n))
      (adaptiveIdealGame sim) AdaptivePrivacyAdversary.WithinQueries (fun n _ => ε₀ n) := by
  have hmain := indistinguishableWithin_adaptiveRealGame_of_closeTo
    (fun n => (base n).ofSeed (realSeed n) (build n))
    (fun n => (base n).ofSeed (idealSeed n) (build n))
    sim ε₀ (fun _ => 0) hpriv
    (fun n db => by
      simp only [Scheme.ofSeed, ProbComp.eval_map]
      exact (hclose n).map (build n db))
    (fun _ _ _ => CloseTo.refl _) (fun _ => rfl) (fun _ => rfl)
  intro n q advBundle hq
  simpa only [mul_zero, add_zero] using hmain n q advBundle hq

/-- Step helper (#5285, #11120): reduces concrete adaptive privacy of `base.ofSeed realSeed build`
to the distinguishing advantage of `adaptiveServerToSeedDistinguisher` between `realSeed` and
`idealSeed`, assuming `base.ofSeed idealSeed build` is perfectly private with `sim` (#6041). Leaves
PRF key-schedule and polynomial-time adversary packaging outside this helper. -/
theorem indistinguishableWithin_ofSeed_of_reduction_le {ι S H R Q A Resource : Type}
    (base : ℕ → Scheme ι H R Q A) (realSeed idealSeed : ℕ → ProbComp S)
    (build : ℕ → (ι → Bool) → S → H) (sim : ℕ → ProbComp Q)
    (Within : ℕ → Resource → AdaptivePrivacyAdversary ι Q A → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hpriv : ∀ n, ((base n).ofSeed (idealSeed n) (build n)).IsPerfectlyPrivateWith (sim n))
    (hred : ∀ n r advBundle, Within n r advBundle →
      Game.advantage
        ((ProbComp.eval (realSeed n)).bind
          (adaptiveServerToSeedDistinguisher (base n) (build n) advBundle))
        ((ProbComp.eval (idealSeed n)).bind
          (adaptiveServerToSeedDistinguisher (base n) (build n) advBundle)) ≤ ε n r) :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun n => (base n).ofSeed (realSeed n) (build n))
      (adaptiveIdealGame sim) Within ε := by
  intro n r advBundle hw
  rw [adaptiveRealGame, adaptiveIdealGame,
    ← hpriv n advBundle.St advBundle.adv advBundle.db advBundle.k advBundle.st₀]
  simpa only [eval_adaptiveServerToSeedDistinguisher, adaptiveRealGame] using hred n r advBundle hw

section PianoSeed

open Piano

/-- Preprocessing table bundle `(primarySets, replOffsets, backupSets)` for `pianoIdealScheme`. -/
structure PianoTable (M₁ M₂ : ℕ) (Chunk Offset : Type) : Type where
  /-- Primary hint index sets per chunk and offset. -/
  primarySets : Fin M₁ → Chunk → Offset
  /-- Replacement offsets for online updates. -/
  replOffsets : Chunk → Fin M₂ → Offset
  /-- Backup hint index sets per chunk and offset. -/
  backupSets : Chunk → Fin M₂ → Chunk → Offset

/-- Uniform table sampler matching `pianoIdealScheme`'s preprocessing distribution. -/
noncomputable def uniformPianoTable (M₁ M₂ : ℕ) (Chunk Offset : Type)
    [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [Nonempty Offset] :
    ProbComp (PianoTable M₁ M₂ Chunk Offset) := do
  let primarySets ← ProbComp.uniform (Fin M₁ → Chunk → Offset)
  let replOffsets ← ProbComp.uniform (Chunk → Fin M₂ → Offset)
  let backupSets ← ProbComp.uniform (Chunk → Fin M₂ → Chunk → Offset)
  pure ⟨primarySets, replOffsets, backupSets⟩

/-- Variant of `pianoIdealScheme` whose preprocessing tables `(primarySets, replOffsets,
backupSets)` are drawn from an arbitrary table distribution `tableDist` (such as a PRF-keyed
expansion). -/
noncomputable def pianoWithTables (M₁ M₂ : ℕ) (Chunk Offset : Type) [Fintype Chunk]
    [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset]
    (tableDist : ProbComp (PianoTable M₁ M₂ Chunk Offset)) :
    Scheme (Chunk × Offset) (HintTable M₁ M₂ Chunk Offset)
      (PianoQueryRecord M₁ Chunk Offset) (Chunk → Offset) Bool :=
  (pianoIdealScheme M₁ M₂ Chunk Offset).ofSeed tableDist
    fun db tbl => streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets

/-- With uniform table sampling, `pianoWithTables` equals `pianoIdealScheme` in adaptive server
views and is therefore perfectly private. -/
theorem isPerfectlyPrivateWith_pianoWithTables_uniform (M₁ M₂ : ℕ) (Chunk Offset : Type)
    [Fintype Chunk] [DecidableEq Chunk] [Fintype Offset] [DecidableEq Offset] [Nonempty Offset] :
    (pianoWithTables M₁ M₂ Chunk Offset
      (uniformPianoTable M₁ M₂ Chunk Offset)).IsPerfectlyPrivateWith
      (ProbComp.uniform (Chunk → Offset)) := by
  intro St adv db k st₀
  have hpre :
      ProbComp.eval ((pianoWithTables M₁ M₂ Chunk Offset
          (uniformPianoTable M₁ M₂ Chunk Offset)).preprocess db) =
        ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).preprocess db) := by
    simp only [pianoWithTables, Scheme.ofSeed, uniformPianoTable, pianoIdealScheme,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
  have hreal :
      ProbComp.eval ((pianoWithTables M₁ M₂ Chunk Offset
          (uniformPianoTable M₁ M₂ Chunk Offset)).realAdaptiveView adv db k st₀) =
        ProbComp.eval ((pianoIdealScheme M₁ M₂ Chunk Offset).realAdaptiveView adv db k st₀) := by
    rw [Scheme.realAdaptiveView, Scheme.realAdaptiveView, ProbComp.eval_bind, ProbComp.eval_bind,
      hpre]
    simp only [pianoWithTables, Scheme.realAdaptiveFrom_ofSeed]
  rw [hreal]
  exact isPerfectlyPrivateWith_pianoIdealScheme St adv db k st₀

/-- Step helper (#5285, #11120): reduces concrete adaptive privacy of `pianoWithTables` under an
arbitrary table sampler `tableDist` (e.g., PRF-generated tables) to the seed-table distinguishing
advantage against `uniformPianoTable` (#6041, Theorems 3.2 and C.1). Leaves asymptotic
`PseudorandomFunction` key-schedule packaging outside this helper. -/
theorem pianoWithTables_privacyAdvantage_le_of_reduction_le {Resource : Type}
    (M₁ M₂ : ℕ → ℕ) (Chunk Offset : ℕ → Type)
    [∀ n, Fintype (Chunk n)] [∀ n, DecidableEq (Chunk n)]
    [∀ n, Fintype (Offset n)] [∀ n, DecidableEq (Offset n)] [∀ n, Nonempty (Offset n)]
    (tableDist : ∀ n, ProbComp (PianoTable (M₁ n) (M₂ n) (Chunk n) (Offset n)))
    (Within : ℕ → Resource → Prop) (ε : ℕ → Resource → ℝ≥0)
    (db : ∀ n, Chunk n × Offset n → Bool) (St : ℕ → Type)
    (adv : ∀ n, AdaptiveServer (Chunk n × Offset n) (Chunk n → Offset n) Bool (St n))
    (finalize : ∀ n, St n → Bool) (k : ℕ → ℕ) (st₀ : ∀ n, St n)
    (hred : ∀ n r, Within n r →
      Game.advantage
        ((ProbComp.eval (tableDist n)).bind fun tbl =>
          (ProbComp.eval ((pianoIdealScheme (M₁ n) (M₂ n) (Chunk n) (Offset n)).realAdaptiveFrom
            (adv n) (k n)
            (streamPreprocess (db n) tbl.primarySets tbl.replOffsets tbl.backupSets) (st₀ n))).map
            (finalize n))
        ((ProbComp.eval (uniformPianoTable (M₁ n) (M₂ n) (Chunk n) (Offset n))).bind fun tbl =>
          (ProbComp.eval ((pianoIdealScheme (M₁ n) (M₂ n) (Chunk n) (Offset n)).realAdaptiveFrom
            (adv n) (k n)
            (streamPreprocess (db n) tbl.primarySets tbl.replOffsets tbl.backupSets) (st₀ n))).map
            (finalize n)) ≤ ε n r) :
    ∀ n r, Within n r →
      (pianoWithTables (M₁ n) (M₂ n) (Chunk n) (Offset n) (tableDist n)).privacyAdvantage
        (ProbComp.uniform (Chunk n → Offset n)) (adv n) (finalize n) (db n) (k n) (st₀ n) ≤
        ε n r := by
  intro n r hw
  have hpriv := isPerfectlyPrivateWith_pianoWithTables_uniform (M₁ n) (M₂ n) (Chunk n) (Offset n)
  rw [Scheme.privacyAdvantage, ← hpriv (St n) (adv n) (db n) (k n) (st₀ n)]
  have heq (sampler : ProbComp (PianoTable (M₁ n) (M₂ n) (Chunk n) (Offset n))) :
      (ProbComp.eval ((pianoWithTables (M₁ n) (M₂ n) (Chunk n) (Offset n)
          sampler).realAdaptiveView (adv n) (db n) (k n) (st₀ n))).map (finalize n) =
        (ProbComp.eval sampler).bind fun tbl =>
          (ProbComp.eval ((pianoIdealScheme (M₁ n) (M₂ n) (Chunk n) (Offset n)).realAdaptiveFrom
            (adv n) (k n)
            (streamPreprocess (db n) tbl.primarySets tbl.replOffsets tbl.backupSets) (st₀ n))).map
            (finalize n) := by
    rw [pianoWithTables, Scheme.realAdaptiveView]
    simp_rw [Scheme.realAdaptiveFrom_ofSeed]
    simp only [Scheme.ofSeed, ProbComp.eval_map, ProbComp.eval_bind, PMF.bind_map, PMF.map_bind,
      Function.comp_def]
  rw [heq (tableDist n), heq (uniformPianoTable (M₁ n) (M₂ n) (Chunk n) (Offset n))]
  exact hred n r hw

end PianoSeed

end Cslib.Crypto.Protocols.PIR.Preprocessing
