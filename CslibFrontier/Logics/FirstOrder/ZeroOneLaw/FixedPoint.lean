/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.OperatorEmbedding
public import CslibFrontier.Logics.FirstOrder.ZeroOneLaw.Infinitary

/-!
# The Kolaitis–Vardi `0-1` laws for `FO(DTC)`, `FO(TC)`, `FO(LFP)`, and `FO(PFP)`

Combining the syntax-determined embeddings of `FO(DTC)`, `FO(TC)`, `FO(LFP)`, and `FO(PFP)` into
`L^k_{∞ω}` (`CslibFrontier.Logics.FirstOrder.FiniteVariable.OperatorEmbedding`) with the
`L^k_{∞ω}` `0-1` law (`CslibFrontier.Logics.FirstOrder.ZeroOneLaw.Infinitary`) immediately yields
the Kolaitis–Vardi (1992) `0-1` laws ([KolaitisVardi1992]) for all four logics:

1. **Simple graphs (`G(Fin n, p)` for constant `0 < p < 1`, and `G(n, 1/2)`).** For every closed
   sentence `φ` of `FO(DTC)`, `FO(TC)`, `FO(LFP)`, or `FO(PFP)` in `Language.graph`, the
   probability that `G(Fin n, p)` satisfies `φ` converges to `0` or to `1` as `n → ∞`, and the
   limit is independent of `p` (matching `G(n, 1/2)`). For `FO(PFP)`, `FO(TC)`, and `FO(DTC)`—whose
   `L^k_{∞ω}` embeddings preserve truth on infinite structures as well—the limit is `1` if and only
   if `φ` holds in the Rado graph.
2. **Finite relational vocabularies (`bernoulliStructure p n` and `uniformStructure n`).** Over any
   finite relational language `L` without nullary relation symbols, for constant probabilities
   `0 < p R < 1` per relation symbol and every closed sentence `φ` of `FO(DTC)`, `FO(TC)`,
   `FO(LFP)`, or `FO(PFP)`, the probability that `bernoulliStructure p n` (and in particular
   `uniformStructure n`) satisfies `φ` converges to `0` or to `1`, independently of `p`. For
   `FO(PFP)`, `FO(TC)`, and `FO(DTC)`, the limit is `1` if and only if `φ` holds in any model of
   `Relational.extensionTheory L`.

For `FO(LFP)`, the finite-model equivalence `PFP.realize_lfp_eq_pfp` equates `LFP` satisfaction
with `PFP` satisfaction on every `Fin n`, so the `0-1` law and `p`-independence follow directly
without assuming anything about transfinite `LFP` stages on infinite structures (the limit is `1`
iff the underlying raw sentence holds under `PFP.interpretation` on the Rado graph / model of
`extensionTheory L`).

## Main results

* `Cslib.Logic.FO.graph.binomialRandom_pfp_zero_one_law`,
  `Cslib.Logic.FO.graph.binomialRandom_lfp_zero_one_law`,
  `Cslib.Logic.FO.graph.binomialRandom_tc_zero_one_law`,
  `Cslib.Logic.FO.graph.binomialRandom_dtc_zero_one_law`: `0-1` laws on `G(Fin n, p)` (`0 < p < 1`).
* `Cslib.Logic.FO.graph.randomGraph_pfp_zero_one_law`,
  `Cslib.Logic.FO.graph.randomGraph_lfp_zero_one_law`,
  `Cslib.Logic.FO.graph.randomGraph_tc_zero_one_law`,
  `Cslib.Logic.FO.graph.randomGraph_dtc_zero_one_law`: `0-1` laws on `G(n, 1/2)`.
* `Cslib.Logic.FO.graph.tendsto_binomialRandom_real_pfp_one_iff_radoGraph`,
  `Cslib.Logic.FO.graph.tendsto_binomialRandom_real_tc_one_iff_radoGraph`,
  `Cslib.Logic.FO.graph.tendsto_binomialRandom_real_dtc_one_iff_radoGraph`: Rado-graph
  characterizations (with matching `zero_iff` forms) of the almost-sure theories of `FO(PFP)`,
  `FO(TC)`, and `FO(DTC)`.
* `Cslib.Logic.FO.graph.tendsto_binomialRandom_real_pfp_one_iff_tendsto_randomGraphProb`,
  `Cslib.Logic.FO.graph.tendsto_binomialRandom_real_lfp_one_iff_tendsto_randomGraphProb`,
  `Cslib.Logic.FO.graph.tendsto_binomialRandom_real_tc_one_iff_tendsto_randomGraphProb`,
  `Cslib.Logic.FO.graph.tendsto_binomialRandom_real_dtc_one_iff_tendsto_randomGraphProb`:
  independence of constant edge probability `p ∈ (0, 1)`.
* `Cslib.Logic.FO.Relational.bernoulliStructure_pfp_zero_one_law`,
  `Cslib.Logic.FO.Relational.bernoulliStructure_lfp_zero_one_law`,
  `Cslib.Logic.FO.Relational.bernoulliStructure_tc_zero_one_law`,
  `Cslib.Logic.FO.Relational.bernoulliStructure_dtc_zero_one_law`: `0-1` laws over arbitrary
  finite relational vocabularies without nullary relation symbols (with matching
  `uniformStructure_*`, `p`-independence, and `extensionTheory` model characterizations).

## References

* [P. G. Kolaitis and M. Y. Vardi, *Infinitary logic and 0-1 laws*][KolaitisVardi1992].
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Chapters 11–12.
-/

public section

universe u v

open FirstOrder Language Structure MeasureTheory ProbabilityTheory unitInterval Filter
open scoped SimpleGraph

namespace Cslib.Logic.FO

/-! ### Simple graphs: `G(Fin n, p)` and `G(n, 1/2)` -/

namespace graph

private theorem binomialRandom_eventuallyEq_infinitary (p : I) {k : ℕ}
    {ψ : FiniteVariable.InfinitaryFormula.{0, 0, 0} Language.graph k} (hψ : ψ.freeVars = ∅)
    (P : ∀ n, SimpleGraph (Fin n) → Prop)
    (hP : ∀ n (a : Fin k → Fin n) (G : SimpleGraph (Fin n)),
      (letI := G.structure; ψ.Realize a) ↔ P n G) :
    (fun n => G(Fin n, p).real {G | SatisfiesInfinitary G ψ}) =ᶠ[atTop]
      fun n => G(Fin n, p).real {G | P n G} := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  ext G
  exact (satisfiesInfinitary_iff_realize G hψ (fun _ => ⟨0, hn⟩)).trans (hP n _ G)

private theorem randomGraphProb_eventuallyEq_infinitary {k : ℕ}
    {ψ : FiniteVariable.InfinitaryFormula.{0, 0, 0} Language.graph k} (hψ : ψ.freeVars = ∅)
    (P : ∀ n, SimpleGraph (Fin n) → Prop)
    (hP : ∀ n (a : Fin k → Fin n) (G : SimpleGraph (Fin n)),
      (letI := G.structure; ψ.Realize a) ↔ P n G) :
    (fun n => randomGraphProb n fun G => SatisfiesInfinitary G ψ) =ᶠ[atTop]
      fun n => randomGraphProb n (P n) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine congrArg (randomGraphProb n) (funext fun G => propext ?_)
  exact (satisfiesInfinitary_iff_realize G hψ (fun _ => ⟨0, hn⟩)).trans (hP n _ G)

private theorem pfp_eq_inf (p : I) (φ : PFP.Formula Language.graph [] Empty) :
    (fun n => G(Fin n, p).real {G | SatisfiesInfinitary G (PFP.toInfinitarySentence.{0} φ)})
      =ᶠ[atTop] fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim} :=
  binomialRandom_eventuallyEq_infinitary p (PFP.freeVars_toInfinitarySentence φ) _
    fun _ a G => by let _ := G.structure; exact PFP.realize_toInfinitarySentence φ a

private theorem lfp_eq_inf (p : I) (φ : LFP.Formula Language.graph [] Empty) :
    (fun n => G(Fin n, p).real {G | SatisfiesInfinitary G (LFP.toInfinitarySentence.{0} φ)})
      =ᶠ[atTop] fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim} :=
  binomialRandom_eventuallyEq_infinitary p (LFP.freeVars_toInfinitarySentence φ) _
    fun _ a G => by let _ := G.structure; exact LFP.realize_toInfinitarySentence φ a

private theorem tc_eq_inf (p : I) (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    (fun n => G(Fin n, p).real {G | SatisfiesInfinitary G (TC.toInfinitarySentence.{0} φ)})
      =ᶠ[atTop] fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim} :=
  binomialRandom_eventuallyEq_infinitary p (TC.freeVars_toInfinitarySentence φ) _
    fun _ a G => by let _ := G.structure; exact TC.realize_toInfinitarySentence φ a

private theorem dtc_eq_inf (p : I) (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    (fun n => G(Fin n, p).real {G | SatisfiesInfinitary G (DTC.toInfinitarySentence.{0} φ)})
      =ᶠ[atTop] fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim} :=
  binomialRandom_eventuallyEq_infinitary p (DTC.freeVars_toInfinitarySentence φ) _
    fun _ a G => by let _ := G.structure; exact DTC.realize_toInfinitarySentence φ a

private theorem pfp_eq_inf_rg (φ : PFP.Formula Language.graph [] Empty) :
    (fun n => randomGraphProb n fun G => SatisfiesInfinitary G (PFP.toInfinitarySentence.{0} φ))
      =ᶠ[atTop] fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim :=
  randomGraphProb_eventuallyEq_infinitary (PFP.freeVars_toInfinitarySentence φ) _
    fun _ a G => by let _ := G.structure; exact PFP.realize_toInfinitarySentence φ a

private theorem lfp_eq_inf_rg (φ : LFP.Formula Language.graph [] Empty) :
    (fun n => randomGraphProb n fun G => SatisfiesInfinitary G (LFP.toInfinitarySentence.{0} φ))
      =ᶠ[atTop] fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim :=
  randomGraphProb_eventuallyEq_infinitary (LFP.freeVars_toInfinitarySentence φ) _
    fun _ a G => by let _ := G.structure; exact LFP.realize_toInfinitarySentence φ a

private theorem tc_eq_inf_rg (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    (fun n => randomGraphProb n fun G => SatisfiesInfinitary G (TC.toInfinitarySentence.{0} φ))
      =ᶠ[atTop] fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim :=
  randomGraphProb_eventuallyEq_infinitary (TC.freeVars_toInfinitarySentence φ) _
    fun _ a G => by let _ := G.structure; exact TC.realize_toInfinitarySentence φ a

private theorem dtc_eq_inf_rg (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    (fun n => randomGraphProb n fun G => SatisfiesInfinitary G (DTC.toInfinitarySentence.{0} φ))
      =ᶠ[atTop] fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim :=
  randomGraphProb_eventuallyEq_infinitary (DTC.freeVars_toInfinitarySentence φ) _
    fun _ a G => by let _ := G.structure; exact DTC.realize_toInfinitarySentence φ a

/-! #### `FO(PFP)` on random graphs -/

/-- **Kolaitis–Vardi `0-1` law for `FO(PFP)` on `G(Fin n, p)`** ([KolaitisVardi1992]). -/
theorem binomialRandom_pfp_zero_one_law {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (φ : PFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 0) ∨
      Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 1) :=
  (binomialRandom_infinitary_zero_one_law hp0 hp1
    (PFP.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (pfp_eq_inf p φ)) (fun h => h.congr' (pfp_eq_inf p φ))

/-- **Kolaitis–Vardi `0-1` law for `FO(PFP)` on `G(n, 1/2)`** ([KolaitisVardi1992]). -/
theorem randomGraph_pfp_zero_one_law (φ : PFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (randomGraph_infinitary_zero_one_law (PFP.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (pfp_eq_inf_rg φ)) (fun h => h.congr' (pfp_eq_inf_rg φ))

/-- A closed `FO(PFP)` sentence holds almost surely in `G(Fin n, p)` (`0 < p < 1`) iff it holds
in the Rado graph (hence independently of `p`). -/
theorem tendsto_binomialRandom_real_pfp_one_iff_radoGraph {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (φ : PFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 1) ↔
      (letI := SimpleGraph.radoGraph.structure;
        φ.Realize (M := ℕ) PFP.interpretation ScopedEnv.empty Empty.elim) := by
  rw [← tendsto_congr' (pfp_eq_inf p φ),
    tendsto_binomialRandom_real_infinitary_one_iff_radoGraph hp0 hp1
      (PFP.freeVars_toInfinitarySentence.{0} φ),
    satisfiesInfinitary_iff_realize SimpleGraph.radoGraph (PFP.freeVars_toInfinitarySentence φ)
      (fun _ => 0)]
  let _ := SimpleGraph.radoGraph.structure
  exact PFP.realize_toInfinitarySentence φ (fun _ => 0)

/-- A closed `FO(PFP)` sentence holds almost never in `G(Fin n, p)` (`0 < p < 1`) iff it fails
in the Rado graph. -/
theorem tendsto_binomialRandom_real_pfp_zero_iff_radoGraph {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (φ : PFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 0) ↔
      ¬(letI := SimpleGraph.radoGraph.structure;
        φ.Realize (M := ℕ) PFP.interpretation ScopedEnv.empty Empty.elim) := by
  rw [← tendsto_congr' (pfp_eq_inf p φ),
    tendsto_binomialRandom_real_infinitary_zero_iff_radoGraph hp0 hp1
      (PFP.freeVars_toInfinitarySentence.{0} φ),
    satisfiesInfinitary_iff_realize SimpleGraph.radoGraph (PFP.freeVars_toInfinitarySentence φ)
      (fun _ => 0)]
  let _ := SimpleGraph.radoGraph.structure
  exact not_congr (PFP.realize_toInfinitarySentence φ (fun _ => 0))

/-- **Independence of `p` for `FO(PFP)` on `G(Fin n, p)`.** -/
theorem tendsto_binomialRandom_real_pfp_one_iff_tendsto_randomGraphProb {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (φ : PFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 1) ↔
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  rw [← tendsto_congr' (pfp_eq_inf p φ), ← tendsto_congr' (pfp_eq_inf_rg φ)]
  exact tendsto_binomialRandom_real_infinitary_one_iff_tendsto_randomGraphProb hp0 hp1
    (PFP.freeVars_toInfinitarySentence.{0} φ)

/-! #### `FO(LFP)` on random graphs -/

/-- **Kolaitis–Vardi `0-1` law for `FO(LFP)` on `G(Fin n, p)`** ([KolaitisVardi1992]). -/
theorem binomialRandom_lfp_zero_one_law {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (φ : LFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim})
        atTop (nhds 0) ∨
      Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim})
        atTop (nhds 1) :=
  (binomialRandom_infinitary_zero_one_law hp0 hp1
    (LFP.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (lfp_eq_inf p φ)) (fun h => h.congr' (lfp_eq_inf p φ))

/-- **Kolaitis–Vardi `0-1` law for `FO(LFP)` on `G(n, 1/2)`** ([KolaitisVardi1992]). -/
theorem randomGraph_lfp_zero_one_law (φ : LFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (randomGraph_infinitary_zero_one_law (LFP.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (lfp_eq_inf_rg φ)) (fun h => h.congr' (lfp_eq_inf_rg φ))

/-- **Independence of `p` for `FO(LFP)` on `G(Fin n, p)`.** -/
theorem tendsto_binomialRandom_real_lfp_one_iff_tendsto_randomGraphProb {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (φ : LFP.Formula Language.graph [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim})
        atTop (nhds 1) ↔
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  rw [← tendsto_congr' (lfp_eq_inf p φ), ← tendsto_congr' (lfp_eq_inf_rg φ)]
  exact tendsto_binomialRandom_real_infinitary_one_iff_tendsto_randomGraphProb hp0 hp1
    (LFP.freeVars_toInfinitarySentence.{0} φ)

/-! #### `FO(TC)` on random graphs -/

/-- **Kolaitis–Vardi `0-1` law for `FO(TC)` on `G(Fin n, p)`** ([KolaitisVardi1992]). -/
theorem binomialRandom_tc_zero_one_law {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 0) ∨
      Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 1) :=
  (binomialRandom_infinitary_zero_one_law hp0 hp1
    (TC.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (tc_eq_inf p φ)) (fun h => h.congr' (tc_eq_inf p φ))

/-- **Kolaitis–Vardi `0-1` law for `FO(TC)` on `G(n, 1/2)`** ([KolaitisVardi1992]). -/
theorem randomGraph_tc_zero_one_law (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (randomGraph_infinitary_zero_one_law (TC.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (tc_eq_inf_rg φ)) (fun h => h.congr' (tc_eq_inf_rg φ))

/-- A closed `FO(TC)` sentence holds almost surely in `G(Fin n, p)` (`0 < p < 1`) iff it holds
in the Rado graph (hence independently of `p`). -/
theorem tendsto_binomialRandom_real_tc_one_iff_radoGraph {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 1) ↔
      (letI := SimpleGraph.radoGraph.structure;
        φ.Realize (M := ℕ) TC.interpretation ScopedEnv.empty Empty.elim) := by
  rw [← tendsto_congr' (tc_eq_inf p φ),
    tendsto_binomialRandom_real_infinitary_one_iff_radoGraph hp0 hp1
      (TC.freeVars_toInfinitarySentence.{0} φ),
    satisfiesInfinitary_iff_realize SimpleGraph.radoGraph (TC.freeVars_toInfinitarySentence φ)
      (fun _ => 0)]
  let _ := SimpleGraph.radoGraph.structure
  exact TC.realize_toInfinitarySentence φ (fun _ => 0)

/-- A closed `FO(TC)` sentence holds almost never in `G(Fin n, p)` (`0 < p < 1`) iff it fails
in the Rado graph. -/
theorem tendsto_binomialRandom_real_tc_zero_iff_radoGraph {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 0) ↔
      ¬(letI := SimpleGraph.radoGraph.structure;
        φ.Realize (M := ℕ) TC.interpretation ScopedEnv.empty Empty.elim) := by
  rw [← tendsto_congr' (tc_eq_inf p φ),
    tendsto_binomialRandom_real_infinitary_zero_iff_radoGraph hp0 hp1
      (TC.freeVars_toInfinitarySentence.{0} φ),
    satisfiesInfinitary_iff_realize SimpleGraph.radoGraph (TC.freeVars_toInfinitarySentence φ)
      (fun _ => 0)]
  let _ := SimpleGraph.radoGraph.structure
  exact not_congr (TC.realize_toInfinitarySentence φ (fun _ => 0))

/-- **Independence of `p` for `FO(TC)` on `G(Fin n, p)`.** -/
theorem tendsto_binomialRandom_real_tc_one_iff_tendsto_randomGraphProb {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 1) ↔
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  rw [← tendsto_congr' (tc_eq_inf p φ), ← tendsto_congr' (tc_eq_inf_rg φ)]
  exact tendsto_binomialRandom_real_infinitary_one_iff_tendsto_randomGraphProb hp0 hp1
    (TC.freeVars_toInfinitarySentence.{0} φ)

/-! #### `FO(DTC)` on random graphs -/

/-- **Kolaitis–Vardi `0-1` law for `FO(DTC)` on `G(Fin n, p)`** ([KolaitisVardi1992]). -/
theorem binomialRandom_dtc_zero_one_law {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 0) ∨
      Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 1) :=
  (binomialRandom_infinitary_zero_one_law hp0 hp1
    (DTC.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (dtc_eq_inf p φ)) (fun h => h.congr' (dtc_eq_inf p φ))

/-- **Kolaitis–Vardi `0-1` law for `FO(DTC)` on `G(n, 1/2)`** ([KolaitisVardi1992]). -/
theorem randomGraph_dtc_zero_one_law (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (randomGraph_infinitary_zero_one_law (DTC.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (dtc_eq_inf_rg φ)) (fun h => h.congr' (dtc_eq_inf_rg φ))

/-- A closed `FO(DTC)` sentence holds almost surely in `G(Fin n, p)` (`0 < p < 1`) iff it holds
in the Rado graph (hence independently of `p`). -/
theorem tendsto_binomialRandom_real_dtc_one_iff_radoGraph {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 1) ↔
      (letI := SimpleGraph.radoGraph.structure;
        φ.Realize (M := ℕ) DTC.interpretation ScopedEnv.empty Empty.elim) := by
  rw [← tendsto_congr' (dtc_eq_inf p φ),
    tendsto_binomialRandom_real_infinitary_one_iff_radoGraph hp0 hp1
      (DTC.freeVars_toInfinitarySentence.{0} φ),
    satisfiesInfinitary_iff_realize SimpleGraph.radoGraph (DTC.freeVars_toInfinitarySentence φ)
      (fun _ => 0)]
  let _ := SimpleGraph.radoGraph.structure
  exact DTC.realize_toInfinitarySentence φ (fun _ => 0)

/-- A closed `FO(DTC)` sentence holds almost never in `G(Fin n, p)` (`0 < p < 1`) iff it fails
in the Rado graph. -/
theorem tendsto_binomialRandom_real_dtc_zero_iff_radoGraph {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 0) ↔
      ¬(letI := SimpleGraph.radoGraph.structure;
        φ.Realize (M := ℕ) DTC.interpretation ScopedEnv.empty Empty.elim) := by
  rw [← tendsto_congr' (dtc_eq_inf p φ),
    tendsto_binomialRandom_real_infinitary_zero_iff_radoGraph hp0 hp1
      (DTC.freeVars_toInfinitarySentence.{0} φ),
    satisfiesInfinitary_iff_realize SimpleGraph.radoGraph (DTC.freeVars_toInfinitarySentence φ)
      (fun _ => 0)]
  let _ := SimpleGraph.radoGraph.structure
  exact not_congr (DTC.realize_toInfinitarySentence φ (fun _ => 0))

/-- **Independence of `p` for `FO(DTC)` on `G(Fin n, p)`.** -/
theorem tendsto_binomialRandom_real_dtc_one_iff_tendsto_randomGraphProb {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (φ : Operator.Formula Language.graph TC.shape [] Empty) :
    Tendsto (fun n => G(Fin n, p).real
        {G | letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim})
        atTop (nhds 1) ↔
      Tendsto (fun n => randomGraphProb n fun G =>
        letI := G.structure;
          φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  rw [← tendsto_congr' (dtc_eq_inf p φ), ← tendsto_congr' (dtc_eq_inf_rg φ)]
  exact tendsto_binomialRandom_real_infinitary_one_iff_tendsto_randomGraphProb hp0 hp1
    (DTC.freeVars_toInfinitarySentence.{0} φ)

end graph

/-! ### Finite relational vocabularies (`bernoulliStructure` and `uniformStructure`) -/

namespace Relational

section FiniteRelational

variable {L : Language.{u, v}} [L.IsRelational] [Finite (Σ l, L.Relations l)]
  [IsEmpty (L.Relations 0)]

omit [L.IsRelational] [Finite (Σ l, L.Relations l)] [IsEmpty (L.Relations 0)] in
private theorem structProb_eventuallyEq_infinitary (μ : ∀ n, PMF (L.Structure (Fin n))) {k : ℕ}
    {ψ : FiniteVariable.InfinitaryFormula.{0, u, v} L k} (hψ : ψ.freeVars = ∅)
    (P : ∀ n, L.Structure (Fin n) → Prop)
    (hP : ∀ n (a : Fin k → Fin n) (S : L.Structure (Fin n)),
      (letI := S; ψ.Realize a) ↔ P n S) :
    (fun n => infinitaryProb (μ n) ψ) =ᶠ[atTop] fun n => structProb (μ n) (P n) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [infinitaryProb_def]
  refine congrArg (structProb (μ n)) (funext fun S => propext ?_)
  let _ := S
  exact (realizeInfinitary_iff_realize hψ (fun _ => ⟨0, hn⟩)).trans (hP n _ S)

omit [Finite (Σ l, L.Relations l)] [IsEmpty (L.Relations 0)] in
private theorem pfp_eq_inf (μ : ∀ n, PMF (L.Structure (Fin n))) (φ : PFP.Formula L [] Empty) :
    (fun n => infinitaryProb (μ n) (PFP.toInfinitarySentence.{0} φ)) =ᶠ[atTop]
      fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim :=
  structProb_eventuallyEq_infinitary μ (PFP.freeVars_toInfinitarySentence φ) _
    fun _ a S => by let _ := S; exact PFP.realize_toInfinitarySentence φ a

omit [Finite (Σ l, L.Relations l)] [IsEmpty (L.Relations 0)] in
private theorem lfp_eq_inf (μ : ∀ n, PMF (L.Structure (Fin n))) (φ : LFP.Formula L [] Empty) :
    (fun n => infinitaryProb (μ n) (LFP.toInfinitarySentence.{0} φ)) =ᶠ[atTop]
      fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim :=
  structProb_eventuallyEq_infinitary μ (LFP.freeVars_toInfinitarySentence φ) _
    fun _ a S => by let _ := S; exact LFP.realize_toInfinitarySentence φ a

omit [Finite (Σ l, L.Relations l)] [IsEmpty (L.Relations 0)] in
private theorem tc_eq_inf (μ : ∀ n, PMF (L.Structure (Fin n)))
    (φ : Operator.Formula L TC.shape [] Empty) :
    (fun n => infinitaryProb (μ n) (TC.toInfinitarySentence.{0} φ)) =ᶠ[atTop]
      fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim :=
  structProb_eventuallyEq_infinitary μ (TC.freeVars_toInfinitarySentence φ) _
    fun _ a S => by let _ := S; exact TC.realize_toInfinitarySentence φ a

omit [Finite (Σ l, L.Relations l)] [IsEmpty (L.Relations 0)] in
private theorem dtc_eq_inf (μ : ∀ n, PMF (L.Structure (Fin n)))
    (φ : Operator.Formula L TC.shape [] Empty) :
    (fun n => infinitaryProb (μ n) (DTC.toInfinitarySentence.{0} φ)) =ᶠ[atTop]
      fun n => structProb (μ n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim :=
  structProb_eventuallyEq_infinitary μ (DTC.freeVars_toInfinitarySentence φ) _
    fun _ a S => by let _ := S; exact DTC.realize_toInfinitarySentence φ a

/-! #### `FO(PFP)` on random relational structures -/

/-- **Kolaitis–Vardi `0-1` law for `FO(PFP)` on `bernoulliStructure p n`**
([KolaitisVardi1992]). -/
theorem bernoulliStructure_pfp_zero_one_law {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : PFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (bernoulliStructure_infinitary_zero_one_law hp (PFP.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (pfp_eq_inf _ φ)) (fun h => h.congr' (pfp_eq_inf _ φ))

/-- **Kolaitis–Vardi `0-1` law for `FO(PFP)` on `uniformStructure n`** ([KolaitisVardi1992]). -/
theorem uniformStructure_pfp_zero_one_law (φ : PFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (uniformStructure_infinitary_zero_one_law (PFP.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (pfp_eq_inf _ φ)) (fun h => h.congr' (pfp_eq_inf _ φ))

/-- A closed `FO(PFP)` sentence holds almost surely in `bernoulliStructure p n` (`0 < p R < 1`)
iff it holds in any model `M₀` of `extensionTheory L`. -/
theorem tendsto_bernoulliStructure_pfp_one_iff_model {M₀ : Type*} [L.Structure M₀]
    [M₀ ⊨ extensionTheory L] {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : PFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      φ.Realize (M := M₀) PFP.interpretation ScopedEnv.empty Empty.elim := by
  have : Infinite M₀ := infinite_of_model_extensionTheory (L := L)
  rw [← tendsto_congr' (pfp_eq_inf _ φ),
    tendsto_infinitaryProb_bernoulliStructure_one_iff_model (M₀ := M₀) hp
      (PFP.freeVars_toInfinitarySentence.{0} φ),
    realizeInfinitary_iff_realize (PFP.freeVars_toInfinitarySentence φ)
      (fun _ => Classical.arbitrary M₀)]
  exact PFP.realize_toInfinitarySentence φ _

/-- A closed `FO(PFP)` sentence holds almost never in `bernoulliStructure p n` (`0 < p R < 1`)
iff it fails in any model `M₀` of `extensionTheory L`. -/
theorem tendsto_bernoulliStructure_pfp_zero_iff_model {M₀ : Type*} [L.Structure M₀]
    [M₀ ⊨ extensionTheory L] {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : PFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ↔
      ¬φ.Realize (M := M₀) PFP.interpretation ScopedEnv.empty Empty.elim := by
  have : Infinite M₀ := infinite_of_model_extensionTheory (L := L)
  rw [← tendsto_congr' (pfp_eq_inf _ φ),
    tendsto_infinitaryProb_bernoulliStructure_zero_iff_model (M₀ := M₀) hp
      (PFP.freeVars_toInfinitarySentence.{0} φ),
    realizeInfinitary_iff_realize (PFP.freeVars_toInfinitarySentence φ)
      (fun _ => Classical.arbitrary M₀)]
  exact not_congr (PFP.realize_toInfinitarySentence φ _)

/-- **Independence of `p` for `FO(PFP)` on `bernoulliStructure p n`.** -/
theorem tendsto_bernoulliStructure_pfp_one_iff_uniformStructure {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : PFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) PFP.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  rw [← tendsto_congr' (pfp_eq_inf _ φ), ← tendsto_congr' (pfp_eq_inf _ φ)]
  exact tendsto_infinitaryProb_bernoulliStructure_one_iff_uniformStructure hp
    (PFP.freeVars_toInfinitarySentence.{0} φ)

/-! #### `FO(LFP)` on random relational structures -/

/-- **Kolaitis–Vardi `0-1` law for `FO(LFP)` on `bernoulliStructure p n`**
([KolaitisVardi1992]). -/
theorem bernoulliStructure_lfp_zero_one_law {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : LFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (bernoulliStructure_infinitary_zero_one_law hp (LFP.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (lfp_eq_inf _ φ)) (fun h => h.congr' (lfp_eq_inf _ φ))

/-- **Kolaitis–Vardi `0-1` law for `FO(LFP)` on `uniformStructure n`** ([KolaitisVardi1992]). -/
theorem uniformStructure_lfp_zero_one_law (φ : LFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (uniformStructure_infinitary_zero_one_law (LFP.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (lfp_eq_inf _ φ)) (fun h => h.congr' (lfp_eq_inf _ φ))

/-- **Independence of `p` for `FO(LFP)` on `bernoulliStructure p n`.** -/
theorem tendsto_bernoulliStructure_lfp_one_iff_uniformStructure {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : LFP.Formula L [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  rw [← tendsto_congr' (lfp_eq_inf _ φ), ← tendsto_congr' (lfp_eq_inf _ φ)]
  exact tendsto_infinitaryProb_bernoulliStructure_one_iff_uniformStructure hp
    (LFP.freeVars_toInfinitarySentence.{0} φ)

/-! #### `FO(TC)` on random relational structures -/

/-- **Kolaitis–Vardi `0-1` law for `FO(TC)` on `bernoulliStructure p n`**
([KolaitisVardi1992]). -/
theorem bernoulliStructure_tc_zero_one_law {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (bernoulliStructure_infinitary_zero_one_law hp (TC.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (tc_eq_inf _ φ)) (fun h => h.congr' (tc_eq_inf _ φ))

/-- **Kolaitis–Vardi `0-1` law for `FO(TC)` on `uniformStructure n`** ([KolaitisVardi1992]). -/
theorem uniformStructure_tc_zero_one_law (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (uniformStructure_infinitary_zero_one_law (TC.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (tc_eq_inf _ φ)) (fun h => h.congr' (tc_eq_inf _ φ))

/-- A closed `FO(TC)` sentence holds almost surely in `bernoulliStructure p n` (`0 < p R < 1`)
iff it holds in any model `M₀` of `extensionTheory L`. -/
theorem tendsto_bernoulliStructure_tc_one_iff_model {M₀ : Type*} [L.Structure M₀]
    [M₀ ⊨ extensionTheory L] {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      φ.Realize (M := M₀) TC.interpretation ScopedEnv.empty Empty.elim := by
  have : Infinite M₀ := infinite_of_model_extensionTheory (L := L)
  rw [← tendsto_congr' (tc_eq_inf _ φ),
    tendsto_infinitaryProb_bernoulliStructure_one_iff_model (M₀ := M₀) hp
      (TC.freeVars_toInfinitarySentence.{0} φ),
    realizeInfinitary_iff_realize (TC.freeVars_toInfinitarySentence φ)
      (fun _ => Classical.arbitrary M₀)]
  exact TC.realize_toInfinitarySentence φ _

/-- A closed `FO(TC)` sentence holds almost never in `bernoulliStructure p n` (`0 < p R < 1`)
iff it fails in any model `M₀` of `extensionTheory L`. -/
theorem tendsto_bernoulliStructure_tc_zero_iff_model {M₀ : Type*} [L.Structure M₀]
    [M₀ ⊨ extensionTheory L] {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ↔
      ¬φ.Realize (M := M₀) TC.interpretation ScopedEnv.empty Empty.elim := by
  have : Infinite M₀ := infinite_of_model_extensionTheory (L := L)
  rw [← tendsto_congr' (tc_eq_inf _ φ),
    tendsto_infinitaryProb_bernoulliStructure_zero_iff_model (M₀ := M₀) hp
      (TC.freeVars_toInfinitarySentence.{0} φ),
    realizeInfinitary_iff_realize (TC.freeVars_toInfinitarySentence φ)
      (fun _ => Classical.arbitrary M₀)]
  exact not_congr (TC.realize_toInfinitarySentence φ _)

/-- **Independence of `p` for `FO(TC)` on `bernoulliStructure p n`.** -/
theorem tendsto_bernoulliStructure_tc_one_iff_uniformStructure {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) TC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  rw [← tendsto_congr' (tc_eq_inf _ φ), ← tendsto_congr' (tc_eq_inf _ φ)]
  exact tendsto_infinitaryProb_bernoulliStructure_one_iff_uniformStructure hp
    (TC.freeVars_toInfinitarySentence.{0} φ)

/-! #### `FO(DTC)` on random relational structures -/

/-- **Kolaitis–Vardi `0-1` law for `FO(DTC)` on `bernoulliStructure p n`**
([KolaitisVardi1992]). -/
theorem bernoulliStructure_dtc_zero_one_law {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (bernoulliStructure_infinitary_zero_one_law hp (DTC.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (dtc_eq_inf _ φ)) (fun h => h.congr' (dtc_eq_inf _ φ))

/-- **Kolaitis–Vardi `0-1` law for `FO(DTC)` on `uniformStructure n`** ([KolaitisVardi1992]). -/
theorem uniformStructure_dtc_zero_one_law (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ∨
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) :=
  (uniformStructure_infinitary_zero_one_law (DTC.freeVars_toInfinitarySentence.{0} φ)).imp
    (fun h => h.congr' (dtc_eq_inf _ φ)) (fun h => h.congr' (dtc_eq_inf _ φ))

/-- A closed `FO(DTC)` sentence holds almost surely in `bernoulliStructure p n` (`0 < p R < 1`)
iff it holds in any model `M₀` of `extensionTheory L`. -/
theorem tendsto_bernoulliStructure_dtc_one_iff_model {M₀ : Type*} [L.Structure M₀]
    [M₀ ⊨ extensionTheory L] {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      φ.Realize (M := M₀) DTC.interpretation ScopedEnv.empty Empty.elim := by
  have : Infinite M₀ := infinite_of_model_extensionTheory (L := L)
  rw [← tendsto_congr' (dtc_eq_inf _ φ),
    tendsto_infinitaryProb_bernoulliStructure_one_iff_model (M₀ := M₀) hp
      (DTC.freeVars_toInfinitarySentence.{0} φ),
    realizeInfinitary_iff_realize (DTC.freeVars_toInfinitarySentence φ)
      (fun _ => Classical.arbitrary M₀)]
  exact DTC.realize_toInfinitarySentence φ _

/-- A closed `FO(DTC)` sentence holds almost never in `bernoulliStructure p n` (`0 < p R < 1`)
iff it fails in any model `M₀` of `extensionTheory L`. -/
theorem tendsto_bernoulliStructure_dtc_zero_iff_model {M₀ : Type*} [L.Structure M₀]
    [M₀ ⊨ extensionTheory L] {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 0) ↔
      ¬φ.Realize (M := M₀) DTC.interpretation ScopedEnv.empty Empty.elim := by
  have : Infinite M₀ := infinite_of_model_extensionTheory (L := L)
  rw [← tendsto_congr' (dtc_eq_inf _ φ),
    tendsto_infinitaryProb_bernoulliStructure_zero_iff_model (M₀ := M₀) hp
      (DTC.freeVars_toInfinitarySentence.{0} φ),
    realizeInfinitary_iff_realize (DTC.freeVars_toInfinitarySentence φ)
      (fun _ => Classical.arbitrary M₀)]
  exact not_congr (DTC.realize_toInfinitarySentence φ _)

/-- **Independence of `p` for `FO(DTC)` on `bernoulliStructure p n`.** -/
theorem tendsto_bernoulliStructure_dtc_one_iff_uniformStructure {p : (Σ l, L.Relations l) → I}
    (hp : ∀ R, 0 < (p R : ℝ) ∧ (p R : ℝ) < 1) (φ : Operator.Formula L TC.shape [] Empty) :
    Tendsto (fun n => structProb (bernoulliStructure p n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) ↔
      Tendsto (fun n => structProb (uniformStructure (L := L) n) fun S =>
        letI := S; φ.Realize (M := Fin n) DTC.interpretation ScopedEnv.empty Empty.elim)
        atTop (nhds 1) := by
  rw [← tendsto_congr' (dtc_eq_inf _ φ), ← tendsto_congr' (dtc_eq_inf _ φ)]
  exact tendsto_infinitaryProb_bernoulliStructure_one_iff_uniformStructure hp
    (DTC.freeVars_toInfinitarySentence.{0} φ)

end FiniteRelational

end Relational

end Cslib.Logic.FO
