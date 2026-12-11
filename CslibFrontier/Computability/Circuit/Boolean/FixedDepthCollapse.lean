/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0
import CslibFrontier.Computability.Circuit.Boolean.TC0Wires
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.Counting.Space
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EXPEqMA
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.PSPACEinMA
import CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-Depth `TC⁰`, `TC0Wires`, and `ACC⁰` Collapse Theorems

This module formalizes fixed-depth circuit-class collapses from `CircuitEval` membership and their
consequences for `P`, `PSPACE`, and `NEXP` [Williams2014], [BeigelTarui1994], [Vollmer1999],
[ImpagliazzoKabanetsWigderson2002]:

1. **Fixed-depth constant-depth classes (`ConstDepthAt`, `ConstDepthWiresAt`, `TC0Depth`,
   `TC0WiresDepth`, `AC0ModDepth`):**
   `ConstDepthAt I d` (resp. `ConstDepthWiresAt I d`) is the class of Boolean languages decided at
   every input length by circuits over `I` of depth at most `d` and polynomially bounded gate count
   (resp. gate and wire counts). Taking the union over `d : ℕ` recovers `ConstDepth I` and
   `ConstDepthWires I`, and in particular `TC0`, `TC0Wires`, and `AC0Mod m`.
2. **Universal-simulation fixed-depth collapse**
   (`PPoly_subset_constDepthAt_of_circuitEvalLanguage_mem`,
   `PPoly_subset_constDepthWiresAt_of_circuitEvalLanguage_mem`):
   reusing `hardwirePrefix` from `ACC0.UniversalSimulation` (which adds `+ 1` depth, `+ 2` gates,
   and `0` incoming wires for any `Unbounded.signature.Hom σ` preserving
   `Unbounded.interpretation`), if `circuitEvalLanguage` has depth-`d₀` circuits over `I`, then
   every language in `PPoly` lies in `ConstDepthAt I (d₀ + 1)` (resp.
   `ConstDepthWiresAt I (d₀ + 1)`). Specializing to majority and modular gates yields:
   * `circuitEvalLanguage ∈ TC0Depth d₀ → PPoly = TC0Depth (d₀ + 1)` and `TC0 = TC0Depth (d₀ + 1)`;
   * `circuitEvalLanguage ∈ TC0WiresDepth d₀ → PPoly = TC0WiresDepth (d₀ + 1)` and
     `TC0Wires = TC0WiresDepth (d₀ + 1)`;
   * `circuitEvalLanguage ∈ AC0ModDepth m d₀ → PPoly = AC0ModDepth m (d₀ + 1)`.
3. **Depth-hierarchy separation barriers (`P_not_subset_TC0_of_infinite_depth_hierarchy`,
   `P_not_subset_TC0Wires_of_infinite_depth_hierarchy`):**
   an infinite strict depth hierarchy inside `TC⁰` (or `TC0Wires`) implies `P ⊄ TC⁰` (resp.
   `P ⊄ TC0Wires`).
4. **Full `NEXP ⊆ TC⁰` fixed-depth wire-bounded collapse (`NEXP_collapse_of_NEXP_subset_TC0`):**
   combining `TC0_eq_TC0Wires`, `TC0 ⊆ PPoly`, Impagliazzo–Kabanets–Wigderson
   (`NEXP ⊆ P/poly → NEXP = EXP = MA`), `MA ⊆ PP ⊆ PSPACE`, and fixed-depth wire-bounded collapse
   proves that `NEXP ⊆ TC0` (equivalently `NEXP ⊆ TC0Wires`) collapses
   `NEXP = EXP = PSPACE = PP = PH = Σ₂^P = MA` for every instance encoding `enc`, and forces a
   single fixed depth `d*` with `PPoly = TC0WiresDepth d*`, `TC0 = TC0WiresDepth d*`, and
   `NEXP ⊆ TC0WiresDepth d*` (hence also `TC0Depth d*` via `TC0WiresDepth_subset_TC0Depth`).
5. **Yao–Beigel–Tarui uniform-exponent `SYM ∘ AND` collapse
   (`exists_fixed_symAnd_exponent_of_circuitEvalLanguage_mem_ACC0`,
   `PSPACE_collapse_of_PSPACE_subset_ACC0`):**
   if `circuitEvalLanguage ∈ ACC0`, then there is a single uniform exponent `E₀ : ℕ` (independent of
   the language) such that every `L ∈ PPoly` has depth-2 `SymAnd` circuits of fan-in
   `≤ c * (log₂ (n + 2)) ^ E₀` and size `≤ 2 ^ (c * (log₂ (n + 2)) ^ E₀)`.

## Main definitions

* `Cslib.Circuits.Boolean.ConstDepthAt`, `Cslib.Circuits.Boolean.ConstDepthWiresAt`:
  fixed-depth polynomial-gate and polynomial-wire circuit classes.
* `Cslib.Circuits.Boolean.TC0Depth`, `Cslib.Circuits.Boolean.TC0WiresDepth`,
  `Cslib.Circuits.Boolean.AC0ModDepth`: fixed-depth `TC⁰`, wire-bounded `TC⁰`, and `AC⁰[m]`.

## Main results

* `Cslib.Circuits.Boolean.iUnion_TC0Depth`, `Cslib.Circuits.Boolean.iUnion_TC0WiresDepth`,
  `Cslib.Circuits.Boolean.iUnion_AC0ModDepth`: unions over fixed depth recover `TC0`, `TC0Wires`,
  and `AC0Mod m`.
* `Cslib.Circuits.Boolean.PPoly_eq_TC0Depth_of_circuitEvalLanguage_mem`,
  `Cslib.Circuits.Boolean.PPoly_eq_TC0WiresDepth_of_circuitEvalLanguage_mem`,
  `Cslib.Circuits.Boolean.PPoly_eq_AC0ModDepth_of_circuitEvalLanguage_mem`:
  fixed-depth collapse of `P/poly` from `circuitEvalLanguage`.
* `Cslib.Circuits.Boolean.P_not_subset_TC0_of_infinite_depth_hierarchy`,
  `Cslib.Circuits.Boolean.P_not_subset_TC0Wires_of_infinite_depth_hierarchy`:
  strict depth hierarchy implies `P ⊄ TC⁰` / `P ⊄ TC0Wires`.
* `Cslib.Circuits.Boolean.NEXP_collapse_of_NEXP_subset_TC0`:
  full `NEXP = EXP = PSPACE = PP = PH = Σ₂^P = MA` and fixed-depth wire-bounded `TC0WiresDepth d*`
  collapse from `NEXP ⊆ TC0` (via `TC0 = TC0Wires`).
* `Cslib.Circuits.Boolean.exists_fixed_symAnd_exponent_of_circuitEvalLanguage_mem_ACC0`,
  `Cslib.Circuits.Boolean.PSPACE_collapse_of_PSPACE_subset_ACC0`:
  uniform-exponent `SYM ∘ AND` collapse of `P/poly` and `PSPACE ⊆ ACC⁰` collapse.

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
* [R. Beigel, J. Tarui, *On ACC*][BeigelTarui1994]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Fixed-Depth Constant-Depth Circuit Classes -/

/-- Languages decided at every input length by circuits over `I` of depth at most `d` and
polynomially bounded gate count. -/
@[expose] def ConstDepthAt {σ : Signature} (I : Interpretation σ Bool) (d : ℕ) :
    Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧ C.depth ≤ d ∧ C.size ≤ s n}

/-- Languages decided at every input length by circuits over `I` of depth at most `d` and
polynomially bounded gate and incoming-wire counts. -/
@[expose] def ConstDepthWiresAt {σ : Signature} (I : Interpretation σ Bool) (d : ℕ) :
    Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n ∧ C.totalFanIn ≤ s n}

/-- **`TC⁰` at fixed depth `d`**: polynomial-gate-count majority circuits of depth at most `d`. -/
@[expose] def TC0Depth (d : ℕ) : Set (Language Bool) :=
  ConstDepthAt (Unbounded.extInterpretation majority) d

/-- **Wire-bounded `TC⁰` at fixed depth `d`**: polynomial-wire majority circuits of depth at most
`d`. -/
@[expose] def TC0WiresDepth (d : ℕ) : Set (Language Bool) :=
  ConstDepthWiresAt (Unbounded.extInterpretation majority) d

/-- **`AC⁰[m]` at fixed depth `d`**: polynomial-size `MOD_m` circuits of depth at most `d`. -/
@[expose] def AC0ModDepth (m d : ℕ) : Set (Language Bool) :=
  ConstDepthAt (Unbounded.extInterpretation (modGate m)) d

/-- `⋃ d, ConstDepthAt I d = ConstDepth I`. -/
theorem iUnion_constDepthAt {σ : Signature} (I : Interpretation σ Bool) :
    (⋃ d, ConstDepthAt I d) = ConstDepth I := by
  ext L
  simp only [Set.mem_iUnion, ConstDepthAt, ConstDepth.mem_iff, Set.mem_ofPred_eq]

/-- `⋃ d, ConstDepthWiresAt I d = ConstDepthWires I`. -/
theorem iUnion_constDepthWiresAt {σ : Signature} (I : Interpretation σ Bool) :
    (⋃ d, ConstDepthWiresAt I d) = ConstDepthWires I := by
  ext L
  simp only [Set.mem_iUnion, ConstDepthWiresAt, ConstDepthWires, Set.mem_ofPred_eq]

/-- `⋃ d, TC0Depth d = TC0`. -/
theorem iUnion_TC0Depth : (⋃ d, TC0Depth d) = TC0 :=
  iUnion_constDepthAt _

/-- `⋃ d, TC0WiresDepth d = TC0Wires`. -/
theorem iUnion_TC0WiresDepth : (⋃ d, TC0WiresDepth d) = TC0Wires :=
  iUnion_constDepthWiresAt _

/-- `⋃ d, AC0ModDepth m d = AC0Mod m`. -/
theorem iUnion_AC0ModDepth (m : ℕ) : (⋃ d, AC0ModDepth m d) = AC0Mod m :=
  iUnion_constDepthAt _

theorem TC0WiresDepth_subset_TC0Depth (d : ℕ) : TC0WiresDepth d ⊆ TC0Depth d :=
  fun _ ⟨s, hs, hC⟩ => ⟨s, hs, fun n =>
    let ⟨C, hc, hd, hsz, _⟩ := hC n
    ⟨C, hc, hd, hsz⟩⟩

private theorem TC0_subset_PPoly : TC0 ⊆ PPoly :=
  TC0_subset_NC_one.trans (NC_subset_PPoly 1)

private theorem TC0Depth_subset_TC0 (d : ℕ) : TC0Depth d ⊆ TC0 :=
  iUnion_TC0Depth ▸ Set.subset_iUnion TC0Depth d

private theorem TC0WiresDepth_subset_TC0Wires (d : ℕ) : TC0WiresDepth d ⊆ TC0Wires :=
  iUnion_TC0WiresDepth ▸ Set.subset_iUnion TC0WiresDepth d

private theorem TC0Depth_subset_PPoly (d : ℕ) : TC0Depth d ⊆ PPoly :=
  (TC0Depth_subset_TC0 d).trans TC0_subset_PPoly

private theorem TC0WiresDepth_subset_PPoly (d : ℕ) : TC0WiresDepth d ⊆ PPoly :=
  (TC0WiresDepth_subset_TC0Depth d).trans (TC0Depth_subset_PPoly d)

private theorem AC0ModDepth_subset_PPoly (m d : ℕ) : AC0ModDepth m d ⊆ PPoly :=
  ((iUnion_AC0ModDepth m ▸ Set.subset_iUnion (AC0ModDepth m) d).trans
    (AC0Mod_subset_TC0 m)).trans TC0_subset_PPoly

/-! ### 2. Fixed-Depth Collapse of `P/poly` via `circuitEvalLanguage` -/

/-- Shared prefix-hardwiring step lifting `circuitEvalLanguage` circuits of depth `d₀` (with
optional wire-count bound controlled by `P_wire`) to depth-`(d₀ + 1)` circuits for every
`L ∈ PPoly`, reusing `hardwirePrefix` from `ACC0.UniversalSimulation`. -/
private theorem exists_hardwired_of_circuitEval {σ : Signature} (φ : Unbounded.signature.Hom σ)
    {I : Interpretation σ Bool} [φ.Preserves Unbounded.interpretation I] {d₀ : ℕ} {P_wire : Prop}
    {sE : ℕ → ℕ} (hsE : PolynomiallyBounded sE)
    (hU : ∀ N, ∃ U : Circuit σ N 1,
      U.Computes I (single (circuitEvalLanguage.slice N)) ∧
      U.depth ≤ d₀ ∧ U.size ≤ sE N ∧ (P_wire → U.totalFanIn ≤ sE N))
    {L : Language Bool} (hL : L ∈ PPoly) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
      ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧
        C.depth ≤ d₀ + 1 ∧ C.size ≤ s n ∧ (P_wire → C.totalFanIn ≤ s n) := by
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE
  obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
  let Nbound : ℕ → ℕ := fun n => n + 124 * (p n + 1) * (n + p n + 2)
  refine ⟨fun n => cE * (Nbound n + 1) ^ kE + 2, by dsimp [Nbound]; fun_prop, fun n => ?_⟩
  obtain ⟨hCs, hCc⟩ := hCfam n
  obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hU ((evalPrefix (Cfam n)).length + n)
  have hNle : (evalPrefix (Cfam n)).length + n ≤ Nbound n := by
    have := length_evalPrefix_le_of_le le_rfl (Cfam n) hCs
    dsimp only [Nbound]
    omega
  have hs_bound : sE ((evalPrefix (Cfam n)).length + n) ≤ cE * (Nbound n + 1) ^ kE :=
    (hsE_le _).trans
      (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hNle 1) kE))
  refine ⟨hardwirePrefix φ (evalPrefix (Cfam n)) U, fun x => ?_,
    (depth_hardwirePrefix_le φ _ U).trans (Nat.add_le_add_right hUd 1),
    (size_hardwirePrefix φ _ U).trans_le (Nat.add_le_add_right (hUs.trans hs_bound) 2),
    fun hpw => (totalFanIn_hardwirePrefix φ _ U).trans_le
      (((hUw hpw).trans hs_bound).trans (Nat.le_add_right _ 2))⟩
  funext o
  rw [Subsingleton.elim o 0, eval_hardwirePrefix, Circuit.computes_single_iff.mp hUc,
    single_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff,
    BitString.ofFn_ofList (by simp), mem_circuitEvalLanguage_evalPrefix,
    ← Circuit.computes_single_iff.mp hCc x]

/-- **Generic fixed-depth collapse of `P/poly`** [Williams2014]: if `circuitEvalLanguage` has
depth-`d₀` polynomial-size circuits over a basis `I` containing `AC⁰` via `φ`, then every language
in `PPoly` has depth-`(d₀ + 1)` polynomial-size circuits over `I`. -/
theorem PPoly_subset_constDepthAt_of_circuitEvalLanguage_mem {σ : Signature}
    (φ : Unbounded.signature.Hom σ) {I : Interpretation σ Bool}
    [φ.Preserves Unbounded.interpretation I] {d₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ ConstDepthAt I d₀) :
    PPoly ⊆ ConstDepthAt I (d₀ + 1) := by
  obtain ⟨sE, hsE, hU⟩ := hEval
  intro L hL
  obtain ⟨s, hs, hC⟩ := exists_hardwired_of_circuitEval φ (P_wire := False) hsE
    (fun N => let ⟨U, h1, h2, h3⟩ := hU N; ⟨U, h1, h2, h3, False.elim⟩) hL
  exact ⟨s, hs, fun n => let ⟨C, h1, h2, h3, _⟩ := hC n; ⟨C, h1, h2, h3⟩⟩

/-- **Generic wire-bounded fixed-depth collapse of `P/poly`**: if `circuitEvalLanguage` has
depth-`d₀` polynomial-wire circuits over a basis `I` containing `AC⁰` via `φ`, then every language
in `PPoly` has depth-`(d₀ + 1)` polynomial-wire circuits over `I`. -/
theorem PPoly_subset_constDepthWiresAt_of_circuitEvalLanguage_mem {σ : Signature}
    (φ : Unbounded.signature.Hom σ) {I : Interpretation σ Bool}
    [φ.Preserves Unbounded.interpretation I] {d₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ ConstDepthWiresAt I d₀) :
    PPoly ⊆ ConstDepthWiresAt I (d₀ + 1) := by
  obtain ⟨sE, hsE, hU⟩ := hEval
  intro L hL
  obtain ⟨s, hs, hC⟩ := exists_hardwired_of_circuitEval φ (P_wire := True) hsE
    (fun N => let ⟨U, h1, h2, h3, h4⟩ := hU N; ⟨U, h1, h2, h3, fun _ => h4⟩) hL
  exact ⟨s, hs, fun n => let ⟨C, h1, h2, h3, h4⟩ := hC n; ⟨C, h1, h2, h3, h4 trivial⟩⟩

/-- If `circuitEvalLanguage ∈ TC0Depth d₀`, then `PPoly = TC0Depth (d₀ + 1)`. -/
theorem PPoly_eq_TC0Depth_of_circuitEvalLanguage_mem {d₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ TC0Depth d₀) :
    PPoly = TC0Depth (d₀ + 1) :=
  (PPoly_subset_constDepthAt_of_circuitEvalLanguage_mem Unbounded.toExt hEval).antisymm
    (TC0Depth_subset_PPoly (d₀ + 1))

/-- If `circuitEvalLanguage ∈ TC0Depth d₀`, then `TC0 = TC0Depth (d₀ + 1)`. -/
theorem TC0_eq_TC0Depth_of_circuitEvalLanguage_mem {d₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ TC0Depth d₀) :
    TC0 = TC0Depth (d₀ + 1) :=
  (TC0_subset_PPoly.trans (PPoly_eq_TC0Depth_of_circuitEvalLanguage_mem hEval).le).antisymm
    (TC0Depth_subset_TC0 (d₀ + 1))

/-- If `circuitEvalLanguage ∈ TC0WiresDepth d₀`, then `PPoly = TC0WiresDepth (d₀ + 1)`. -/
theorem PPoly_eq_TC0WiresDepth_of_circuitEvalLanguage_mem {d₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ TC0WiresDepth d₀) :
    PPoly = TC0WiresDepth (d₀ + 1) :=
  (PPoly_subset_constDepthWiresAt_of_circuitEvalLanguage_mem Unbounded.toExt hEval).antisymm
    (TC0WiresDepth_subset_PPoly (d₀ + 1))

/-- If `circuitEvalLanguage ∈ TC0WiresDepth d₀`, then `TC0Wires = TC0WiresDepth (d₀ + 1)`. -/
theorem TC0Wires_eq_TC0WiresDepth_of_circuitEvalLanguage_mem {d₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ TC0WiresDepth d₀) :
    TC0Wires = TC0WiresDepth (d₀ + 1) :=
  ((TC0Wires_subset_TC0.trans TC0_subset_PPoly).trans
    (PPoly_eq_TC0WiresDepth_of_circuitEvalLanguage_mem hEval).le).antisymm
    (TC0WiresDepth_subset_TC0Wires (d₀ + 1))

/-- If `circuitEvalLanguage ∈ AC0ModDepth m d₀`, then `PPoly = AC0ModDepth m (d₀ + 1)`. -/
theorem PPoly_eq_AC0ModDepth_of_circuitEvalLanguage_mem {m d₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ AC0ModDepth m d₀) :
    PPoly = AC0ModDepth m (d₀ + 1) :=
  (PPoly_subset_constDepthAt_of_circuitEvalLanguage_mem Unbounded.toExt hEval).antisymm
    (AC0ModDepth_subset_PPoly m (d₀ + 1))

/-! ### 3. Depth-Hierarchy Barriers for `P ⊆ TC⁰` and `P ⊆ TC0Wires` -/

/-- **Infinite `TC⁰` depth hierarchy implies `P ⊄ TC⁰`**: if every fixed depth `TC0Depth d` is
strictly contained in some larger `TC0Depth d'`, then `P` is not contained in `TC0`. -/
theorem P_not_subset_TC0_of_infinite_depth_hierarchy
    (hhier : ∀ d, ∃ d' > d, TC0Depth d ⊂ TC0Depth d') :
    ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ TC0) := by
  intro hP
  have hEval : circuitEvalLanguage ∈ TC0 := hP circuitEvalLanguage circuitEvalLanguage_mem_P
  rw [← iUnion_TC0Depth, Set.mem_iUnion] at hEval
  obtain ⟨d₀, hd₀⟩ := hEval
  have hcol := TC0_eq_TC0Depth_of_circuitEvalLanguage_mem hd₀
  obtain ⟨d', -, hss⟩ := hhier (d₀ + 1)
  have hsub : TC0Depth d' ⊆ TC0Depth (d₀ + 1) := hcol ▸ TC0Depth_subset_TC0 d'
  exact hss.not_subset hsub

/-- **Infinite `TC0Wires` depth hierarchy implies `P ⊄ TC0Wires`**. -/
theorem P_not_subset_TC0Wires_of_infinite_depth_hierarchy
    (hhier : ∀ d, ∃ d' > d, TC0WiresDepth d ⊂ TC0WiresDepth d') :
    ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ TC0Wires) := by
  intro hP
  have hEval : circuitEvalLanguage ∈ TC0Wires := hP circuitEvalLanguage circuitEvalLanguage_mem_P
  rw [← iUnion_TC0WiresDepth, Set.mem_iUnion] at hEval
  obtain ⟨d₀, hd₀⟩ := hEval
  have hcol := TC0Wires_eq_TC0WiresDepth_of_circuitEvalLanguage_mem hd₀
  obtain ⟨d', -, hss⟩ := hhier (d₀ + 1)
  have hsub : TC0WiresDepth d' ⊆ TC0WiresDepth (d₀ + 1) := hcol ▸ TC0WiresDepth_subset_TC0Wires d'
  exact hss.not_subset hsub

/-! ### 4. Full `NEXP ⊆ TC⁰` Fixed-Depth Wire-Bounded Collapse -/

/-- From `PSPACE enc = MA enc`, collapse the entire chain `PSPACE = PP = PH = Σ₂ᵖ = MA` on `enc`. -/
private theorem pspace_chain_of_PSPACE_eq_MA {α : Type} {enc : α ↪ List Bool}
    (hPM : PSPACE enc = MA enc) :
    PSPACE enc = PP enc ∧ PP enc = PH enc ∧ PH enc = SigmaP 2 enc ∧ SigmaP 2 enc = MA enc := by
  have hPS_PP : PSPACE enc = PP enc :=
    Set.Subset.antisymm (hPM.le.trans MA_subset_PP) PP_subset_PSPACE
  have hPS_PH : PSPACE enc = PH enc :=
    Set.Subset.antisymm (hPM.le.trans (MA_subset_SigmaP_two.trans (SigmaP_subset_PH 2)))
      PH_subset_PSPACE
  have hPS_S2 : PSPACE enc = SigmaP 2 enc :=
    Set.Subset.antisymm (hPM.le.trans MA_subset_SigmaP_two) (SigmaP_subset_PSPACE 2)
  exact ⟨hPS_PP, hPS_PP.symm.trans hPS_PH, hPS_PH.symm.trans hPS_S2, hPS_S2.symm.trans hPM⟩

/-- **Full collapse from `NEXP ⊆ TC⁰`** (equivalently `NEXP ⊆ TC0Wires`, via `TC0_eq_TC0Wires`):
if every bit-string language in `NEXP` belongs to `TC0`, then there is a single fixed depth `d*`
such that `PPoly = TC0 = TC0WiresDepth d*` and every bit-string language in `NEXP` belongs to
`TC0WiresDepth d*` (hence also `TC0Depth d*` via `TC0WiresDepth_subset_TC0Depth`), and
simultaneously `NEXP = EXP = PSPACE = PP = PH = Σ₂^P = MA` for every instance encoding `enc`. -/
theorem NEXP_collapse_of_NEXP_subset_TC0
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ TC0) :
    (∃ d_star : ℕ, PPoly = TC0WiresDepth d_star ∧ TC0 = TC0WiresDepth d_star ∧
      ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ TC0WiresDepth d_star) ∧
    ∀ {α : Type} (enc : α ↪ List Bool),
      NEXP enc = EXP enc ∧ EXP enc = PSPACE enc ∧ PSPACE enc = PP enc ∧
        PP enc = PH enc ∧ PH enc = SigmaP 2 enc ∧ SigmaP 2 enc = MA enc := by
  have hNEXP_PPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly :=
    fun L hL => TC0_subset_PPoly (h L hL)
  have hEval : circuitEvalLanguage ∈ TC0Wires :=
    TC0_eq_TC0Wires ▸
      h circuitEvalLanguage (EXP_subset_NEXP (P_subset_EXP circuitEvalLanguage_mem_P))
  rw [← iUnion_TC0WiresDepth, Set.mem_iUnion] at hEval
  obtain ⟨d₀, hd₀⟩ := hEval
  have hPPoly_eq := PPoly_eq_TC0WiresDepth_of_circuitEvalLanguage_mem hd₀
  have hTC0_eq : TC0 = TC0WiresDepth (d₀ + 1) :=
    TC0_eq_TC0Wires.trans (TC0Wires_eq_TC0WiresDepth_of_circuitEvalLanguage_mem hd₀)
  refine ⟨⟨d₀ + 1, hPPoly_eq, hTC0_eq, fun L hL => hTC0_eq ▸ h L hL⟩, fun {α} enc => ?_⟩
  have hNE : NEXP enc = EXP enc := NEXP_eq_EXP_of_NEXP_subset_PPoly hNEXP_PPoly enc
  have hEM : EXP enc = MA enc :=
    EXP_eq_MA_of_EXP_subset_PPoly (fun L hL => hNEXP_PPoly L (EXP_subset_NEXP hL)) enc
  have hEP : EXP enc = PSPACE enc :=
    Set.Subset.antisymm (hEM.le.trans (MA_subset_SigmaP_two.trans (SigmaP_subset_PSPACE 2)))
      PSPACE_subset_EXP
  exact ⟨hNE, hEP, pspace_chain_of_PSPACE_eq_MA (hEP.symm.trans hEM)⟩

/-! ### 5. Yao–Beigel–Tarui Uniform-Exponent `SYM ∘ AND` Collapse and `PSPACE ⊆ ACC⁰` -/

/-- **Uniform-exponent `SYM ∘ AND` collapse of `P/poly` when `circuitEvalLanguage ∈ ACC⁰`**
[BeigelTarui1994], [Williams2014]: if `circuitEvalLanguage ∈ ACC0`, then there is a single fixed
exponent `E₀ : ℕ` (independent of `L`) such that every `L ∈ PPoly` is computed by depth-2
`SymAnd` circuits of fan-in at most `c * (Nat.log 2 (n + 2)) ^ E₀` and size at most
`2 ^ (c * (Nat.log 2 (n + 2)) ^ E₀)`. -/
theorem exists_fixed_symAnd_exponent_of_circuitEvalLanguage_mem_ACC0
    (hEval : circuitEvalLanguage ∈ ACC0) :
    ∃ E₀ : ℕ, ∀ L ∈ PPoly, ∃ c : ℕ, ∀ n : ℕ,
      ∃ C : SymAnd (Fin n), C.eval = L.slice n ∧
        C.fanIn ≤ c * (Nat.log 2 (n + 2)) ^ E₀ ∧
        C.size ≤ 2 ^ (c * (Nat.log 2 (n + 2)) ^ E₀) := by
  obtain ⟨m, hm2, hEval_m⟩ := mem_ACC0_iff.1 hEval
  rw [← iUnion_AC0ModDepth, Set.mem_iUnion] at hEval_m
  obtain ⟨d₀, hd₀⟩ := hEval_m
  have hPPoly_eq := PPoly_eq_AC0ModDepth_of_circuitEvalLanguage_mem hd₀
  let E₀ : ℕ := 5 ^ ((d₀ + 1) * (m + 2))
  refine ⟨E₀, fun L hL => ?_⟩
  rw [hPPoly_eq] at hL
  obtain ⟨s, hs, hC⟩ := hL
  obtain ⟨e, he⟩ := (PolynomiallyBounded.id.add hs).exists_clog_le_mul_log
  let K : ℕ := 6 * ((m + 1) ^ 2 + 2 * e + 2)
  refine ⟨K ^ E₀, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  obtain ⟨C', hC'eval, hC'fan, hC'size⟩ := C.exists_symAnd_eval_eq (by omega : 0 < m)
  have hlog_pos : 1 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
  have hlog_n : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have hlog : Nat.log 2 (n + C.size) ≤ e * (Nat.log 2 n + 1) :=
    (Nat.log_mono_right (by omega)).trans ((Nat.log_le_clog 2 _).trans (he n))
  have hlog' : Nat.log 2 (n + C.size) ≤ 2 * e * Nat.log 2 (n + 2) := by
    have : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 (n + 2) := by omega
    calc Nat.log 2 (n + C.size) ≤ e * (Nat.log 2 n + 1) := hlog
      _ ≤ e * (2 * Nat.log 2 (n + 2)) := Nat.mul_le_mul_left e this
      _ = 2 * e * Nat.log 2 (n + 2) := by ring
  have hbase : 2 * (3 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + 2)) ≤ K * Nat.log 2 (n + 2) := by
    have h1 : (m + 1) ^ 2 ≤ (m + 1) ^ 2 * Nat.log 2 (n + 2) :=
      Nat.le_mul_of_pos_right _ hlog_pos
    have h2 : 2 ≤ 2 * Nat.log 2 (n + 2) := by omega
    dsimp only [K]
    nlinarith
  have hKpos : 1 ≤ K * Nat.log 2 (n + 2) :=
    Nat.mul_pos (by dsimp only [K]; omega) hlog_pos
  have hexp : 5 ^ (C.depth * (m + 2)) ≤ E₀ :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right (m + 2) hCd)
  have hfan_le :
      (2 * (3 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + 2))) ^ 5 ^ (C.depth * (m + 2)) ≤
        K ^ E₀ * (Nat.log 2 (n + 2)) ^ E₀ := by
    calc (2 * (3 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + 2))) ^ 5 ^ (C.depth * (m + 2))
        ≤ (K * Nat.log 2 (n + 2)) ^ 5 ^ (C.depth * (m + 2)) := Nat.pow_le_pow_left hbase _
      _ ≤ (K * Nat.log 2 (n + 2)) ^ E₀ := Nat.pow_le_pow_right hKpos hexp
      _ = K ^ E₀ * (Nat.log 2 (n + 2)) ^ E₀ := Nat.mul_pow K _ E₀
  refine ⟨C', funext fun x => by simpa only [hC'eval, single_apply] using congrFun (hCc x) 0,
    hC'fan.trans hfan_le, hC'size.trans (Nat.pow_le_pow_right (by norm_num) hfan_le)⟩

/-- **Full collapse from `PSPACE ⊆ ACC⁰`**: if every bit-string language in `PSPACE` belongs to
`ACC0`, then there exist fixed `m ≥ 2` and `d*` with `PPoly = AC0ModDepth m d*` and
`PSPACE ⊆ AC0ModDepth m d*`, and simultaneously `PSPACE = PP = PH = Σ₂^P = MA` for every instance
encoding `enc`. -/
theorem PSPACE_collapse_of_PSPACE_subset_ACC0
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ ACC0) :
    (∃ m d_star : ℕ, 2 ≤ m ∧ PPoly = AC0ModDepth m d_star ∧
      ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ AC0ModDepth m d_star) ∧
    ∀ {α : Type} (enc : α ↪ List Bool),
      PSPACE enc = PP enc ∧ PP enc = PH enc ∧ PH enc = SigmaP 2 enc ∧ SigmaP 2 enc = MA enc := by
  have hPS_PPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ PPoly :=
    fun L hL => (ACC0_subset_TC0.trans TC0_subset_PPoly) (h L hL)
  have hEval : circuitEvalLanguage ∈ ACC0 :=
    h circuitEvalLanguage (P_subset_PSPACE circuitEvalLanguage_mem_P)
  obtain ⟨m, hm2, hEval_m⟩ := mem_ACC0_iff.1 hEval
  rw [← iUnion_AC0ModDepth, Set.mem_iUnion] at hEval_m
  obtain ⟨d₀, hd₀⟩ := hEval_m
  have hPPoly_eq := PPoly_eq_AC0ModDepth_of_circuitEvalLanguage_mem hd₀
  refine ⟨⟨m, d₀ + 1, hm2, hPPoly_eq, fun L hL => hPPoly_eq ▸ hPS_PPoly L hL⟩,
    fun {α} enc => pspace_chain_of_PSPACE_eq_MA
      (EasyWitness.PSPACE_eq_MA_of_PSPACE_subset_PPoly hPS_PPoly enc)⟩

end Cslib.Circuits.Boolean
