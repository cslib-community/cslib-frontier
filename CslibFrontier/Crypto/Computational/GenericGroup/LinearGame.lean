/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GenericGroup.Relabel
public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Computational.GenericGroup.SymbolicTable
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.EmbeddingPerm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Generic-group games with linear inputs

A bound, not stated in the book, for a family of games in the generic group model of
[BonehShoup2023], Section 16.3. The bound of Theorem 16.3 for discrete logarithm
(`Cslib.Crypto.GenericGroup.succProbability_dlogGame_le_choose`) is one instance; a bound for
another game of this form is another.

`linearGame W A` draws a uniform injective labeling `L : ZMod q ↪ S` and a uniform point
`x : ι → ZMod q`, gives the adversary the label `L 1` and the labels `L (x i)`, and runs it
against the group oracle of `L` (`runLabeled`). The adversary outputs a value `o : γ` and an
element `w k` of `S` for each `k : κ`; it wins when every `w k` is a label, of `v k` say, and
`W x o v` holds. Suppose that for every `o` and every family of linear forms
`F k = ∑ i, a k i X i + b k`, the test `W x o (F · (x))` holds for at most an `ε` fraction of the
points `x`. Then, for prime `q`, an adversary that makes at most `T` queries to the group oracle
wins with probability at most `C(3T + |ι| + 1 + |κ|, 2) / q + ε` (`succProbability_linearGame_le`).
As in `Cslib.Crypto.GenericGroup.dlogGame`, the budget is `ProbOracleComp.IsQueryBounded`: at most
`T` labeling and group-operation queries on every path, whatever the adversary's private coins.

This is a query bound in an idealized model: it assumes no computational hardness, says nothing
about any specific group, and applies to adversaries that are otherwise unbounded.

The proof is the proof of [BonehShoup2023], Theorem 16.3 (Games 0–2), with linear forms in the
`|ι|` unknowns `X i` in place of linear polynomials in one unknown. It reduces to labels in
`ZMod q` with a uniform permutation as labeling (`Cslib.Crypto.GenericGroup.relabel`), samples the
permutation lazily, and replaces it by a table on linear forms that is identical until two distinct
forms of the table agree at `x`. The table ends with at most `3T + |ι| + 1 + |κ|` forms: the
generator and the inputs, at most three for each query, and one for each output. Over `ZMod q`
with `q` prime, two distinct linear forms agree at a uniform point with probability at most `1 / q`
(`Cslib.Probability.toOuterMeasure_uniform_linearComb_eq`), which gives the first term; this is the
only use of primality. The forms of the outputs in the table do not depend on `x`, so the
hypothesis on `W` gives the second term.

## Main definitions

* `Cslib.Crypto.GenericGroup.linearGame`: the game with linear inputs and winning test `W`.
* `Cslib.Crypto.GenericGroup.distGame`: a generic-group distinguishing game with arbitrary input
  exponent distribution `μ : PMF (ι → ZMod q)`.

## Main results

* `Cslib.Crypto.GenericGroup.succProbability_linearGame_le`: the bound
  `C(3T + |ι| + 1 + |κ|, 2) / q + ε`.
* `Cslib.Crypto.GenericGroup.advantage_distGame_le`: distinguishing bound
  `C(3T + |ι| + 1, 2) * (ε₁ + ε₂)` between `distGame μ₁ A` and `distGame μ₂ A` when distinct
  linear forms collide with probability at most `ε₁` under `μ₁` and at most `ε₂` under `μ₂`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 16.3, Theorem 16.3 and its proof, pp. 693–695.
-/

public section

namespace Cslib.Crypto.GenericGroup

open Probability OracleComp RandomOracle
open scoped NNReal ENNReal

variable {q : ℕ} {S : Type}

/-- A generic-group game with linear inputs. The labeling `L` and the point `x : ι → ZMod q` are
uniform; the adversary gets `L 1` and the labels `L (x i)`, queries the group oracle of `L`, and
outputs a value `o : γ` and elements `w k` of `S`. It wins when every `w k` is a label, of `v k`
say, and `W x o v` holds. -/
@[expose] noncomputable def linearGame {ι κ γ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [NeZero q] [Fintype S] [DecidableEq S] [Nonempty (ZMod q ↪ S)]
    (W : (ι → ZMod q) → γ → (κ → ZMod q) → Bool)
    (A : S → (ι → S) → ProbOracleComp (GroupOracleSpec q S) (γ × (κ → S))) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let x ← PMF.uniformOfFintype (ι → ZMod q)
  let out ← runLabeled L (A (L 1) fun i => L (x i))
  return decide (∃ v : κ → ZMod q, (∀ k, L (v k) = out.2 k) ∧ W x out.1 v)

variable {ι κ γ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Reduction to a uniform permutation as labeling -/

/-- The game with labels in `ZMod q` and a uniform permutation `σ` as labeling. The adversary
outputs elements of `ZMod q`, and wins when `W` holds at their preimages under `σ`. -/
private noncomputable def permLinearGame [NeZero q] (W : (ι → ZMod q) → γ → (κ → ZMod q) → Bool)
    (B : ZMod q → (ι → ZMod q) →
      ProbOracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) : Game := do
  let σ ← PMF.uniformOfFintype (Equiv.Perm (ZMod q))
  let x ← PMF.uniformOfFintype (ι → ZMod q)
  let out ← runLabeled (σ : ZMod q → ZMod q) (B (σ 1) fun i => σ (x i))
  return W x out.1 fun k => σ.symm (out.2 k)

/-- The adversary `A` on labels in `ZMod q`, through the embedding `j`: each output of `A` is read
as the preimage under `j`, or as `0` when it has none. -/
private noncomputable def relabelOut (j : ZMod q ↪ S)
    (A : S → (ι → S) → ProbOracleComp (GroupOracleSpec q S) (γ × (κ → S))) (g : ZMod q)
    (u : ι → ZMod q) : ProbOracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q)) :=
  (fun out => (out.1, fun k => (Function.partialInv j (out.2 k)).getD 0)) <$>
    relabel j (A (j g) fun i => j (u i))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem isQueryBounded_relabelOut (j : ZMod q ↪ S)
    {A : S → (ι → S) → ProbOracleComp (GroupOracleSpec q S) (γ × (κ → S))} {T : ℕ}
    (hA : ∀ g u, (A g u).IsQueryBounded T) (g : ZMod q) (u : ι → ZMod q) :
    (relabelOut j A g u).IsQueryBounded T :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_relabel j (hA _ _))

/-- The game with linear inputs is won at most as often as the game with a uniform permutation as
labeling, averaged over the embedding `j`. An output that is not a label loses in the first game
and is read as the preimage of `0` in the second. -/
private theorem linearGame_le_bind_permLinearGame [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (W : (ι → ZMod q) → γ → (κ → ZMod q) → Bool)
    (A : S → (ι → S) → ProbOracleComp (GroupOracleSpec q S) (γ × (κ → S))) :
    linearGame W A true ≤
      (PMF.uniformOfFintype (ZMod q ↪ S)).bind (fun j => permLinearGame W (relabelOut j A))
        true := by
  simp only [linearGame, permLinearGame, pmf_norm]
  rw [PMF.uniformOfFintype_embedding_bind_perm_trans]
  refine PMF.bind_apply_mono_on_support _ _ fun j _ =>
    PMF.bind_apply_mono_on_support _ _ fun σ _ => PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  conv_rhs =>
    rw [relabelOut, runLabeled, OracleComp.interpret_map, ← runLabeled, runLabeled_relabel]
  simp only [pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  by_cases h : ∃ v : κ → ZMod q, (∀ k, j (σ (v k)) = out.2 k) ∧ W x out.1 v
  · obtain ⟨v, hv, hW⟩ := h
    exact (PMF.coe_le_one _ _).trans_eq (by
      simp [show (fun k => σ.symm ((Function.partialInv j (out.2 k)).getD 0)) = v from
        funext fun k => by rw [← hv k, Function.partialInv_left j.injective]; simp, hW])
  · simp [h]

/-! ### Where primality is used -/

/-- Two distinct linear forms over `ZMod q`, `q` prime, agree at a uniform point with probability
at most `1 / q`. -/
private theorem toOuterMeasure_uniform_linearForm_eq_le [NeZero q] (hq : q.Prime)
    {K K' : (ι → ZMod q) × ZMod q} (h : K ≠ K') :
    (PMF.uniformOfFintype (ι → ZMod q)).toOuterMeasure
      {x | ∑ i, K.1 i * x i + K.2 = ∑ i, K'.1 i * x i + K'.2} ≤ 1 / (q : ℝ≥0∞) := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases ha : K.1 = K'.1
  · simp [ha, show K.2 ≠ K'.2 from fun hc => h (Prod.ext ha hc)]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    refine le_of_eq_of_le (congrArg _ (Set.ext fun x => ?_))
      (ZMod.card q ▸ Cslib.Probability.toOuterMeasure_uniform_linearComb_eq (F := ZMod q)
        (d := fun i => K.1 i - K'.1 i) (i₀ := i₀) (sub_ne_zero.mpr hi₀) (K'.2 - K.2)).le
    simp only [Set.mem_ofPred_eq, mul_sub, Finset.sum_sub_distrib, mul_comm (x _)]
    constructor <;> intro hx <;> linear_combination hx

/-- Two distinct linear forms over `ZMod q`, `q` prime, agree at a uniform point with probability
at most `1 / q`. -/
theorem succProbability_uniform_linearForm_eq_le [NeZero q] (hq : q.Prime)
    {K K' : (ι → ZMod q) × ZMod q} (h : K ≠ K') :
    Game.succProbability ((PMF.uniformOfFintype (ι → ZMod q)).bind fun x =>
      PMF.pure (decide (∑ i, K.1 i * x i + K.2 = ∑ i, K'.1 i * x i + K'.2))) ≤ 1 / (q : ℝ≥0) := by
  ennreal_to_nnreal [Game.succProbability] using
    (PMF.bind_pure_decide_apply_true _ _).trans_le (toOuterMeasure_uniform_linearForm_eq_le hq h)

/-! ### Keyed tables

The core bound follows the book's Games 1 and 2. A *key* `K : AffForm ι q` stands for the linear
form `∑ i, K.coeff i * X i + K.const`, and a table records `(key, label)` pairs. Two primitive
queries act on a table: `fwd K` asks for the label of the key `K`, and `inv ℓ` for the key of the
label `ℓ`; a group query is at most three of them (`toPrim`). The *real* handler (`realStep`)
answers as a lazily sampled permutation of values at `x`. The *symbolic* handler (`symOracle`,
latched with `symBad`) gives fresh labels to fresh keys and new constants to unknown labels; it
looks at `x` only to raise a flag when two distinct keys agree at `x`. The two handlers agree until
the flag is raised. -/

/-- A table of `(key, label)` pairs. -/
private abbrev Tab (ι : Type) (q : ℕ) := List (AffForm ι q × ZMod q)

/-- The primitive queries on a table: the label of a key, and the key of a label. -/
private inductive Prim (ι : Type) (q : ℕ) where
  | fwd (K : AffForm ι q)
  | inv (ℓ : ZMod q)

/-- The reply types of the primitive queries. -/
private abbrev PrimSpec (ι : Type) (q : ℕ) : OracleSpec (Prim ι q)
  | .fwd _ => ZMod q
  | .inv _ => AffForm ι q

/-- A table whose representation at `x` extends to a permutation: a partial bijection between
values and labels. -/
private def Consistent (x : ι → ZMod q) (tab : Tab ι q) : Prop :=
  RandomPermutation.IsPartialBijection (tableRep (affEval x) tab)

section Tables

variable [NeZero q]

/-! #### The two handlers -/

/-- Whether one step of `symOracle` inserts a new key agreeing at `x` with an existing key in the
table. -/
private def symBad (x : ι → ZMod q) (tab : Tab ι q) :
    (p : Prim ι q) → PrimSpec ι q p → Tab ι q → Bool
  | .fwd K, _, _ =>
    (tab.lookup K).isNone && ((tableRep (affEval x) tab).lookup (affEval x K)).isSome
  | .inv ℓ, K, _ => (tableKeyOf tab ℓ).isNone && decide (TableClash (affEval x) tab K)

/-- One step of the real handler, with its flag. It differs from `withLatch symOracle (symBad x)`
only where the flag is raised: a new key whose value at `x` is already taken gets that value's
label, and a new constant whose value is already taken is redrawn among the unused values. -/
private noncomputable def realStep (x : ι → ZMod q) :
    (p : Prim ι q) → Tab ι q → PMF (PrimSpec ι q p × (Tab ι q × Bool))
  | .fwd K, tab =>
    match tab.lookup K with
    | some ℓ => PMF.pure (ℓ, tab, false)
    | none =>
      match (tableRep (affEval x) tab).lookup (affEval x K) with
      | some ℓ => PMF.pure (ℓ, tab, true)
      | none => (draw (tableFreshLabels tab)).map fun ℓ => (ℓ, (K, ℓ) :: tab, false)
  | .inv ℓ, tab =>
    match tableKeyOf tab ℓ with
    | some K => PMF.pure (K, tab, false)
    | none => (draw (tableFreshConsts (fun b => (⟨0, b⟩ : AffForm ι q)) tab)).bind fun b =>
        if TableClash (affEval x) tab ⟨0, b⟩ then
          (draw (tableFreshValues (affEval x) tab)).map fun b' =>
            ((⟨0, b'⟩ : AffForm ι q), (⟨0, b'⟩, ℓ) :: tab, true)
        else PMF.pure ((⟨0, b⟩ : AffForm ι q), (⟨0, b⟩, ℓ) :: tab, false)

/-- The symbolic handler without its flag. It does not depend on `x`. -/
private noncomputable def symOracle : (p : Prim ι q) → StateT (Tab ι q) PMF (PrimSpec ι q p)
  | .fwd K => fun tab =>
    match tab.lookup K with
    | some ℓ => PMF.pure (ℓ, tab)
    | none => (draw (tableFreshLabels tab)).map fun ℓ => (ℓ, (K, ℓ) :: tab)
  | .inv ℓ => fun tab =>
    match tableKeyOf tab ℓ with
    | some K => PMF.pure (K, tab)
    | none => (draw (tableFreshConsts (fun b => (⟨0, b⟩ : AffForm ι q)) tab)).map fun b =>
        ((⟨0, b⟩ : AffForm ι q), (⟨0, b⟩, ℓ) :: tab)

/-! #### One step of each handler -/

omit [DecidableEq ι] in
/-- A forward step of the real handler, read at `x`, is a forward query to the lazy permutation. -/
private theorem realStep_fwd_map {x : ι → ZMod q} {tab : Tab ι q}
    (hcon : Consistent x tab) (K : AffForm ι q) :
    (realStep x (.fwd K) tab).map (fun y => (y.1, tableRep (affEval x) y.2.1)) =
      RandomPermutation.answer (.forward (affEval x K)) (tableRep (affEval x) tab) := by
  rcases h₁ : tab.lookup K with _ | ℓ
  · rcases h₂ : (tableRep (affEval x) tab).lookup (affEval x K) with _ | ℓ
    · simp only [realStep, h₁, h₂, PMF.map_comp, RandomPermutation.answer_forward_of_none h₂,
        unusedRange_tableRep]
      rfl
    · simp only [realStep, h₁, h₂, PMF.pure_map, RandomPermutation.answer_forward_of_some h₂]
  · simp only [realStep, h₁, PMF.pure_map,
      RandomPermutation.answer_forward_of_some (lookup_tableRep_of_lookup hcon h₁)]

omit [DecidableEq ι] in
/-- An inverse step of the real handler, read at `x`, is an inverse query to the lazy
permutation: a redrawn constant is uniform among the unused values (`PMF.unifOn_rehash_eq`). -/
private theorem realStep_inv_map {x : ι → ZMod q} {tab : Tab ι q} (hcon : Consistent x tab)
    (ℓ : ZMod q) :
    (realStep x (.inv ℓ) tab).map (fun y => (affEval x y.1, tableRep (affEval x) y.2.1)) =
      RandomPermutation.answer (.inverse ℓ) (tableRep (affEval x) tab) := by
  rcases h : tableKeyOf tab ℓ with _ | K
  · have hinv : RandomPermutation.invLookup (tableRep (affEval x) tab) ℓ = none := by
      simp [invLookup_tableRep, h]
    have hv : (tableFreshValues (affEval x) tab).Nonempty :=
      unusedDomain_tableRep (affEval x) tab ▸ hcon.unusedDomain_nonempty hinv
    have hsub := tableFreshValues_subset_freshConsts (fun b => affEval_zero_left x b) tab
    have hc : (tableFreshConsts (fun b => (⟨0, b⟩ : AffForm ι q)) tab).Nonempty := hv.mono hsub
    rw [RandomPermutation.answer_inverse_of_none hinv, unusedDomain_tableRep, dite_eq_left hv,
      ← PMF.unifOn_rehash_eq hsub hc hv, PMF.map_bind]
    simp only [realStep, h, draw, hc, ↓reduceDIte, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun b hb => by
      rw [PMF.mem_support_uniformOfFinset_iff] at hb
      by_cases hbv : b ∈ tableFreshValues (affEval x) tab <;>
        simp [hbv, tableClash_iff_notMem_freshValues (fun b => affEval_zero_left x b) hb, hv,
          pmf_norm, tableRep]
  · simp only [realStep, h, PMF.pure_map, RandomPermutation.answer_inverse_of_some
      (by rw [invLookup_tableRep (affEval x) tab ℓ, h]; rfl)]

omit [DecidableEq ι] in
/-- The real handler keeps tables consistent. -/
private theorem consistent_of_mem_support_realStep {x : ι → ZMod q} {tab : Tab ι q}
    (hcon : Consistent x tab) (p : Prim ι q) {y : PrimSpec ι q p × (Tab ι q × Bool)}
    (hy : y ∈ (realStep x p tab).support) : Consistent x y.2.1 := by
  cases p with
  | fwd K =>
    exact RandomPermutation.answer_preserve_isPartialBijection (.forward (affEval x K)) _ hcon y.1 _
      (realStep_fwd_map hcon K ▸ (PMF.support_map _ _).symm ▸ Set.mem_image_of_mem _ hy)
  | inv ℓ =>
    exact RandomPermutation.answer_preserve_isPartialBijection (.inverse ℓ) _ hcon (affEval x y.1) _
      (realStep_inv_map hcon ℓ ▸ (PMF.support_map _ _).symm ▸ Set.mem_image_of_mem _ hy)

omit [DecidableEq ι] in
/-- The real and latched symbolic steps give every unflagged outcome the same probability. -/
private theorem realStep_agree (x : ι → ZMod q) (p : Prim ι q) (tab : Tab ι q)
    (a : PrimSpec ι q p) (tab' : Tab ι q) :
    withBadFlag (realStep x) p (tab, false) (a, (tab', false)) =
      withLatch symOracle (symBad x) p (tab, false) (a, (tab', false)) := by
  rw [withBadFlag_false, withLatch_apply]
  cases p with
  | fwd K =>
    rcases h₁ : tab.lookup K with _ | ℓ
    · rcases h₂ : (tableRep (affEval x) tab).lookup (affEval x K) with _ | ℓ <;>
        simp [realStep, symOracle, symBad, h₁, h₂, pmf_norm]
    · simp [realStep, symOracle, symBad, h₁, pmf_norm]
  | inv ℓ =>
    rcases h : tableKeyOf tab ℓ with _ | K
    · simp only [realStep, symOracle, symBad, h, Option.isNone_none, Bool.true_and, Bool.false_or,
        pmf_norm, PMF.bind_apply]
      exact tsum_congr fun b => congrArg _
        (by by_cases hcl : TableClash (affEval x) tab ⟨0, b⟩ <;> simp [hcl])
    · simp [realStep, symOracle, symBad, h, pmf_norm]

omit [DecidableEq ι] in
/-- A raised flag of the latched symbolic handler means that two distinct keys agree at `x`. -/
private theorem symFlag_preserve (x : ι → ZMod q) (p : Prim ι q) (s : Tab ι q × Bool)
    (hs : s.2 = true → HasImageCollision (affEval x) s.1) (a : PrimSpec ι q p) (s' : Tab ι q × Bool)
    (h : (a, s') ∈ (withLatch symOracle (symBad x) p s).support) (hb : s'.2 = true) :
    HasImageCollision (affEval x) s'.1 := by
  rcases s' with ⟨tab', b'⟩
  obtain ⟨hm, rfl⟩ := mem_support_withLatch_iff.mp h
  cases p with
  | fwd K =>
    rcases h₁ : s.1.lookup K with _ | ℓ <;> supp_cases hm [symOracle, h₁]
    · refine (Bool.or_eq_true_iff.mp hb).elim (fun h => (hs h).mono fun _ => .tail _) fun hf => ?_
      obtain ⟨_, hlu⟩ : ∃ ℓ, (affEval x K, ℓ) ∈ tableRep (affEval x) s.1 := by
        simpa [symBad, h₁] using hf
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hlu
      exact ⟨e, .tail _ he, (K, _), .head _,
        (bne_iff_ne.mp (List.lookup_eq_none_iff.mp h₁ e he)).symm, (Prod.mk.inj heq).1⟩
    · exact hs ((Bool.or_eq_true_iff.mp hb).resolve_right (by simp [symBad, h₁]))
  | inv ℓ =>
    rcases h₁ : tableKeyOf s.1 ℓ with _ | K <;> supp_cases hm [symOracle, h₁]
    · refine (Bool.or_eq_true_iff.mp hb).elim (fun h => (hs h).mono fun _ => .tail _) fun hf => ?_
      obtain ⟨e, he, hne, heq⟩ := of_decide_eq_true (by simpa [symBad, h₁] using hf)
      exact ⟨e, .tail _ he, (⟨0, _⟩, ℓ), .head _, hne, heq⟩
    · exact hs ((Bool.or_eq_true_iff.mp hb).resolve_right (by simp [symBad, h₁]))

omit [DecidableEq ι] in
/-- The symbolic step adds at most one entry. -/
private theorem length_le_of_mem_support_symOracle (p : Prim ι q) (tab : Tab ι q)
    (a : PrimSpec ι q p) (tab' : Tab ι q) (h : (a, tab') ∈ (symOracle p tab).support) :
    tab'.length ≤ tab.length + 1 := by
  cases p with
  | fwd K => cases h₁ : tab.lookup K <;> supp_cases h [symOracle, h₁] <;> simp
  | inv ℓ => cases h₂ : tableKeyOf tab ℓ <;> supp_cases h [symOracle, h₂] <;> simp

end Tables

/-! #### Group queries as primitive queries -/

/-- A group query as primitive queries: a labeling query asks for the label of a constant form; a
group operation asks for the keys of its two labels, then for the label of the combined key. -/
private def toPrim : (query : GroupQuery q (ZMod q)) →
    OracleComp (PrimSpec ι q) (GroupOracleSpec q (ZMod q) query)
  | .label β => OracleComp.query (spec := PrimSpec ι q) (.fwd ⟨0, β⟩)
  | .op ℓ₁ ℓ₂ c₁ c₂ => do
    let K₁ ← OracleComp.query (spec := PrimSpec ι q) (.inv ℓ₁)
    let K₂ ← OracleComp.query (spec := PrimSpec ι q) (.inv ℓ₂)
    let ℓ ← OracleComp.query (spec := PrimSpec ι q) (.fwd (affComb c₁ K₁ c₂ K₂))
    return some ℓ

/-- A group query as queries to a permutation used as labeling: a labeling query evaluates it; a
group operation inverts it on the two labels and evaluates it on the combination. -/
private def toPerm : (query : GroupQuery q (ZMod q)) →
    OracleComp (RandomPermutation.PermOracleSpec (ZMod q)) (GroupOracleSpec q (ZMod q) query)
  | .label β => OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.forward β)
  | .op ℓ₁ ℓ₂ c₁ c₂ => do
    let y₁ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ₁)
    let y₂ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q)) (.inverse ℓ₂)
    let ℓ ← OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
      (.forward (c₁ * y₁ + c₂ * y₂))
    return some ℓ

/-- The adversary `D` on primitive queries: its generator and inputs are the labels of the forms
`1` and `X i`, and each of its outputs is read as the key of that label. -/
private noncomputable def primGame
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) :
    OracleComp (PrimSpec ι q) (γ × (κ → AffForm ι q)) := do
  let u ← tabulateM (R := ZMod q)
    (fun o => OracleComp.query (spec := PrimSpec ι q) (.fwd (affStartKey o)))
    (Finset.univ : Finset (Option ι)).toList
  let out ← OracleComp.interpret toPrim (D (u none) fun i => u (some i))
  let F ← tabulateM (R := AffForm ι q)
    (fun k => OracleComp.query (spec := PrimSpec ι q) (.inv (out.2 k)))
    (Finset.univ : Finset κ).toList
  return (out.1, F)

/-- The adversary `D` on permutation queries: its generator and inputs are the labels of `1` and
`x i`, and each of its outputs is read as the preimage of that label. -/
private noncomputable def permGame (x : ι → ZMod q)
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) :
    OracleComp (RandomPermutation.PermOracleSpec (ZMod q)) (γ × (κ → ZMod q)) := do
  let u ← tabulateM (R := ZMod q)
    (fun o => OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
      (.forward (affStartVal x o)))
    (Finset.univ : Finset (Option ι)).toList
  let out ← OracleComp.interpret toPerm (D (u none) fun i => u (some i))
  let v ← tabulateM (R := ZMod q)
    (fun k => OracleComp.query (spec := RandomPermutation.PermOracleSpec (ZMod q))
      (.inverse (out.2 k)))
    (Finset.univ : Finset κ).toList
  return (out.1, v)

/-- `primGame D` makes at most `3T + |ι| + 1 + |κ|` primitive queries: one for each input, at
most three for each group query, and one for each output. -/
private theorem isQueryBounded_primGame {T : ℕ}
    {D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))}
    (hD : ∀ g u, (D g u).IsQueryBounded T) :
    (primGame D).IsQueryBounded (3 * T + Fintype.card ι + 1 + Fintype.card κ) := by
  have hq (p : Prim ι q) : (OracleComp.query (spec := PrimSpec ι q) p).IsQueryBounded 1 :=
    IsCostBounded.query p
  have htoPrim : ∀ query : GroupQuery q (ZMod q),
      (toPrim (ι := ι) query).IsQueryBounded ((fun _ : GroupQuery q (ZMod q) => 3) query) := fun
    | .label _ => (hq _).mono (by norm_num)
    | .op _ _ _ _ => (hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind_pure
  refine ((isQueryBounded_tabulateM (R := ZMod q) (fun _ => hq _) _).bind fun _ =>
    (IsCostBounded.interpret htoPrim ((hD _ _).isCostBounded_mul_of_forall_le fun _ => le_rfl)).bind
      fun _ => (isQueryBounded_tabulateM (R := AffForm ι q)
        (fun _ => hq _) _).bind_pure).mono ?_
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_option]
  omega

/-- Against a permutation `σ`, the permutation queries of `toPerm` answer as the group oracle of
`σ`. -/
private theorem interpret_evalPerm_toPerm (σ : Equiv.Perm (ZMod q))
    (query : GroupQuery q (ZMod q)) :
    OracleComp.interpret (fun p => PMF.pure (RandomPermutation.evalPerm σ p)) (toPerm query) =
      PMF.pure (answer σ query) := by
  cases query with
  | label β => simp [toPerm]
  | op ℓ₁ ℓ₂ c₁ c₂ =>
    obtain ⟨β₁, rfl⟩ := σ.surjective ℓ₁
    obtain ⟨β₂, rfl⟩ := σ.surjective ℓ₂
    simp [toPerm, answer_op_label σ.injective, pmf_norm]

/-- Against a permutation `σ`, `permGame x D` runs `D` on the labels `σ 1` and `σ (x i)` against
the group oracle of `σ` and reads its outputs through `σ.symm`. -/
private theorem interpret_evalPerm_permGame (σ : Equiv.Perm (ZMod q)) (x : ι → ZMod q)
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) :
    OracleComp.interpret (fun p => PMF.pure (RandomPermutation.evalPerm σ p)) (permGame x D) =
      (OracleComp.interpret (fun query => PMF.pure (answer σ query))
        (D (σ 1) fun i => σ (x i))).map fun out => (out.1, fun k => σ.symm (out.2 k)) := by
  rw [permGame]
  simp only [interp_norm, pmf_norm, OracleComp.interpret_interpret, interpret_evalPerm_toPerm]
  rw [interpret_tabulateM_pure (spec := RandomPermutation.PermOracleSpec (ZMod q)) (R := ZMod q) _
    (fun o => OracleComp.query (.forward (affStartVal x o))) (fun o => σ (affStartVal x o))
    (fun _ => by simp)]
  simp only [pmf_norm, Finset.mem_toList, Finset.mem_univ, ite_true, affStartVal]
  refine (congrArg (PMF.bind _) (funext fun out => by
    rw [interpret_tabulateM_pure (spec := RandomPermutation.PermOracleSpec (ZMod q)) (R := ZMod q) _
      (fun k => OracleComp.query (.inverse (out.2 k))) (fun k => σ.symm (out.2 k))
      (fun _ => by simp)]
    simp [pmf_norm])).trans (PMF.bind_pure_comp _ _)

section Games

variable [NeZero q]

omit [DecidableEq ι] in
private theorem consistent_of_mem_support_withBadFlag (x : ι → ZMod q) (p : Prim ι q)
    (s : Tab ι q × Bool) (hs : Consistent x s.1) (a : PrimSpec ι q p) (s' : Tab ι q × Bool)
    (h : (a, s') ∈ (withBadFlag (realStep x) p s).support) : Consistent x s'.1 := by
  supp_cases h [withBadFlag] with ⟨z, hz, heq⟩
  exact (show z.2.1 = s'.1 from congrArg (fun r => r.2.1) heq) ▸
    consistent_of_mem_support_realStep hs p hz

omit [DecidableEq ι] in
private theorem realFl_fwd_map {x : ι → ZMod q} {s : Tab ι q × Bool} (hs : Consistent x s.1)
    (K : AffForm ι q) :
    ((withBadFlag (realStep x) (.fwd K)).run s).map (fun y => (y.1, tableRep (affEval x) y.2.1)) =
      (RandomPermutation.answer (.forward (affEval x K))).run (tableRep (affEval x) s.1) :=
  withBadFlag_map_state (realStep x) (.fwd K) s id (tableRep (affEval x)) (realStep_fwd_map hs K)

omit [DecidableEq ι] in
private theorem realFl_inv_map {x : ι → ZMod q} {s : Tab ι q × Bool} (hs : Consistent x s.1)
    (ℓ : ZMod q) :
    ((withBadFlag (realStep x) (.inv ℓ)).run s).map
        (fun y => (affEval x y.1, tableRep (affEval x) y.2.1)) =
      (RandomPermutation.answer (.inverse ℓ)).run (tableRep (affEval x) s.1) :=
  withBadFlag_map_state (realStep x) (.inv ℓ) s (affEval x) (tableRep (affEval x))
    (realStep_inv_map hs ℓ)

omit [DecidableEq ι] in
/-- The real handler on one group query, read at `x`, is the lazy permutation on that query. -/
private theorem realGroup_step (x : ι → ZMod q) (query : GroupQuery q (ZMod q))
    (s : Tab ι q × Bool) (hs : Consistent x s.1) :
    ((OracleComp.interpret (withBadFlag (realStep x)) (toPrim query)).run s).map
        (fun y => (y.1, tableRep (affEval x) y.2.1)) =
      (OracleComp.interpret RandomPermutation.answer (toPerm query)).run
        (tableRep (affEval x) s.1) := by
  cases query with
  | label β =>
    simpa only [toPrim, toPerm, OracleComp.interpret_query, affEval_zero_left] using
      realFl_fwd_map hs ⟨0, β⟩
  | op ℓ₁ ℓ₂ c₁ c₂ =>
    let r (s : Tab ι q × Bool) := tableRep (affEval x) s.1
    let I (s : Tab ι q × Bool) : Prop := Consistent x s.1
    simp only [toPrim, toPerm, interp_norm, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure]
    exact map_bind_eq_of_step (affEval x) id r I (realFl_inv_map hs ℓ₁)
      (consistent_of_mem_support_withBadFlag x (.inv ℓ₁) s hs) _ _ fun K₁ s₁ hs₁ =>
      map_bind_eq_of_step (affEval x) id r I (realFl_inv_map hs₁ ℓ₂)
        (consistent_of_mem_support_withBadFlag x (.inv ℓ₂) s₁ hs₁) _ _ fun K₂ s₂ hs₂ =>
      map_bind_eq_of_step id id r (fun _ => True)
        (affEval_comb x c₁ c₂ K₁ K₂ ▸ realFl_fwd_map hs₂ (affComb c₁ K₁ c₂ K₂))
        (fun _ _ _ => trivial) _ _ fun _ _ _ => by simp only [PMF.pure_map, id]

/-- The real handler on `primGame D`, read at `x`, is the lazy permutation on `permGame x D`. -/
private theorem real_eq_lazy (x : ι → ZMod q)
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) :
    ((OracleComp.interpret (withBadFlag (realStep x)) (primGame D)).run ([], false)).map
        (fun r => ((r.1.1, fun k => affEval x (r.1.2 k)), tableRep (affEval x) r.2.1)) =
      (OracleComp.interpret RandomPermutation.answer (permGame x D)).run [] := by
  let r (s : Tab ι q × Bool) := tableRep (affEval x) s.1
  let I (s : Tab ι q × Bool) : Prop := Consistent x s.1
  let ψ (b : γ × (κ → AffForm ι q)) := (b.1, fun k => affEval x (b.2 k))
  have hinv {α : Type} (p : OracleComp (PrimSpec ι q) α) s (hs : I s) :=
    OracleComp.run_interpret_invariant _ I (consistent_of_mem_support_withBadFlag x) p s hs
  simp only [primGame, permGame, interp_norm, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure]
  refine map_bind_eq_of_step (fun (t : Option ι → ZMod q) o => id (t o)) ψ r I
    (map_run_tabulateM _ _ _ _ id rfl r I (consistent_of_mem_support_withBadFlag x)
      (fun o s hs => by
        simpa only [OracleComp.interpret_query, id, affEval_affStartKey] using
          realFl_fwd_map hs (affStartKey o)) _ ([], false) RandomPermutation.isPartialBijection_nil)
    (hinv _ _ RandomPermutation.isPartialBijection_nil) _ _ fun u s₁ hs₁ =>
    map_bind_eq_of_step id ψ r I (by
      rw [OracleComp.interpret_interpret, OracleComp.interpret_interpret]
      exact OracleComp.run_interpret_map_state_of_invariant _ _ r I
        (fun q => hinv (toPrim q)) (realGroup_step x) (D (u none) fun i => u (some i)) s₁ hs₁)
      (hinv _ s₁ hs₁) _ _ fun out s₂ hs₂ =>
    map_bind_eq_of_step (fun (t : κ → AffForm ι q) k => affEval x (t k)) ψ r I
      (map_run_tabulateM _ _ _ _ (affEval x) (affEval_zero x) r I
        (consistent_of_mem_support_withBadFlag x)
        (fun k s hs => by
          simpa only [OracleComp.interpret_query, id] using realFl_inv_map hs (out.2 k))
        _ s₂ hs₂) (hinv _ s₂ hs₂) _ _ fun _ _ _ => PMF.pure_map _ _

/-- With a uniform permutation as labeling, the group oracle is the real handler on primitive
queries. -/
private theorem uniform_interpret_eq_real (x : ι → ZMod q)
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) :
    (PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind (fun σ =>
        (OracleComp.interpret (fun query => PMF.pure (answer σ query))
          (D (σ 1) fun i => σ (x i))).map fun out => (out.1, fun k => σ.symm (out.2 k))) =
      ((OracleComp.interpret (withBadFlag (realStep x)) (primGame D)).run ([], false)).map
        fun r => (r.1.1, fun k => affEval x (r.1.2 k)) := by
  simpa only [Probability.PMF.monad_bind_eq_bind, interpret_evalPerm_permGame,
    ← real_eq_lazy x D, PMF.map_comp, Function.comp_def] using
    RandomPermutation.uniform_interpret_eq_lazy (permGame x D)

/-- The game against a deterministic adversary with a uniform permutation as labeling. -/
private noncomputable def detGame (W : (ι → ZMod q) → γ → (κ → ZMod q) → Bool)
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) :
    Game :=
  (PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind fun σ =>
    (PMF.uniformOfFintype (ι → ZMod q)).bind fun x =>
      (OracleComp.interpret (fun query => PMF.pure (answer σ query))
        (D (σ 1) fun i => σ (x i))).bind fun out => PMF.pure (W x out.1 fun k => σ.symm (out.2 k))

/-- The game against a deterministic adversary is the real handler on `primGame D`, averaged over
`x`. -/
private theorem detGame_eq (W : (ι → ZMod q) → γ → (κ → ZMod q) → Bool)
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) :
    detGame W D = (PMF.uniformOfFintype (ι → ZMod q)).bind fun x =>
      ((OracleComp.interpret (withBadFlag (realStep x)) (primGame D)).run ([], false)).bind
        fun r => PMF.pure (W x r.1.1 fun k => affEval x (r.1.2 k)) := by
  unfold detGame
  pmf_swap with x
  simpa only [pmf_norm] using
    congrArg (·.bind fun r => PMF.pure (W x r.1 r.2)) (uniform_interpret_eq_real x D)

/-- For a fixed `x`, the real and symbolic games differ on `true` by at most the probability that
the symbolic table has two distinct keys agreeing at `x`. -/
private theorem real_sym_le (x : ι → ZMod q) (W : (ι → ZMod q) → γ → (κ → ZMod q) → Bool)
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) :
    let realG :=
      ((OracleComp.interpret (withBadFlag (realStep x)) (primGame D)).run ([], false)).bind
        fun r => PMF.pure (W x r.1.1 fun k => affEval x (r.1.2 k))
    let symG := ((OracleComp.interpret symOracle (primGame D)).run []).bind
      fun y => PMF.pure (W x y.1.1 fun k => affEval x (y.1.2 k))
    let errG := ((OracleComp.interpret symOracle (primGame D)).run []).bind
      fun y => PMF.pure (decide (HasImageCollision (affEval x) y.2))
    realG true ≤ symG true + errG true ∧ symG true ≤ realG true + errG true := by
  dsimp only
  have hiub := OracleComp.IdenticalUntilBad.of_flag (isFlagMonotone_withBadFlag (realStep x))
    (isFlagMonotone_withLatch symOracle (symBad x)) (realStep_agree x)
  rw [← OracleComp.run_interpret_withLatch_map_fst symOracle (symBad x) (primGame D) [] false,
    PMF.bind_map, PMF.bind_map]
  have hbad := (PMF.toOuterMeasure_mono
    ((OracleComp.interpret (withLatch symOracle (symBad x)) (primGame D)).run ([], false))
    (s := {y | FlagBad y.2}) (t := {y | HasImageCollision (affEval x) y.2.1})
    fun y hy => OracleComp.run_interpret_invariant (withLatch symOracle (symBad x))
      (fun s => s.2 = true → HasImageCollision (affEval x) s.1) (symFlag_preserve x)
      (primGame D) ([], false) (by simp) y.1 y.2 hy.2 hy.1).trans_eq
    (PMF.bind_pure_decide_apply_true _ _).symm
  exact ⟨(hiub.bind_apply_le (primGame D) ([], false) _ true).trans
      (hiub.bad_eq .. ▸ add_le_add le_rfl hbad),
    (hiub.symm.bind_apply_le (primGame D) ([], false) _ true).trans (add_le_add le_rfl hbad)⟩

end Games

/-- Under `μ`, the symbolic run of `primGame D` produces a colliding table with probability at
most `C(3T + |ι| + 1 + |κ|, 2) * ε`. -/
private theorem symRun_collision_le [NeZero q] {T : ℕ} (μ : PMF (ι → ZMod q)) {ε : ℝ≥0∞}
    (hε : ∀ {K K' : AffForm ι q}, K ≠ K' → μ.toOuterMeasure {x | affEval x K = affEval x K'} ≤ ε)
    {D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))}
    (hD : ∀ g u, (D g u).IsQueryBounded T) :
    (μ.bind fun x => ((OracleComp.interpret symOracle (primGame D)).run []).bind fun y =>
      PMF.pure (decide (HasImageCollision (affEval x) y.2))) true ≤
      (((3 * T + Fintype.card ι + 1 + Fintype.card κ).choose 2 : ℕ) : ℝ≥0∞) * ε := by
  classical
  rw [PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun y hy => by
    rw [PMF.bind_pure_decide_apply_true _ (fun x : ι → ZMod q => HasImageCollision (affEval x) y.2)]
    have : y.2.length ≤ 3 * T + Fintype.card ι + 1 + Fintype.card κ := by
      simpa using (isQueryBounded_primGame hD).measure_le symOracle List.length
        length_le_of_mem_support_symOracle (s := []) hy
    exact (Internal.toOuterMeasure_hasImageCollision_le_of_bound μ affEval y.2
      fun _ _ _ _ h => hε h).trans (by gcongr)

/-- A test that holds on at most an `ε` fraction of the points holds at a uniform point with
probability at most `ε`. -/
private theorem uniform_bind_apply_true_le [NeZero q] {E : (ι → ZMod q) → Bool} {ε : ℝ≥0}
    (h : (((Finset.univ.filter fun x => E x).card : ℕ) : ℝ≥0) ≤ ε * (q : ℝ≥0) ^ Fintype.card ι) :
    ((PMF.uniformOfFintype (ι → ZMod q)).bind fun x => PMF.pure (E x)) true ≤ ε := by
  classical
  rw [show ((PMF.uniformOfFintype (ι → ZMod q)).bind fun x => PMF.pure (E x)) true =
      (PMF.uniformOfFintype (ι → ZMod q)).toOuterMeasure {x | E x = true} by
    simpa only [Bool.decide_eq_true] using
      PMF.bind_pure_decide_apply_true (PMF.uniformOfFintype (ι → ZMod q)) fun x => E x = true,
    PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, ZMod.card, Nat.cast_pow,
    ← div_eq_mul_inv, ENNReal.div_le_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q))]
  simpa only [Set.mem_ofPred_eq] using show _ ≤ _ by exact_mod_cast h

omit [DecidableEq κ] in
/-- **The core bound for deterministic adversaries.** The symbolic table ends with at most
`3T + |ι| + 1 + |κ|` keys, so two distinct keys agree at `x` with probability at most
`C(3T + |ι| + 1 + |κ|, 2) / q`; the keys of the outputs do not depend on `x`, so the hypothesis on
`W` bounds the symbolic game by `ε`. -/
private theorem detGame_apply_le [NeZero q] (hq : q.Prime) {T : ℕ}
    (W : (ι → ZMod q) → γ → (κ → ZMod q) → Bool)
    {D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))}
    (hD : ∀ g u, (D g u).IsQueryBounded T) (ε : ℝ≥0)
    (hW : ∀ (o : γ) (F : κ → (ι → ZMod q) × ZMod q),
      (((Finset.univ.filter fun x : ι → ZMod q =>
        W x o fun k => ∑ i, (F k).1 i * x i + (F k).2).card : ℕ) : ℝ≥0) ≤
          ε * (q : ℝ≥0) ^ Fintype.card ι) :
    detGame W D true ≤
      (((3 * T + Fintype.card ι + 1 + Fintype.card κ).choose 2 : ℕ) : ℝ≥0∞) / q + ε := by
  classical
  rw [detGame_eq, add_comm]
  refine (PMF.bind_apply_le_add_on_support _ true fun x _ => (real_sym_le x W D).1).trans
    (add_le_add ?_ ?_)
  · rw [PMF.bind_comm]
    exact PMF.bind_apply_le_on_support _ fun y _ =>
      uniform_bind_apply_true_le (hW y.1.1 fun k => ((y.1.2 k).coeff, (y.1.2 k).const))
  · simpa only [mul_one_div] using symRun_collision_le (PMF.uniformOfFintype (ι → ZMod q))
      (fun {K K'} h => toOuterMeasure_uniform_linearForm_eq_le hq (K := (K.coeff, K.const))
        (K' := (K'.coeff, K'.const)) fun heq =>
          h (AffForm.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))) hD

/-- The replies of the group oracle on labels in `ZMod q` form a finite type. -/
private instance [NeZero q] (query : GroupQuery q (ZMod q)) :
    Fintype (GroupOracleSpec q (ZMod q) query) := by
  cases query
  · exact inferInstanceAs (Fintype (ZMod q))
  · exact inferInstanceAs (Fintype (Option (ZMod q)))

omit [Fintype κ] [DecidableEq κ] in
private theorem runLabeled_eq_bind_fixCoins [NeZero q] {α : Type}
    (B : ZMod q → (ι → ZMod q) → ProbOracleComp (GroupOracleSpec q (ZMod q)) α)
    (σ : Equiv.Perm (ZMod q)) (g : ZMod q) (u : ι → ZMod q) :
    runLabeled (σ : ZMod q → ZMod q) (B g u) =
      (Probability.PMF.pi fun gu : ZMod q × (ι → ZMod q) =>
        ProbOracleComp.coinLaw (B gu.1 gu.2)).bind fun Ω =>
          OracleComp.interpret (fun query => PMF.pure (answer σ query))
            (ProbOracleComp.fixCoins (B g u) (Ω (g, u))) := by
  rw [runLabeled, ← ProbOracleComp.bind_interpret_fixCoins (B g u) (answer σ),
    ← Probability.PMF.pi_map_eval (fun gu : ZMod q × (ι → ZMod q) =>
      ProbOracleComp.coinLaw (B gu.1 gu.2)) (g, u), PMF.bind_map]
  rfl

omit [Fintype κ] [DecidableEq κ] in
/-- Fixing the adversary's coins for each pair of inputs makes the game an average of games against
deterministic adversaries. -/
private theorem permLinearGame_eq_bind_detGame [NeZero q]
    (W : (ι → ZMod q) → γ → (κ → ZMod q) → Bool)
    (B : ZMod q → (ι → ZMod q) →
      ProbOracleComp (GroupOracleSpec q (ZMod q)) (γ × (κ → ZMod q))) :
    permLinearGame W B =
      (Probability.PMF.pi fun gu : ZMod q × (ι → ZMod q) =>
        ProbOracleComp.coinLaw (B gu.1 gu.2)).bind fun Ω =>
          detGame W fun g u => ProbOracleComp.fixCoins (B g u) (Ω (g, u)) := by
  unfold permLinearGame detGame
  simp_rw [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, runLabeled_eq_bind_fixCoins B]
  pmf_swap

/-! ### The bound -/

/-- **Bound for games with linear inputs.** For prime `q`, suppose that for every output value
`o` and every choice of linear forms `F k` for the outputs, `W` holds on at most an `ε` fraction of
the points. Then an adversary that makes at most `T` queries to the group oracle on every path wins
the game with linear inputs with probability at most `C(3T + |ι| + 1 + |κ|, 2) / q + ε`. -/
theorem succProbability_linearGame_le [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (hq : q.Prime) {T : ℕ} (W : (ι → ZMod q) → γ → (κ → ZMod q) → Bool)
    {A : S → (ι → S) → ProbOracleComp (GroupOracleSpec q S) (γ × (κ → S))}
    (hA : ∀ g u, (A g u).IsQueryBounded T) (ε : ℝ≥0)
    (hW : ∀ (o : γ) (F : κ → (ι → ZMod q) × ZMod q),
      (((Finset.univ.filter fun x : ι → ZMod q =>
        W x o fun k => ∑ i, (F k).1 i * x i + (F k).2).card : ℕ) : ℝ≥0) ≤
          ε * (q : ℝ≥0) ^ Fintype.card ι) :
    (linearGame W A).succProbability ≤
      (((3 * T + Fintype.card ι + 1 + Fintype.card κ).choose 2 : ℕ) : ℝ≥0) / q + ε := by
  ennreal_to_nnreal [Game.succProbability] using
    (linearGame_le_bind_permLinearGame W A).trans (PMF.bind_apply_le_on_support _ fun j _ => by
      rw [permLinearGame_eq_bind_detGame]
      exact PMF.bind_apply_le_on_support _ fun Ω _ =>
        detGame_apply_le hq W (fun g u => ProbOracleComp.isQueryBounded_fixCoins
          (isQueryBounded_relabelOut j hA g u) _) ε hW)

/-! ### Distinguishing games with arbitrary exponent distributions -/

section DistGame

omit [Fintype ι] [DecidableEq ι] in
/-- A generic-group distinguishing game with input exponent distribution `μ : PMF (ι → ZMod q)`:
draw a uniform injective labeling `L : ZMod q ↪ S` and `x ← μ`, give the adversary `L 1` and
`fun i => L (x i)`, run it against `answer L`, and return its Boolean output. -/
@[expose] noncomputable def distGame {ι : Type}
    [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)] (μ : PMF (ι → ZMod q))
    (A : S → (ι → S) → ProbOracleComp (GroupOracleSpec q S) Bool) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let x ← μ
  runLabeled L (A (L 1) fun i => L (x i))

private noncomputable def detDistGame [NeZero q] (μ : PMF (ι → ZMod q))
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) Bool) : Game :=
  (PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind fun σ =>
    μ.bind fun x =>
      OracleComp.interpret (fun query => PMF.pure (answer σ query)) (D (σ 1) fun i => σ (x i))

private noncomputable def symDistGame [NeZero q]
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) Bool) : Game :=
  ((OracleComp.interpret symOracle
    (primGame (κ := Empty) (γ := Bool) fun g u => (fun b => (b, Empty.elim)) <$> D g u)).run
    []).bind fun y => PMF.pure y.1.1

private theorem detDistGame_eq [NeZero q] (μ : PMF (ι → ZMod q))
    (D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) Bool) :
    detDistGame μ D = μ.bind fun x =>
      ((OracleComp.interpret (withBadFlag (realStep x))
        (primGame (κ := Empty) (γ := Bool) fun g u => (fun b => (b, Empty.elim)) <$> D g u)).run
        ([], false)).bind fun r => PMF.pure r.1.1 := by
  unfold detDistGame
  pmf_swap with x
  simpa only [OracleComp.interpret_map, pmf_norm] using
    congrArg (fun p => p.bind fun r => PMF.pure r.1)
      (uniform_interpret_eq_real x (κ := Empty) (γ := Bool)
        fun g u => (fun b => (b, Empty.elim)) <$> D g u)

private theorem advantage_detDistGame_symDistGame_le [NeZero q] {T : ℕ}
    (μ : PMF (ι → ZMod q)) {ε : ℝ≥0}
    (hμ : ∀ K K' : (ι → ZMod q) × ZMod q, K ≠ K' →
      Game.succProbability (μ.bind fun x => PMF.pure (decide (∑ i, K.1 i * x i + K.2 =
        ∑ i, K'.1 i * x i + K'.2))) ≤ ε)
    {D : ZMod q → (ι → ZMod q) → OracleComp (GroupOracleSpec q (ZMod q)) Bool}
    (hD : ∀ g u, (D g u).IsQueryBounded T) :
    Game.advantage (detDistGame μ D) (symDistGame D) ≤
      ((3 * T + Fintype.card ι + 1).choose 2 : ℝ≥0) * ε := by
  classical
  let D' g u := (fun b => (b, (Empty.elim : Empty → ZMod q))) <$> D g u
  rw [detDistGame_eq, ← PMF.bind_const μ (symDistGame D)]
  refine (Game.advantage_bind_le_succProbability_bind μ _ _ _ fun x =>
    real_sym_le x (fun _ b _ => b) D').trans ?_
  ennreal_to_nnreal [Game.succProbability] using by
    simpa only [Fintype.card_empty, add_zero] using symRun_collision_le μ
      (fun {K K'} hne =>
        (PMF.bind_pure_decide_apply_true μ (fun x => affEval x K = affEval x K')).symm ▸
        (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).symm ▸ ENNReal.coe_le_coe.mpr
          (hμ (K.coeff, K.const) (K'.coeff, K'.const) fun heq =>
            hne (AffForm.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))))
      (D := D') fun g u => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hD g u)

private theorem distGame_eq_bind_detDistGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (μ : PMF (ι → ZMod q)) (A : S → (ι → S) → ProbOracleComp (GroupOracleSpec q S) Bool) :
    distGame μ A =
      (PMF.uniformOfFintype (ZMod q ↪ S)).bind fun j =>
        (Probability.PMF.pi fun gu : ZMod q × (ι → ZMod q) =>
          ProbOracleComp.coinLaw (relabel j (A (j gu.1) fun i => j (gu.2 i)))).bind fun Ω =>
            detDistGame μ fun g u =>
              ProbOracleComp.fixCoins (relabel j (A (j g) fun i => j (u i))) (Ω (g, u)) := by
  unfold distGame detDistGame
  simp only [PMF.monad_bind_eq_bind]
  rw [PMF.uniformOfFintype_embedding_bind_perm_trans]
  refine congrArg (PMF.bind _) (funext fun j => ?_)
  refine (congrArg (PMF.bind _) (funext fun σ => congrArg (PMF.bind μ) (funext fun x =>
    (runLabeled_relabel j σ _).symm.trans
      (runLabeled_eq_bind_fixCoins
        (fun g u => relabel j (A (j g) fun i => j (u i))) σ _ _)))).trans ?_
  pmf_swap

omit [DecidableEq ι] in
/-- **Generic-group distinguishing bound for arbitrary exponent distributions.** If distinct linear
forms agree with probability at most `ε₁` under `μ₁` and at most `ε₂` under `μ₂`, then any
adversary making at most `T` group oracle queries distinguishes `distGame μ₁ A` from
`distGame μ₂ A` with advantage at most `C(3T + |ι| + 1, 2) * (ε₁ + ε₂)`. -/
theorem advantage_distGame_le [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    {μ₁ μ₂ : PMF (ι → ZMod q)} {ε₁ ε₂ : ℝ≥0} {T : ℕ}
    {A : S → (ι → S) → ProbOracleComp (GroupOracleSpec q S) Bool}
    (hA : ∀ g u, (A g u).IsQueryBounded T)
    (h₁ : ∀ K K' : (ι → ZMod q) × ZMod q, K ≠ K' →
      Game.succProbability (μ₁.bind fun x =>
        PMF.pure (decide (∑ i, K.1 i * x i + K.2 = ∑ i, K'.1 i * x i + K'.2))) ≤ ε₁)
    (h₂ : ∀ K K' : (ι → ZMod q) × ZMod q, K ≠ K' →
      Game.succProbability (μ₂.bind fun x =>
        PMF.pure (decide (∑ i, K.1 i * x i + K.2 = ∑ i, K'.1 i * x i + K'.2))) ≤ ε₂) :
    Game.advantage (distGame μ₁ A) (distGame μ₂ A) ≤
      ((3 * T + Fintype.card ι + 1).choose 2 : ℝ≥0) * (ε₁ + ε₂) := by
  classical
  rw [distGame_eq_bind_detDistGame μ₁ A, distGame_eq_bind_detDistGame μ₂ A]
  peel_binds j Ω
  let D g u := ProbOracleComp.fixCoins (relabel j (A (j g) fun i => j (u i))) (Ω (g, u))
  have hD (g : ZMod q) (u : ι → ZMod q) :=
    ProbOracleComp.isQueryBounded_fixCoins (isQueryBounded_relabel j (hA _ _)) (Ω (g, u))
  rw [mul_add]
  game_trans symDistGame D using
    [advantage_detDistGame_symDistGame_le μ₁ h₁ hD, advantage_detDistGame_symDistGame_le μ₂ h₂ hD]

end DistGame

end Cslib.Crypto.GenericGroup
