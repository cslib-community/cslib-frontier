/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Certificates.PolyTime
import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.PolyTime -- shake: keep
import CslibFrontier.Tactic.PolyTime

/-!
# Client tests for polynomial-time giant detection, local certificates, and case classification

External `module` usability client (without `import all`) exercising `Giant.PolyTime`,
`Certificates.LocalPolyTime`, and `Certificates.PolyTime` across:

* Degenerate `deg = 0, 1, 2` boundary checks (`isGiant`, `isSymmetric`, `isKTransitive`,
  `transitivityDegree`, `aggregateStep`, and `aggregateCerts` generator caps).
* Concrete small-group witnesses (`S_3`, `A_3`, `A_4`, `V_4`, `D_4`) verifying exact giantness,
  symmetry, `k`-transitivity, and exact transitivity degrees.
* Extended-degree `BaseAction` witnesses demonstrating `buildGiantWitness` / `verifyGiantWitness`,
  affected vs unaffected points (`affectedPoints`, `unaffectedPoints`), `preservesStringOn`,
  `verifyFullCert`, and `verifyNonFullCert`.
* External-module semantic API usability checks chaining `beardInit`,
  `toSubgroup_testSetStabilizer`, `stabAEmbed` interface lemmas, and `beardEnlarge_spec`, and
  instantiating `orbitalColorOf_isCoherent2`, `toSubgroup_aggregateCerts_le_autG`, and
  `classifyAggCase_spec` without `import all`.
* End-to-end `ComputableInPolyTime` composition via `polytime` from an external `module`.
-/

namespace CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.GiantCertsPolyTime

open Cslib.Algorithms.GraphIsomorphism.Babai
open Cslib.Algorithms.GraphIsomorphism.Babai.Sims
open Cslib.Algorithms.GraphIsomorphism.Babai.Giant
open Cslib.Algorithms.GraphIsomorphism.Babai.Certificates
open Cslib.GroupTheory
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Degenerate `deg = 0, 1, 2` boundary and generator-cap witnesses -/

/-- Degenerate `deg = 0, 1, 2` checks: `isGiant`, `isSymmetric`, `isKTransitive`,
`transitivityDegree`, `aggregateStep`, and `aggregateCerts` maintain `gens.length ≤ deg ^ 2`. -/
example :
    let g0 : PermGroupGen := ⟨0, [FinPerm.id 0, FinPerm.id 0]⟩
    let g1 : PermGroupGen := ⟨1, [FinPerm.id 1, FinPerm.id 1, FinPerm.id 1]⟩
    let g2Triv : PermGroupGen := ⟨2, []⟩
    let g2Sym : PermGroupGen := ⟨2, [swapPerm 2 0 1]⟩
    isGiant g0 = true ∧
      isSymmetric g0 = true ∧
      transitivityDegree g0 = 0 ∧
      isGiant g1 = true ∧
      isSymmetric g1 = true ∧
      transitivityDegree g1 = 1 ∧
      isGiant g2Triv = true ∧
      isSymmetric g2Triv = false ∧
      isKTransitive g2Triv 1 = false ∧
      transitivityDegree g2Triv = 0 ∧
      isGiant g2Sym = true ∧
      isSymmetric g2Sym = true ∧
      isKTransitive g2Sym 2 = true ∧
      transitivityDegree g2Sym = 2 ∧
      (aggregateStep g1 g1).gens.length ≤ 1 ^ 2 ∧
      (aggregateCerts 2 [g2Sym, g2Sym, g2Sym, g2Sym, g2Sym]).gens.length ≤ 2 ^ 2 := by
  intro g0 g1 g2Triv g2Sym
  simp only [g0, g1, g2Triv, g2Sym, isGiant, isSymmetric, isKTransitive, transitivityDegree,
    aggregateStep, aggregateCerts, generate, mem, memTable, buildTable, buildState_eq_iterate]
  decide

/-! ### 2. Concrete small-group witnesses (`S_3`, `A_3`, `A_4`, `V_4`, `D_4`) -/

/-- Pre-stepped Schreier-Sims table witnesses for `S_3`, `A_3`, `A_4`, `V_4`, and `D_4`:
exact giant detection, symmetry, `k`-transitivity, and transitivity degree. -/
example :
    let b3 := BaseOrder.standard 3
    let b4 := BaseOrder.standard 4
    let s3 : PermGroupGen := ⟨3, [⟨3, [1, 0, 2]⟩, ⟨3, [0, 2, 1]⟩]⟩
    let a3 : PermGroupGen := ⟨3, [⟨3, [1, 2, 0]⟩]⟩
    let a4 : PermGroupGen := ⟨4, [⟨4, [1, 2, 0, 3]⟩, ⟨4, [1, 0, 3, 2]⟩]⟩
    let v4 : PermGroupGen := ⟨4, [⟨4, [1, 0, 3, 2]⟩, ⟨4, [2, 3, 0, 1]⟩]⟩
    let d4 : PermGroupGen := ⟨4, [⟨4, [1, 2, 3, 0]⟩, ⟨4, [0, 3, 2, 1]⟩]⟩
    let stS3 := (buildStep b3)^[25] (buildInit b3 s3)
    let stA3 := (buildStep b3)^[15] (buildInit b3 a3)
    let stA4 := (buildStep b4)^[55] (buildInit b4 a4)
    let stV4 := (buildStep b4)^[30] (buildInit b4 v4)
    let stD4 := (buildStep b4)^[45] (buildInit b4 d4)
    stS3.pending = [] ∧ stA3.pending = [] ∧ stA4.pending = [] ∧
      stV4.pending = [] ∧ stD4.pending = [] ∧
      isGiantTable b3 stS3.table = true ∧
      transitivityDegreeTable stS3.table = 3 ∧
      isKTransitiveTable stS3.table 3 = true ∧
      isGiantTable b3 stA3.table = true ∧
      memTable b3 stA3.table (swapPerm 3 0 1) = false ∧
      transitivityDegreeTable stA3.table = 1 ∧
      isKTransitiveTable stA3.table 2 = false ∧
      isGiantTable b4 stA4.table = true ∧
      memTable b4 stA4.table (swapPerm 4 0 1) = false ∧
      transitivityDegreeTable stA4.table = 2 ∧
      isKTransitiveTable stA4.table 3 = false ∧
      isGiantTable b4 stV4.table = false ∧
      transitivityDegreeTable stV4.table = 1 ∧
      isGiantTable b4 stD4.table = false ∧
      transitivityDegreeTable stD4.table = 1 := by
  decide

/-! ### 3. `BaseAction`, affected points, and local certificate witnesses -/

/-- `A_3` acting on `[0, 1, 2]` inside `deg = 4` (with point `3` fixed): valid giant `BaseAction`,
`buildGiantWitness` passes `verifyGiantWitness`, and points `0, 1, 2` are affected while `3` is
unaffected. -/
example :
    let a3ext : PermGroupGen := ⟨4, [⟨4, [1, 2, 0, 3]⟩]⟩
    let act : BaseAction := ⟨a3ext, [0, 1, 2]⟩
    let w := buildGiantWitness act
    act.isValid = true ∧
      act.isGiant = true ∧
      verifyGiantWitness act w = true ∧
      affectedPoints act [0, 1, 2, 3] = [0, 1, 2] ∧
      unaffectedPoints act [0, 1, 2, 3] = [3] := by
  intro a3ext act w
  have hbuild : ∀ (b : BaseOrder) (G : PermGroupGen) (k : ℕ),
      k ≤ buildFuel b.deg G.gens.length →
      ((buildStep b)^[k] (buildInit b G)).pending = [] →
      buildTable b G = ((buildStep b)^[k] (buildInit b G)).table := fun b G k hk hdone => by
    rw [buildTable, buildState_eq_iterate,
      show buildFuel b.deg G.gens.length = (buildFuel b.deg G.gens.length - k) + k by omega,
      Function.iterate_add_apply, Function.iterate_fixed (by simp only [buildStep, hdone])]
  have hdegA3 : a3ext.deg = 4 := rfl
  have hdegRes : (restrictGroupRaw [0, 1, 2] a3ext).deg = 3 := rfl
  have htRes := hbuild (BaseOrder.standard 3) (restrictGroupRaw [0, 1, 2] a3ext) 25
    (by decide) (by decide)
  have htP : ∀ x ∈ ([0, 1, 2, 3] : List ℕ), buildTable (BaseOrder.pointFirst 4 x) a3ext =
      ((buildStep (BaseOrder.pointFirst 4 x))^[25]
        (buildInit (BaseOrder.pointFirst 4 x) a3ext)).table := by
    intro x hx
    fin_cases hx <;> exact hbuild _ _ 25 (by decide) (by decide)
  have htSub : ∀ x ∈ ([0, 1, 2, 3] : List ℕ),
      buildTable (BaseOrder.standard 3)
        (restrictGroupRaw [0, 1, 2] (strongGenSet ((buildStep (BaseOrder.pointFirst 4 x))^[25]
          (buildInit (BaseOrder.pointFirst 4 x) a3ext)).table 1)) =
      ((buildStep (BaseOrder.standard 3))^[25] (buildInit (BaseOrder.standard 3)
        (restrictGroupRaw [0, 1, 2] (strongGenSet ((buildStep (BaseOrder.pointFirst 4 x))^[25]
          (buildInit (BaseOrder.pointFirst 4 x) a3ext)).table 1)))).table := by
    intro x hx
    fin_cases hx <;> exact hbuild _ _ 25 (by decide) (by decide)
  have hAff : ∀ x ∈ ([0, 1, 2, 3] : List ℕ), isAffectedPoint act x = decide (x ∈ [0, 1, 2]) := by
    intro x hx
    simp only [act, isAffectedPoint, stabilizer, prefixStabilizer, isGiant, hdegA3,
      restrictGroupRaw_deg]
    rw [htP x hx]
    have hlen : ([0, 1, 2] : List ℕ).length = 3 := rfl
    rw [hlen, htSub x hx]
    fin_cases hx <;> decide
  have hVal : act.isValid = true := by decide
  have hGiant : act.isGiant = true := by
    simp only [act, BaseAction.isGiant, isGiant, hdegRes]
    rw [htRes]
    decide
  refine ⟨hVal, hGiant, verifyGiantWitness_buildGiantWitness
    ((BaseAction.isValid_eq_true_iff act).1 hVal)
    ((BaseAction.isGiant_eq_true_iff act ((BaseAction.isValid_eq_true_iff act).1 hVal)).1 hGiant),
    ?_, ?_⟩
  · simp only [affectedPoints, List.filter, hAff 0 (by decide), hAff 1 (by decide),
      hAff 2 (by decide), hAff 3 (by decide)]
    decide
  · simp only [unaffectedPoints, List.filter, hAff 0 (by decide), hAff 1 (by decide),
      hAff 2 (by decide), hAff 3 (by decide)]
    decide

/-- Concrete `preservesStringOn`, `verifyFullCert`, and `verifyNonFullCert` acceptance and
rejection witnesses on `A_3` (inside `deg = 4`) and `V_4`. -/
example :
    let a3ext : PermGroupGen := ⟨4, [⟨4, [1, 2, 0, 3]⟩]⟩
    let v4 : PermGroupGen := ⟨4, [⟨4, [1, 0, 3, 2]⟩, ⟨4, [2, 3, 0, 1]⟩]⟩
    let act : BaseAction := ⟨a3ext, [0, 1, 2]⟩
    let sV4 : ConcreteBeardState := ⟨[0, 1, 2, 3], v4⟩
    preservesStringOn a3ext [0, 1, 2, 3] [7, 7, 7, 9] = true ∧
      preservesStringOn a3ext [0, 1, 2, 3] [0, 1, 2, 9] = false ∧
      verifyFullCert act [7, 7, 7, 9] [0, 1, 2] a3ext = true ∧
      verifyFullCert act [0, 1, 2, 9] [0, 1, 2] a3ext = false ∧
      verifyNonFullCert sV4 [0, 1, 2, 3] v4 = true ∧
      verifyNonFullCert sV4 [0, 1, 2, 3] a3ext = false := by
  intro a3ext v4 act sV4
  have hshort : ∀ (b : BaseOrder) (G : PermGroupGen) (k : ℕ),
      k ≤ buildFuel b.deg G.gens.length →
      ((buildStep b)^[k] (buildInit b G)).pending = [] →
      buildTable b G = ((buildStep b)^[k] (buildInit b G)).table := by
    intro b G k hk hdone
    rw [buildTable, buildState_eq_iterate,
      show buildFuel b.deg G.gens.length = (buildFuel b.deg G.gens.length - k) + k by omega,
      Function.iterate_add_apply, Function.iterate_fixed (by simp only [buildStep, hdone])]
  have hdegA3 : a3ext.deg = 4 := rfl
  have hdegV4 : v4.deg = 4 := rfl
  have hdegRes : (restrictGroupRaw [0, 1, 2] a3ext).deg = 3 := rfl
  have htStd := hshort (BaseOrder.standard 4) a3ext 25 (by decide) (by decide)
  have htRes := hshort (BaseOrder.standard 3) (restrictGroupRaw [0, 1, 2] a3ext) 25
    (by decide) (by decide)
  have htV4 := hshort (BaseOrder.standard 4) v4 30 (by decide) (by decide)
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · simp only [act, verifyFullCert, BaseAction.isGiant, isGiant, mem, hdegA3, hdegRes]
    rw [htStd, htRes]
    decide
  · simp only [act, verifyFullCert, BaseAction.isGiant, isGiant, mem, hdegA3, hdegRes]
    rw [htStd, htRes]
    decide
  · simp only [sV4, verifyNonFullCert, isGiant, mem, hdegV4]
    rw [htV4]
    decide
  · simp only [sV4, verifyNonFullCert, isGiant, mem, hdegA3]
    rw [htStd]
    decide

/-! ### 4. External-module semantic API usability witnesses -/

/-- External-module check chaining `beardInit` and `toSubgroup_testSetStabilizer` directly into
`beardEnlarge_spec` via `map_top_stabAEmbed`, `stabAEmbed_apply`, `stabAEmbed_eq`, and
`stabAEmbed_injective` without `import all`. -/
example {act : BaseAction} (hact : act.Valid)
    (hG : Perm.AltQuotient.IsGiant (act.hom hact)) {testSet : List ℕ}
    (hnd : testSet.Nodup) (hsub : ∀ a ∈ testSet, a ∈ act.base)
    {L : Type*} (x : Fin act.group.deg → L) :
    let s0 := beardInit act testSet
    let res := beardEnlarge s0 testSet (List.range act.group.deg)
    res.nextWindow.Nodup ∧
      {i : Fin act.group.deg | i.val ∈ res.nextWindow} =
        (Perm.Certificates.beardStep (act.hom hact) (testSetFinset act.base testSet) x
          ⟨∅, ⊤⟩).window ∧
      res.psiAKernel.toSubgroupAt ((kernel_deg _ _).trans (testSetStabilizer_deg act testSet))
          (kernel_valid (testSetStabilizer_valid hact hG hnd hsub) _) ≤
        act.group.toSubgroup hact.group_valid := by
  intro s0 res
  have hH0 : s0.group.toSubgroupAt (testSetStabilizer_deg act testSet)
      (testSetStabilizer_valid hact hG hnd hsub) =
      (⊤ : Subgroup (Perm.Certificates.stabA (act.hom hact)
        (testSetFinset act.base testSet))).map (stabAEmbed hact testSet) := by
    rw [map_top_stabAEmbed]
    exact toSubgroup_testSetStabilizer hact hG hnd hsub
  obtain ⟨-, -, hnd_next, hwin, hker⟩ := beardEnlarge_spec hact hnd hsub
    (testSetStabilizer_deg act testSet) (testSetStabilizer_valid hact hG hnd hsub) hH0 x
  have hsub_le : res.psiAKernel.toSubgroupAt
      ((kernel_deg _ _).trans (testSetStabilizer_deg act testSet))
      (kernel_valid (testSetStabilizer_valid hact hG hnd hsub) _) ≤
      act.group.toSubgroup hact.group_valid := by
    have hle_top :
        ((⊤ ⊓ (Perm.Certificates.psiA (act.hom hact) (testSetFinset act.base testSet)).ker).map
          (stabAEmbed hact testSet)) ≤
        (⊤ : Subgroup _).map (stabAEmbed hact testSet) :=
      (Subgroup.map_le_map_iff_of_injective (stabAEmbed_injective hact testSet)).2 le_top
    rw [hker]
    refine hle_top.trans ?_
    rw [stabAEmbed_eq, ← Subgroup.map_map]
    rintro _ ⟨s, -, rfl⟩
    exact s.property
  refine ⟨hnd_next List.nodup_nil, ?_, hsub_le⟩
  have hw0 : {i : Fin act.group.deg | i.val ∈ s0.window} = ∅ := by
    simp only [s0, beardInit, List.not_mem_nil, Set.ofPred_false]
  rwa [hw0] at hwin

/-- External-module instantiation of `orbitalColorOf_isCoherent2` returning
`Cslib.Combinatorics.CoherentConfig.IsCoherent2` without `import all`. -/
example {n : ℕ} {Q : PermGroupGen} (hQ_deg : Q.deg = n) (hQ : Q.Valid)
    (htrans : MulAction.IsPretransitive (Q.toSubgroupAt hQ_deg hQ) (Fin n))
    (hnot2 : ¬ MulAction.IsMultiplyPretransitive (Q.toSubgroupAt hQ_deg hQ) (Fin n) 2) :
    let c : Fin n → Fin n → ℕ := fun u v => orbitalColorOf Q u.val v.val
    Cslib.Combinatorics.CoherentConfig.IsCoherent2 c ∧ (∀ x y : Fin n, c x x = c y y) ∧
      ∃ u v u' v' : Fin n, u ≠ v ∧ u' ≠ v' ∧ c u v ≠ c u' v' :=
  orbitalColorOf_isCoherent2 hQ_deg hQ htrans hnot2

/-- External-module instantiation of `toSubgroup_aggregateCerts_le_autG` and
`aggregateCerts_gens_length_le` without `import all`. -/
example {act : BaseAction} (hact : act.Valid) {str : List ℕ} {certs : List PermGroupGen}
    (hver : ∀ K ∈ certs, ∃ testSet : List ℕ, testSet.Nodup ∧ (∀ a ∈ testSet, a ∈ act.base) ∧
      verifyFullCert act str testSet K = true) :
    (aggregateCerts act.group.deg certs).gens.length ≤ act.group.deg ^ 2 ∧
      ∃ hval : (aggregateCerts act.group.deg certs).Valid,
        (aggregateCerts act.group.deg certs).toSubgroupAt (aggregateCerts_deg _ _) hval ≤
          (Perm.Certificates.autG (G := act.group.toSubgroup hact.group_valid)
            (fun i => str.getD i.val 0)).map (act.group.toSubgroup hact.group_valid).subtype :=
  ⟨aggregateCerts_gens_length_le _ _, toSubgroup_aggregateCerts_le_autG hact hver⟩

/-- External-module check that `classifyAggCase_spec` and its generator-length bounds are directly
usable on any valid base action `(BaseAction.mk F base).Valid`. -/
example {F : PermGroupGen} {base : List ℕ} (hF : (BaseAction.mk F base).Valid) :
    let res := classifyAggCase F base
    res.baseGroup.gens.length ≤ base.length ^ 2 ∧
      res.fixedBaseGroup.gens.length ≤ res.fixedBaseGroup.deg ^ 2 ∧
      ∃ (hb_deg : res.baseGroup.deg = base.length) (hb_val : res.baseGroup.Valid),
        res.baseGroup.toSubgroupAt hb_deg hb_val = ((BaseAction.mk F base).hom hF).range := by
  intro res
  obtain ⟨hb_deg, hb_val, heq, _⟩ := classifyAggCase_spec hF
  exact ⟨classifyAggCase_baseGroup_gens_length_le F base,
    classifyAggCase_fixedBaseGroup_gens_length_le F base, hb_deg, hb_val, heq⟩

/-! ### 5. External-module `ComputableInPolyTime` composition witnesses -/

/-- Composing `Giant.PolyTime`, `Certificates.LocalPolyTime`, and `Certificates.PolyTime`
routines via `polytime` from an external `module` without `import all`. -/
example {γ : Type} {encIn : γ ↪ List Bool}
    {act : γ → BaseAction} {str testSet dom : γ → List ℕ} {G K M : γ → PermGroupGen}
    {s : γ → ConcreteBeardState} {u v t : γ → ℕ}
    (hact : ComputableInPolyTime act encIn encBaseAction)
    (hstr : ComputableInPolyTime str encIn (encList encUnary))
    (htest : ComputableInPolyTime testSet encIn (encList encUnary))
    (hdom : ComputableInPolyTime dom encIn (encList encUnary))
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hK : ComputableInPolyTime K encIn encPermGroupGen)
    (hM : ComputableInPolyTime M encIn encPermGroupGen)
    (hs : ComputableInPolyTime s encIn encConcreteBeardState)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => verifyGiantWitness (act x) (buildGiantWitness (act x)))
        encIn encBool ∧
      ComputableInPolyTime
        (fun x => beardEnlarge (beardInit (act x) (testSet x)) (testSet x) (dom x))
        encIn encBeardEnlargeResult ∧
      ComputableInPolyTime (fun x => verifyFullCert (act x) (str x) (testSet x)
          (extractFullCert (s x) (dom x))) encIn encBool ∧
      ComputableInPolyTime (fun x => verifyNonFullCert (s x) (testSet x) (M x)) encIn encBool ∧
      ComputableInPolyTime (fun x => classifyAggCase (aggregateStep (G x) (K x)) (dom x))
        encIn encAggClassification ∧
      ComputableInPolyTime (fun x => orbitalColorOf (G x) (u x) (v x)) encIn encUnary ∧
      ComputableInPolyTime (fun x => transitivityDegree (unaffectedStabilizer (act x) (dom x)))
        encIn encUnary ∧
      ComputableInPolyTime (fun x => isKTransitive (restrictGroup (dom x) (G x)) (t x))
        encIn encBool ∧
      ComputableInPolyTime (fun x => isSymmetric (G x)) encIn encBool :=
  ⟨by polytime, by polytime, by polytime, by polytime, by polytime, by polytime, by polytime,
    by polytime, by polytime⟩

end CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.GiantCertsPolyTime
