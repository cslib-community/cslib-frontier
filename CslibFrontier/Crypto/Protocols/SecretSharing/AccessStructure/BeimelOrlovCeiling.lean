/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.InformationBounds
public import CslibFrontier.Probability.KinserSubspaceInequality
import CslibFrontier.Probability.IngletonConeFour
import CslibFrontier.Tactic.LinarithCast

/-!
# Beimel–Orlov Linear Ceiling for 4-Variable Non-Shannon Bounds and Kinser `I_5`

Motivated by the $O(n)$ non-Shannon secret-sharing ceiling of [BeimelOrlov2011] (whose broader
$5$-variable and $>5$-variable non-Shannon information-inequality barriers, e.g. over
`AlmostEntropicCone 5`, are not formalized here, and whose paywalled article text was not
inspected locally), this module constructs an explicit diagonal-inclusive pair-sum polymatroid
with share ratio at most `3 * n + 1` (`≤ 4 * n`) that simultaneously defeats every $4$-variable
information inequality and extends to Kinser's $5$-variable subspace-rank inequality $I_5$
(`kinserExpr`, [Kinser2011]):

1. **Diagonal-inclusive pair-sum polymatroid (`pairsLE`, `pairSumVecLE`, `boVecLE`):**
   Adding the diagonal self-pair bits `pairBit i i` to `pairSumVec` from
   `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/InformationBounds.lean` yields
   `pairSumVecLE n ∈ SubspaceRankCone (n + 1)` and, for every `c ≥ 1` and monotone access
   structure `Γ : AccessStructure (Fin n)` with `¬ Γ.authorized ∅`, a secret-sharing polymatroid
   `boVecLE c Γ`; furthermore, for every `c > 0`, `n ≥ 1`, and monotone `Γ` (even when
   `¬ Γ.authorized Finset.univ`), `shareRatio ≤ c * n + 1` and `1 / (c * n + 1) ≤ infoRate`.
2. **Finite clique-cover verification for `kinserExpr` (`I_5`) and Ingleton:**
   A poset-pruned bitmask tree-search and kernel-checked `decide` engine certifies that for
   `c = 3` and *every* monotone `Γ : AccessStructure (Fin n)`:
   - `boVec3_kinserExpr_five_nonneg`: every `5`-subset `biUnion` pullback of `boVecLE 3 Γ`
     satisfies Kinser's $5$-subspace inequality `kinserExpr (by decide : 4 ≤ 5)`
     ([Kinser2011], Theorem 1, eq. (2), p. 2), using a $12$-quad weight-$1$ cover on patterns of
     deficit $\ge -3$ together with a $4$-pair weight-$2$ cover on the unique `-4` deficit pattern.
   - `boVec3_ingleton_nonneg`, `boVec3_pullback4_mem_subspaceRankCone`: by specializing `kinserExpr`
     to `![A, B, C, D, D]`, `boVecLE 3 Γ` satisfies Ingleton's inequality on every four subsets,
     putting every `4`-subset `biUnion` pullback into `SubspaceRankCone 4 = IngletonCone 4`
     ([HammerRomashchenkoShenVereshchagin2000], via `subspaceRankCone_four_eq_ingletonCone`) and
     hence into `AlmostEntropicCone 4`.
3. **Master ceiling (`beimel_orlov_linear_ceiling`):**
   No combination of Shannon inequalities, valid $4$-variable linear information inequalities on
   `AlmostEntropicCone 4` (including Ingleton [Ingleton1971], Zhang–Yeung [ZhangYeung1998], and
   Matúš's infinite families [Matus2007]), and Kinser's $5$-subspace inequality `kinserExpr` can
   establish a secret-sharing share-ratio lower bound exceeding `3 * n + 1` (`≤ 4 * n`) for any
   `n`-party monotone access structure with `¬ Γ.authorized ∅` ([Csirmaz1997], [BeimelOrlov2011]).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.pairsLE`,
  `Cslib.Crypto.Protocols.SecretSharing.pairSumVecLE`: diagonal-inclusive participant pairs
  and pair-sum subspace-rank vector.
* `Cslib.Crypto.Protocols.SecretSharing.boVecLE`: diagonal-inclusive Beimel–Orlov polymatroid
  family `c • pairSumVecLE n + deltaAccessVec Γ`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.boVecLE_isSecretSharingPolymatroid`,
  `Cslib.Crypto.Protocols.SecretSharing.boVecLE_shareRatio_le`: secret-sharing realizability and
  `c * n + 1` share-ratio upper bound (`c > 0`, without requiring `Γ.authorized Finset.univ`).
* `Cslib.Crypto.Protocols.SecretSharing.boVec3_ingleton_nonneg`,
  `Cslib.Crypto.Protocols.SecretSharing.boVec3_pullback4_mem_subspaceRankCone`: Ingleton
  nonnegativity and `SubspaceRankCone 4` membership for every `4`-subset pullback of `boVecLE 3 Γ`.
* `Cslib.Crypto.Protocols.SecretSharing.boVec3_kinserExpr_five_nonneg`: every `5`-subset
  pullback of `boVecLE 3 Γ` obeys `kinserExpr (by decide : 4 ≤ 5)`.
* `Cslib.Crypto.Protocols.SecretSharing.beimel_orlov_linear_ceiling`: universal `3 * n + 1`
  polymatroid ceiling against all `4`-variable non-Shannon inequalities and Kinser's $I_5$.

## Implementation notes

* **Diagonal-inclusive pair sum:** `pairSumVecLE n S = pairSumVec n S + diagSum n S`, where
  `diagSum n S = ∑ i : Fin n, pairBit i i S` adds each participant's singleton indicator so that
  `boVecLE_shareRatio_le` holds for all `c > 0` and `n ≥ 1` without assuming `Γ.authorized univ`.
* **Kernel-checked finite cover engine:** `BOSpec`, `BOStep`, `BOQuad`, `checkTree`, and
  `checkAvailMs` encode a poset-pruned bitmask search over the indicator values of
  `deltaAccessVec Γ` on the 14 unions appearing in `I_5`. `boI5_certified` checks the 14-step tree
  and 13 cover quads via `decide`, and `boVec3_specExpr_nonneg` lifts the finite certificate to
  arbitrary `n` and monotone `Γ` through element membership bitmasks `varMemMask`.
* **Ingleton via `I_5`:** `boVec3_ingleton_nonneg` specializes `boVec3_kinserExpr_five_nonneg` at
  `![A, B, C, D, D]`, avoiding a separate Ingleton cover search.

## References

* [A. Beimel, I. Orlov, *Secret Sharing and Non-Shannon Information
  Inequalities*][BeimelOrlov2011] (background motivation; metadata verified via Crossref; paywalled
  article text not inspected locally).
* [R. Kinser, *New inequalities for subspace arrangements*][Kinser2011], Theorem 1, eq. (2), p. 2.
* [A. W. Ingleton, *Representation of matroids*][Ingleton1971].
* [Z. Zhang, R. W. Yeung, *On characterization of entropy function via information
  inequalities*][ZhangYeung1998].
* [F. Matúš, *Infinitely many information inequalities*][Matus2007].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability.PMF

/-! ### Section 1: Diagonal-Inclusive Pair-Sum Polymatroids (`boVecLE`) -/

section DiagonalPairSum

/-- Ordered participant pairs `(i, j) ∈ Fin n × Fin n` with `i ≤ j` (including the diagonal). -/
@[expose] def pairsLE (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2

/-- Diagonal-inclusive pair-sum polymatroid `S ↦ ∑_{i ≤ j} pairBit i j S` on `Fin (n + 1)`. -/
@[expose] def pairSumVecLE (n : ℕ) : Finset (Fin (n + 1)) → ℝ :=
  fun S => ∑ p ∈ pairsLE n, pairBit p.1 p.2 S

/-- `pairSumVecLE n` lies in `SubspaceRankCone (n + 1)`. -/
theorem pairSumVecLE_mem_subspaceRankCone (n : ℕ) :
    pairSumVecLE n ∈ SubspaceRankCone (n + 1) :=
  subspaceRankCone_sum_mem (pairsLE n) fun p _ => pairBit_mem_subspaceRankCone p.1 p.2

/-- Diagonal participant indicator sum `S ↦ ∑ i, pairBit i i S`. -/
private def diagSum (n : ℕ) (S : Finset (Fin (n + 1))) : ℝ :=
  ∑ i : Fin n, pairBit i i S

private theorem pairSumVecLE_eq_add_diag (n : ℕ) (S : Finset (Fin (n + 1))) :
    pairSumVecLE n S = pairSumVec n S + diagSum n S := by
  unfold pairSumVecLE pairSumVec diagSum
  let diag : Finset (Fin n × Fin n) := Finset.univ.image fun i : Fin n => (i, i)
  have hpart : pairsLE n = pairsLT n ∪ diag := by
    ext ⟨i, j⟩
    simp [pairsLE, pairsLT, diag, le_iff_lt_or_eq]
  have hdisj : Disjoint (pairsLT n) diag := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hlt hd
    simp only [pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hlt
    rcases Finset.mem_image.mp hd with ⟨k, _, hk⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    exact lt_irrefl _ hlt
  rw [hpart, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]

private theorem diagSum_isPolymatroid (n : ℕ) :
    IsPolymatroid (diagSum n) :=
  (subspaceRankCone_subset_ingletonCone (n + 1)
    (subspaceRankCone_sum_mem Finset.univ fun i _ => pairBit_mem_subspaceRankCone i i)).1

private theorem diagSum_secret (n : ℕ) :
    diagSum n {secretIdx n} = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold pairBit
  simp [castSucc_ne_secretIdx]

private theorem diagSum_union_secret (n : ℕ) (S : Finset (Fin (n + 1))) :
    diagSum n (S ∪ {secretIdx n}) = diagSum n S := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pairBit
  simp [castSucc_ne_secretIdx]

/-- Diagonal-inclusive Beimel–Orlov polymatroid `c • pairSumVecLE n + deltaAccessVec Γ`,
achieving share ratio at most `c * n + 1` for every `c > 0` (`n ≥ 1`). -/
@[expose] noncomputable def boVecLE {n : ℕ} (c : ℝ) (Γ : AccessStructure (Fin n)) :
    Finset (Fin (n + 1)) → ℝ :=
  fun S => c * pairSumVecLE n S + deltaAccessVec Γ S

private theorem boVecLE_secret {n : ℕ} (c : ℝ) (Γ : AccessStructure (Fin n)) :
    boVecLE c Γ {secretIdx n} = 1 := by
  unfold boVecLE deltaAccessVec
  rw [pairSumVecLE_eq_add_diag, pairSumVec_secret, diagSum_secret, add_zero, mul_zero, zero_add]
  simp

/-- For every `c ≥ 1` and every `Γ` with `¬ Γ.authorized ∅`, `boVecLE c Γ` is a secret-sharing
polymatroid realizing `Γ`. -/
theorem boVecLE_isSecretSharingPolymatroid {n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    {Γ : AccessStructure (Fin n)} (hempty : ¬ Γ.authorized ∅) :
    IsSecretSharingPolymatroid Γ (boVecLE c Γ) := by
  have hss0 := boVec_isSecretSharingPolymatroid hc hempty
  have hdp := diagSum_isPolymatroid n
  have hsplit : ∀ S, boVecLE c Γ S = boVec c Γ S + c * diagSum n S := fun S => by
    unfold boVecLE boVec
    rw [pairSumVecLE_eq_add_diag]
    ring
  exact
    { isPolymatroid :=
        { empty_eq := by
            rw [hsplit, hss0.isPolymatroid.empty_eq, hdp.empty_eq]
            ring
          mono := fun hST => by
            rw [hsplit, hsplit]
            linarith [hss0.isPolymatroid.mono hST,
              mul_le_mul_of_nonneg_left (hdp.mono hST) (by linarith : 0 ≤ c)]
          submod := fun S T => by
            simp_rw [hsplit]
            linarith [hss0.isPolymatroid.submod S T,
              mul_le_mul_of_nonneg_left (hdp.submod S T) (by linarith : 0 ≤ c)] }
      secret_pos := boVecLE_secret c Γ ▸ zero_lt_one
      reconstruct := fun X hX => by
        rw [hsplit, hsplit, diagSum_union_secret, hss0.reconstruct X hX]
      secrecy := fun X hX => by
        rw [hsplit, hsplit, hsplit, diagSum_union_secret, diagSum_secret, mul_zero, add_zero,
          hss0.secrecy X hX]
        ring }

/-- Explicit linear share-ratio upper bound `c * n + 1` and reciprocal information-rate lower
bound `1 / (c * n + 1)` for `boVecLE c Γ` whenever `c > 0` and `n ≥ 1`. -/
theorem boVecLE_shareRatio_le {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (Γ : AccessStructure (Fin n)) :
    shareRatio hn (boVecLE c Γ) ≤ c * (n : ℝ) + 1 ∧
      (1 : ℝ) / (c * (n : ℝ) + 1) ≤ infoRate hn (boVecLE c Γ) := by
  have hdiag_sing (i : Fin n) : diagSum n {i.castSucc} = 1 := by
    simp [diagSum, pairBit, Fin.castSucc_inj]
  have hmax : maxShare hn (boVecLE c Γ) ≤ c * (n : ℝ) + 1 := by
    rw [maxShare_le_iff]
    intro i
    unfold boVecLE
    rw [pairSumVecLE_eq_add_diag, pairSumVec_singleton n i, hdiag_sing i,
      Nat.cast_sub hn, Nat.cast_one]
    have hd := (deltaAccessVec_bounds Γ {i.castSucc}).2
    linarith
  have hsr : shareRatio hn (boVecLE c Γ) ≤ c * (n : ℝ) + 1 := by
    unfold shareRatio
    rwa [boVecLE_secret, div_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
  have hsr_pos : 0 < shareRatio hn (boVecLE c Γ) := by
    have hi := single_le_maxShare hn (boVecLE c Γ) ⟨0, hn⟩
    change c * pairSumVecLE n {(⟨0, hn⟩ : Fin n).castSucc} +
        deltaAccessVec Γ {(⟨0, hn⟩ : Fin n).castSucc} ≤
      maxShare hn (boVecLE c Γ) at hi
    rw [pairSumVecLE_eq_add_diag, pairSumVec_singleton n ⟨0, hn⟩, hdiag_sing ⟨0, hn⟩,
      Nat.cast_sub hn, Nat.cast_one] at hi
    have hd := (deltaAccessVec_bounds Γ {(⟨0, hn⟩ : Fin n).castSucc}).1
    unfold shareRatio
    rw [boVecLE_secret, div_one]
    linarith
  rw [infoRate_eq_inv_shareRatio, one_div]
  exact ⟨hsr, (inv_le_inv₀ (add_pos hcn_pos one_pos) hsr_pos).mpr hsr⟩

end DiagonalPairSum

/-! ### Section 2: Unified Finite Cover Engine (`BOSpec` / `checkTree` / `BOQuad`) -/

section CliqueCoverEngine

private structure BOSpec where
  nVars : ℕ
  negSets : List ℕ
  posSets : List ℕ

private def BOSpec.origSets (s : BOSpec) : List ℕ := s.negSets ++ s.posSets

private structure BOStep where
  origIdx : ℕ
  origBit : ℕ
  setMask : ℕ
  weight : ℤ
  subMask : ℕ

private structure BOQuad where
  p1 : ℕ × ℕ
  p2 : ℕ × ℕ
  p3 : ℕ × ℕ
  p4 : ℕ × ℕ
  req : ℕ := 1

private def boBit (bits idx : ℕ) : Bool := (bits &&& (1 <<< idx)) != 0

private def specPairBit (m1 m2 s : ℕ) : ℤ :=
  if (s &&& m1) != 0 || (s &&& m2) != 0 then 1 else 0

private def specPairInt (spec : BOSpec) (m1 m2 : ℕ) : ℤ :=
  (spec.posSets.map fun s => specPairBit m1 m2 s).sum -
    (spec.negSets.map fun s => specPairBit m1 m2 s).sum

private def specValInt (spec : BOSpec) (bits : ℕ) : ℤ :=
  ((List.range spec.origSets.length).map fun i =>
    if boBit bits i then if i < spec.negSets.length then (-1 : ℤ) else 1 else 0).sum

private def boMono (orig : List ℕ) (bits : ℕ) : Bool :=
  (List.range orig.length).all fun i =>
    (List.range orig.length).all fun j =>
      !((orig.getD i 0 &&& orig.getD j 0) == orig.getD i 0 && boBit bits i && !boBit bits j)

private def boMsConsistent (orig : List ℕ) (bits ms : ℕ) : Bool :=
  (List.range orig.length).all fun i => !((orig.getD i 0 &&& ms) != 0 && !boBit bits i)

private def boValidStepsAux (n negLen : ℕ) (orig : List ℕ) :
    List BOStep → List BOStep → Bool
  | _, [] => true
  | prev, s :: rest =>
    s.origIdx < n &&
    s.origBit == 1 <<< s.origIdx &&
    s.setMask == orig.getD s.origIdx 0 &&
    s.weight == (if s.origIdx < negLen then -1 else 1) &&
    prev.all (fun sj =>
      ((s.subMask &&& sj.origBit) != 0) == ((sj.setMask &&& s.setMask) == sj.setMask)) &&
    boValidStepsAux n negLen orig (prev ++ [s]) rest

private def boValidSteps (spec : BOSpec) (steps : List BOStep) : Bool :=
  let orig := spec.origSets
  let n := orig.length
  let idxs := steps.map (·.origIdx)
  steps.length == n &&
  idxs.dedup == idxs &&
  (List.range n).all (fun i => idxs.contains i) &&
  boValidStepsAux n spec.negSets.length orig [] steps

private def boTupleHolds (orig : List ℕ) (bits ms : ℕ) (q : BOQuad) : Bool :=
  let okPair (p : ℕ × ℕ) : Bool :=
    boBit bits p.1 && ((orig.getD p.1 0 &&& ms) == 0) && !boBit bits p.2
  okPair q.p1 && okPair q.p2 && okPair q.p3 && okPair q.p4

private def boQuadsValid (nSets : ℕ) (quads : List BOQuad) : Bool :=
  quads.all fun q =>
    q.p1.1 < nSets && q.p1.2 < nSets &&
    q.p2.1 < nSets && q.p2.2 < nSets &&
    q.p3.1 < nSets && q.p3.2 < nSets &&
    q.p4.1 < nSets && q.p4.2 < nSets &&
    (q.req == 1 || q.req == 2)

private def checkAvailMs (orig : List ℕ) (quads : List BOQuad) (bits need zeroUnion : ℕ) :
    ℕ → ℕ → Bool
  | 0, accMs => quads.any fun q => need ≤ q.req && boTupleHolds orig bits accMs q
  | k + 1, accMs =>
    let b := 1 <<< k
    if (zeroUnion &&& b) == 0 then
      checkAvailMs orig quads bits need zeroUnion k accMs &&
        checkAvailMs orig quads bits need zeroUnion k (accMs ||| b)
    else checkAvailMs orig quads bits need zeroUnion k accMs

private def checkTree (orig : List ℕ) (quads : List BOQuad) (nVars : ℕ) :
    List BOStep → ℕ → ℕ → ℤ → Bool
  | [], origBits, zeroUnion, val =>
    if val < 0 then
      if val < -6 then false else
      let need := if val < -3 then 2 else 1
      checkAvailMs orig quads origBits need zeroUnion nVars 0
    else true
  | s :: rest, origBits, zeroUnion, val =>
    let ok0 :=
      if (origBits &&& s.subMask) != 0 then true
      else checkTree orig quads nVars rest origBits (zeroUnion ||| s.setMask) val
    let ok1 :=
      checkTree orig quads nVars rest (origBits ||| s.origBit) zeroUnion (val + s.weight)
    ok0 && ok1

private def normPairNat (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

private def uniqPairs4 (a b c d : ℕ) : List (ℕ × ℕ) :=
  ([a, b, c, d].flatMap fun x => [a, b, c, d].map fun y => normPairNat x y).dedup

private def boQuadsPos (spec : BOSpec) (quads : List BOQuad) : Bool :=
  let orig := spec.origSets
  let N := 1 <<< spec.nVars
  let cands (p : ℕ × ℕ) : List ℕ :=
    (List.range N).filter fun m => (orig.getD p.1 0 &&& m) != 0 && (orig.getD p.2 0 &&& m) == 0
  quads.all fun q =>
    if q.req == 1 then
      (cands q.p1).all fun m1 => (cands q.p2).all fun m2 =>
        if 0 < specPairInt spec m1 m2 then true
        else (cands q.p3).all fun m3 =>
          if 0 < specPairInt spec m1 m3 || 0 < specPairInt spec m2 m3 then true
          else (cands q.p4).all fun m4 =>
            0 < specPairInt spec m1 m4 || 0 < specPairInt spec m2 m4 || 0 < specPairInt spec m3 m4
    else
      (cands q.p1).all fun m1 => (cands q.p2).all fun m2 =>
        (cands q.p3).all fun m3 => (cands q.p4).all fun m4 =>
          2 ≤ ((uniqPairs4 m1 m2 m3 m4).map fun p => specPairInt spec p.1 p.2).sum

private def boPairsNonneg (spec : BOSpec) : Bool :=
  let N := 1 <<< spec.nVars
  (List.range N).all fun m1 => (List.range N).all fun m2 => 0 ≤ specPairInt spec m1 m2

private def boSpecCertified (spec : BOSpec) (steps : List BOStep) (quads : List BOQuad) : Bool :=
  boValidSteps spec steps &&
  boQuadsValid spec.origSets.length quads &&
  boPairsNonneg spec &&
  boQuadsPos spec quads &&
  checkTree spec.origSets quads spec.nVars steps 0 0 0

private def boI5Spec : BOSpec := ⟨5, [3, 21, 4, 8, 14, 16, 26], [5, 17, 6, 10, 12, 18, 24]⟩

private def boI5Steps : List BOStep :=
  [ { origIdx := 2, origBit := 4, setMask := 4, weight := -1, subMask := 0 }
  , { origIdx := 3, origBit := 8, setMask := 8, weight := -1, subMask := 0 }
  , { origIdx := 5, origBit := 32, setMask := 16, weight := -1, subMask := 0 }
  , { origIdx := 0, origBit := 1, setMask := 3, weight := -1, subMask := 0 }
  , { origIdx := 7, origBit := 128, setMask := 5, weight := 1, subMask := 4 }
  , { origIdx := 8, origBit := 256, setMask := 17, weight := 1, subMask := 32 }
  , { origIdx := 9, origBit := 512, setMask := 6, weight := 1, subMask := 4 }
  , { origIdx := 10, origBit := 1024, setMask := 10, weight := 1, subMask := 8 }
  , { origIdx := 11, origBit := 2048, setMask := 12, weight := 1, subMask := 12 }
  , { origIdx := 12, origBit := 4096, setMask := 18, weight := 1, subMask := 32 }
  , { origIdx := 13, origBit := 8192, setMask := 24, weight := 1, subMask := 40 }
  , { origIdx := 1, origBit := 2, setMask := 21, weight := -1, subMask := 420 }
  , { origIdx := 4, origBit := 16, setMask := 14, weight := -1, subMask := 3596 }
  , { origIdx := 6, origBit := 64, setMask := 26, weight := -1, subMask := 13352 }
  ]

private def boI5Quads : List BOQuad :=
  [ { p1 := (4, 9), p2 := (4, 10), p3 := (4, 11), p4 := (4, 9), req := 1 }
  , { p1 := (4, 10), p2 := (4, 11), p3 := (6, 10), p4 := (4, 10), req := 1 }
  , { p1 := (4, 9), p2 := (4, 11), p3 := (4, 12), p4 := (4, 13), req := 1 }
  , { p1 := (1, 11), p2 := (1, 13), p3 := (4, 11), p4 := (1, 11), req := 1 }
  , { p1 := (4, 10), p2 := (6, 10), p3 := (6, 13), p4 := (4, 10), req := 1 }
  , { p1 := (0, 7), p2 := (0, 9), p3 := (0, 7), p4 := (0, 7), req := 1 }
  , { p1 := (6, 10), p2 := (6, 12), p3 := (6, 13), p4 := (6, 10), req := 1 }
  , { p1 := (1, 7), p2 := (1, 8), p3 := (1, 9), p4 := (1, 12), req := 1 }
  , { p1 := (0, 8), p2 := (0, 12), p3 := (0, 8), p4 := (0, 8), req := 1 }
  , { p1 := (1, 7), p2 := (1, 8), p3 := (1, 11), p4 := (1, 13), req := 1 }
  , { p1 := (0, 10), p2 := (6, 13), p3 := (0, 10), p4 := (0, 10), req := 1 }
  , { p1 := (0, 10), p2 := (4, 11), p3 := (0, 10), p4 := (0, 10), req := 1 }
  , { p1 := (0, 9), p2 := (1, 7), p3 := (4, 10), p4 := (4, 11), req := 2 }
  ]

private theorem boI5_certified : boSpecCertified boI5Spec boI5Steps boI5Quads = true := by decide

end CliqueCoverEngine

/-! ### Section 3: Soundness of the Cover Engine and Bitmask Correspondence -/

section CoverSoundness

private theorem and_ne_zero_iff_testBit (a b : ℕ) :
    (a &&& b) ≠ 0 ↔ ∃ r : ℕ, a.testBit r = true ∧ b.testBit r = true := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    apply h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.testBit r <;> cases hb : b.testBit r <;> simp_all
  · rintro ⟨r, ha, hb⟩ hzero
    have := congrArg (fun n => n.testBit r) hzero
    simp [Nat.testBit_and, Nat.zero_testBit, ha, hb] at this

private theorem boBit_eq_testBit (bits idx : ℕ) : boBit bits idx = bits.testBit idx := by
  apply Bool.eq_iff_iff.mpr
  rw [boBit, bne_iff_ne, and_ne_zero_iff_testBit]
  refine ⟨fun ⟨r, h1, h2⟩ => ?_, fun h =>
    ⟨idx, h, by rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true rfl]⟩⟩
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h2
  subst h2
  exact h1

private theorem checkAvailMs_sound (orig : List ℕ) (quads : List BOQuad)
    (bits need zeroUnion ms : ℕ) (hzu : (zeroUnion &&& ms) = 0) :
    ∀ k accMs : ℕ,
      (∀ r : ℕ, r < k → accMs.testBit r = false) →
      (∀ r : ℕ, k ≤ r → accMs.testBit r = ms.testBit r) →
      checkAvailMs orig quads bits need zeroUnion k accMs = true →
      ∃ q ∈ quads, need ≤ q.req ∧ boTupleHolds orig bits ms q = true := by
  intro k
  induction k with
  | zero =>
      intro accMs _ hagree hchk
      have heq : accMs = ms := Nat.eq_of_testBit_eq fun r => hagree r (Nat.zero_le r)
      rw [heq] at hchk
      unfold checkAvailMs at hchk
      simpa [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hchk
  | succ k ih =>
      intro accMs hzero hagree hchk
      unfold checkAvailMs at hchk
      dsimp only at hchk
      -- Split on bit `k` of the target mask `ms`.
      by_cases hmk : ms.testBit k = true
      · have hzuk : (zeroUnion &&& (1 <<< k)) == 0 := by
          rw [beq_iff_eq]
          by_contra hnz
          rcases (and_ne_zero_iff_testBit zeroUnion (1 <<< k)).mp hnz with ⟨r, hz, h1⟩
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h1
          subst h1
          have := congrArg (fun n => n.testBit k) hzu
          simp [Nat.testBit_and, hz, hmk] at this
        simp only [hzuk, ↓reduceIte, Bool.and_eq_true] at hchk
        refine ih (accMs ||| (1 <<< k)) (fun r hr => ?_) (fun r hr => ?_) hchk.2
        · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
          simp [hzero r (Nat.lt_succ_of_lt hr), show k ≠ r by omega]
        · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
          rcases eq_or_lt_of_le hr with rfl | hgt
          · simp [hmk]
          · simp [show k ≠ r by omega, hagree r (by omega)]
      · -- Bit `k` is clear in `ms`, so `accMs` is unchanged in either branch.
        have hmkf : ms.testBit k = false := Bool.eq_false_iff.mpr hmk
        have hbr : checkAvailMs orig quads bits need zeroUnion k accMs = true := by
          split_ifs at hchk
          · exact ((Bool.and_eq_true _ _).mp hchk).1
          · exact hchk
        refine ih accMs (fun r hr => hzero r (Nat.lt_succ_of_lt hr)) (fun r hr => ?_) hbr
        rcases eq_or_lt_of_le hr with rfl | hgt
        · rw [hzero k (Nat.lt_succ_self k), hmkf]
        · exact hagree r (by omega)

private theorem boValidStepsAux_append {n negLen : ℕ} {orig : List ℕ} :
    ∀ (r1 r2 : List BOStep) (prev : List BOStep),
      boValidStepsAux n negLen orig prev (r1 ++ r2) = true →
      boValidStepsAux n negLen orig (prev ++ r1) r2 = true := by
  intro r1
  induction r1 with
  | nil =>
      intro r2 prev h
      simpa using h
  | cons a rs ih =>
      intro r2 prev h
      rw [List.cons_append] at h
      unfold boValidStepsAux at h
      simp only [Bool.and_eq_true] at h
      have h' := ih r2 (prev ++ [a]) h.2
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'

private theorem boValidSteps_at {spec : BOSpec} {steps done rest : List BOStep} {s : BOStep}
    (hvalid : boValidSteps spec steps = true) (hsplit : done ++ s :: rest = steps) :
    s.origIdx < spec.origSets.length ∧
      s.origBit = 1 <<< s.origIdx ∧
      s.setMask = spec.origSets.getD s.origIdx 0 ∧
      s.weight = (if s.origIdx < spec.negSets.length then -1 else 1) ∧
      ∀ sj ∈ done,
        ((s.subMask &&& sj.origBit) != 0) = ((sj.setMask &&& s.setMask) == sj.setMask) := by
  unfold boValidSteps at hvalid
  simp only [Bool.and_eq_true] at hvalid
  have haux : boValidStepsAux spec.origSets.length spec.negSets.length spec.origSets []
      (done ++ s :: rest) = true := hsplit ▸ hvalid.2
  have hrest := boValidStepsAux_append done (s :: rest) [] haux
  unfold boValidStepsAux at hrest
  simp only [List.nil_append, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hrest
  obtain ⟨⟨⟨⟨⟨hi, hob⟩, hsm⟩, hw⟩, hsub⟩, _⟩ := hrest
  exact ⟨hi, hob, hsm, hw, hsub⟩

private theorem boValidSteps_summary {spec : BOSpec} {steps : List BOStep}
    (hvalid : boValidSteps spec steps = true) :
    (∀ s ∈ steps, s.origIdx < spec.origSets.length ∧
      s.weight = (if s.origIdx < spec.negSets.length then -1 else 1)) ∧
    (∀ i < spec.origSets.length, ∃ s ∈ steps, s.origIdx = i) ∧
    List.Perm (List.range spec.origSets.length) (steps.map (·.origIdx)) := by
  have hall : ∀ s ∈ steps, s.origIdx < spec.origSets.length ∧
      s.weight = (if s.origIdx < spec.negSets.length then -1 else 1) := by
    intro s hs
    rcases List.append_of_mem hs with ⟨d, r, hdr⟩
    rcases boValidSteps_at hvalid hdr.symm with ⟨hi, _, _, hw, _⟩
    exact ⟨hi, hw⟩
  unfold boValidSteps at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, List.contains_iff_mem] at hvalid
  obtain ⟨⟨⟨_, hdedup⟩, hcov⟩, _⟩ := hvalid
  have hcov' : ∀ i < spec.origSets.length, ∃ s ∈ steps, s.origIdx = i := fun i hi => by
    obtain ⟨s, hs, hsi⟩ := List.mem_map.mp (hcov i hi)
    exact ⟨s, hs, hsi⟩
  refine ⟨hall, hcov', (List.perm_ext_iff_of_nodup List.nodup_range ?_).mpr fun x => ?_⟩
  · exact List.dedup_eq_self.mp hdedup
  · rw [List.mem_range, List.mem_map]
    exact ⟨fun hx => hcov' x hx, fun ⟨s, hs, hxs⟩ => hxs ▸ (hall s hs).1⟩

private theorem origBits_and_subMask_eq_zero {spec : BOSpec} {steps done rest : List BOStep}
    {s : BOStep} (hvalid : boValidSteps spec steps = true)
    (hsplit : done ++ s :: rest = steps) {bits origBits : ℕ}
    (hmono : boMono spec.origSets bits = true)
    (hob : ∀ r : ℕ, origBits.testBit r =
      (boBit bits r && done.any fun sj => decide (sj.origIdx = r)))
    (hb : boBit bits s.origIdx = false) :
    (origBits &&& s.subMask) = 0 := by
  by_contra hnz
  rcases (and_ne_zero_iff_testBit origBits s.subMask).mp hnz with ⟨r, hor_r, hsm_r⟩
  have hob_r := (hob r).symm ▸ hor_r
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hob_r
  rcases hob_r with ⟨hbr, sj, hsj_mem, rfl⟩
  rcases List.append_of_mem hsj_mem with ⟨d', r', hdr'⟩
  have hdr_full : d' ++ sj :: (r' ++ s :: rest) = steps := by
    subst hdr'
    simpa [List.append_assoc] using hsplit
  obtain ⟨hsj_idx, hsj_bit, hsj_mask, _, _⟩ := boValidSteps_at hvalid hdr_full
  obtain ⟨hs_idx, _, hs_mask, _, hs_sub⟩ := boValidSteps_at hvalid hsplit
  have hsub_j : (s.subMask &&& sj.origBit) != 0 := by
    rw [bne_iff_ne, hsj_bit, and_ne_zero_iff_testBit]
    exact ⟨sj.origIdx, hsm_r, by rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true rfl]⟩
  have hmask_sub := beq_iff_eq.mp ((hs_sub sj hsj_mem).symm.trans hsub_j)
  rw [hsj_mask, hs_mask] at hmask_sub
  unfold boMono at hmono
  simp only [List.all_eq_true, List.mem_range] at hmono
  have hcontra := hmono sj.origIdx hsj_idx s.origIdx hs_idx
  simp only [hbr, hb, Bool.not_false, Bool.and_true, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hcontra
  exact hcontra hmask_sub

private theorem checkTree_nil_case (quads : List BOQuad) (spec : BOSpec) (steps : List BOStep)
    (hvalid : boValidSteps spec steps = true) (bits ms : ℕ)
    (hbits_lt : bits < 2 ^ spec.origSets.length) (hms_lt : ms < 2 ^ spec.nVars)
    {origBits zeroUnion : ℕ} {val : ℤ}
    (hchk : checkTree spec.origSets quads spec.nVars [] origBits zeroUnion val = true)
    (hob : ∀ r : ℕ, origBits.testBit r =
      (boBit bits r && steps.any fun s => decide (s.origIdx = r)))
    (hzu : (zeroUnion &&& ms) = 0)
    (hval_eq : val = (steps.map fun s => if boBit bits s.origIdx then s.weight else 0).sum)
    (hneg : specValInt spec bits < 0) :
    -6 ≤ specValInt spec bits ∧
      ∃ q ∈ quads, (if specValInt spec bits < -3 then 2 else 1) ≤ q.req ∧
        boTupleHolds spec.origSets bits ms q = true := by
  obtain ⟨hall, hcov, hperm⟩ := boValidSteps_summary hvalid
  -- All step indices have been processed, so `origBits = bits`.
  have hob_eq : origBits = bits := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [hob r, boBit_eq_testBit]
    by_cases hr : r < spec.origSets.length
    · obtain ⟨s, hs, hsi⟩ := hcov r hr
      have hany : (steps.any fun x => decide (x.origIdx = r)) = true :=
        List.any_eq_true.mpr ⟨s, hs, decide_eq_true hsi⟩
      rw [hany, Bool.and_true]
    · have hf1 : bits.testBit r = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hbits_lt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hr)))
      have hf2 : (steps.any fun s => decide (s.origIdx = r)) = false := by
        by_contra ht
        simp only [Bool.not_eq_false, List.any_eq_true, decide_eq_true_eq] at ht
        rcases ht with ⟨s, hs, rfl⟩
        exact hr (hall s hs).1
      simp [hf1, hf2]
  -- Permuting step indices identifies the accumulated score `val` with `specValInt spec bits`.
  have hval_spec : val = specValInt spec bits := by
    rw [hval_eq]
    let w : ℕ → ℤ := fun i => if boBit bits i then if i < spec.negSets.length then -1 else 1 else 0
    have hmap : (steps.map fun s => if boBit bits s.origIdx then s.weight else 0) =
        (steps.map (·.origIdx)).map w := by
      rw [List.map_map]
      exact List.map_congr_left fun s hs => by simp only [Function.comp_apply, w, (hall s hs).2]
    rw [hmap, ← (hperm.map w).sum_eq]
    rfl
  -- Unpack the leaf check in `checkTree` and lift `checkAvailMs` via `checkAvailMs_sound`.
  rw [hob_eq, hval_spec] at hchk
  unfold checkTree at hchk
  simp only [hneg, ↓reduceIte] at hchk
  by_cases h6 : specValInt spec bits < -6
  · simp [h6] at hchk
  · have hge6 : -6 ≤ specValInt spec bits := by omega
    simp only [h6, ↓reduceIte] at hchk
    refine ⟨hge6, checkAvailMs_sound spec.origSets quads bits _ zeroUnion ms hzu
      spec.nVars 0 (fun _ _ => by simp) (fun r hr => ?_) hchk⟩
    simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hms_lt (Nat.pow_le_pow_right (by omega) hr))]

private theorem checkTree_loop (quads : List BOQuad) (spec : BOSpec) (steps : List BOStep)
    (hvalid : boValidSteps spec steps = true) (bits ms : ℕ)
    (hbits_lt : bits < 2 ^ spec.origSets.length) (hms_lt : ms < 2 ^ spec.nVars)
    (hmono : boMono spec.origSets bits = true) (hms : boMsConsistent spec.origSets bits ms = true) :
    ∀ done rem : List BOStep, ∀ origBits zeroUnion : ℕ, ∀ val : ℤ,
      done ++ rem = steps →
      checkTree spec.origSets quads spec.nVars rem origBits zeroUnion val = true →
      (∀ r : ℕ, origBits.testBit r = (boBit bits r && done.any fun s => decide (s.origIdx = r))) →
      (zeroUnion &&& ms) = 0 →
      val = (done.map fun s => if boBit bits s.origIdx then s.weight else 0).sum →
      specValInt spec bits < 0 →
      -6 ≤ specValInt spec bits ∧
        ∃ q ∈ quads, (if specValInt spec bits < -3 then 2 else 1) ≤ q.req ∧
          boTupleHolds spec.origSets bits ms q = true := by
  intro done rem
  induction rem generalizing done with
  | nil =>
      intro origBits zeroUnion val hsplit hchk hob hzu hval_eq hneg
      rw [List.append_nil] at hsplit
      subst hsplit
      exact checkTree_nil_case quads spec done hvalid bits ms hbits_lt hms_lt
        hchk hob hzu hval_eq hneg
  | cons s rest ih =>
      intro origBits zeroUnion val hsplit hchk hob hzu hval_eq hneg
      obtain ⟨hs_idx, hs_bit, hs_mask, _, _⟩ := boValidSteps_at hvalid hsplit
      have hsplit' : (done ++ [s]) ++ rest = steps := by simpa [List.append_assoc] using hsplit
      unfold checkTree at hchk
      simp only [Bool.and_eq_true] at hchk
      -- Branch on whether the current step's set has indicator bit `1` or `0`.
      by_cases hb : boBit bits s.origIdx = true
      · refine ih (done ++ [s]) (origBits ||| s.origBit) zeroUnion (val + s.weight)
          hsplit' hchk.2 (fun r => ?_) hzu (by simp [hval_eq, hb]) hneg
        rw [Nat.testBit_or, hs_bit, Nat.one_shiftLeft, Nat.testBit_two_pow, hob r,
          List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        by_cases hr : s.origIdx = r
        · subst hr
          simp [hb]
        · simp [hr]
      · -- Indicator bit is `0`: monotonicity rules out pruning and `s.setMask` avoids `ms`.
        have hbf : boBit bits s.origIdx = false := Bool.eq_false_iff.mpr hb
        have hok0 : checkTree spec.origSets quads spec.nVars rest origBits
            (zeroUnion ||| s.setMask) val = true := by
          simpa [origBits_and_subMask_eq_zero hvalid hsplit hmono hob hbf] using hchk.1
        have hs_ms : (s.setMask &&& ms) = 0 := by
          have h := (List.all_eq_true.mp hms s.origIdx (List.mem_range.mpr hs_idx))
          simpa [hs_mask, hbf] using h
        have hzu' : ((zeroUnion ||| s.setMask) &&& ms) = 0 := by
          simp [Nat.and_or_distrib_right, hzu, hs_ms]
        refine ih (done ++ [s]) origBits (zeroUnion ||| s.setMask) val hsplit' hok0
          (fun r => ?_) hzu' (by simp [hval_eq, hbf]) hneg
        rw [hob r, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        by_cases hr : r = s.origIdx
        · subst hr
          simp [hbf]
        · simp [Ne.symm hr]

private theorem checkTree_sound (spec : BOSpec) (steps : List BOStep) (quads : List BOQuad)
    (hvalid : boValidSteps spec steps = true)
    (htree : checkTree spec.origSets quads spec.nVars steps 0 0 0 = true)
    (bits ms : ℕ) (hbits_lt : bits < 2 ^ spec.origSets.length) (hms_lt : ms < 2 ^ spec.nVars)
    (hmono : boMono spec.origSets bits = true) (hms : boMsConsistent spec.origSets bits ms = true)
    (hneg : specValInt spec bits < 0) :
    -6 ≤ specValInt spec bits ∧
      ∃ q ∈ quads, (if specValInt spec bits < -3 then 2 else 1) ≤ q.req ∧
        boTupleHolds spec.origSets bits ms q = true :=
  checkTree_loop quads spec steps hvalid bits ms hbits_lt hms_lt hmono hms [] steps 0 0 0 rfl
    htree (fun _ => by simp) (by simp) rfl hneg

end CoverSoundness

/-! ### Section 4: Set Masks, Pair Sums, and Nonnegativity for Any Certified Spec -/

section SpecPullbackNonneg

/-- Bitmask recording which sets `vars r` contain `x`. -/
private def varMemMask {m k : ℕ} (vars : Fin k → Finset (Fin m)) (x : Fin m) : ℕ :=
  Nat.ofBits fun r => decide (x ∈ vars r)

private theorem varMemMask_lt {m k : ℕ} (vars : Fin k → Finset (Fin m)) (x : Fin m) :
    varMemMask vars x < 2 ^ k :=
  Nat.ofBits_lt_two_pow _

private def evalMaskUnion {m k : ℕ} (vars : Fin k → Finset (Fin m)) (mask : ℕ) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin k)).biUnion fun r => if mask.testBit r.val then vars r else ∅

private theorem mem_evalMaskUnion_iff {m k : ℕ} (vars : Fin k → Finset (Fin m))
    (mask : ℕ) (x : Fin m) :
    x ∈ evalMaskUnion vars mask ↔ (mask &&& varMemMask vars x) ≠ 0 := by
  rw [and_ne_zero_iff_testBit]
  unfold evalMaskUnion varMemMask
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Nat.testBit_ofBits]
  constructor
  · rintro ⟨r, hr⟩
    split_ifs at hr with hbit
    · exact ⟨r.val, hbit, by simp [r.isLt, hr]⟩
    · simp at hr
  · rintro ⟨r, h1, h2⟩
    split_ifs at h2 with hrk
    exact ⟨⟨r, hrk⟩, by simp [h1, of_decide_eq_true h2]⟩

private def specExpr {m : ℕ} (spec : BOSpec) (vars : Fin spec.nVars → Finset (Fin m))
    (h : Finset (Fin m) → ℝ) : ℝ :=
  (spec.posSets.map fun mask => h (evalMaskUnion vars mask)).sum -
  (spec.negSets.map fun mask => h (evalMaskUnion vars mask)).sum

variable {n : ℕ}

private theorem specExpr_boVec3 (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    specExpr spec vars (boVecLE 3 Γ) =
      3 * ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) +
        specExpr spec vars (deltaAccessVec Γ) := by
  have hlin (l : List ℕ) :
      (l.map fun mask => boVecLE 3 Γ (evalMaskUnion vars mask)).sum =
      3 * (∑ p ∈ pairsLE n, (l.map fun mask => pairBit p.1 p.2 (evalMaskUnion vars mask)).sum) +
        (l.map fun mask => deltaAccessVec Γ (evalMaskUnion vars mask)).sum := by
    induction l with
    | nil => simp
    | cons a ls ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        change 3 * (∑ p ∈ pairsLE n, pairBit p.1 p.2 (evalMaskUnion vars a)) +
            deltaAccessVec Γ (evalMaskUnion vars a) + _ = _
        ring
  unfold specExpr
  rw [hlin spec.posSets, hlin spec.negSets]
  simp only [Finset.sum_sub_distrib]
  ring

private theorem specExpr_pairBit (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (i j : Fin n) :
    specExpr spec vars (pairBit i j) =
      (specPairInt spec (varMemMask vars i.castSucc) (varMemMask vars j.castSucc) : ℝ) := by
  have hmap : ∀ l : List ℕ,
      (l.map fun mask => pairBit i j (evalMaskUnion vars mask)).sum =
      ((l.map fun s =>
        specPairBit (varMemMask vars i.castSucc) (varMemMask vars j.castSucc) s).sum : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons a ls ih =>
        simp only [List.map_cons, List.sum_cons, ih, Int.cast_add]
        congr 1
        unfold pairBit specPairBit
        have hi := mem_evalMaskUnion_iff vars a i.castSucc
        have hj := mem_evalMaskUnion_iff vars a j.castSucc
        by_cases h1 : (a &&& varMemMask vars i.castSucc) = 0 <;>
          by_cases h2 : (a &&& varMemMask vars j.castSucc) = 0 <;>
          simp [hi, hj, h1, h2]
  unfold specExpr specPairInt
  rw [hmap spec.posSets, hmap spec.negSets, Int.cast_sub]

open Classical in
private noncomputable def boVarsBits (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) : ℕ :=
  Nat.ofBits fun idx : Fin spec.origSets.length =>
    decide (secretIdx n ∈ evalMaskUnion vars spec.origSets[idx.val] ∨
      Γ.authorized (projPart (evalMaskUnion vars spec.origSets[idx.val])))

open Classical in
private theorem boVarsBits_test (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    {idx : ℕ} (hidx : idx < spec.origSets.length) :
    boBit (boVarsBits spec vars Γ) idx =
      decide (secretIdx n ∈ evalMaskUnion vars (spec.origSets.getD idx 0) ∨
        Γ.authorized (projPart (evalMaskUnion vars (spec.origSets.getD idx 0)))) := by
  rw [boBit_eq_testBit]
  unfold boVarsBits
  rw [Nat.testBit_ofBits_lt _ idx hidx]
  simp [List.getElem?_eq_getElem hidx]

open Classical in
private theorem specExpr_delta_sublist (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    (off : ℕ) (sub : List ℕ)
    (hsub : ∀ t < sub.length, sub[t]? = spec.origSets[off + t]?) :
    (sub.map fun mask => deltaAccessVec Γ (evalMaskUnion vars mask)).sum =
      (((List.range sub.length).map fun t =>
        if boBit (boVarsBits spec vars Γ) (off + t) then (1 : ℤ) else 0).sum : ℝ) := by
  induction sub generalizing off with
  | nil => simp
  | cons a rest ih =>
      have ha : spec.origSets[off]? = some a := (hsub 0 (by simp)).symm
      have hlt : off < spec.origSets.length := (List.getElem?_eq_some_iff.mp ha).1
      have hgd : spec.origSets.getD off 0 = a := by simp [ha]
      have hrest : ∀ t < rest.length, rest[t]? = spec.origSets[(off + 1) + t]? := fun t ht => by
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using hsub (t + 1) (by simp [ht])
      have hterm : deltaAccessVec Γ (evalMaskUnion vars a) =
          ((if boBit (boVarsBits spec vars Γ) off then (1 : ℤ) else 0 : ℤ) : ℝ) := by
        rw [boVarsBits_test spec vars Γ hlt, hgd]
        unfold deltaAccessVec
        by_cases h : secretIdx n ∈ evalMaskUnion vars a ∨
            Γ.authorized (projPart (evalMaskUnion vars a)) <;> simp [h]
      have htail : ((List.range rest.length).map fun t =>
            if boBit (boVarsBits spec vars Γ) ((off + 1) + t) then (1 : ℤ) else 0) =
          (((List.range rest.length).map Nat.succ).map fun t =>
            if boBit (boVarsBits spec vars Γ) (off + t) then (1 : ℤ) else 0) := by
        rw [List.map_map]
        exact List.map_congr_left fun t _ => by simp [Nat.add_assoc, Nat.add_comm 1 t]
      rw [List.map_cons, List.sum_cons, ih (off + 1) hrest, hterm, List.length_cons,
        List.range_succ_eq_map, List.map_cons, List.sum_cons, ← htail, Int.cast_add]
      simp [Int.cast_ite]

private theorem specValInt_eq_pos_sub_neg (spec : BOSpec) (bits : ℕ) :
    (specValInt spec bits : ℝ) =
      (((List.range spec.posSets.length).map fun t =>
        if boBit bits (spec.negSets.length + t) then (1 : ℤ) else 0).sum : ℝ) -
      (((List.range spec.negSets.length).map fun t =>
        if boBit bits t then (1 : ℤ) else 0).sum : ℝ) := by
  unfold specValInt BOSpec.origSets
  rw [List.length_append, List.range_add, List.map_append, List.sum_append]
  have hl : ((List.range spec.negSets.length).map fun i =>
      if boBit bits i then if i < spec.negSets.length then (-1 : ℤ) else 1 else 0) =
      ((List.range spec.negSets.length).map fun i =>
        -(if boBit bits i then (1 : ℤ) else 0)) := by
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    split_ifs <;> simp
  have hl' : ((List.range spec.negSets.length).map fun i =>
      -(if boBit bits i then (1 : ℤ) else 0)).sum =
      -((List.range spec.negSets.length).map fun i =>
        if boBit bits i then (1 : ℤ) else 0).sum := by
    rw [List.sum_neg, List.map_map]
    rfl
  have hr : (((List.range spec.posSets.length).map (spec.negSets.length + ·)).map fun i =>
      if boBit bits i then if i < spec.negSets.length then (-1 : ℤ) else 1 else 0) =
      ((List.range spec.posSets.length).map fun t =>
        if boBit bits (spec.negSets.length + t) then (1 : ℤ) else 0) := by
    rw [List.map_map]
    refine List.map_congr_left fun t _ => by
      simp [show ¬ (spec.negSets.length + t < spec.negSets.length) by omega]
  rw [hl, hl', hr]
  push_cast
  ring

open Classical in
private theorem specExpr_deltaAccessVec (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    specExpr spec vars (deltaAccessVec Γ) = (specValInt spec (boVarsBits spec vars Γ) : ℝ) := by
  have hneg := specExpr_delta_sublist spec vars Γ 0 spec.negSets fun t ht => by
    simp [BOSpec.origSets, List.getElem?_append_left ht]
  have hpos := specExpr_delta_sublist spec vars Γ spec.negSets.length spec.posSets fun t _ => by
    simp [BOSpec.origSets, List.getElem?_append_right (Nat.le_add_right _ t)]
  unfold specExpr
  rw [hpos, hneg, specValInt_eq_pos_sub_neg]
  simp

open Classical in
private theorem boMono_boVarsBits (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    boMono spec.origSets (boVarsBits spec vars Γ) = true := by
  simp only [boMono, List.all_eq_true, List.mem_range]
  intro i hi j hj
  rw [boVarsBits_test spec vars Γ hi, boVarsBits_test spec vars Γ hj, Bool.not_eq_true']
  by_contra h
  have h := Bool.eq_true_of_not_eq_false h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨hsubm, hbi⟩, hbj⟩ := h
  have hsubS : evalMaskUnion vars (spec.origSets.getD i 0) ⊆
      evalMaskUnion vars (spec.origSets.getD j 0) := fun x hx => by
    rw [mem_evalMaskUnion_iff] at hx ⊢
    exact fun hz => hx (by rw [← hsubm, Nat.and_assoc, hz, Nat.and_zero])
  exact hbj (hbi.imp (fun hs => hsubS hs) (fun ha => Γ.mono (projPart_mono hsubS) ha))

open Classical in
private theorem boMsConsistent_boVarsBits (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    boMsConsistent spec.origSets (boVarsBits spec vars Γ)
      (varMemMask vars (secretIdx n)) = true := by
  simp only [boMsConsistent, List.all_eq_true, List.mem_range]
  intro i hi
  rw [boVarsBits_test spec vars Γ hi, Bool.not_eq_true']
  by_contra h
  have h := Bool.eq_true_of_not_eq_false h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_false_iff_not] at h
  exact h.2 (Or.inl ((mem_evalMaskUnion_iff vars _ _).mpr h.1))

private theorem normPairNat_comm (a b : ℕ) : normPairNat a b = normPairNat b a := by
  unfold normPairNat
  split_ifs with h1 h2
  · rw [le_antisymm h1 h2]
  · rfl
  · rfl
  · omega

private theorem specPairInt_comm (spec : BOSpec) (a b : ℕ) :
    specPairInt spec a b = specPairInt spec b a := by
  have hmap : ∀ l : List ℕ,
      (l.map fun s => specPairBit a b s) = l.map fun s => specPairBit b a s := fun l =>
    List.map_congr_left fun s _ => by
      unfold specPairBit
      by_cases h1 : (s &&& a) = 0 <;> by_cases h2 : (s &&& b) = 0 <;> simp [h1, h2]
  unfold specPairInt
  rw [hmap, hmap]

private theorem specPairInt_nonneg_of_boPairsNonneg {spec : BOSpec}
    (hnonneg : boPairsNonneg spec = true) (vars : Fin spec.nVars → Finset (Fin (n + 1)))
    (a b : Fin n) :
    0 ≤ specPairInt spec (varMemMask vars a.castSucc) (varMemMask vars b.castSucc) := by
  unfold boPairsNonneg at hnonneg
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, Nat.shiftLeft_eq,
    one_mul] at hnonneg
  exact hnonneg _ (varMemMask_lt vars _) _ (varMemMask_lt vars _)

private theorem sum_uniqPairs4_le_pairsLE (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1)))
    (hnonneg : boPairsNonneg spec = true) (i1 i2 i3 i4 : Fin n) :
    (((uniqPairs4 (varMemMask vars i1.castSucc) (varMemMask vars i2.castSucc)
        (varMemMask vars i3.castSucc) (varMemMask vars i4.castSucc)).map
      fun p => specPairInt spec p.1 p.2).sum : ℝ) ≤
      ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
  let m := varMemMask vars
  let U := uniqPairs4 (m i1.castSucc) (m i2.castSucc) (m i3.castSucc) (m i4.castSucc)
  let normFin : Fin n → Fin n → Fin n × Fin n := fun a b => if a ≤ b then (a, b) else (b, a)
  let ls : List (Fin n) := [i1, i2, i3, i4]
  let P : Finset (Fin n × Fin n) := (ls.flatMap fun a => ls.map fun b => normFin a b).toFinset
  let fMap : Fin n × Fin n → ℕ × ℕ := fun p => normPairNat (m p.1.castSucc) (m p.2.castSucc)
  -- Every ordered pair drawn from `{i1, i2, i3, i4}` lands in `pairsLE n`, with nonnegative weight.
  have hP_sub : P ⊆ pairsLE n := fun p hp => by
    simp only [P, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨a, _, b, _, rfl⟩
    simp only [pairsLE, normFin, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : a ≤ b <;> simp [h, le_of_not_ge]
  have hpair_nn := specPairInt_nonneg_of_boPairsNonneg hnonneg vars
  have hg_nn : ∀ x : Fin n × Fin n, 0 ≤ specPairInt spec (fMap x).1 (fMap x).2 := fun x => by
    unfold fMap normPairNat
    split_ifs <;> exact hpair_nn _ _
  -- Deduplicated mask pairs embed into `P.image fMap`, bounding the `U`-sum by the `P`-sum.
  have hml : [m i1.castSucc, m i2.castSucc, m i3.castSucc, m i4.castSucc] =
      ls.map fun a => m a.castSucc := rfl
  have hu_sub : U.toFinset ⊆ P.image fMap := fun q hq => by
    simp only [U, uniqPairs4, hml, List.mem_toFinset, List.mem_dedup, List.mem_flatMap,
      List.mem_map] at hq
    rcases hq with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine Finset.mem_image.mpr ⟨normFin a b, List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩), ?_⟩
    by_cases hab : a ≤ b <;> simp [fMap, normFin, hab, normPairNat_comm]
  have hle_int : (U.map fun p => specPairInt spec p.1 p.2).sum ≤
      ∑ x ∈ P, specPairInt spec (fMap x).1 (fMap x).2 := calc
    (U.map fun p => specPairInt spec p.1 p.2).sum
      = ∑ q ∈ U.toFinset, specPairInt spec q.1 q.2 :=
        (List.sum_toFinset _ (List.nodup_dedup _)).symm
    _ ≤ ∑ q ∈ P.image fMap, specPairInt spec q.1 q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun q hq _ => by
          rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
          exact hg_nn x
    _ ≤ ∑ x ∈ P, specPairInt spec (fMap x).1 (fMap x).2 :=
        Finset.sum_image_le_of_nonneg fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
          exact hg_nn x
  -- Rewrite the `P`-sum back to `specExpr` and enlarge `P ⊆ pairsLE n`.
  calc ((U.map fun p => specPairInt spec p.1 p.2).sum : ℝ)
      ≤ ∑ x ∈ P, (specPairInt spec (fMap x).1 (fMap x).2 : ℝ) := by exact_mod_cast hle_int
    _ = ∑ x ∈ P, specExpr spec vars (pairBit x.1 x.2) := Finset.sum_congr rfl fun x _ => by
        rw [specExpr_pairBit spec vars x.1 x.2]
        unfold fMap normPairNat
        split_ifs
        · rfl
        · exact congrArg Int.cast (specPairInt_comm spec _ _)
    _ ≤ ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun x _ _ => by
          rw [specExpr_pairBit]
          exact_mod_cast hpair_nn x.1 x.2

open Classical in
private theorem boPair_witness (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    {p : ℕ × ℕ} (hp1 : p.1 < spec.origSets.length) (hp2 : p.2 < spec.origSets.length)
    (h1 : boBit (boVarsBits spec vars Γ) p.1 = true)
    (h2 : (spec.origSets.getD p.1 0 &&& varMemMask vars (secretIdx n)) = 0)
    (h3 : boBit (boVarsBits spec vars Γ) p.2 = false) :
    ∃ i : Fin n,
      (spec.origSets.getD p.1 0 &&& varMemMask vars i.castSucc) ≠ 0 ∧
      (spec.origSets.getD p.2 0 &&& varMemMask vars i.castSucc) = 0 := by
  rw [boVarsBits_test spec vars Γ hp1] at h1
  rw [boVarsBits_test spec vars Γ hp2] at h3
  have hns : secretIdx n ∉ evalMaskUnion vars (spec.origSets.getD p.1 0) := fun hs =>
    ((mem_evalMaskUnion_iff vars _ _).mp hs) h2
  have ha1 : Γ.authorized (projPart (evalMaskUnion vars (spec.origSets.getD p.1 0))) :=
    Or.resolve_left (decide_eq_true_eq.mp h1) hns
  have ha2 :
      ¬ Γ.authorized (projPart (evalMaskUnion vars (spec.origSets.getD p.2 0))) := fun h => by
    have : decide (secretIdx n ∈ evalMaskUnion vars (spec.origSets.getD p.2 0) ∨
        Γ.authorized (projPart (evalMaskUnion vars (spec.origSets.getD p.2 0)))) = true :=
      decide_eq_true (Or.inr h)
    rw [this] at h3
    cases h3
  have hnsub : ¬ projPart (evalMaskUnion vars (spec.origSets.getD p.1 0)) ⊆
      projPart (evalMaskUnion vars (spec.origSets.getD p.2 0)) := fun hs =>
    ha2 (Γ.mono hs ha1)
  rw [Finset.not_subset] at hnsub
  rcases hnsub with ⟨i, hi1, hi2⟩
  refine ⟨i, (mem_evalMaskUnion_iff vars _ _).mp ((mem_projPart _ i).mp hi1), ?_⟩
  by_contra hnz
  exact hi2 ((mem_projPart _ i).mpr ((mem_evalMaskUnion_iff vars _ _).mpr hnz))

private theorem pairSumLE_ge_one_of_pos_int (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (hnonneg : boPairsNonneg spec = true)
    (a b : Fin n)
    (hpos : 0 < specPairInt spec (varMemMask vars a.castSucc) (varMemMask vars b.castSucc)) :
    (1 : ℝ) ≤ ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
  let p : Fin n × Fin n := if a ≤ b then (a, b) else (b, a)
  have hp_mem : p ∈ pairsLE n := by
    unfold pairsLE p
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by by_cases h : a ≤ b <;> simp [h, le_of_not_ge]⟩
  have hsym : pairBit p.1 p.2 = pairBit a b := by
    funext S
    unfold p pairBit
    by_cases h : a ≤ b <;> simp [h, or_comm]
  have hp_ge1 : (1 : ℝ) ≤ specExpr spec vars (pairBit p.1 p.2) := by
    rw [hsym, specExpr_pairBit]
    exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
  refine hp_ge1.trans (Finset.single_le_sum (f := fun q => specExpr spec vars (pairBit q.1 q.2))
    (fun q _ => ?_) hp_mem)
  rw [specExpr_pairBit]
  exact_mod_cast specPairInt_nonneg_of_boPairsNonneg hnonneg vars q.1 q.2

open Classical in
private theorem boQuad_witness_pairSumLE (spec : BOSpec) (quads : List BOQuad)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    (hquads : boQuadsValid spec.origSets.length quads = true)
    (hnonneg : boPairsNonneg spec = true) (hpos : boQuadsPos spec quads = true)
    {q : BOQuad} (hq_mem : q ∈ quads)
    (hq_holds : boTupleHolds spec.origSets (boVarsBits spec vars Γ)
      (varMemMask vars (secretIdx n)) q = true) :
    (q.req : ℝ) ≤ ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
  -- Extract the four separating participant witnesses from the quad condition.
  have hqv := List.all_eq_true.mp hquads q hq_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hqv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp1a, hp1b⟩, hp2a⟩, hp2b⟩, hp3a⟩, hp3b⟩, hp4a⟩, hp4b⟩, hreq⟩ := hqv
  unfold boTupleHolds at hq_holds
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hq_holds
  rcases hq_holds with
    ⟨⟨⟨⟨⟨ha1, hm1⟩, hb1⟩, ⟨⟨ha2, hm2⟩, hb2⟩⟩, ⟨⟨ha3, hm3⟩, hb3⟩⟩, ⟨⟨ha4, hm4⟩, hb4⟩⟩
  obtain ⟨i1, hi1a, hi1b⟩ := boPair_witness spec vars Γ hp1a hp1b ha1 hm1 hb1
  obtain ⟨i2, hi2a, hi2b⟩ := boPair_witness spec vars Γ hp2a hp2b ha2 hm2 hb2
  obtain ⟨i3, hi3a, hi3b⟩ := boPair_witness spec vars Γ hp3a hp3b ha3 hm3 hb3
  obtain ⟨i4, hi4a, hi4b⟩ := boPair_witness spec vars Γ hp4a hp4b ha4 hm4 hb4
  have hcand (p : ℕ × ℕ) (i : Fin n)
      (h1 : (spec.origSets.getD p.1 0 &&& varMemMask vars i.castSucc) ≠ 0)
      (h2 : (spec.origSets.getD p.2 0 &&& varMemMask vars i.castSucc) = 0) :
      varMemMask vars i.castSucc ∈ (List.range (1 <<< spec.nVars)).filter fun x =>
        (spec.origSets.getD p.1 0 &&& x) != 0 && (spec.origSets.getD p.2 0 &&& x) == 0 := by
    simp only [List.mem_filter, List.mem_range, Nat.shiftLeft_eq, one_mul, Bool.and_eq_true]
    exact ⟨varMemMask_lt vars _, bne_iff_ne.mpr h1, beq_iff_eq.mpr h2⟩
  have hqp := List.all_eq_true.mp hpos q hq_mem
  dsimp only at hqp
  -- Dispatch on required weight `q.req = 1` (one positive pair) vs. `q.req = 2` (pair sum ≥ 2).
  rcases hreq with hreq1 | hreq2
  · simp only [hreq1, Nat.cast_one]
    simp only [hreq1, BEq.refl, ↓reduceIte] at hqp
    have h12 := List.all_eq_true.mp (List.all_eq_true.mp hqp _ (hcand q.p1 i1 hi1a hi1b)) _
      (hcand q.p2 i2 hi2a hi2b)
    split_ifs at h12 with hp12
    · exact pairSumLE_ge_one_of_pos_int spec vars hnonneg i1 i2 hp12
    · have h123 := List.all_eq_true.mp h12 _ (hcand q.p3 i3 hi3a hi3b)
      split_ifs at h123 with hp3
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hp3
        rcases hp3 with h | h <;> exact pairSumLE_ge_one_of_pos_int spec vars hnonneg _ _ h
      · have h1234 := List.all_eq_true.mp h123 _ (hcand q.p4 i4 hi4a hi4b)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1234
        rcases h1234 with (h | h) | h <;> exact pairSumLE_ge_one_of_pos_int spec vars hnonneg _ _ h
  · simp only [hreq2, Nat.cast_ofNat]
    simp only [hreq2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hqp
    have h1234 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hqp _ (hcand q.p1 i1 hi1a hi1b)) _ (hcand q.p2 i2 hi2a hi2b)) _
      (hcand q.p3 i3 hi3a hi3b)) _ (hcand q.p4 i4 hi4a hi4b)
    rw [decide_eq_true_eq] at h1234
    exact (show (2 : ℝ) ≤ _ by exact_mod_cast h1234).trans
      (sum_uniqPairs4_le_pairsLE spec vars hnonneg i1 i2 i3 i4)

open Classical in
private theorem boVec3_specExpr_nonneg (spec : BOSpec) (steps : List BOStep)
    (quads : List BOQuad) (hcert : boSpecCertified spec steps quads = true)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    0 ≤ specExpr spec vars (boVecLE 3 Γ) := by
  unfold boSpecCertified at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨hvalid, hqv⟩, hnn⟩, hqp⟩, htree⟩
  rw [specExpr_boVec3, specExpr_deltaAccessVec]
  have hW_nn : 0 ≤ ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
    refine Finset.sum_nonneg fun p _ => ?_
    rw [specExpr_pairBit]
    exact_mod_cast specPairInt_nonneg_of_boPairsNonneg hnn vars p.1 p.2
  by_cases hneg : specValInt spec (boVarsBits spec vars Γ) < 0
  · obtain ⟨hge6, q, hq_mem, hreq, hq_holds⟩ := checkTree_sound spec steps quads hvalid htree
      (boVarsBits spec vars Γ) (varMemMask vars (secretIdx n))
      (Nat.ofBits_lt_two_pow _) (varMemMask_lt vars _) (boMono_boVarsBits spec vars Γ)
      (boMsConsistent_boVarsBits spec vars Γ) hneg
    have hW_req := boQuad_witness_pairSumLE spec quads vars Γ hqv hnn hqp hq_mem hq_holds
    split_ifs at hreq <;> cast_linarith
  · cast_linarith [show (0 : ℤ) ≤ specValInt spec (boVarsBits spec vars Γ) by omega]

end SpecPullbackNonneg

/-!
### Section 5: Public Bridges (`Ingleton`, `AlmostEntropicCone 4`, `Kinser I_5`, and Master Ceiling)
-/

section PublicBridges

private theorem evalMaskUnion_eq_biUnion {m k : ℕ} (vars : Fin k → Finset (Fin m)) (mask : ℕ) :
    evalMaskUnion vars mask =
      ((Finset.univ : Finset (Fin k)).filter fun r => mask.testBit r.val).biUnion vars := by
  ext x
  simp only [evalMaskUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨r, hb, hr⟩ => ⟨r, by simp [hb, hr]⟩⟩
  split_ifs at hr with hb
  · exact ⟨r, hb, hr⟩
  · simp at hr

private theorem evalMaskUnion_eq_of_decide {m : ℕ} (f : Fin 5 → Finset (Fin m))
    (mask : ℕ) (S : Finset (Fin 5))
    (h : (Finset.univ.filter fun r : Fin 5 => mask.testBit r.val) = S := by decide) :
    evalMaskUnion f mask = S.biUnion f := by
  rw [evalMaskUnion_eq_biUnion, h]

private theorem kinserExpr_five_eq (h : Finset (Fin 5) → ℝ) :
    kinserExpr (by decide : 4 ≤ 5) h =
      h {0, 2} + h {0, 4} + h {1, 2} + ((h {1, 3} + h {2, 3}) + (h {1, 4} + h {3, 4})) -
      (h {0, 1} + h {0, 2, 4} + h {2} + ((h {3} + h {1, 2, 3}) + (h {4} + h {1, 3, 4}))) := by
  dsimp only [kinserExpr]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

private theorem specExpr_boI5_eq_kinserExpr {m : ℕ} (f : Fin 5 → Finset (Fin m))
    (h : Finset (Fin m) → ℝ) :
    specExpr boI5Spec f h = kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f)) := by
  rw [kinserExpr_five_eq]
  simp only [specExpr, boI5Spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [evalMaskUnion_eq_of_decide f 3 {0, 1}, evalMaskUnion_eq_of_decide f 21 {0, 2, 4},
    evalMaskUnion_eq_of_decide f 4 {2}, evalMaskUnion_eq_of_decide f 8 {3},
    evalMaskUnion_eq_of_decide f 14 {1, 2, 3}, evalMaskUnion_eq_of_decide f 16 {4},
    evalMaskUnion_eq_of_decide f 26 {1, 3, 4}, evalMaskUnion_eq_of_decide f 5 {0, 2},
    evalMaskUnion_eq_of_decide f 17 {0, 4}, evalMaskUnion_eq_of_decide f 6 {1, 2},
    evalMaskUnion_eq_of_decide f 10 {1, 3}, evalMaskUnion_eq_of_decide f 12 {2, 3},
    evalMaskUnion_eq_of_decide f 18 {1, 4}, evalMaskUnion_eq_of_decide f 24 {3, 4}]
  ring

variable {n : ℕ}

/-- Every `5`-subset `biUnion` pullback of `boVecLE 3 Γ` satisfies Kinser's $5$-subspace rank
inequality `0 ≤ kinserExpr (by decide : 4 ≤ 5)` ([Kinser2011], Theorem 1, eq. (2), p. 2). -/
theorem boVec3_kinserExpr_five_nonneg (Γ : AccessStructure (Fin n))
    (f : Fin 5 → Finset (Fin (n + 1))) :
    0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => boVecLE 3 Γ (S.biUnion f)) := by
  rw [← specExpr_boI5_eq_kinserExpr f (boVecLE 3 Γ)]
  exact boVec3_specExpr_nonneg boI5Spec boI5Steps boI5Quads boI5_certified f Γ

/-- For every `n`, every monotone `Γ : AccessStructure (Fin n)`, and every four subsets
`A B C D ⊆ Fin (n + 1)`, `boVecLE 3 Γ` satisfies Ingleton's inequality `0 ≤ ingletonExpr`
(obtained by specializing `boVec3_kinserExpr_five_nonneg` at `![A, B, C, D, D]`). -/
theorem boVec3_ingleton_nonneg (Γ : AccessStructure (Fin n))
    (A B C D : Finset (Fin (n + 1))) :
    0 ≤ ingletonExpr (boVecLE 3 Γ) C D A B := by
  have heq : ingletonExpr (boVecLE 3 Γ) C D A B =
      kinserExpr (by decide : 4 ≤ 5)
        (fun S => boVecLE 3 Γ (S.biUnion ![A, B, C, D, D])) := by
    rw [kinserExpr_five_eq]
    dsimp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.union_self,
      Finset.union_assoc]
    rw [Finset.union_comm C A, Finset.union_comm D A, Finset.union_comm C B,
      Finset.union_comm D B, Finset.union_left_comm C A D, Finset.union_left_comm C B D]
    ring
  rw [heq]
  exact boVec3_kinserExpr_five_nonneg Γ ![A, B, C, D, D]

/-- Every `4`-subset `biUnion` pullback of `boVecLE 3 Γ` lies in `SubspaceRankCone 4` whenever
`¬ Γ.authorized ∅` (via `subspaceRankCone_four_eq_ingletonCone`). -/
theorem boVec3_pullback4_mem_subspaceRankCone {Γ : AccessStructure (Fin n)}
    (hempty : ¬ Γ.authorized ∅) (f : Fin 4 → Finset (Fin (n + 1))) :
    (fun S : Finset (Fin 4) => boVecLE 3 Γ (S.biUnion f)) ∈ SubspaceRankCone 4 := by
  rw [subspaceRankCone_four_eq_ingletonCone]
  refine ⟨(boVecLE_isSecretSharingPolymatroid (by norm_num) hempty).isPolymatroid.comp_biUnion f,
    fun A B C D => ?_⟩
  have heq : ingletonExpr (fun S => boVecLE 3 Γ (S.biUnion f)) C D A B =
      ingletonExpr (boVecLE 3 Γ) (C.biUnion f) (D.biUnion f) (A.biUnion f) (B.biUnion f) := by
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_biUnion]
  rw [heq]
  exact boVec3_ingleton_nonneg Γ (A.biUnion f) (B.biUnion f) (C.biUnion f) (D.biUnion f)

private theorem boVec3_nonShannon4_nonneg {Γ : AccessStructure (Fin n)}
    (hempty : ¬ Γ.authorized ∅) (A B C D : Finset (Fin (n + 1))) :
    0 ≤ ingletonExpr (boVecLE 3 Γ) C D A B ∧
    0 ≤ zhangYeungExpr (boVecLE 3 Γ) A B C D ∧
    ∀ s : ℕ, 0 ≤ matusFirstExpr s (boVecLE 3 Γ) A B C D ∧
      0 ≤ matusSecondExpr s (boVecLE 3 Γ) A B C D := by
  let h := boVecLE 3 Γ
  let f : Fin 4 → Finset (Fin (n + 1)) := ![A, B, C, D]
  have hf := subspaceRankCone_subset_almostEntropic (boVec3_pullback4_mem_subspaceRankCone hempty f)
  have h0 : f 0 = A := rfl
  have h1 : f 1 = B := rfl
  have h2 : f 2 = C := rfl
  have h3 : f 3 = D := rfl
  have hpb_zy : zhangYeungExpr (fun S => h (S.biUnion f)) {0} {1} {2} {3} =
      zhangYeungExpr h A B C D := by
    unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_biUnion, Finset.singleton_biUnion, h0, h1, h2, h3]
  have hpb_m1 : ∀ s, matusFirstExpr s (fun S => h (S.biUnion f)) {0} {1} {2} {3} =
      matusFirstExpr s h A B C D := fun s => by
    unfold matusFirstExpr ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_biUnion, Finset.singleton_biUnion, h0, h1, h2, h3]
  have hpb_m2 : ∀ s, matusSecondExpr s (fun S => h (S.biUnion f)) {0} {1} {2} {3} =
      matusSecondExpr s h A B C D := fun s => by
    unfold matusSecondExpr ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_biUnion, Finset.singleton_biUnion, h0, h1, h2, h3]
  refine ⟨boVec3_ingleton_nonneg Γ A B C D,
    hpb_zy ▸ zhangYeung_ineq_almostEntropic hf {0} {1} {2} {3}, fun s =>
      ⟨hpb_m1 s ▸ matusFirst_ineq_almostEntropic s hf {0} {1} {2} {3},
       hpb_m2 s ▸ matusSecond_ineq_almostEntropic s hf {0} {1} {2} {3}⟩⟩

/-- **Universal Linear Ceiling against `4`-Variable Non-Shannon Inequalities and `Kinser_5`:**
For every `n ≥ 1` and every monotone access structure `Γ : AccessStructure (Fin n)` with
`¬ Γ.authorized ∅`, `h := boVecLE 3 Γ` realizes `Γ` with linear share ratio
`shareRatio hn h ≤ 3 * n + 1` (`1 / (3 * n + 1) ≤ infoRate hn h`, note `3 * n + 1 ≤ 4 * n` for
all `n ≥ 1`), such that:
1. every `4`-subset `biUnion` pullback lies in `SubspaceRankCone 4 ⊆ AlmostEntropicCone 4`, hence
   obeys every linear inequality valid on `AlmostEntropicCone 4` as well as Ingleton
   ([Ingleton1971]), Zhang–Yeung ([ZhangYeung1998]), and Matúš's infinite families ([Matus2007]);
2. every `5`-subset `biUnion` pullback obeys Kinser's $5$-subspace rank inequality `kinserExpr`
   ([Kinser2011]).
See [BeimelOrlov2011] and [Csirmaz1997] for the surrounding $O(n)$ non-Shannon barrier context. -/
theorem beimel_orlov_linear_ceiling (hn : 0 < n) {Γ : AccessStructure (Fin n)}
    (hempty : ¬ Γ.authorized ∅) :
    ∃ h : Finset (Fin (n + 1)) → ℝ,
      IsSecretSharingPolymatroid Γ h ∧
      shareRatio hn h ≤ 3 * (n : ℝ) + 1 ∧
      (1 : ℝ) / (3 * (n : ℝ) + 1) ≤ infoRate hn h ∧
      (∀ f : Fin 4 → Finset (Fin (n + 1)),
        (fun S : Finset (Fin 4) => h (S.biUnion f)) ∈ SubspaceRankCone 4 ∧
          (fun S : Finset (Fin 4) => h (S.biUnion f)) ∈ AlmostEntropicCone 4) ∧
      (∀ (c : Finset (Fin 4) → ℝ),
        (∀ g ∈ AlmostEntropicCone 4, 0 ≤ ∑ S : Finset (Fin 4), c S * g S) →
        ∀ f : Fin 4 → Finset (Fin (n + 1)),
          0 ≤ ∑ S : Finset (Fin 4), c S * h (S.biUnion f)) ∧
      (∀ A B C D : Finset (Fin (n + 1)),
        0 ≤ ingletonExpr h C D A B ∧
        0 ≤ zhangYeungExpr h A B C D ∧
        ∀ s : ℕ, 0 ≤ matusFirstExpr s h A B C D ∧ 0 ≤ matusSecondExpr s h A B C D) ∧
      (∀ f : Fin 5 → Finset (Fin (n + 1)),
        0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f))) := by
  have hss := boVecLE_isSecretSharingPolymatroid (by norm_num : (1 : ℝ) ≤ 3) hempty
  have hsr := boVecLE_shareRatio_le hn (by norm_num : (0 : ℝ) < 3) Γ
  exact ⟨boVecLE 3 Γ, hss, hsr.1, hsr.2,
    fun f => ⟨boVec3_pullback4_mem_subspaceRankCone hempty f,
      subspaceRankCone_subset_almostEntropic (boVec3_pullback4_mem_subspaceRankCone hempty f)⟩,
    fun _ hc f => hc _ (subspaceRankCone_subset_almostEntropic
      (boVec3_pullback4_mem_subspaceRankCone hempty f)),
    fun A B C D => boVec3_nonShannon4_nonneg hempty A B C D,
    fun f => boVec3_kinserExpr_five_nonneg Γ f⟩

end PublicBridges

end Cslib.Crypto.Protocols.SecretSharing
