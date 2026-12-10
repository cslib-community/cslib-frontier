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
# Beimel–Orlov Linear Ceiling for Non-Shannon and Subspace-Rank Secret-Sharing Bounds

This module formalizes the universal $O(n)$ ceiling of [BeimelOrlov2011] against all
$4$-variable information inequalities and Kinser's $5$-variable subspace-rank inequality $I_5$
(`kinserExpr`, [Kinser2011]):

1. **Diagonal-inclusive pair-sum polymatroid (`pairsLE`, `pairSumVecLE`, `boVecLE`):**
   Adding the diagonal self-pair bits `pairBit i i` to `pairSumVec` from
   `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/InformationBounds.lean` yields
   `pairSumVecLE n ∈ SubspaceRankCone (n + 1)` and, for every `c ≥ 1` and monotone access
   structure `Γ : AccessStructure (Fin n)` with `¬ Γ.authorized ∅`, a secret-sharing polymatroid
   `boVecLE c Γ` with `shareRatio ≤ (c + 1) * n` and `1 / ((c + 1) * n) ≤ infoRate`.
2. **Unified finite clique-cover verification:**
   A single parameterized bitmask tree-search and kernel-checked `decide` engine certifies that
   for `c = 3` and *every* monotone `Γ : AccessStructure (Fin n)`:
   - `boVec3_ingleton_nonneg`: `boVecLE 3 Γ` satisfies Ingleton's inequality on every four subsets,
     putting every `4`-subset `biUnion` pullback into `SubspaceRankCone 4 = IngletonCone 4`
     ([HammerRomashchenkoShenVereshchagin2000], via `subspaceRankCone_four_eq_ingletonCone`) and
     hence into `AlmostEntropicCone 4` (`boVec3_pullback4_mem_subspaceRankCone`,
     `boVec3_pullback4_mem_almostEntropic`);
   - `boVec3_kinserExpr_five_nonneg`: every `5`-subset `biUnion` pullback of `boVecLE 3 Γ`
     satisfies Kinser's $5$-subspace inequality `kinserExpr (by decide : 4 ≤ 5)`
     ([Kinser2011], Theorem 1, eq. (2), p. 2), using a $12$-quad weight-$1$ cover on patterns of
     deficit $\ge -3$ together with a $4$-pair weight-$2$ cover on the unique `-4` deficit pattern.
3. **Master barrier (`beimel_orlov_linear_ceiling`):**
   No combination of Shannon inequalities, all valid $4$-variable linear information inequalities
   on `AlmostEntropicCone 4` (including Ingleton [Ingleton1971], Zhang–Yeung [ZhangYeung1998], and
   Matúš's infinite families [Matus2007]), and Kinser's $5$-subspace inequality `kinserExpr` can
   establish a secret-sharing share-ratio lower bound exceeding `4 * n` for any `n`-party monotone
   access structure ([Csirmaz1997], [BeimelOrlov2011]).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.pairsLE`,
  `Cslib.Crypto.Protocols.SecretSharing.pairSumVecLE`: diagonal-inclusive participant pairs
  and pair-sum subspace-rank vector.
* `Cslib.Crypto.Protocols.SecretSharing.boVecLE`: diagonal-inclusive Beimel–Orlov polymatroid
  family `c • pairSumVecLE n + deltaAccessVec Γ`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.boVecLE_isSecretSharingPolymatroid`,
  `Cslib.Crypto.Protocols.SecretSharing.boVecLE_shareRatio_le`: secret-sharing realizability and
  `(c + 1) * n` share-ratio upper bound.
* `Cslib.Crypto.Protocols.SecretSharing.boVec3_pullback4_mem_subspaceRankCone`,
  `Cslib.Crypto.Protocols.SecretSharing.boVec3_pullback4_mem_almostEntropic`: every `4`-subset
  pullback of `boVecLE 3 Γ` lies in `SubspaceRankCone 4 ⊆ AlmostEntropicCone 4`.
* `Cslib.Crypto.Protocols.SecretSharing.boVec3_kinserExpr_five_nonneg`: every `5`-subset
  pullback of `boVecLE 3 Γ` obeys `kinserExpr (by decide : 4 ≤ 5)`.
* `Cslib.Crypto.Protocols.SecretSharing.beimel_orlov_linear_ceiling`: universal `4 * n`
  polymatroid ceiling against all `4`-variable non-Shannon inequalities and Kinser's $I_5$.

## References

* [A. Beimel, I. Orlov, *Secret Sharing and Non-Shannon Information
  Inequalities*][BeimelOrlov2011] (metadata verified via Crossref; paywalled article text not
  inspected locally).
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

private theorem sum_pairBit_mem_subspaceRankCone {n : ℕ} (P : Finset (Fin n × Fin n)) :
    (fun S => ∑ p ∈ P, pairBit p.1 p.2 S) ∈ SubspaceRankCone (n + 1) := by
  induction P using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact IsSubspaceRankCone.zero
  | @insert a s ha ih =>
      have hadd : (fun S => ∑ p ∈ insert a s, pairBit p.1 p.2 S) =
          pairBit a.1 a.2 + (fun S => ∑ p ∈ s, pairBit p.1 p.2 S) := by
        funext S
        exact Finset.sum_insert ha
      rw [hadd]
      exact IsSubspaceRankCone.add (pairBit_mem_subspaceRankCone a.1 a.2) ih

/-- `pairSumVecLE n` lies in `SubspaceRankCone (n + 1)`. -/
theorem pairSumVecLE_mem_subspaceRankCone (n : ℕ) :
    pairSumVecLE n ∈ SubspaceRankCone (n + 1) :=
  sum_pairBit_mem_subspaceRankCone (pairsLE n)

private theorem pairSumVecLE_eq_add_diag (n : ℕ) (S : Finset (Fin (n + 1))) :
    pairSumVecLE n S = pairSumVec n S + ∑ i : Fin n, pairBit i i S := by
  unfold pairSumVecLE pairSumVec
  let diag : Finset (Fin n × Fin n) := Finset.univ.image fun i : Fin n => (i, i)
  have hpart : pairsLE n = pairsLT n ∪ diag := by
    ext ⟨i, j⟩
    simp only [pairsLE, pairsLT, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun h => (lt_or_eq_of_le h).elim Or.inl fun e => Or.inr ⟨i, rfl, e⟩,
      fun h => h.elim le_of_lt fun ⟨_, hk1, hk2⟩ => hk1 ▸ hk2 ▸ le_rfl⟩
  have hdisj : Disjoint (pairsLT n) diag := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hlt hd
    simp only [pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hlt
    simp only [diag, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at hd
    rcases hd with ⟨k, rfl, rfl⟩
    exact lt_irrefl _ hlt
  rw [hpart, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]

private theorem diagSum_isPolymatroid (n : ℕ) :
    IsPolymatroid (fun S : Finset (Fin (n + 1)) => ∑ i : Fin n, pairBit i i S) := by
  have heq : (fun S : Finset (Fin (n + 1)) => ∑ i : Fin n, pairBit i i S) =
      fun S => ∑ p ∈ Finset.univ.image (fun i : Fin n => (i, i)), pairBit p.1 p.2 S := by
    funext S
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  rw [heq]
  exact (subspaceRankCone_subset_ingletonCone (n + 1)
    (sum_pairBit_mem_subspaceRankCone _)).1

private theorem diagSum_secret (n : ℕ) :
    (∑ i : Fin n, pairBit i i {secretIdx n}) = 0 :=
  Finset.sum_eq_zero fun i _ => by unfold pairBit; simp [castSucc_ne_secretIdx]

private theorem diagSum_union_secret (n : ℕ) (S : Finset (Fin (n + 1))) :
    (∑ i : Fin n, pairBit i i (S ∪ {secretIdx n})) = ∑ i : Fin n, pairBit i i S :=
  Finset.sum_congr rfl fun i _ => by unfold pairBit; simp [castSucc_ne_secretIdx]

/-- Diagonal-inclusive Beimel–Orlov polymatroid `c • pairSumVecLE n + deltaAccessVec Γ`, achieving
share ratio at most `(c + 1) * n` for every `c ≥ 1` and nontrivial `Γ`. -/
@[expose] noncomputable def boVecLE {n : ℕ} (c : ℝ) (Γ : AccessStructure (Fin n)) :
    Finset (Fin (n + 1)) → ℝ :=
  fun S => c * pairSumVecLE n S + deltaAccessVec Γ S

/-- For every `c ≥ 1` and every `Γ` with `¬ Γ.authorized ∅`, `boVecLE c Γ` is a secret-sharing
polymatroid realizing `Γ`. -/
theorem boVecLE_isSecretSharingPolymatroid {n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    {Γ : AccessStructure (Fin n)} (hempty : ¬ Γ.authorized ∅) :
    IsSecretSharingPolymatroid Γ (boVecLE c Γ) := by
  have hss0 := boVec_isSecretSharingPolymatroid hc hempty
  have hdp := diagSum_isPolymatroid n
  have hsplit : ∀ S, boVecLE c Γ S = boVec c Γ S + c * ∑ i : Fin n, pairBit i i S := fun S => by
    unfold boVecLE boVec
    rw [pairSumVecLE_eq_add_diag]
    ring
  exact
    { isPolymatroid :=
        { empty_eq := by rw [hsplit, hss0.isPolymatroid.empty_eq, hdp.empty_eq]; ring
          mono := fun hST => by
            rw [hsplit, hsplit]
            linarith [hss0.isPolymatroid.mono hST,
              mul_le_mul_of_nonneg_left (hdp.mono hST) (by linarith : 0 ≤ c)]
          submod := fun S T => by
            simp_rw [hsplit]
            linarith [hss0.isPolymatroid.submod S T,
              mul_le_mul_of_nonneg_left (hdp.submod S T) (by linarith : 0 ≤ c)] }
      secret_pos := by rw [hsplit, diagSum_secret, mul_zero, add_zero]; exact hss0.secret_pos
      reconstruct := fun X hX => by rw [hsplit, hsplit, diagSum_union_secret, hss0.reconstruct X hX]
      secrecy := fun X hX => by
        rw [hsplit, hsplit, hsplit, diagSum_union_secret, diagSum_secret, mul_zero, add_zero,
          hss0.secrecy X hX]
        ring }

/-- Explicit linear share-ratio upper bound `(c + 1) * n` and reciprocal information-rate lower
bound `1 / ((c + 1) * n)` for `boVecLE c Γ` whenever `c ≥ 1` and `n ≥ 1`. -/
theorem boVecLE_shareRatio_le {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 1 ≤ c)
    (Γ : AccessStructure (Fin n)) :
    shareRatio hn (boVecLE c Γ) ≤ (c + 1) * (n : ℝ) ∧
      (1 : ℝ) / ((c + 1) * (n : ℝ)) ≤ infoRate hn (boVecLE c Γ) := by
  have hs1 : boVecLE c Γ {secretIdx n} = 1 := by
    unfold boVecLE deltaAccessVec
    rw [pairSumVecLE_eq_add_diag, pairSumVec_secret, diagSum_secret, add_zero, mul_zero, zero_add]
    simp
  have hdiag_sing : ∀ i : Fin n, (∑ j : Fin n, pairBit j j {i.castSucc}) = 1 := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hji => by unfold pairBit; simp [Fin.castSucc_inj, hji])
      (fun h => absurd (Finset.mem_univ i) h)]
    unfold pairBit
    simp
  have hmax : maxShare hn (boVecLE c Γ) ≤ (c + 1) * (n : ℝ) := by
    rw [maxShare_le_iff]
    intro i
    unfold boVecLE
    rw [pairSumVecLE_eq_add_diag, pairSumVec_singleton n i, hdiag_sing i,
      Nat.cast_sub hn, Nat.cast_one]
    have hd := (deltaAccessVec_bounds Γ {i.castSucc}).2
    cast_linarith [hn, hd]
  have hsr : shareRatio hn (boVecLE c Γ) ≤ (c + 1) * (n : ℝ) := by
    unfold shareRatio
    rwa [hs1, div_one]
  have hsr_pos : 0 < shareRatio hn (boVecLE c Γ) := by
    have hi := single_le_maxShare hn (boVecLE c Γ) ⟨0, hn⟩
    change c * pairSumVecLE n {(⟨0, hn⟩ : Fin n).castSucc} +
        deltaAccessVec Γ {(⟨0, hn⟩ : Fin n).castSucc} ≤
      maxShare hn (boVecLE c Γ) at hi
    rw [pairSumVecLE_eq_add_diag, pairSumVec_singleton n ⟨0, hn⟩, hdiag_sing ⟨0, hn⟩,
      Nat.cast_sub hn, Nat.cast_one] at hi
    have hd := (deltaAccessVec_bounds Γ {(⟨0, hn⟩ : Fin n).castSucc}).1
    unfold shareRatio
    rw [hs1, div_one]
    have h1 : (1 : ℝ) ≤ c * (n : ℝ) :=
      one_le_mul_of_one_le_of_one_le hc (Nat.one_le_cast.mpr hn)
    ring_nf at hi
    linarith
  have hcn_pos : 0 < (c + 1) * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (by linarith) hn_pos
  rw [infoRate_eq_inv_shareRatio, one_div]
  exact ⟨hsr, (inv_le_inv₀ hcn_pos hsr_pos).mpr hsr⟩

end DiagonalPairSum

/-! ### Section 2: Unified Finite Cover Engine (`BOSpec` / `checkTree` / `BOQuad`) -/

section CliqueCoverEngine

private structure BOSpec where
  nVars : ℕ
  negSets : List ℕ
  posSets : List ℕ

private def BOSpec.origSets (s : BOSpec) : List ℕ := s.negSets ++ s.posSets

private structure BOStep where
  stepBit : ℕ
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
    ℕ → List BOStep → List BOStep → Bool
  | _, _, [] => true
  | k, prev, s :: rest =>
    s.stepBit == 1 <<< k &&
    s.origIdx < n &&
    s.origBit == 1 <<< s.origIdx &&
    s.setMask == orig.getD s.origIdx 0 &&
    s.weight == (if s.origIdx < negLen then -1 else 1) &&
    prev.all (fun sj =>
      ((s.subMask &&& sj.stepBit) != 0) == ((sj.setMask &&& s.setMask) == sj.setMask)) &&
    boValidStepsAux n negLen orig (k + 1) (prev ++ [s]) rest

private def boValidSteps (spec : BOSpec) (steps : List BOStep) : Bool :=
  let orig := spec.origSets
  let n := orig.length
  let idxs := steps.map (·.origIdx)
  steps.length == n &&
  idxs.dedup == idxs &&
  (List.range n).all (fun i => idxs.contains i) &&
  boValidStepsAux n spec.negSets.length orig 0 [] steps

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
    List BOStep → ℕ → ℕ → ℕ → ℤ → Bool
  | [], _, origBits, zeroUnion, val =>
    if val < 0 then
      if val < -6 then false else
      let need := if val < -3 then 2 else 1
      checkAvailMs orig quads origBits need zeroUnion nVars 0
    else true
  | s :: rest, stepBits, origBits, zeroUnion, val =>
    let ok0 :=
      if (stepBits &&& s.subMask) != 0 then true
      else checkTree orig quads nVars rest stepBits origBits (zeroUnion ||| s.setMask) val
    let ok1 :=
      checkTree orig quads nVars rest (stepBits ||| s.stepBit) (origBits ||| s.origBit)
        zeroUnion (val + s.weight)
    ok0 && ok1

private def normPairNat (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

private def uniqPairs4 (a b c d : ℕ) : List (ℕ × ℕ) :=
  let raw :=
    [ normPairNat a a, normPairNat a b, normPairNat a c, normPairNat a d
    , normPairNat b b, normPairNat b c, normPairNat b d
    , normPairNat c c, normPairNat c d, normPairNat d d ]
  raw.foldl (fun acc p => if p ∈ acc then acc else p :: acc) []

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
          2 ≤ (uniqPairs4 m1 m2 m3 m4).foldl (fun acc p => acc + specPairInt spec p.1 p.2) 0

private def boPairsNonneg (spec : BOSpec) : Bool :=
  let N := 1 <<< spec.nVars
  (List.range N).all fun m1 => (List.range N).all fun m2 => 0 ≤ specPairInt spec m1 m2

private def boSpecCertified (spec : BOSpec) (steps : List BOStep) (quads : List BOQuad) : Bool :=
  boValidSteps spec steps &&
  boQuadsValid spec.origSets.length quads &&
  boPairsNonneg spec &&
  boQuadsPos spec quads &&
  checkTree spec.origSets quads spec.nVars steps 0 0 0 0

private def boBoxSpec : BOSpec := ⟨4, [4, 8, 3, 13, 14], [5, 9, 6, 10, 12]⟩
private def boI5Spec : BOSpec := ⟨5, [3, 21, 4, 8, 14, 16, 26], [5, 17, 6, 10, 12, 18, 24]⟩

private def boBoxSteps : List BOStep :=
  [ { stepBit := 1, origIdx := 0, origBit := 1, setMask := 4, weight := -1, subMask := 0 }
  , { stepBit := 2, origIdx := 1, origBit := 2, setMask := 8, weight := -1, subMask := 0 }
  , { stepBit := 4, origIdx := 2, origBit := 4, setMask := 3, weight := -1, subMask := 0 }
  , { stepBit := 8, origIdx := 5, origBit := 32, setMask := 5, weight := 1, subMask := 1 }
  , { stepBit := 16, origIdx := 6, origBit := 64, setMask := 9, weight := 1, subMask := 2 }
  , { stepBit := 32, origIdx := 7, origBit := 128, setMask := 6, weight := 1, subMask := 1 }
  , { stepBit := 64, origIdx := 8, origBit := 256, setMask := 10, weight := 1, subMask := 2 }
  , { stepBit := 128, origIdx := 9, origBit := 512, setMask := 12, weight := 1, subMask := 3 }
  , { stepBit := 256, origIdx := 3, origBit := 8, setMask := 13, weight := -1, subMask := 155 }
  , { stepBit := 512, origIdx := 4, origBit := 16, setMask := 14, weight := -1, subMask := 227 }
  ]

private def boBoxQuads : List BOQuad :=
  [ { p1 := (3, 9), p2 := (4, 9), p3 := (3, 9), p4 := (4, 9), req := 1 }
  , { p1 := (2, 5), p2 := (2, 7), p3 := (2, 5), p4 := (2, 7), req := 1 }
  , { p1 := (2, 6), p2 := (2, 8), p3 := (2, 6), p4 := (2, 8), req := 1 }
  , { p1 := (3, 5), p2 := (3, 6), p3 := (3, 9), p4 := (3, 9), req := 1 }
  , { p1 := (4, 7), p2 := (4, 8), p3 := (4, 9), p4 := (4, 9), req := 1 }
  , { p1 := (9, 5), p2 := (9, 6), p3 := (9, 7), p4 := (9, 8), req := 1 }
  ]

private def boI5Steps : List BOStep :=
  [ { stepBit := 1, origIdx := 2, origBit := 4, setMask := 4, weight := -1, subMask := 0 }
  , { stepBit := 2, origIdx := 3, origBit := 8, setMask := 8, weight := -1, subMask := 0 }
  , { stepBit := 4, origIdx := 5, origBit := 32, setMask := 16, weight := -1, subMask := 0 }
  , { stepBit := 8, origIdx := 0, origBit := 1, setMask := 3, weight := -1, subMask := 0 }
  , { stepBit := 16, origIdx := 7, origBit := 128, setMask := 5, weight := 1, subMask := 1 }
  , { stepBit := 32, origIdx := 8, origBit := 256, setMask := 17, weight := 1, subMask := 4 }
  , { stepBit := 64, origIdx := 9, origBit := 512, setMask := 6, weight := 1, subMask := 1 }
  , { stepBit := 128, origIdx := 10, origBit := 1024, setMask := 10, weight := 1, subMask := 2 }
  , { stepBit := 256, origIdx := 11, origBit := 2048, setMask := 12, weight := 1, subMask := 3 }
  , { stepBit := 512, origIdx := 12, origBit := 4096, setMask := 18, weight := 1, subMask := 4 }
  , { stepBit := 1024, origIdx := 13, origBit := 8192, setMask := 24, weight := 1, subMask := 6 }
  , { stepBit := 2048, origIdx := 1, origBit := 2, setMask := 21, weight := -1, subMask := 53 }
  , { stepBit := 4096, origIdx := 4, origBit := 16, setMask := 14, weight := -1, subMask := 451 }
  , { stepBit := 8192, origIdx := 6, origBit := 64, setMask := 26, weight := -1,
      subMask := 1670 }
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

private theorem boBox_certified :
    boSpecCertified boBoxSpec boBoxSteps boBoxQuads = true := by decide
private theorem boI5_certified : boSpecCertified boI5Spec boI5Steps boI5Quads = true := by decide

end CliqueCoverEngine

/-! ### Section 3: Soundness of the Cover Engine and Bitmask Correspondence -/

section CoverSoundness

private theorem testBit_one_shiftLeft (k r : ℕ) : (1 <<< k).testBit r = decide (r = k) := by
  rw [Nat.testBit_shiftLeft]
  have h1 : ∀ t : ℕ, (1 : ℕ).testBit t = decide (t = 0) := fun t => by
    cases t with
    | zero => decide
    | succ s => simp [Nat.testBit_succ]
  rw [h1]
  by_cases h : r = k
  · subst h; simp
  · by_cases hge : r ≥ k
    · simp [hge, show r - k ≠ 0 by omega, h]
    · simp [hge, h]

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
    ⟨idx, h, by rw [testBit_one_shiftLeft, decide_eq_true rfl]⟩⟩
  rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
  subst h2
  exact h1

private theorem and_or_eq_zero {a b c : ℕ} (ha : (a &&& c) = 0) (hb : (b &&& c) = 0) :
    ((a ||| b) &&& c) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  have ha' := congrArg (fun n => n.testBit r) ha
  have hb' := congrArg (fun n => n.testBit r) hb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, Bool.and_eq_false_iff] at ha' hb' ⊢
  rcases ha' with ha0 | hc0
  · rcases hb' with hb0 | hc0
    · exact Or.inl (by simp [ha0, hb0])
    · exact Or.inr hc0
  · exact Or.inr hc0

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
      by_cases hmk : ms.testBit k = true
      · have hzuk : (zeroUnion &&& (1 <<< k)) == 0 := by
          rw [beq_iff_eq]
          by_contra hnz
          rcases (and_ne_zero_iff_testBit zeroUnion (1 <<< k)).mp hnz with ⟨r, hz, h1⟩
          rw [testBit_one_shiftLeft, decide_eq_true_eq] at h1
          subst h1
          have := congrArg (fun n => n.testBit r) hzu
          simp [Nat.testBit_and, hz, hmk] at this
        simp only [hzuk, ↓reduceIte, Bool.and_eq_true] at hchk
        refine ih (accMs ||| (1 <<< k)) (fun r hr => ?_) (fun r hr => ?_) hchk.2
        · rw [Nat.testBit_or, testBit_one_shiftLeft]
          simp [hzero r (Nat.lt_succ_of_lt hr), show r ≠ k by omega]
        · rw [Nat.testBit_or, testBit_one_shiftLeft]
          rcases eq_or_lt_of_le hr with rfl | hgt
          · simp [hmk]
          · simp [show r ≠ k by omega, hagree r (by omega)]
      · have hmkf : ms.testBit k = false := Bool.eq_false_iff.mpr hmk
        have hbr : checkAvailMs orig quads bits need zeroUnion k accMs = true := by
          split_ifs at hchk
          · exact ((Bool.and_eq_true _ _).mp hchk).1
          · exact hchk
        refine ih accMs (fun r hr => hzero r (Nat.lt_succ_of_lt hr)) (fun r hr => ?_) hbr
        rcases eq_or_lt_of_le hr with rfl | hgt
        · rw [hzero k (Nat.lt_succ_self k), hmkf]
        · exact hagree r (by omega)

private theorem boValidStepsAux_append {n negLen : ℕ} {orig : List ℕ} :
    ∀ (r1 r2 : List BOStep) (k : ℕ) (prev : List BOStep),
      boValidStepsAux n negLen orig k prev (r1 ++ r2) = true →
      boValidStepsAux n negLen orig (k + r1.length) (prev ++ r1) r2 = true := by
  intro r1
  induction r1 with
  | nil => intro r2 k prev h; simpa using h
  | cons a rs ih =>
      intro r2 k prev h
      rw [List.cons_append] at h
      unfold boValidStepsAux at h
      simp only [Bool.and_eq_true] at h
      have h' := ih r2 (k + 1) (prev ++ [a]) h.2
      simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc,
        Nat.add_comm 1 rs.length] at h' ⊢
      exact h'

private theorem boValidSteps_at {spec : BOSpec} {steps done rest : List BOStep} {s : BOStep}
    (hvalid : boValidSteps spec steps = true) (hsplit : done ++ s :: rest = steps) :
    s.stepBit = 1 <<< done.length ∧
      s.origIdx < spec.origSets.length ∧
      s.origBit = 1 <<< s.origIdx ∧
      s.setMask = spec.origSets.getD s.origIdx 0 ∧
      s.weight = (if s.origIdx < spec.negSets.length then -1 else 1) ∧
      ∀ sj ∈ done,
        ((s.subMask &&& sj.stepBit) != 0) = ((sj.setMask &&& s.setMask) == sj.setMask) := by
  unfold boValidSteps at hvalid
  simp only [Bool.and_eq_true] at hvalid
  have haux : boValidStepsAux spec.origSets.length spec.negSets.length spec.origSets 0 []
      (done ++ s :: rest) = true := hsplit ▸ hvalid.2
  have hrest := boValidStepsAux_append done (s :: rest) 0 [] haux
  unfold boValidStepsAux at hrest
  simp only [Nat.zero_add, List.nil_append, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hrest
  rcases hrest with ⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, _⟩
  exact ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩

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
    rcases boValidSteps_at hvalid hdr.symm with ⟨_, hi, _, _, hw, _⟩
    exact ⟨hi, hw⟩
  unfold boValidSteps at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, List.contains_iff_mem] at hvalid
  rcases hvalid with ⟨⟨⟨_, hdedup⟩, hcov⟩, _⟩
  have hcov' : ∀ i < spec.origSets.length, ∃ s ∈ steps, s.origIdx = i := fun i hi => by
    obtain ⟨s, hs, hsi⟩ := List.mem_map.mp (hcov i hi)
    exact ⟨s, hs, hsi⟩
  refine ⟨hall, hcov', (List.perm_ext_iff_of_nodup List.nodup_range ?_).mpr fun x => ?_⟩
  · exact List.dedup_eq_self.mp hdedup
  · rw [List.mem_range, List.mem_map]
    exact ⟨fun hx => hcov' x hx, fun ⟨s, hs, hxs⟩ => hxs ▸ (hall s hs).1⟩

private theorem stepBits_and_subMask_eq_zero {spec : BOSpec} {steps done rest : List BOStep}
    {s : BOStep} (hvalid : boValidSteps spec steps = true)
    (hsplit : done ++ s :: rest = steps) {bits stepBits : ℕ}
    (hmono : boMono spec.origSets bits = true)
    (hsb : ∀ r : ℕ, stepBits.testBit r = true →
      ∃ sj ∈ done, sj.stepBit = 1 <<< r ∧ boBit bits sj.origIdx = true)
    (hb : boBit bits s.origIdx = false) :
    (stepBits &&& s.subMask) = 0 := by
  by_contra hnz
  rcases (and_ne_zero_iff_testBit stepBits s.subMask).mp hnz with ⟨r, hsb_r, hsm_r⟩
  rcases hsb r hsb_r with ⟨sj, hsj_mem, hsj_bit, hbj⟩
  rcases List.append_of_mem hsj_mem with ⟨d', r', hdr'⟩
  have hdr_full : d' ++ sj :: (r' ++ s :: rest) = steps := by
    subst hdr'; simpa [List.append_assoc] using hsplit
  have hsj_at := boValidSteps_at hvalid hdr_full
  have hs_at := boValidSteps_at hvalid hsplit
  have hsub_j : (s.subMask &&& sj.stepBit) != 0 := by
    rw [bne_iff_ne, hsj_bit, and_ne_zero_iff_testBit]
    exact ⟨r, hsm_r, by rw [testBit_one_shiftLeft, decide_eq_true rfl]⟩
  have hmask_sub := beq_iff_eq.mp ((hs_at.2.2.2.2.2 sj hsj_mem).symm.trans hsub_j)
  rw [hsj_at.2.2.2.1, hs_at.2.2.2.1] at hmask_sub
  unfold boMono at hmono
  simp only [List.all_eq_true, List.mem_range] at hmono
  have hcontra := hmono sj.origIdx hsj_at.2.1 s.origIdx hs_at.2.1
  simp only [hbj, hb, Bool.not_false, Bool.and_true, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hcontra
  exact hcontra hmask_sub

private theorem checkTree_nil_case (quads : List BOQuad) (spec : BOSpec) (steps : List BOStep)
    (hvalid : boValidSteps spec steps = true) (bits ms : ℕ)
    (hbits_lt : bits < 2 ^ spec.origSets.length) (hms_lt : ms < 2 ^ spec.nVars)
    {origBits zeroUnion : ℕ} {val : ℤ}
    (hchk : checkTree spec.origSets quads spec.nVars [] origBits origBits zeroUnion val = true)
    (hob : ∀ r : ℕ, origBits.testBit r =
      (boBit bits r && steps.any fun s => decide (s.origIdx = r)))
    (hzu : (zeroUnion &&& ms) = 0)
    (hval_eq : val = (steps.map fun s => if boBit bits s.origIdx then s.weight else 0).sum)
    (hneg : specValInt spec bits < 0) :
    -6 ≤ specValInt spec bits ∧
      ∃ q ∈ quads, (if specValInt spec bits < -3 then 2 else 1) ≤ q.req ∧
        boTupleHolds spec.origSets bits ms q = true := by
  obtain ⟨hall, hcov, hperm⟩ := boValidSteps_summary hvalid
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
  have hval_spec : val = specValInt spec bits := by
    rw [hval_eq]
    let w : ℕ → ℤ := fun i => if boBit bits i then if i < spec.negSets.length then -1 else 1 else 0
    have hmap : (steps.map fun s => if boBit bits s.origIdx then s.weight else 0) =
        (steps.map (·.origIdx)).map w := by
      rw [List.map_map]
      exact List.map_congr_left fun s hs => by simp only [Function.comp_apply, w, (hall s hs).2]
    rw [hmap, ← (hperm.map w).sum_eq]
    rfl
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
    ∀ done rem : List BOStep, ∀ stepBits origBits zeroUnion : ℕ, ∀ val : ℤ,
      done ++ rem = steps →
      checkTree spec.origSets quads spec.nVars rem stepBits origBits zeroUnion val = true →
      (∀ r : ℕ, stepBits.testBit r = true →
        ∃ sj ∈ done, sj.stepBit = 1 <<< r ∧ boBit bits sj.origIdx = true) →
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
      intro stepBits origBits zeroUnion val hsplit hchk _ hob hzu hval_eq hneg
      rw [List.append_nil] at hsplit
      subst hsplit
      have hchk' :
          checkTree spec.origSets quads spec.nVars [] origBits origBits zeroUnion val = true := by
        simpa [checkTree] using hchk
      exact checkTree_nil_case quads spec done hvalid bits ms hbits_lt hms_lt
        hchk' hob hzu hval_eq hneg
  | cons s rest ih =>
      intro stepBits origBits zeroUnion val hsplit hchk hsb hob hzu hval_eq hneg
      have hs_at := boValidSteps_at hvalid hsplit
      have hsplit' : (done ++ [s]) ++ rest = steps := by simpa [List.append_assoc] using hsplit
      unfold checkTree at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hb : boBit bits s.origIdx = true
      · refine ih (done ++ [s]) (stepBits ||| s.stepBit) (origBits ||| s.origBit) zeroUnion
          (val + s.weight) hsplit' hchk.2 (fun r hr => ?_) (fun r => ?_) hzu ?_ hneg
        · rw [Nat.testBit_or, hs_at.1, testBit_one_shiftLeft] at hr
          rcases Bool.or_eq_true _ _ |>.mp hr with hr1 | hr2
          · obtain ⟨sj, hsj, hj1, hj2⟩ := hsb r hr1
            exact ⟨sj, List.mem_append_left _ hsj, hj1, hj2⟩
          · rw [decide_eq_true_eq] at hr2
            exact ⟨s, List.mem_append_right _ (List.mem_singleton.mpr rfl),
              by rw [hs_at.1, hr2], hb⟩
        · rw [Nat.testBit_or, hs_at.2.2.1, testBit_one_shiftLeft, hob r, List.any_append,
            List.any_cons, List.any_nil, Bool.or_false]
          by_cases hr : r = s.origIdx
          · subst hr; simp [hb]
          · simp only [show ¬ s.origIdx = r from Ne.symm hr, decide_false, Bool.or_false,
              show decide (r = s.origIdx) = false from decide_eq_false hr]
        · rw [hval_eq, List.map_append, List.sum_append]
          simp [hb]
      · have hbf : boBit bits s.origIdx = false := Bool.eq_false_iff.mpr hb
        have hzero : (stepBits &&& s.subMask) = 0 :=
          stepBits_and_subMask_eq_zero hvalid hsplit hmono hsb hbf
        have hok0 : checkTree spec.origSets quads spec.nVars rest stepBits origBits
            (zeroUnion ||| s.setMask) val = true := by
          simpa [hzero] using hchk.1
        have hs_ms : (s.setMask &&& ms) = 0 := by
          unfold boMsConsistent at hms
          simp only [List.all_eq_true, List.mem_range] at hms
          have h := hms s.origIdx hs_at.2.1
          rw [hs_at.2.2.2.1]
          simpa [hbf] using h
        refine ih (done ++ [s]) stepBits origBits (zeroUnion ||| s.setMask) val hsplit' hok0
          (fun r hr =>
            let ⟨sj, hsj, hj1, hj2⟩ := hsb r hr; ⟨sj, List.mem_append_left _ hsj, hj1, hj2⟩)
          (fun r => ?_) (and_or_eq_zero hzu hs_ms) ?_ hneg
        · rw [hob r, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
          by_cases hr : r = s.origIdx
          · subst hr; simp [hbf]
          · simp only [show ¬ s.origIdx = r from Ne.symm hr, decide_false, Bool.or_false]
        · rw [hval_eq, List.map_append, List.sum_append]
          simp [hbf]

private theorem checkTree_sound (spec : BOSpec) (steps : List BOStep) (quads : List BOQuad)
    (hvalid : boValidSteps spec steps = true)
    (htree : checkTree spec.origSets quads spec.nVars steps 0 0 0 0 = true)
    (bits ms : ℕ) (hbits_lt : bits < 2 ^ spec.origSets.length) (hms_lt : ms < 2 ^ spec.nVars)
    (hmono : boMono spec.origSets bits = true) (hms : boMsConsistent spec.origSets bits ms = true)
    (hneg : specValInt spec bits < 0) :
    -6 ≤ specValInt spec bits ∧
      ∃ q ∈ quads, (if specValInt spec bits < -3 then 2 else 1) ≤ q.req ∧
        boTupleHolds spec.origSets bits ms q = true :=
  checkTree_loop quads spec steps hvalid bits ms hbits_lt hms_lt hmono hms [] steps 0 0 0 0 rfl
    htree (fun _ hr => by simp at hr) (fun _ => by simp) (by simp) rfl hneg

end CoverSoundness

/-! ### Section 4: Set Masks, Pair Sums, and Nonnegativity for Any Certified Spec -/

section SpecPullbackNonneg

private def boolMask : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => boolMask (fun i => f i.succ) * 2 + if f 0 then 1 else 0

private theorem boolMask_lt : ∀ {k : ℕ} (f : Fin k → Bool), boolMask f < 2 ^ k
  | 0, _ => by simp [boolMask]
  | _ + 1, f => by
    have := boolMask_lt (fun i => f i.succ)
    unfold boolMask
    rw [pow_succ]
    split_ifs <;> omega

private theorem boolMask_testBit : ∀ {k : ℕ} (f : Fin k → Bool) (r : Fin k),
    (boolMask f).testBit r.val = f r
  | _ + 1, f, ⟨0, _⟩ => by
    unfold boolMask
    cases hf : f 0 <;> simp [hf, Nat.testBit_zero]
  | _ + 1, f, ⟨r + 1, hr⟩ => by
    unfold boolMask
    have ih := boolMask_testBit (fun i => f i.succ) ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    rw [Nat.testBit_succ, Nat.mul_comm _ 2, Nat.mul_add_div (by omega)]
    cases hf : f 0 <;> simpa [hf] using ih

private def evalMaskUnion {m k : ℕ} (vars : Fin k → Finset (Fin m)) (mask : ℕ) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin k)).biUnion fun r => if mask.testBit r.val then vars r else ∅

private theorem mem_evalMaskUnion_iff {m k : ℕ} (vars : Fin k → Finset (Fin m))
    (mask : ℕ) (x : Fin m) :
    x ∈ evalMaskUnion vars mask ↔
      (mask &&& boolMask fun r => decide (x ∈ vars r)) ≠ 0 := by
  rw [and_ne_zero_iff_testBit]
  unfold evalMaskUnion
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr⟩
    split_ifs at hr with hbit
    · exact ⟨r.val, hbit, by rw [boolMask_testBit]; exact decide_eq_true hr⟩
    · simp at hr
  · rintro ⟨r, h1, h2⟩
    have hrk : r < k := by
      by_contra hlt
      have hf := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (boolMask_lt (fun i => decide (x ∈ vars i)))
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hlt)))
      rw [h2] at hf
      cases hf
    have h2' :
        (boolMask fun i : Fin k => decide (x ∈ vars i)).testBit (⟨r, hrk⟩ : Fin k).val = true :=
      h2
    rw [boolMask_testBit, decide_eq_true_eq] at h2'
    exact ⟨⟨r, hrk⟩, by simp only [h1, ↓reduceIte]; exact h2'⟩

private def specExpr {m : ℕ} (spec : BOSpec) (vars : Fin spec.nVars → Finset (Fin m))
    (h : Finset (Fin m) → ℝ) : ℝ :=
  (spec.posSets.map fun mask => h (evalMaskUnion vars mask)).sum -
  (spec.negSets.map fun mask => h (evalMaskUnion vars mask)).sum

private theorem specExpr_boVec3 {n : ℕ} (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    specExpr spec vars (boVecLE 3 Γ) =
      3 * ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) +
        specExpr spec vars (deltaAccessVec Γ) := by
  have hlin_sum : ∀ l : List ℕ,
      (l.map fun mask => boVecLE 3 Γ (evalMaskUnion vars mask)).sum =
      3 * (∑ p ∈ pairsLE n, (l.map fun mask => pairBit p.1 p.2 (evalMaskUnion vars mask)).sum) +
        (l.map fun mask => deltaAccessVec Γ (evalMaskUnion vars mask)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a ls ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hba : boVecLE 3 Γ (evalMaskUnion vars a) =
            3 * (∑ p ∈ pairsLE n, pairBit p.1 p.2 (evalMaskUnion vars a)) +
              deltaAccessVec Γ (evalMaskUnion vars a) := rfl
        rw [hba]
        simp only [Finset.sum_add_distrib]
        ring
  unfold specExpr
  rw [hlin_sum spec.posSets, hlin_sum spec.negSets]
  simp only [Finset.sum_sub_distrib]
  ring

private theorem specExpr_pairBit {n : ℕ} (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (i j : Fin n) :
    let m := fun x : Fin (n + 1) => boolMask fun r => decide (x ∈ vars r)
    specExpr spec vars (pairBit i j) = (specPairInt spec (m i.castSucc) (m j.castSucc) : ℝ) := by
  intro m
  have hmap : ∀ l : List ℕ,
      (l.map fun mask => pairBit i j (evalMaskUnion vars mask)).sum =
      ((l.map fun s => specPairBit (m i.castSucc) (m j.castSucc) s).sum : ℝ) := fun l => by
    induction l with
    | nil => simp
    | cons a ls ih =>
        simp only [List.map_cons, List.sum_cons, ih, Int.cast_add]
        congr 1
        unfold pairBit specPairBit
        have hi := mem_evalMaskUnion_iff vars a i.castSucc
        have hj := mem_evalMaskUnion_iff vars a j.castSucc
        by_cases h1 : (a &&& m i.castSucc) = 0 <;> by_cases h2 : (a &&& m j.castSucc) = 0 <;>
          simp [m, hi, hj, h1, h2]
  unfold specExpr specPairInt
  rw [hmap spec.posSets, hmap spec.negSets, Int.cast_sub]

open Classical in
private noncomputable def boVarsBits {n : ℕ} (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) : ℕ :=
  boolMask fun idx : Fin spec.origSets.length =>
    decide (secretIdx n ∈ evalMaskUnion vars spec.origSets[idx.val] ∨
      Γ.authorized (projPart (evalMaskUnion vars spec.origSets[idx.val])))

open Classical in
private theorem boVarsBits_test {n : ℕ} (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    {idx : ℕ} (hidx : idx < spec.origSets.length) :
    boBit (boVarsBits spec vars Γ) idx =
      decide (secretIdx n ∈ evalMaskUnion vars (spec.origSets.getD idx 0) ∨
        Γ.authorized (projPart (evalMaskUnion vars (spec.origSets.getD idx 0)))) := by
  rw [boBit_eq_testBit]
  unfold boVarsBits
  rw [boolMask_testBit _ ⟨idx, hidx⟩]
  simp [List.getElem?_eq_getElem hidx]

open Classical in
private theorem specExpr_delta_sublist {n : ℕ} (spec : BOSpec)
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

private theorem list_sum_map_neg {α : Type*} (f : α → ℤ) (l : List α) :
    (l.map fun x => -(f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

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
        -(if boBit bits i then (1 : ℤ) else 0)) :=
    List.map_congr_left fun i hi => by rw [List.mem_range] at hi; split_ifs <;> simp
  have hr : (((List.range spec.posSets.length).map (spec.negSets.length + ·)).map fun i =>
      if boBit bits i then if i < spec.negSets.length then (-1 : ℤ) else 1 else 0) =
      ((List.range spec.posSets.length).map fun t =>
        if boBit bits (spec.negSets.length + t) then (1 : ℤ) else 0) := by
    rw [List.map_map]
    refine List.map_congr_left fun t _ => by
      simp [show ¬ (spec.negSets.length + t < spec.negSets.length) by omega]
  rw [hl, hr, list_sum_map_neg]
  push_cast
  ring

open Classical in
private theorem specExpr_deltaAccessVec {n : ℕ} (spec : BOSpec)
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
private theorem boMono_of_vars {n : ℕ} (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    let m := fun x : Fin (n + 1) => boolMask fun r => decide (x ∈ vars r)
    boMono spec.origSets (boVarsBits spec vars Γ) = true ∧
      boMsConsistent spec.origSets (boVarsBits spec vars Γ) (m (secretIdx n)) = true := by
  intro m
  have hS : ∀ idx, ∀ x : Fin (n + 1), x ∈ evalMaskUnion vars (spec.origSets.getD idx 0) ↔
      (spec.origSets.getD idx 0 &&& m x) ≠ 0 := fun idx x =>
    mem_evalMaskUnion_iff vars (spec.origSets.getD idx 0) x
  refine ⟨?_, ?_⟩
  · unfold boMono
    rw [List.all_eq_true]; intro i hi; rw [List.all_eq_true]; intro j hj
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    rw [boVarsBits_test spec vars Γ hi', boVarsBits_test spec vars Γ hj']
    cases hsubm : (spec.origSets.getD i 0 &&& spec.origSets.getD j 0) == spec.origSets.getD i 0
    · simp only [Bool.false_and, Bool.not_false]
    · cases hbi : decide (secretIdx n ∈ evalMaskUnion vars (spec.origSets.getD i 0) ∨
          Γ.authorized (projPart (evalMaskUnion vars (spec.origSets.getD i 0))))
      · simp only [Bool.and_false, Bool.false_and, Bool.not_false]
      · have hsubS : evalMaskUnion vars (spec.origSets.getD i 0) ⊆
            evalMaskUnion vars (spec.origSets.getD j 0) := fun x hx => by
          rw [hS i x] at hx; rw [hS j x]
          intro hz; apply hx; rw [← beq_iff_eq.mp hsubm]
          apply Nat.eq_of_testBit_eq; intro r
          have hzr := congrArg (fun n => n.testBit r) hz
          simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hzr ⊢
          tauto
        have hbj : decide (secretIdx n ∈ evalMaskUnion vars (spec.origSets.getD j 0) ∨
            Γ.authorized (projPart (evalMaskUnion vars (spec.origSets.getD j 0)))) = true :=
          decide_eq_true ((decide_eq_true_eq.mp hbi).elim (fun hs => Or.inl (hsubS hs))
            (fun ha => Or.inr (Γ.mono (projPart_mono hsubS) ha)))
        simp only [hbj, Bool.not_true, Bool.and_false, Bool.not_false]
  · unfold boMsConsistent
    rw [List.all_eq_true]; intro i hi
    have hi' := List.mem_range.mp hi
    rw [boVarsBits_test spec vars Γ hi']
    cases hnz : (spec.origSets.getD i 0 &&& m (secretIdx n)) != 0
    · simp only [Bool.false_and, Bool.not_false]
    · have hs : secretIdx n ∈ evalMaskUnion vars (spec.origSets.getD i 0) :=
        (hS i (secretIdx n)).mpr (bne_iff_ne.mp hnz)
      have hbi : decide (secretIdx n ∈ evalMaskUnion vars (spec.origSets.getD i 0) ∨
          Γ.authorized (projPart (evalMaskUnion vars (spec.origSets.getD i 0)))) = true :=
        decide_eq_true (Or.inl hs)
      simp only [hbi, Bool.not_true, Bool.and_false, Bool.not_false]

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

private theorem uniqPairs4_mem_iff (a b c d : ℕ) (p : ℕ × ℕ) :
    p ∈ uniqPairs4 a b c d ↔
      p ∈ [ normPairNat a a, normPairNat a b, normPairNat a c, normPairNat a d
          , normPairNat b b, normPairNat b c, normPairNat b d
          , normPairNat c c, normPairNat c d, normPairNat d d ] := by
  have hfold : ∀ (raw init : List (ℕ × ℕ)) (q : ℕ × ℕ),
      q ∈ raw.foldl (fun acc x => if x ∈ acc then acc else x :: acc) init ↔ q ∈ init ∨ q ∈ raw := by
    intro raw
    induction raw with
    | nil => intro init q; simp
    | cons y ys ih =>
        intro init q
        rw [List.foldl_cons, ih]
        by_cases hy : y ∈ init <;> simp only [hy, ↓reduceIte, List.mem_cons]
        · exact ⟨fun h => h.elim Or.inl fun h2 => Or.inr (Or.inr h2),
            fun h => h.elim Or.inl fun h2 => h2.elim (fun e => Or.inl (e ▸ hy)) Or.inr⟩
        · tauto
  have hraw := hfold [ normPairNat a a, normPairNat a b, normPairNat a c, normPairNat a d
                     , normPairNat b b, normPairNat b c, normPairNat b d
                     , normPairNat c c, normPairNat c d, normPairNat d d ] [] p
  simpa [uniqPairs4] using hraw

private theorem uniqPairs4_nodup (a b c d : ℕ) : (uniqPairs4 a b c d).Nodup := by
  have hfold : ∀ (raw init : List (ℕ × ℕ)), init.Nodup →
      (raw.foldl (fun acc x => if x ∈ acc then acc else x :: acc) init).Nodup := by
    intro raw
    induction raw with
    | nil => intro init hi; exact hi
    | cons y ys ih =>
        intro init hi
        rw [List.foldl_cons]
        split_ifs with hy
        · exact ih init hi
        · exact ih (y :: init) (List.nodup_cons.mpr ⟨hy, hi⟩)
  exact hfold _ [] List.nodup_nil

private theorem sum_image_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    (P : Finset α) (f : α → β) (g : β → ℤ) (hg : ∀ x ∈ P, 0 ≤ g (f x)) :
    ∑ y ∈ P.image f, g y ≤ ∑ x ∈ P, g (f x) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ hx => Finset.mem_image_of_mem f hx)]
  refine Finset.sum_le_sum fun y hy => ?_
  rcases Finset.mem_image.mp hy with ⟨x₀, hx₀, rfl⟩
  exact Finset.single_le_sum (fun x hx => hg x (Finset.mem_filter.mp hx).1)
    (Finset.mem_filter.mpr ⟨hx₀, rfl⟩)

private theorem toFinset_uniqPairs4_subset {n : ℕ} (m : Fin (n + 1) → ℕ) (i1 i2 i3 i4 : Fin n) :
    let normFin : Fin n → Fin n → Fin n × Fin n := fun a b => if a ≤ b then (a, b) else (b, a)
    let ls : List (Fin n) := [i1, i2, i3, i4]
    let P : Finset (Fin n × Fin n) := (ls.flatMap fun a => ls.map fun b => normFin a b).toFinset
    let fMap : Fin n × Fin n → ℕ × ℕ := fun p => normPairNat (m p.1.castSucc) (m p.2.castSucc)
    (uniqPairs4 (m i1.castSucc) (m i2.castSucc) (m i3.castSucc) (m i4.castSucc)).toFinset ⊆
      P.image fMap := by
  intro normFin ls P fMap q hq
  rw [List.mem_toFinset, uniqPairs4_mem_iff] at hq
  have hin : ∀ a b : Fin n, a ∈ ls → b ∈ ls →
      normPairNat (m a.castSucc) (m b.castSucc) ∈ P.image fMap := fun a b ha hb => by
    refine Finset.mem_image.mpr ⟨normFin a b, ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
    · by_cases hab : a ≤ b
      · simp [fMap, normFin, hab]
      · simp [fMap, normFin, hab, normPairNat_comm]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hin i1 i1 (by simp [ls]) (by simp [ls])
  · exact hin i1 i2 (by simp [ls]) (by simp [ls])
  · exact hin i1 i3 (by simp [ls]) (by simp [ls])
  · exact hin i1 i4 (by simp [ls]) (by simp [ls])
  · exact hin i2 i2 (by simp [ls]) (by simp [ls])
  · exact hin i2 i3 (by simp [ls]) (by simp [ls])
  · exact hin i2 i4 (by simp [ls]) (by simp [ls])
  · exact hin i3 i3 (by simp [ls]) (by simp [ls])
  · exact hin i3 i4 (by simp [ls]) (by simp [ls])
  · exact hin i4 i4 (by simp [ls]) (by simp [ls])

private theorem foldl_add_list_eq_sum {α : Type*} (f : α → ℤ) (l : List α) :
    l.foldl (fun acc x => acc + f x) 0 = (l.map f).sum := by
  have hgen : ∀ (z : ℤ), l.foldl (fun acc x => acc + f x) z = z + (l.map f).sum := by
    induction l with
    | nil => intro z; simp
    | cons x xs ih =>
        intro z
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        ring
  simpa using hgen 0

private theorem sum_uniqPairs4_le_pairsLE {n : ℕ} (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1)))
    (hnonneg : boPairsNonneg spec = true) (i1 i2 i3 i4 : Fin n) :
    let m := fun x : Fin (n + 1) => boolMask fun r => decide (x ∈ vars r)
    (((uniqPairs4 (m i1.castSucc) (m i2.castSucc) (m i3.castSucc) (m i4.castSucc)).foldl
      (fun acc p => acc + specPairInt spec p.1 p.2) 0 : ℤ) : ℝ) ≤
      ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
  intro m
  let normFin : Fin n → Fin n → Fin n × Fin n := fun a b => if a ≤ b then (a, b) else (b, a)
  let ls : List (Fin n) := [i1, i2, i3, i4]
  let P : Finset (Fin n × Fin n) := (ls.flatMap fun a => ls.map fun b => normFin a b).toFinset
  let fMap : Fin n × Fin n → ℕ × ℕ := fun p => normPairNat (m p.1.castSucc) (m p.2.castSucc)
  have hP_sub : P ⊆ pairsLE n := fun p hp => by
    simp only [P, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨a, _, b, _, rfl⟩
    unfold pairsLE normFin
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by by_cases h : a ≤ b <;> simp [h, le_of_not_ge]⟩
  have hpair_nn : ∀ a b : Fin n, 0 ≤ specPairInt spec (m a.castSucc) (m b.castSucc) := fun a b => by
    unfold boPairsNonneg at hnonneg
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, Nat.shiftLeft_eq,
      one_mul] at hnonneg
    exact hnonneg _ (boolMask_lt _) _ (boolMask_lt _)
  have hg_nn : ∀ x : Fin n × Fin n, 0 ≤ specPairInt spec (fMap x).1 (fMap x).2 := fun x => by
    unfold fMap normPairNat
    split_ifs <;> exact hpair_nn _ _
  have hu_sub := toFinset_uniqPairs4_subset m i1 i2 i3 i4
  have h1 : (uniqPairs4 (m i1.castSucc) (m i2.castSucc) (m i3.castSucc) (m i4.castSucc)).foldl
      (fun acc p => acc + specPairInt spec p.1 p.2) 0 =
      ∑ q ∈ (uniqPairs4 (m i1.castSucc) (m i2.castSucc) (m i3.castSucc)
        (m i4.castSucc)).toFinset, specPairInt spec q.1 q.2 := by
    rw [foldl_add_list_eq_sum]
    exact (List.sum_toFinset _ (uniqPairs4_nodup _ _ _ _)).symm
  have h2 : ∑ q ∈ (uniqPairs4 (m i1.castSucc) (m i2.castSucc) (m i3.castSucc)
        (m i4.castSucc)).toFinset, specPairInt spec q.1 q.2 ≤
      ∑ q ∈ P.image fMap, specPairInt spec q.1 q.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun q hq _ => by
      rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩; exact hg_nn x
  have h3 :=
    sum_image_le_sum_of_nonneg P fMap (fun q => specPairInt spec q.1 q.2) fun x _ => hg_nn x
  have hle_int : (uniqPairs4 (m i1.castSucc) (m i2.castSucc) (m i3.castSucc)
      (m i4.castSucc)).foldl (fun acc p => acc + specPairInt spec p.1 p.2) 0 ≤
      ∑ x ∈ P, specPairInt spec (fMap x).1 (fMap x).2 := by omega
  have hle_real : (((uniqPairs4 (m i1.castSucc) (m i2.castSucc) (m i3.castSucc)
      (m i4.castSucc)).foldl (fun acc p => acc + specPairInt spec p.1 p.2) 0 : ℤ) : ℝ) ≤
      ∑ x ∈ P, (specPairInt spec (fMap x).1 (fMap x).2 : ℝ) := by
    rw [← Int.cast_sum]
    exact Int.cast_le.mpr hle_int
  refine hle_real.trans ?_
  have hP_eq : ∑ x ∈ P, (specPairInt spec (fMap x).1 (fMap x).2 : ℝ) =
      ∑ x ∈ P, specExpr spec vars (pairBit x.1 x.2) := Finset.sum_congr rfl fun x _ => by
    rw [specExpr_pairBit spec vars x.1 x.2]
    unfold fMap normPairNat
    split_ifs <;> [rfl; exact congrArg Int.cast (specPairInt_comm spec _ _)]
  rw [hP_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun x _ _ => by
    rw [specExpr_pairBit]; exact_mod_cast hpair_nn x.1 x.2

open Classical in
private theorem boPair_witness {n : ℕ} (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    {p : ℕ × ℕ} (hp1 : p.1 < spec.origSets.length) (hp2 : p.2 < spec.origSets.length)
    (h1 : boBit (boVarsBits spec vars Γ) p.1 = true)
    (h2 : (spec.origSets.getD p.1 0 &&& boolMask fun r => decide (secretIdx n ∈ vars r)) = 0)
    (h3 : boBit (boVarsBits spec vars Γ) p.2 = false) :
    ∃ i : Fin n,
      (spec.origSets.getD p.1 0 &&& boolMask fun r => decide (i.castSucc ∈ vars r)) ≠ 0 ∧
      (spec.origSets.getD p.2 0 &&& boolMask fun r => decide (i.castSucc ∈ vars r)) = 0 := by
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

private theorem pairSumLE_ge_one_of_pos_int {n : ℕ} (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (hnonneg : boPairsNonneg spec = true)
    (a b : Fin n)
    (hpos : 0 < specPairInt spec (boolMask fun r => decide (a.castSucc ∈ vars r))
      (boolMask fun r => decide (b.castSucc ∈ vars r))) :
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
    dsimp only
    exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
  refine hp_ge1.trans (Finset.single_le_sum (f := fun q => specExpr spec vars (pairBit q.1 q.2))
    (fun q _ => ?_) hp_mem)
  rw [specExpr_pairBit]
  unfold boPairsNonneg at hnonneg
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, Nat.shiftLeft_eq,
    one_mul] at hnonneg
  exact_mod_cast hnonneg _ (boolMask_lt _) _ (boolMask_lt _)

open Classical in
private theorem boQuad_witness_pairSumLE {n : ℕ} (spec : BOSpec) (quads : List BOQuad)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    (hquads : boQuadsValid spec.origSets.length quads = true)
    (hnonneg : boPairsNonneg spec = true) (hpos : boQuadsPos spec quads = true)
    {q : BOQuad} (hq_mem : q ∈ quads)
    (hq_holds : boTupleHolds spec.origSets (boVarsBits spec vars Γ)
      (boolMask fun r => decide (secretIdx n ∈ vars r)) q = true) :
    (q.req : ℝ) ≤ ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
  let m := fun x : Fin (n + 1) => boolMask fun r => decide (x ∈ vars r)
  have hqv := List.all_eq_true.mp hquads q hq_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hqv
  unfold boTupleHolds at hq_holds
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hq_holds
  rcases hq_holds with
    ⟨⟨⟨⟨⟨ha1, hm1⟩, hb1⟩, ⟨⟨ha2, hm2⟩, hb2⟩⟩, ⟨⟨ha3, hm3⟩, hb3⟩⟩, ⟨⟨ha4, hm4⟩, hb4⟩⟩
  obtain ⟨i1, hi1a, hi1b⟩ :=
    boPair_witness spec vars Γ hqv.1.1.1.1.1.1.1.1 hqv.1.1.1.1.1.1.1.2 ha1 hm1 hb1
  obtain ⟨i2, hi2a, hi2b⟩ :=
    boPair_witness spec vars Γ hqv.1.1.1.1.1.1.2 hqv.1.1.1.1.1.2 ha2 hm2 hb2
  obtain ⟨i3, hi3a, hi3b⟩ := boPair_witness spec vars Γ hqv.1.1.1.1.2 hqv.1.1.1.2 ha3 hm3 hb3
  obtain ⟨i4, hi4a, hi4b⟩ := boPair_witness spec vars Γ hqv.1.1.2 hqv.1.2 ha4 hm4 hb4
  have hmem_cand : ∀ (p : ℕ × ℕ) (i : Fin n),
      (spec.origSets.getD p.1 0 &&& m i.castSucc) ≠ 0 →
      (spec.origSets.getD p.2 0 &&& m i.castSucc) = 0 →
      m i.castSucc ∈ (List.range (1 <<< spec.nVars)).filter fun x =>
        (spec.origSets.getD p.1 0 &&& x) != 0 && (spec.origSets.getD p.2 0 &&& x) == 0 := by
    intro p i h1 h2
    simp only [List.mem_filter, List.mem_range, Nat.shiftLeft_eq, one_mul, Bool.and_eq_true]
    exact ⟨boolMask_lt _, bne_iff_ne.mpr h1, beq_iff_eq.mpr h2⟩
  have hqp := List.all_eq_true.mp hpos q hq_mem
  dsimp only at hqp
  rcases hqv.2 with hreq1 | hreq2
  · rw [hreq1]; norm_num
    simp only [hreq1, BEq.refl, ↓reduceIte] at hqp
    have h12 := List.all_eq_true.mp (List.all_eq_true.mp hqp _ (hmem_cand q.p1 i1 hi1a hi1b)) _
      (hmem_cand q.p2 i2 hi2a hi2b)
    by_cases hp12 : 0 < specPairInt spec (m i1.castSucc) (m i2.castSucc)
    · exact pairSumLE_ge_one_of_pos_int spec vars hnonneg i1 i2 hp12
    · simp only [hp12, ↓reduceIte] at h12
      have h123 := List.all_eq_true.mp h12 _ (hmem_cand q.p3 i3 hi3a hi3b)
      by_cases hp13 : 0 < specPairInt spec (m i1.castSucc) (m i3.castSucc)
      · exact pairSumLE_ge_one_of_pos_int spec vars hnonneg i1 i3 hp13
      · by_cases hp23 : 0 < specPairInt spec (m i2.castSucc) (m i3.castSucc)
        · exact pairSumLE_ge_one_of_pos_int spec vars hnonneg i2 i3 hp23
        · simp only [decide_eq_false hp13, decide_eq_false hp23, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte] at h123
          have h1234 := List.all_eq_true.mp h123 _ (hmem_cand q.p4 i4 hi4a hi4b)
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h1234
          rcases h1234 with (hp14 | hp24) | hp34
          · exact pairSumLE_ge_one_of_pos_int spec vars hnonneg i1 i4 hp14
          · exact pairSumLE_ge_one_of_pos_int spec vars hnonneg i2 i4 hp24
          · exact pairSumLE_ge_one_of_pos_int spec vars hnonneg i3 i4 hp34
  · rw [hreq2]; norm_num
    rw [hreq2] at hqp
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hqp
    have h1234 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hqp _ (hmem_cand q.p1 i1 hi1a hi1b)) _ (hmem_cand q.p2 i2 hi2a hi2b)) _
      (hmem_cand q.p3 i3 hi3a hi3b)) _ (hmem_cand q.p4 i4 hi4a hi4b)
    rw [decide_eq_true_eq] at h1234
    have hle : (2 : ℝ) ≤ (((uniqPairs4 (m i1.castSucc) (m i2.castSucc) (m i3.castSucc)
        (m i4.castSucc)).foldl (fun acc p => acc + specPairInt spec p.1 p.2) 0 : ℤ) : ℝ) := by
      exact_mod_cast h1234
    exact hle.trans (sum_uniqPairs4_le_pairsLE spec vars hnonneg i1 i2 i3 i4)

open Classical in
private theorem boVec3_specExpr_nonneg {n : ℕ} (spec : BOSpec) (steps : List BOStep)
    (quads : List BOQuad) (hcert : boSpecCertified spec steps quads = true)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    0 ≤ specExpr spec vars (boVecLE 3 Γ) := by
  unfold boSpecCertified at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨hvalid, hqv⟩, hnn⟩, hqp⟩, htree⟩
  rw [specExpr_boVec3]
  have hW_nn : 0 ≤ ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
    refine Finset.sum_nonneg fun p _ => ?_
    rw [specExpr_pairBit]
    unfold boPairsNonneg at hnn
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, Nat.shiftLeft_eq,
      one_mul] at hnn
    exact_mod_cast hnn _ (boolMask_lt _) _ (boolMask_lt _)
  rw [specExpr_deltaAccessVec]
  by_cases hneg : specValInt spec (boVarsBits spec vars Γ) < 0
  · obtain ⟨hmono, hms⟩ := boMono_of_vars spec vars Γ
    obtain ⟨hge6, q, hq_mem, hreq, hq_holds⟩ := checkTree_sound spec steps quads hvalid htree _ _
      (boolMask_lt _) (boolMask_lt _) hmono hms hneg
    have hW_req := boQuad_witness_pairSumLE spec quads vars Γ hqv hnn hqp hq_mem hq_holds
    have hge6' : -6 ≤ specValInt spec (boVarsBits spec vars Γ) := hge6
    have hreq' : (if specValInt spec (boVarsBits spec vars Γ) < -3 then 2 else 1) ≤ q.req := hreq
    by_cases h3 : specValInt spec (boVarsBits spec vars Γ) < -3
    · simp only [h3, ↓reduceIte] at hreq'
      cast_linarith [hreq', hW_req, hge6']
    · simp only [h3, ↓reduceIte] at hreq'
      cast_linarith [hreq', hW_req, h3]
  · cast_linarith [show (0 : ℤ) ≤ specValInt spec (boVarsBits spec vars Γ) by omega]

end SpecPullbackNonneg

/-!
### Section 5: Public Bridges (`Ingleton`, `AlmostEntropicCone 4`, `Kinser I_5`, and Master Ceiling)
-/

section PublicBridges

private def tuple4 {α : Type*} (A B C D : α) : Fin 4 → α
  | 0 => A | 1 => B | 2 => C | _ => D

private theorem evalMaskUnion_eq_biUnion {m k : ℕ} (vars : Fin k → Finset (Fin m)) (mask : ℕ) :
    evalMaskUnion vars mask =
      ((Finset.univ : Finset (Fin k)).filter fun r => mask.testBit r.val).biUnion vars := by
  ext x
  simp only [evalMaskUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨r, hb, hr⟩ => ⟨r, by simp [hb, hr]⟩⟩
  split_ifs at hr with hb
  · exact ⟨r, hb, hr⟩
  · simp at hr

private theorem specExpr_boBox_eq_ingleton {m : ℕ} (h : Finset (Fin m) → ℝ)
    (A B C D : Finset (Fin m)) :
    specExpr boBoxSpec (tuple4 A B C D) h = ingletonExpr h C D A B := by
  have hm4  : (Finset.univ.filter fun r : Fin 4 => (4  : ℕ).testBit r.val) = {2} := by decide
  have hm8  : (Finset.univ.filter fun r : Fin 4 => (8  : ℕ).testBit r.val) = {3} := by decide
  have hm3  : (Finset.univ.filter fun r : Fin 4 => (3  : ℕ).testBit r.val) = {0, 1} := by decide
  have hm13 : (Finset.univ.filter fun r : Fin 4 => (13 : ℕ).testBit r.val) = {0, 2, 3} := by decide
  have hm14 : (Finset.univ.filter fun r : Fin 4 => (14 : ℕ).testBit r.val) = {1, 2, 3} := by decide
  have hm5  : (Finset.univ.filter fun r : Fin 4 => (5  : ℕ).testBit r.val) = {0, 2} := by decide
  have hm9  : (Finset.univ.filter fun r : Fin 4 => (9  : ℕ).testBit r.val) = {0, 3} := by decide
  have hm6  : (Finset.univ.filter fun r : Fin 4 => (6  : ℕ).testBit r.val) = {1, 2} := by decide
  have hm10 : (Finset.univ.filter fun r : Fin 4 => (10 : ℕ).testBit r.val) = {1, 3} := by decide
  have hm12 : (Finset.univ.filter fun r : Fin 4 => (12 : ℕ).testBit r.val) = {2, 3} := by decide
  simp only [specExpr, boBoxSpec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, evalMaskUnion_eq_biUnion]
  rw [hm4, hm8, hm3, hm13, hm14, hm5, hm9, hm6, hm10, hm12]
  unfold ingletonExpr vecCondMutualInfo vecMutualInfo
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion, tuple4, Finset.union_comm]
  ring

private theorem specExpr_boI5_eq_kinserExpr {m : ℕ} (f : Fin 5 → Finset (Fin m))
    (h : Finset (Fin m) → ℝ) :
    specExpr boI5Spec f h = kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f)) := by
  have h3  : (Finset.univ.filter fun r : Fin 5 => (3  : ℕ).testBit r.val) = {0, 1} := by decide
  have h21 : (Finset.univ.filter fun r : Fin 5 => (21 : ℕ).testBit r.val) = {0, 2, 4} := by decide
  have h4  : (Finset.univ.filter fun r : Fin 5 => (4  : ℕ).testBit r.val) = {2} := by decide
  have h8  : (Finset.univ.filter fun r : Fin 5 => (8  : ℕ).testBit r.val) = {3} := by decide
  have h14 : (Finset.univ.filter fun r : Fin 5 => (14 : ℕ).testBit r.val) = {1, 2, 3} := by decide
  have h16 : (Finset.univ.filter fun r : Fin 5 => (16 : ℕ).testBit r.val) = {4} := by decide
  have h26 : (Finset.univ.filter fun r : Fin 5 => (26 : ℕ).testBit r.val) = {1, 3, 4} := by decide
  have h5  : (Finset.univ.filter fun r : Fin 5 => (5  : ℕ).testBit r.val) = {0, 2} := by decide
  have h17 : (Finset.univ.filter fun r : Fin 5 => (17 : ℕ).testBit r.val) = {0, 4} := by decide
  have h6  : (Finset.univ.filter fun r : Fin 5 => (6  : ℕ).testBit r.val) = {1, 2} := by decide
  have h10 : (Finset.univ.filter fun r : Fin 5 => (10 : ℕ).testBit r.val) = {1, 3} := by decide
  have h12 : (Finset.univ.filter fun r : Fin 5 => (12 : ℕ).testBit r.val) = {2, 3} := by decide
  have h18 : (Finset.univ.filter fun r : Fin 5 => (18 : ℕ).testBit r.val) = {1, 4} := by decide
  have h24 : (Finset.univ.filter fun r : Fin 5 => (24 : ℕ).testBit r.val) = {3, 4} := by decide
  simp only [specExpr, boI5Spec, kinserExpr, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, evalMaskUnion_eq_biUnion, Nat.reduceSub, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, Fin.reduceFinMk]
  rw [h3, h21, h4, h8, h14, h16, h26, h5, h17, h6, h10, h12, h18, h24]
  ring

private theorem isPolymatroid_pullback {n m : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) (f : Fin m → Finset (Fin n)) :
    IsPolymatroid (fun S : Finset (Fin m) => h (S.biUnion f)) where
  empty_eq := by simpa using hh.empty_eq
  mono hST := hh.mono (Finset.biUnion_subset_biUnion_of_subset_left f hST)
  submod S T := by
    have h1 : (S ∪ T).biUnion f = S.biUnion f ∪ T.biUnion f := Finset.union_biUnion
    have h2 : (S ∩ T).biUnion f ⊆ S.biUnion f ∩ T.biUnion f := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hix⟩
      rw [Finset.mem_inter] at hi
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi.1, hix⟩,
        Finset.mem_biUnion.mpr ⟨i, hi.2, hix⟩⟩
    rw [h1]
    linarith [hh.mono h2, hh.submod (S.biUnion f) (T.biUnion f)]

/-- For every `n`, every monotone `Γ : AccessStructure (Fin n)`, and every four subsets
`A B C D ⊆ Fin (n + 1)`, `boVecLE 3 Γ` satisfies Ingleton's inequality `0 ≤ ingletonExpr`. -/
theorem boVec3_ingleton_nonneg {n : ℕ} (Γ : AccessStructure (Fin n))
    (A B C D : Finset (Fin (n + 1))) :
    0 ≤ ingletonExpr (boVecLE 3 Γ) C D A B := by
  rw [← specExpr_boBox_eq_ingleton (boVecLE 3 Γ) A B C D]
  exact boVec3_specExpr_nonneg boBoxSpec boBoxSteps boBoxQuads boBox_certified (tuple4 A B C D) Γ

/-- Every `4`-subset `biUnion` pullback of `boVecLE 3 Γ` lies in `SubspaceRankCone 4` whenever
`¬ Γ.authorized ∅` (via `subspaceRankCone_four_eq_ingletonCone`). -/
theorem boVec3_pullback4_mem_subspaceRankCone {n : ℕ} {Γ : AccessStructure (Fin n)}
    (hempty : ¬ Γ.authorized ∅) (f : Fin 4 → Finset (Fin (n + 1))) :
    (fun S : Finset (Fin 4) => boVecLE 3 Γ (S.biUnion f)) ∈ SubspaceRankCone 4 := by
  rw [subspaceRankCone_four_eq_ingletonCone]
  refine ⟨isPolymatroid_pullback
      (boVecLE_isSecretSharingPolymatroid (by norm_num) hempty).isPolymatroid f,
    fun A B C D => ?_⟩
  have heq : ingletonExpr (fun S => boVecLE 3 Γ (S.biUnion f)) C D A B =
      ingletonExpr (boVecLE 3 Γ) (C.biUnion f) (D.biUnion f) (A.biUnion f) (B.biUnion f) := by
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_biUnion]
  rw [heq]
  exact boVec3_ingleton_nonneg Γ (A.biUnion f) (B.biUnion f) (C.biUnion f) (D.biUnion f)

/-- Every `4`-subset `biUnion` pullback of `boVecLE 3 Γ` lies in `AlmostEntropicCone 4` whenever
`¬ Γ.authorized ∅`. -/
theorem boVec3_pullback4_mem_almostEntropic {n : ℕ} {Γ : AccessStructure (Fin n)}
    (hempty : ¬ Γ.authorized ∅) (f : Fin 4 → Finset (Fin (n + 1))) :
    (fun S : Finset (Fin 4) => boVecLE 3 Γ (S.biUnion f)) ∈ AlmostEntropicCone 4 :=
  subspaceRankCone_subset_almostEntropic (boVec3_pullback4_mem_subspaceRankCone hempty f)

/-- Every `5`-subset `biUnion` pullback of `boVecLE 3 Γ` satisfies Kinser's $5$-subspace rank
inequality `0 ≤ kinserExpr (by decide : 4 ≤ 5)` ([Kinser2011], Theorem 1, eq. (2), p. 2). -/
theorem boVec3_kinserExpr_five_nonneg {n : ℕ} (Γ : AccessStructure (Fin n))
    (f : Fin 5 → Finset (Fin (n + 1))) :
    0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => boVecLE 3 Γ (S.biUnion f)) := by
  rw [← specExpr_boI5_eq_kinserExpr f (boVecLE 3 Γ)]
  exact boVec3_specExpr_nonneg boI5Spec boI5Steps boI5Quads boI5_certified f Γ

private theorem boVec3_nonShannon4_nonneg {n : ℕ} {Γ : AccessStructure (Fin n)}
    (hempty : ¬ Γ.authorized ∅) (A B C D : Finset (Fin (n + 1))) :
    0 ≤ ingletonExpr (boVecLE 3 Γ) C D A B ∧
    0 ≤ zhangYeungExpr (boVecLE 3 Γ) A B C D ∧
    ∀ s : ℕ, 0 ≤ matusFirstExpr s (boVecLE 3 Γ) A B C D ∧
      0 ≤ matusSecondExpr s (boVecLE 3 Γ) A B C D := by
  let h := boVecLE 3 Γ
  let f := tuple4 A B C D
  have hf := boVec3_pullback4_mem_almostEntropic hempty f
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

/-- **Beimel–Orlov (`'11`) Universal Linear Ceiling (`[BeimelOrlov2011]`):**
For every `n ≥ 1` and every nontrivial monotone access structure `Γ : AccessStructure (Fin n)`,
`h := boVecLE 3 Γ` realizes `Γ` with linear share ratio `shareRatio hn h ≤ 4 * n`
(`1 / (4 * n) ≤ infoRate hn h`), such that:
1. every `4`-subset `biUnion` pullback lies in `SubspaceRankCone 4 ⊆ AlmostEntropicCone 4`, hence
   obeys every linear inequality valid on `AlmostEntropicCone 4` as well as Ingleton
   ([Ingleton1971]), Zhang–Yeung ([ZhangYeung1998]), and Matúš's infinite families ([Matus2007]);
2. every `5`-subset `biUnion` pullback obeys Kinser's $5$-subspace rank inequality `kinserExpr`
   ([Kinser2011]). -/
theorem beimel_orlov_linear_ceiling {n : ℕ} (hn : 0 < n) {Γ : AccessStructure (Fin n)}
    (hnt : Γ.IsNontrivial) :
    ∃ h : Finset (Fin (n + 1)) → ℝ,
      IsSecretSharingPolymatroid Γ h ∧
      shareRatio hn h ≤ 4 * (n : ℝ) ∧
      (1 : ℝ) / (4 * (n : ℝ)) ≤ infoRate hn h ∧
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
  have hss := boVecLE_isSecretSharingPolymatroid (by norm_num : (1 : ℝ) ≤ 3) hnt.1
  have hsr := boVecLE_shareRatio_le hn (by norm_num : (1 : ℝ) ≤ 3) Γ
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at hsr
  exact ⟨boVecLE 3 Γ, hss, hsr.1, hsr.2,
    fun f => ⟨boVec3_pullback4_mem_subspaceRankCone hnt.1 f,
      boVec3_pullback4_mem_almostEntropic hnt.1 f⟩,
    fun _ hc f => hc _ (boVec3_pullback4_mem_almostEntropic hnt.1 f),
    fun A B C D => boVec3_nonShannon4_nonneg hnt.1 A B C D,
    fun f => boVec3_kinserExpr_five_nonneg Γ f⟩

end PublicBridges

end Cslib.Crypto.Protocols.SecretSharing
