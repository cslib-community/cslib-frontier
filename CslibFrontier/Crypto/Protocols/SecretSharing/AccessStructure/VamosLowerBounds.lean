/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.InformationBounds
import CslibFrontier.Tactic.FinsetCard

/-!
# Vámos Matroid Secret-Sharing Lower Bounds and Seymour Non-Ideality

This module formalizes non-Shannon information-theoretic share-size lower bounds and
non-ideality for the secret-sharing access structures (matroid ports) induced by the
8-element Vámos matroid $V_8$, connecting
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/InformationBounds.lean` directly
to the non-Shannon information inequalities in `CslibFrontier/Probability/NonShannon.lean`
(`zhangYeung_ineq_almostEntropic` and `matusFirst_ineq_almostEntropic`) and the cone-closure
lemmas in `CslibFrontier/Probability/AlmostEntropicCone.lean`.

## Mathematical setting

The Vámos matroid $V_8$ on `Fin 8` has four disjoint pairs
$A = \{0, 1\}$, $B = \{2, 3\}$, $C = \{4, 5\}$, $D = \{6, 7\}$ and five circuit non-bases of
size $4$: $AB, AC, BC, BD, CD$ ([MetcalfBurton2011], `arXiv:0809.3010v1`, Section 5, p. 5).
Every element of $V_8$ induces a matroid port access structure on the remaining $7$
participants (`vamosPortAccess σ`, transporting the dealer `σ 7` to `secretIdx 7`). Up to
isomorphism there are two ports:

* **`vamosV1Access`** (end-pair dealer `7 ∈ D`, isomorphic to $V_1$ of [MetcalfBurton2011]
  and identical to $V_8$ of [BeimelLivnePadro2008]),
* **`vamosV6Access`** (middle-pair dealer `2 ∈ B`, isomorphic to $V_6$ of
  [MetcalfBurton2011] and [BeimelLivnePadro2008]).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.vamosRank` and `vamosRankVec`: closed-form rank
  function of the Vámos matroid $V_8$ on `Fin 8`.
* `Cslib.Crypto.Protocols.SecretSharing.vamosPortAccess`: matroid port access structure of
  $V_8$ parameterized by a coordinate permutation `σ : Equiv.Perm (Fin 8)`.
* `Cslib.Crypto.Protocols.SecretSharing.vamosV1Access` and `vamosV6Access`: the two
  non-isomorphic Vámos matroid ports $V_1$ and $V_6$ on `Fin 7`.

## Main results

1. **Polymatroidal (`κ`-) ideality of every Vámos port:**
   * `vamosRankVec_isPolymatroid` and `vamosPortAccess_isIdeal_rankVec`: every port
     `vamosPortAccess σ` (in particular both `vamosV1Access` and `vamosV6Access`) is
     nontrivial (`vamosPortAccess_isNontrivial`) and admits an ideal Shannon polymatroid
     realization with `shareRatio = 1` (`κ`-ideal).
2. **Non-Shannon share-size lower bounds on `V_6` and `V_1`:**
   * `vamosV6_shareRatio_ge`: every almost-entropic realization `h ∈ AlmostEntropicCone 8` of
     `vamosV6Access` satisfies `19 / 17 ≤ shareRatio` (`infoRate ≤ 17 / 19`), formalizing
     [MetcalfBurton2011] (`arXiv:0809.3010v1`, Section 6, Theorem 9, p. 8, and Section 7,
     p. 10) via `matusFirst_ineq_almostEntropic 2` (matching DFZ inequality (i)) and strictly
     improving the `10 / 9` (`infoRate ≤ 9 / 10`) bound of [BeimelLivnePadro2008] (consulted
     via [MetcalfBurton2011], Abstract & Section 6, pp. 1–2, 8).
   * `vamosV1_shareRatio_ge`: every almost-entropic realization `h ∈ AlmostEntropicCone 8` of
     `vamosV1Access` satisfies `9 / 8 ≤ shareRatio` (`infoRate ≤ 8 / 9`), proved via a
     16-automorphism-averaged Zhang–Yeung certificate; this strictly improves both
     [MetcalfBurton2011] (`arXiv:0809.3010v1`, Section 6, Theorem 10, pp. 8–9, and Section 7,
     p. 10: `21 / 19 ≤ shareRatio`, `infoRate ≤ 19 / 21`) and [BeimelLivnePadro2008]
     (consulted via [MetcalfBurton2011], Abstract & Section 6, pp. 1–2, 8: `11 / 10`,
     `infoRate ≤ 10 / 11`).
3. **Uniform all-ports bound, Seymour (`'92`) non-ideality, and `AccessScheme` corollaries:**
   * `vamosPortAccess_shareRatio_ge` and `vamosPortAccess_not_ideal_almostEntropic`: by orbit
     reduction under `Aut(V_8)`, every port `vamosPortAccess σ` satisfies
     `19 / 17 ≤ shareRatio` throughout `AlmostEntropicCone 8` and therefore admits no
     almost-entropic (in particular, no entropic / `AccessScheme`) ideal realization
     ([Seymour1992], separating polymatroidal `κ`-ideality from entropic ideality).
   * `AccessScheme.vamosPortAccess_exists_large_share` and
     `AccessScheme.vamosV1_exists_large_share`: concrete finite-alphabet `AccessScheme`
     share-size lower bounds
     `(19 / 17) * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i))` for every port
     `vamosPortAccess σ` (including `vamosV6Access`) and
     `(9 / 8) * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i))` for `vamosV1Access`.

## Implementation notes

* **Matroid port representation:** `vamosRank` encodes the rank function of `V_8` directly from its
  five 4-element circuits `vamosCircuits`, and `vamosPortAccess σ` places dealer `σ (secretIdx 7)`
  at `secretIdx 7` so `vamosV1Access` (`σ = 1`) and `vamosV6Access` (`σ = Equiv.swap 2 7`) represent
  the two automorphism orbits of ports.
* **Non-Shannon certificates:** For `V_6` (`19/17`), a single `matusFirstExpr 2` certificate
  (`v6_core_bound`) suffices; for `V_1` (`9/8`), `avgV1` averages `h` over the 16-element
  stabilizer subgroup `v1AutPerm` before combining `zhangYeungExpr` with three orbit-reduced
  submodularity chains (`v1_avg_small_chain`, `v1_avg_mid_chain`, `v1_avg_top_chain`).
* **Orbit transport:** `vamosOrbitAut` maps every element `e : Fin 8` into either the `V_1` or `V_6`
  orbit, and `transport_port_shareRatio` transports any port realization along `Aut(V_8)` while
  preserving `AlmostEntropicCone 8` and `shareRatio`.

## References

* [P. D. Seymour, *On secret-sharing matroids*][Seymour1992] (paywalled; bibliographic
  metadata verified via Crossref; non-ideality of the Vámos matroid is the foundational result
  strengthened quantitatively in [BeimelLivnePadro2008] and [MetcalfBurton2011]).
* [A. Beimel, N. Livne, C. Padró, *Matroids Can Be Far from Ideal Secret
  Sharing*][BeimelLivnePadro2008] (paywalled; `10 / 9` on $V_6$ and `11 / 10` on $V_1$/$V_8$
  consulted via [MetcalfBurton2011], Abstract, Section 1 p. 2, and Section 6 p. 8).
* [J. R. Metcalf-Burton, *Improved upper bounds for the information rates of the secret
  sharing schemes induced by the Vámos matroid*][MetcalfBurton2011], `arXiv:0809.3010v1`,
  Section 5 (p. 5), Section 6 Theorems 9–10 (pp. 8–9), and Section 7 (p. 10).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability.PMF

universe u v

/-! ## Section 1: Vámos Matroid Rank Function and Matroid Ports -/

section VamosMatroidPorts

/-- Closed-form rank function of the 8-element Vámos matroid `V_8` on `Fin 8` with pairs
`{0, 1}`, `{2, 3}`, `{4, 5}`, `{6, 7}` and five circuit non-bases of size `4`:
`{0, 1, 2, 3}`, `{0, 1, 4, 5}`, `{2, 3, 4, 5}`, `{2, 3, 6, 7}`, and `{4, 5, 6, 7}`
([MetcalfBurton2011], `arXiv:0809.3010v1`, Section 5, p. 5). -/
@[expose] def vamosRank (S : Finset (Fin 8)) : ℕ :=
  if S.card ≤ 3 then S.card
  else if S = {0, 1, 2, 3} ∨ S = {0, 1, 4, 5} ∨ S = {2, 3, 4, 5} ∨
      S = {2, 3, 6, 7} ∨ S = {4, 5, 6, 7} then 3
  else 4

/-- Real-valued rank vector of the Vámos matroid `V_8` in `Finset (Fin 8) → ℝ`. -/
@[expose] def vamosRankVec (S : Finset (Fin 8)) : ℝ :=
  (vamosRank S : ℝ)

private abbrev IsVamosCircuit4 (X : Finset (Fin 8)) : Prop :=
  X = {0, 1, 2, 3} ∨ X = {0, 1, 4, 5} ∨ X = {2, 3, 4, 5} ∨
    X = {2, 3, 6, 7} ∨ X = {4, 5, 6, 7}

private def vamosCircuits : Finset (Finset (Fin 8)) :=
  {{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}}

private theorem mem_vamosCircuits_iff (X : Finset (Fin 8)) :
    X ∈ vamosCircuits ↔ IsVamosCircuit4 X := by
  simp [vamosCircuits]

private theorem isVamosCircuit4_card {X : Finset (Fin 8)} (hX : IsVamosCircuit4 X) :
    X.card = 4 := by
  rcases hX with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem vamosRank_le_min (X : Finset (Fin 8)) : vamosRank X ≤ min 4 X.card := by
  unfold vamosRank
  split_ifs <;> omega

private theorem vamosRank_of_circuit4 {X : Finset (Fin 8)} (hX : IsVamosCircuit4 X) :
    vamosRank X = 3 := by
  have hc := isVamosCircuit4_card hX
  unfold vamosRank
  simp only [show ¬ X.card ≤ 3 by omega, ↓reduceIte]
  simp [hX]

private theorem vamosRank_of_not_circuit4 {X : Finset (Fin 8)} (hX : ¬ IsVamosCircuit4 X) :
    vamosRank X = min 4 X.card := by
  unfold vamosRank
  by_cases h3 : X.card ≤ 3
  · simp only [h3, ↓reduceIte]
    omega
  · simp only [h3, ↓reduceIte]
    have hneg : ¬ (X = {0, 1, 2, 3} ∨ X = {0, 1, 4, 5} ∨ X = {2, 3, 4, 5} ∨
        X = {2, 3, 6, 7} ∨ X = {4, 5, 6, 7}) := hX
    simp only [hneg, ↓reduceIte]
    omega

private theorem vamosRank_mono {S T : Finset (Fin 8)} (hST : S ⊆ T) :
    vamosRank S ≤ vamosRank T := by
  have hc : S.card ≤ T.card := Finset.card_le_card hST
  by_cases hT : IsVamosCircuit4 T
  · rw [vamosRank_of_circuit4 hT]
    by_cases hS : IsVamosCircuit4 S
    · rw [vamosRank_of_circuit4 hS]
    · have hTc := isVamosCircuit4_card hT
      have hSc : S.card ≤ 3 := by
        by_contra h4
        exact hS (Finset.eq_of_subset_of_card_le hST (by omega) ▸ hT)
      rw [vamosRank_of_not_circuit4 hS]
      omega
  · rw [vamosRank_of_not_circuit4 hT]
    have := vamosRank_le_min S
    omega

private theorem vamosRank_submod_one_circuit4 {S T : Finset (Fin 8)}
    (hS : IsVamosCircuit4 S) (hT : ¬ IsVamosCircuit4 T) :
    vamosRank (S ∪ T) + vamosRank (S ∩ T) ≤ vamosRank S + vamosRank T := by
  have hSc := isVamosCircuit4_card hS
  have hci : (S ∪ T).card + (S ∩ T).card = S.card + T.card := Finset.card_union_add_card_inter S T
  have hS_le_U : S.card ≤ (S ∪ T).card := Finset.card_le_card Finset.subset_union_left
  have hI_le_S : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  rw [vamosRank_of_circuit4 hS, vamosRank_of_not_circuit4 hT]
  by_cases hT3 : T.card ≤ 3
  · by_cases hU4 : (S ∪ T).card = 4
    · have hSU : S ∪ T = S :=
        (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
      rw [hSU, vamosRank_of_circuit4 hS]
      have := vamosRank_le_min (S ∩ T)
      omega
    · have h1 := vamosRank_le_min (S ∪ T)
      have h2 := vamosRank_le_min (S ∩ T)
      omega
  · by_cases hI4 : (S ∩ T).card = 4
    · have hIS : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [hIS, vamosRank_of_circuit4 hS]
      have := vamosRank_le_min (S ∪ T)
      omega
    · have h1 := vamosRank_le_min (S ∪ T)
      have h2 := vamosRank_le_min (S ∩ T)
      omega

private theorem vamosRank_submod (S T : Finset (Fin 8)) :
    vamosRank (S ∪ T) + vamosRank (S ∩ T) ≤ vamosRank S + vamosRank T := by
  by_cases hS : IsVamosCircuit4 S
  · by_cases hT : IsVamosCircuit4 T
    · rcases hS with rfl | rfl | rfl | rfl | rfl <;>
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
    · exact vamosRank_submod_one_circuit4 hS hT
  · by_cases hT : IsVamosCircuit4 T
    · rw [Finset.union_comm, Finset.inter_comm, add_comm (vamosRank S)]
      exact vamosRank_submod_one_circuit4 hT hS
    · rw [vamosRank_of_not_circuit4 hS, vamosRank_of_not_circuit4 hT]
      have h1 := vamosRank_le_min (S ∪ T)
      have h2 := vamosRank_le_min (S ∩ T)
      have hcard : (S ∪ T).card + (S ∩ T).card = S.card + T.card ∧
          S.card ≤ (S ∪ T).card ∧ T.card ≤ (S ∪ T).card := by finset_card
      omega

/-- The Vámos matroid rank vector `vamosRankVec` is a Shannon polymatroid. -/
theorem vamosRankVec_isPolymatroid : IsPolymatroid vamosRankVec where
  empty_eq := by simp [vamosRankVec, vamosRank]
  mono hST := by
    unfold vamosRankVec
    exact_mod_cast vamosRank_mono hST
  submod S T := by
    unfold vamosRankVec
    exact_mod_cast vamosRank_submod S T

private theorem perm_preserves_vamosRank (φ : Equiv.Perm (Fin 8))
    (hclosed : ∀ B : Finset (Fin 8), IsVamosCircuit4 B → IsVamosCircuit4 (B.image φ))
    (S : Finset (Fin 8)) :
    vamosRank (S.image φ) = vamosRank S := by
  have hcard : (S.image φ).card = S.card := Finset.card_image_of_injective S φ.injective
  have hinj : Function.Injective (fun B : Finset (Fin 8) => B.image φ) :=
    Finset.image_injective φ.injective
  have hsub : vamosCircuits.image (fun B => B.image φ) ⊆ vamosCircuits := by
    intro X hX
    rcases Finset.mem_image.mp hX with ⟨B, hB, rfl⟩
    exact (mem_vamosCircuits_iff _).mpr (hclosed B ((mem_vamosCircuits_iff B).mp hB))
  have heq : vamosCircuits.image (fun B => B.image φ) = vamosCircuits :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj])
  have hnb_iff : IsVamosCircuit4 (S.image φ) ↔ IsVamosCircuit4 S := by
    rw [← mem_vamosCircuits_iff, ← mem_vamosCircuits_iff]
    refine ⟨fun hmem => ?_, fun hmem => hsub (Finset.mem_image_of_mem _ hmem)⟩
    rw [← heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨B, hB, hBS⟩
    exact (hinj hBS) ▸ hB
  by_cases hnb : IsVamosCircuit4 S
  · rw [vamosRank_of_circuit4 (hnb_iff.mpr hnb), vamosRank_of_circuit4 hnb]
  · rw [vamosRank_of_not_circuit4 (mt hnb_iff.mp hnb), vamosRank_of_not_circuit4 hnb, hcard]

private theorem vamosRank_union_singleton_le (S : Finset (Fin 8)) (x : Fin 8) :
    vamosRank (S ∪ {x}) ≤ vamosRank S + 1 := by
  have hsm := vamosRank_submod S {x}
  have h1 : vamosRank {x} = 1 := by simp [vamosRank]
  omega

/-- Matroid port access structure on `Fin 7` induced by the Vámos matroid `V_8` with the dealer
(secret) placed at `σ (secretIdx 7) = σ 7`: coalition `X : Finset (Fin 7)` is authorized iff
adding the secret does not increase the Vámos rank. -/
@[expose] def vamosPortAccess (σ : Equiv.Perm (Fin 8)) : AccessStructure (Fin 7) where
  authorized X :=
    vamosRank ((liftPart X ∪ {secretIdx 7}).image σ) = vamosRank ((liftPart X).image σ)
  mono X Y hXY hX := by
    have hsm := vamosRank_submod ((liftPart X ∪ {secretIdx 7}).image σ) ((liftPart Y).image σ)
    have hmo := vamosRank_mono
      (Finset.image_subset_image (f := σ) (Finset.subset_union_left (s₁ := liftPart Y)
        (s₂ := {secretIdx 7})))
    have hu : (liftPart X ∪ {secretIdx 7}).image σ ∪ (liftPart Y).image σ =
        (liftPart Y ∪ {secretIdx 7}).image σ := by
      rw [← Finset.image_union]
      congr 1
      ext a
      simp only [Finset.mem_union]
      exact ⟨fun h => h.elim
        (fun h1 => h1.elim (fun hx => Or.inl (Finset.map_subset_map.mpr hXY hx)) Or.inr) Or.inl,
        fun h => h.elim (fun hy => Or.inr hy) (fun hs => Or.inl (Or.inr hs))⟩
    have hi : (liftPart X ∪ {secretIdx 7}).image σ ∩ (liftPart Y).image σ =
        (liftPart X).image σ := by
      rw [← Finset.image_inter _ _ σ.injective]
      congr 1
      ext a
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      refine ⟨fun ⟨h1, h2⟩ => h1.elim id
          (fun heq => absurd (heq ▸ h2) (secretIdx_notMem_liftPart Y)),
        fun hx => ⟨Or.inl hx, Finset.map_subset_map.mpr hXY hx⟩⟩
    rw [hu, hi, hX] at hsm
    omega

/-- End-element Vámos matroid port `V_1` on `Fin 7` (dealer at end-pair element `7 ∈ {6, 7}`,
isomorphic to `V_1` of [MetcalfBurton2011], Section 5, p. 5, and identical to `V_8` of
[BeimelLivnePadro2008]). -/
abbrev vamosV1Access : AccessStructure (Fin 7) := vamosPortAccess 1

/-- Middle-element Vámos matroid port `V_6` on `Fin 7` (dealer at middle-pair element
`2 ∈ {2, 3}`, transported to `secretIdx 7 = 7` via `Equiv.swap 2 7`, isomorphic to `V_6` of
[MetcalfBurton2011], Section 5, p. 5, and [BeimelLivnePadro2008]). -/
abbrev vamosV6Access : AccessStructure (Fin 7) := vamosPortAccess (Equiv.swap 2 7)

/-- Every Vámos matroid port `vamosPortAccess σ` is nontrivial: `∅` is unauthorized and `univ`
is authorized. -/
theorem vamosPortAccess_isNontrivial (σ : Equiv.Perm (Fin 8)) :
    (vamosPortAccess σ).IsNontrivial := by
  refine ⟨?_, ?_⟩
  · change vamosRank ((liftPart (∅ : Finset (Fin 7)) ∪ {secretIdx 7}).image σ) ≠
      vamosRank ((liftPart (∅ : Finset (Fin 7))).image σ)
    simp [vamosRank]
  · change vamosRank ((liftPart (Finset.univ : Finset (Fin 7)) ∪ {secretIdx 7}).image σ) =
      vamosRank ((liftPart (Finset.univ : Finset (Fin 7))).image σ)
    have hcard7 : ((liftPart (Finset.univ : Finset (Fin 7))).image σ).card = 7 := by
      rw [Finset.card_image_of_injective _ σ.injective, liftPart, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    have hcard8 : ((liftPart (Finset.univ : Finset (Fin 7)) ∪ {secretIdx 7}).image σ).card = 8 := by
      rw [Finset.card_image_of_injective _ σ.injective,
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr
          (secretIdx_notMem_liftPart _)),
        Finset.card_singleton, liftPart, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hnot7 : ¬ IsVamosCircuit4 ((liftPart (Finset.univ : Finset (Fin 7))).image σ) :=
      fun h => by
        have := isVamosCircuit4_card h
        omega
    have hnot8 :
        ¬ IsVamosCircuit4 ((liftPart (Finset.univ : Finset (Fin 7)) ∪ {secretIdx 7}).image σ) :=
      fun h => by
        have := isVamosCircuit4_card h
        omega
    rw [vamosRank_of_not_circuit4 hnot8, vamosRank_of_not_circuit4 hnot7, hcard8, hcard7]
    rfl

/-- Every Vámos matroid port `vamosPortAccess σ` (including both `vamosV1Access` and
`vamosV6Access`) is **polymatroidally (`κ`-) ideal**, witnessed by the permuted Vámos rank
vector `S ↦ vamosRankVec (S.image σ)` with `shareRatio = 1`. -/
theorem vamosPortAccess_isIdeal_rankVec (σ : Equiv.Perm (Fin 8)) :
    IsIdealSecretSharing (by decide : 0 < 7) (vamosPortAccess σ)
      (fun S => vamosRankVec (S.image σ)) := by
  have hsing : ∀ x : Fin 8, vamosRankVec (({x} : Finset (Fin 8)).image σ) = 1 := fun x => by
    simp [vamosRankVec, vamosRank]
  have hss : IsSecretSharingPolymatroid (vamosPortAccess σ) (fun S => vamosRankVec (S.image σ)) :=
    { isPolymatroid := vamosRankVec_isPolymatroid.comp_image_perm σ
      secret_pos := hsing (secretIdx 7) ▸ zero_lt_one
      reconstruct := fun X hX => by
        unfold vamosRankVec
        exact_mod_cast hX
      secrecy := fun X hX => by
        rw [hsing]
        have hle := vamosRank_mono (Finset.image_subset_image (f := σ)
          (Finset.subset_union_left (s₁ := liftPart X) (s₂ := {secretIdx 7})))
        have hup : vamosRank ((liftPart X ∪ {secretIdx 7}).image σ) ≤
            vamosRank ((liftPart X).image σ) + 1 := by
          rw [Finset.image_union, Finset.image_singleton]
          exact vamosRank_union_singleton_le _ _
        have hne : vamosRank ((liftPart X ∪ {secretIdx 7}).image σ) ≠
            vamosRank ((liftPart X).image σ) := hX
        unfold vamosRankVec
        exact_mod_cast (show vamosRank ((liftPart X ∪ {secretIdx 7}).image σ) =
          vamosRank ((liftPart X).image σ) + 1 by omega) }
  refine ⟨hss, ?_⟩
  unfold shareRatio
  dsimp only
  rw [hsing, div_one]
  refine le_antisymm ((maxShare_le_iff (by decide : 0 < 7) _).mpr fun i => (hsing i.castSucc).le) ?_
  exact (hsing (0 : Fin 7).castSucc).symm.trans_le
    (single_le_maxShare (by decide : 0 < 7) (fun S => vamosRankVec (S.image σ)) 0)

end VamosMatroidPorts

/-! ## Section 2: Shared Certificate and Permutation Helpers -/

section SharedHelpers

variable {n : ℕ}

private theorem submod_of_eq {h : Finset (Fin n) → ℝ} (hpm : IsPolymatroid h)
    (A B U I : Finset (Fin n)) (hU : A ∪ B = U := by decide) (hI : A ∩ B = I := by decide) :
    h U + h I ≤ h A + h B := by
  have := hpm.submod A B
  rwa [hU, hI] at this

private theorem port_auth_eq {σ : Equiv.Perm (Fin 8)} {h : Finset (Fin 8) → ℝ}
    (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h) (S T : Finset (Fin 8))
    (hSX : S = liftPart (projPart T) ∪ {secretIdx 7} := by decide)
    (hTX : T = liftPart (projPart T) := by decide)
    (hauth : vamosRank ((liftPart (projPart T) ∪ {secretIdx 7}).image σ) =
      vamosRank ((liftPart (projPart T)).image σ) := by decide) :
    h S = h T := by
  have := hss.reconstruct (projPart T) hauth
  rwa [← hSX, ← hTX] at this

private theorem port_unauth_eq {σ : Equiv.Perm (Fin 8)} {h : Finset (Fin 8) → ℝ}
    (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h) (h1 : h {secretIdx 7} = 1)
    (S T : Finset (Fin 8))
    (hSX : S = liftPart (projPart T) ∪ {secretIdx 7} := by decide)
    (hTX : T = liftPart (projPart T) := by decide)
    (hun : vamosRank ((liftPart (projPart T) ∪ {secretIdx 7}).image σ) ≠
      vamosRank ((liftPart (projPart T)).image σ) := by decide) :
    h S = h T + 1 := by
  have := hss.secrecy (projPart T) hun
  rwa [← hSX, ← hTX, h1] at this

private theorem shareRatio_ge_and_infoRate_le {hn : 0 < n} {Γ : AccessStructure (Fin n)}
    {h : Finset (Fin (n + 1)) → ℝ} (hss : IsSecretSharingPolymatroid Γ h) {r : ℝ} (hr : 0 < r)
    (hsr : r ≤ shareRatio hn h) :
    r ≤ shareRatio hn h ∧ infoRate hn h ≤ r⁻¹ := by
  have hmax_pos : 0 < maxShare hn h := by
    have hpos : 0 < shareRatio hn h := lt_of_lt_of_le hr hsr
    unfold shareRatio at hpos
    exact (div_pos_iff_of_pos_right hss.secret_pos).mp hpos
  exact ⟨hsr, (infoRate_le_iff_le_shareRatio hn h hss.secret_pos hmax_pos hr).mpr hsr⟩

private theorem matusFirst2_expanded (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    matusFirstExpr 2 h A B C D =
      6 * h (A ∪ C) + 8 * h (A ∪ D) + 2 * h (B ∪ C) + 2 * h (B ∪ D) -
        2 * h (A ∪ B) + 6 * h (C ∪ D) - 3 * h C - 5 * h D - 3 * h A -
        9 * h (A ∪ C ∪ D) - 2 * h (B ∪ C ∪ D) := by
  unfold matusFirstExpr ingletonExpr vecCondMutualInfo vecMutualInfo
  rw [Finset.union_comm C A, Finset.union_comm D A, Finset.union_comm C B, Finset.union_comm D B,
    Finset.union_comm D C, Finset.union_comm (C ∪ D) A, Finset.union_comm (C ∪ D) B,
    ← Finset.union_assoc A C D, ← Finset.union_assoc B C D, Finset.union_right_comm A D C]
  norm_num
  ring

private theorem zhangYeung_expanded (h : Finset (Fin n) → ℝ)
    (A B C D : Finset (Fin n)) :
    zhangYeungExpr h A B C D =
      3 * h (A ∪ C) + 3 * h (A ∪ D) + h (B ∪ C) + h (B ∪ D) + 3 * h (C ∪ D) -
        h (A ∪ B) - h A - 2 * h C - 2 * h D - 4 * h (A ∪ C ∪ D) - h (B ∪ C ∪ D) := by
  unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
  rw [Finset.union_comm C A, Finset.union_comm D A, Finset.union_comm C B, Finset.union_comm D B,
    Finset.union_comm D C, Finset.union_comm (C ∪ D) A, Finset.union_comm (C ∪ D) B,
    ← Finset.union_assoc A C D, ← Finset.union_assoc B C D, Finset.union_right_comm A D C]
  ring

private theorem perm_fix7_castSucc (φ : Equiv.Perm (Fin 8))
    (hφ7 : φ (secretIdx 7) = secretIdx 7) (i : Fin 7) :
    ∃ j : Fin 7, φ i.castSucc = j.castSucc := by
  have hne : φ i.castSucc ≠ secretIdx 7 := fun heq =>
    castSucc_ne_secretIdx i (φ.injective (heq.trans hφ7.symm))
  have hlt : (φ i.castSucc).val < 7 := by
    have := (φ i.castSucc).isLt
    have hne' : (φ i.castSucc).val ≠ 7 := fun h => hne (Fin.ext h)
    omega
  exact ⟨⟨(φ i.castSucc).val, hlt⟩, Fin.ext rfl⟩

private theorem perm_fix7_liftPart (φ : Equiv.Perm (Fin 8))
    (hφ7 : φ (secretIdx 7) = secretIdx 7) (X : Finset (Fin 7)) :
    (liftPart X).image φ = liftPart (projPart ((liftPart X).image φ)) := by
  have h7not : secretIdx 7 ∉ (liftPart X).image φ := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, hfx⟩
    exact secretIdx_notMem_liftPart X ((φ.injective (hfx.trans hφ7.symm)) ▸ hx)
  ext z
  refine Fin.lastCases ?_ (fun i => ?_) z
  · simp only [show Fin.last 7 = secretIdx 7 from rfl, h7not, secretIdx_notMem_liftPart]
  · simp [liftPart, projPart]

private theorem maxShare_image_perm_eq (φ : Equiv.Perm (Fin 8))
    (hφ7 : φ (secretIdx 7) = secretIdx 7) (h : Finset (Fin 8) → ℝ) :
    maxShare (by decide : 0 < 7) (fun S => h (S.image φ)) =
      maxShare (by decide : 0 < 7) h := by
  refine le_antisymm ?_ ?_
  · rw [maxShare_le_iff]
    intro i
    obtain ⟨j, hj⟩ := perm_fix7_castSucc φ hφ7 i
    simpa [Finset.image_singleton, hj] using single_le_maxShare (by decide : 0 < 7) h j
  · rw [maxShare_le_iff]
    intro i
    have hφinv7 : φ.symm (secretIdx 7) = secretIdx 7 := φ.symm_apply_eq.mpr hφ7.symm
    obtain ⟨j, hj⟩ := perm_fix7_castSucc φ.symm hφinv7 i
    have hφj : φ j.castSucc = i.castSucc := by rw [← hj, φ.apply_symm_apply]
    simpa [Finset.image_singleton, hφj] using
      single_le_maxShare (by decide : 0 < 7) (fun S => h (S.image φ)) j

end SharedHelpers

/-! ## Section 3: Vámos Middle-Element Port `V_6` (`19/17` via Matúš `M_2^{(1)}`) -/

section VamosV6Bound

private theorem v6_core_bound {h : Finset (Fin 8) → ℝ} (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV6Access h) (h1 : h {secretIdx 7} = 1)
    {σ : ℝ} (hs0 : h {0} ≤ σ) (hs1 : h {1} ≤ σ) (hs3 : h {3} ≤ σ) :
    (19 : ℝ) ≤ 17 * σ := by
  have hpm := hss.isPolymatroid
  have h0 : h ∅ = 0 := hpm.empty_eq
  -- Apply Matúš `M_2^{(1)}` to the 4-partition `{0,1}`, `{2,6}`, `{3,7}`, `{4,5}`.
  have hmc := matusFirst_ineq_almostEntropic 2 halm {0, 1} {2, 6} {3, 7} {4, 5}
  have ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ :
      (({0, 1} : Finset (Fin 8)) ∪ {3, 7} ∪ {4, 5} = {0, 1, 3, 4, 5, 7}) ∧
      (({2, 6} : Finset (Fin 8)) ∪ {3, 7} ∪ {4, 5} = {2, 3, 4, 5, 6, 7}) ∧
      (({0, 1} : Finset (Fin 8)) ∪ {3, 7} = {0, 1, 3, 7}) ∧
      (({0, 1} : Finset (Fin 8)) ∪ {4, 5} = {0, 1, 4, 5}) ∧
      (({2, 6} : Finset (Fin 8)) ∪ {3, 7} = {2, 3, 6, 7}) ∧
      (({2, 6} : Finset (Fin 8)) ∪ {4, 5} = {2, 4, 5, 6}) ∧
      (({0, 1} : Finset (Fin 8)) ∪ {2, 6} = {0, 1, 2, 6}) ∧
      (({3, 7} : Finset (Fin 8)) ∪ {4, 5} = {3, 4, 5, 7}) := by decide
  rw [matusFirst2_expanded, u1, u2, u3, u4, u5, u6, u7, u8] at hmc
  -- Substitute secret-sharing reconstruction and secrecy identities for `V_6`.
  have e37 := port_unauth_eq hss h1 {3, 7} {3}
  have e0137 := port_auth_eq hss {0, 1, 3, 7} {0, 1, 3}
  have e3457 := port_auth_eq hss {3, 4, 5, 7} {3, 4, 5}
  have e2367 := port_auth_eq hss {2, 3, 6, 7} {2, 3, 6}
  have e01457 := port_unauth_eq hss h1 {0, 1, 4, 5, 7} {0, 1, 4, 5}
  have e24567 := port_unauth_eq hss h1 {2, 4, 5, 6, 7} {2, 4, 5, 6}
  have e013457 := port_auth_eq hss {0, 1, 3, 4, 5, 7} {0, 1, 3, 4, 5}
  have e234567 := port_auth_eq hss {2, 3, 4, 5, 6, 7} {2, 3, 4, 5, 6}
  have e4567 := port_unauth_eq hss h1 {4, 5, 6, 7} {4, 5, 6}
  have e04567 := port_auth_eq hss {0, 4, 5, 6, 7} {0, 4, 5, 6}
  have e0267 := port_unauth_eq hss h1 {0, 2, 6, 7} {0, 2, 6}
  have e1267 := port_unauth_eq hss h1 {1, 2, 6, 7} {1, 2, 6}
  have e01267 := port_auth_eq hss {0, 1, 2, 6, 7} {0, 1, 2, 6}
  -- Combine with monotonicity and submodularity inequalities to eliminate intermediate sets.
  have m1 : h {0, 1, 4, 5, 7} ≤ h {0, 1, 3, 4, 5, 7} := hpm.mono (by decide)
  have m2 : h {2, 4, 5, 6, 7} ≤ h {2, 3, 4, 5, 6, 7} := hpm.mono (by decide)
  have m3 : h {0, 4, 5} ≤ h {0, 1, 4, 5} := hpm.mono (by decide)
  have m4 : h {4, 5, 6, 7} ≤ h {0, 4, 5, 6, 7} := hpm.mono (by decide)
  have m5 : h {0, 2, 6, 7} ≤ h {0, 1, 2, 6, 7} := hpm.mono (by decide)
  have m6 : h {1, 2, 6, 7} ≤ h {0, 1, 2, 6, 7} := hpm.mono (by decide)
  have s1 := submod_of_eq hpm {0, 4, 5} {4, 5, 6} {0, 4, 5, 6} {4, 5}
  have s2 := submod_of_eq hpm {0, 2, 6} {1, 2, 6} {0, 1, 2, 6} {2, 6}
  have s3 := submod_of_eq hpm {3} {0, 1} {0, 1, 3} ∅
  have s4 := submod_of_eq hpm {3} {4, 5} {3, 4, 5} ∅
  have s5 := submod_of_eq hpm {3} {2, 6} {2, 3, 6} ∅
  have s6 := submod_of_eq hpm {0} {1} {0, 1} ∅
  linarith

/-- **Metcalf–Burton (`'11`) Lower Bound on Vámos Port `V_6`:**
Every almost-entropic secret-sharing realization `h ∈ AlmostEntropicCone 8` of the middle-element
Vámos port `vamosV6Access` satisfies `19 / 17 ≤ shareRatio` and `infoRate ≤ 17 / 19`
([MetcalfBurton2011], `arXiv:0809.3010v1`, Section 6, Theorem 9, p. 8, and Section 7, p. 10),
strictly improving the `10 / 9` (`infoRate ≤ 9 / 10`) bound of [BeimelLivnePadro2008] (consulted
via [MetcalfBurton2011], Abstract & Section 6, pp. 1–2, 8). -/
theorem vamosV6_shareRatio_ge {h : Finset (Fin 8) → ℝ} (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV6Access h) :
    (19 : ℝ) / 17 ≤ shareRatio (by decide : 0 < 7) h ∧
      infoRate (by decide : 0 < 7) h ≤ 17 / 19 := by
  obtain ⟨hss', h1, _, _, hle, halm_fn⟩ := normalize_secretSharing (by decide : 0 < 7) hss
  have hcore := v6_core_bound (halm_fn halm) hss' h1 (hle 0) (hle 1) (hle 3)
  have hbound := shareRatio_ge_and_infoRate_le (hn := by decide) hss (r := (19 : ℝ) / 17)
    (by norm_num) (by linarith)
  simpa [inv_div] using hbound

end VamosV6Bound

/-! ## Section 4: Vámos End-Element Port `V_1` (`9/8` via Automorphism-Averaged Zhang–Yeung) -/

section VamosV1Bound

private def v1AutFun (g : Fin 16) (x : Fin 8) : Fin 8 :=
  let s01 := (g.val / 8) % 2 == 1
  let s23 := (g.val / 4) % 2 == 1
  let s45 := (g.val / 2) % 2 == 1
  let smid := g.val % 2 == 1
  let y : Fin 8 :=
    match x.val with
    | 0 => if s01 then 1 else 0
    | 1 => if s01 then 0 else 1
    | 2 => if s23 then 3 else 2
    | 3 => if s23 then 2 else 3
    | 4 => if s45 then 5 else 4
    | 5 => if s45 then 4 else 5
    | 6 => 6
    | _ => 7
  if smid then
    match y.val with
    | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | _ => y
  else y

private def v1AutComp (a b : Fin 16) : Fin 16 :=
  let s01 := ((a.val / 8) % 2 + (b.val / 8) % 2) % 2
  let b_mid := b.val % 2
  let a23 := (a.val / 4) % 2
  let a45 := (a.val / 2) % 2
  let b23 := (b.val / 4) % 2
  let b45 := (b.val / 2) % 2
  let c23 := if b_mid = 1 then (a45 + b23) % 2 else (a23 + b23) % 2
  let c45 := if b_mid = 1 then (a23 + b45) % 2 else (a45 + b45) % 2
  let cmid := (a.val % 2 + b_mid) % 2
  ⟨s01 * 8 + c23 * 4 + c45 * 2 + cmid, by
    have h1 : s01 < 2 := Nat.mod_lt _ (by omega)
    have h2 : c23 < 2 := by
      dsimp only [c23]
      split_ifs <;> exact Nat.mod_lt _ (by omega)
    have h3 : c45 < 2 := by
      dsimp only [c45]
      split_ifs <;> exact Nat.mod_lt _ (by omega)
    have h4 : cmid < 2 := Nat.mod_lt _ (by omega)
    omega⟩

private structure V1AutSpec : Prop where
  fix7 : ∀ g : Fin 16, v1AutFun g (secretIdx 7) = secretIdx 7
  comp : ∀ a b : Fin 16, ∀ x : Fin 8, v1AutFun a (v1AutFun b x) = v1AutFun (v1AutComp a b) x
  surj : ∀ b c : Fin 16, ∃ a : Fin 16, v1AutComp a b = c
  inj : ∀ g : Fin 16, ∀ x y : Fin 8, v1AutFun g x = v1AutFun g y → x = y

private theorem v1Aut_spec : V1AutSpec := by
  obtain ⟨h1, h2, h3, h4⟩ :
      (∀ g : Fin 16, v1AutFun g (secretIdx 7) = secretIdx 7) ∧
      (∀ a b : Fin 16, ∀ x : Fin 8, v1AutFun a (v1AutFun b x) = v1AutFun (v1AutComp a b) x) ∧
      (∀ b c : Fin 16, ∃ a : Fin 16, v1AutComp a b = c) ∧
      (∀ g : Fin 16, ∀ x y : Fin 8, v1AutFun g x = v1AutFun g y → x = y) := by decide
  exact ⟨h1, h2, h3, h4⟩

private noncomputable def v1AutPerm (g : Fin 16) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (v1AutFun g)
    ⟨v1Aut_spec.inj g, Finite.injective_iff_surjective.mp (v1Aut_spec.inj g)⟩

private theorem v1Aut_circuit4_closed (g : Fin 16) (B : Finset (Fin 8))
    (hB : IsVamosCircuit4 B) : IsVamosCircuit4 (B.image (v1AutPerm g)) := by
  change IsVamosCircuit4 (B.image (v1AutFun g))
  rcases hB with rfl | rfl | rfl | rfl | rfl <;> (fin_cases g <;> decide)

private noncomputable def avgV1 (h : Finset (Fin 8) → ℝ) : Finset (Fin 8) → ℝ :=
  fun S => (1 / 16 : ℝ) * ∑ g : Fin 16, h (S.image (v1AutFun g))

variable {h : Finset (Fin 8) → ℝ}

private theorem avgV1_mem_almostEntropic (halm : h ∈ AlmostEntropicCone 8) :
    avgV1 h ∈ AlmostEntropicCone 8 := by
  have hsum : ∀ G : Finset (Fin 16),
      (fun S : Finset (Fin 8) => ∑ g ∈ G, h (S.image (v1AutFun g))) ∈ AlmostEntropicCone 8 := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
        have h0 : (fun S : Finset (Fin 8) => ∑ g ∈ (∅ : Finset (Fin 16)),
            h (S.image (v1AutFun g))) = 0 := funext fun _ => by simp
        rw [h0]
        exact almostEntropicCone_zero_mem 8
    | @insert a s ha ih =>
        have hadd : (fun S : Finset (Fin 8) => ∑ g ∈ insert a s, h (S.image (v1AutFun g))) =
            (fun S => h (S.image (v1AutFun a))) +
              fun S => ∑ g ∈ s, h (S.image (v1AutFun g)) :=
          funext fun _ => Finset.sum_insert ha
        rw [hadd]
        exact almostEntropicCone_add_mem (almostEntropicCone_perm_mem (v1AutPerm a) halm) ih
  exact almostEntropicCone_smul_mem (by norm_num : (0 : ℝ) ≤ 1 / 16) (hsum Finset.univ)

private theorem avgV1_perm_inv (h : Finset (Fin 8) → ℝ) (b : Fin 16) (S : Finset (Fin 8)) :
    avgV1 h (S.image (v1AutFun b)) = avgV1 h S := by
  unfold avgV1
  congr 1
  have hsurj : Function.Surjective (fun a : Fin 16 => v1AutComp a b) := v1Aut_spec.surj b
  let e : Fin 16 ≃ Fin 16 := Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  rw [← Equiv.sum_comp e (fun c : Fin 16 => h (S.image (v1AutFun c)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [Finset.image_image]
  exact Finset.image_congr fun x _ => v1Aut_spec.comp a b x

private theorem avgV1_part_map (g : Fin 16) (X : Finset (Fin 7)) :
    ∃ Y : Finset (Fin 7), (liftPart X).image (v1AutFun g) = liftPart Y ∧
      (vamosV1Access.authorized Y ↔ vamosV1Access.authorized X) := by
  have hfix7 : (v1AutPerm g) (secretIdx 7) = secretIdx 7 := v1Aut_spec.fix7 g
  let Y := projPart ((liftPart X).image (v1AutFun g))
  have hY_eq : (liftPart X).image (v1AutFun g) = liftPart Y :=
    perm_fix7_liftPart (v1AutPerm g) hfix7 X
  have hauth : vamosV1Access.authorized Y ↔ vamosV1Access.authorized X := by
    change vamosRank ((liftPart Y ∪ {secretIdx 7}).image (1 : Equiv.Perm (Fin 8))) =
        vamosRank ((liftPart Y).image (1 : Equiv.Perm (Fin 8))) ↔
      vamosRank ((liftPart X ∪ {secretIdx 7}).image (1 : Equiv.Perm (Fin 8))) =
        vamosRank ((liftPart X).image (1 : Equiv.Perm (Fin 8)))
    simp only [Equiv.Perm.coe_one, Finset.image_id, ← hY_eq]
    have hu : (liftPart X).image (v1AutFun g) ∪ {secretIdx 7} =
        (liftPart X ∪ {secretIdx 7}).image (v1AutFun g) := by
      have hfix7' : v1AutFun g (secretIdx 7) = secretIdx 7 := hfix7
      rw [Finset.image_union, Finset.image_singleton, hfix7']
    have hpres := perm_preserves_vamosRank (v1AutPerm g) (v1Aut_circuit4_closed g)
    rw [hu]
    change vamosRank ((liftPart X ∪ {secretIdx 7}).image (v1AutPerm g)) =
        vamosRank ((liftPart X).image (v1AutPerm g)) ↔ _
    rw [hpres, hpres]
  exact ⟨Y, hY_eq, hauth⟩

private theorem avgV1_isSecretSharing
    (hss : IsSecretSharingPolymatroid vamosV1Access h) (h1 : h {secretIdx 7} = 1)
    {σ : ℝ} (hσ : ∀ i : Fin 7, h {i.castSucc} ≤ σ) :
    IsSecretSharingPolymatroid vamosV1Access (avgV1 h) ∧
      avgV1 h {secretIdx 7} = 1 ∧
      ∀ i : Fin 7, avgV1 h {i.castSucc} ≤ σ := by
  have hs1 : avgV1 h {secretIdx 7} = 1 := by
    simp [avgV1, v1Aut_spec.fix7, h1]
  -- Verify polymatroid, reconstruction, and secrecy termwise across all 16 automorphisms.
  have hss_avg : IsSecretSharingPolymatroid vamosV1Access (avgV1 h) :=
    { isPolymatroid :=
        { empty_eq := by simp [avgV1, hss.isPolymatroid.empty_eq]
          mono := fun hST => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun g _ => hss.isPolymatroid.mono (Finset.image_subset_image hST))
            (by norm_num)
          submod := fun S T => by
            have hsum : ∑ g : Fin 16,
                  (h ((S ∪ T).image (v1AutFun g)) + h ((S ∩ T).image (v1AutFun g))) ≤
                ∑ g : Fin 16, (h (S.image (v1AutFun g)) + h (T.image (v1AutFun g))) :=
              Finset.sum_le_sum fun g _ =>
                (hss.isPolymatroid.comp_image_perm (v1AutPerm g)).submod S T
            simp only [avgV1, Finset.sum_add_distrib] at hsum ⊢
            linarith }
      secret_pos := hs1 ▸ zero_lt_one
      reconstruct := fun X hX => by
        unfold avgV1
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        obtain ⟨Y, hY, hauth⟩ := avgV1_part_map g X
        rw [Finset.image_union, Finset.image_singleton, v1Aut_spec.fix7 g, hY]
        exact hss.reconstruct Y (hauth.mpr hX)
      secrecy := fun X hX => by
        rw [hs1]
        unfold avgV1
        have hstep : ∀ g : Fin 16,
            h ((liftPart X ∪ {secretIdx 7}).image (v1AutFun g)) =
              h ((liftPart X).image (v1AutFun g)) + 1 := fun g => by
          obtain ⟨Y, hY, hauth⟩ := avgV1_part_map g X
          rw [Finset.image_union, Finset.image_singleton, v1Aut_spec.fix7 g, hY,
            hss.secrecy Y (fun hY' => hX (hauth.mp hY')), h1]
        simp_rw [hstep, Finset.sum_add_distrib]
        norm_num
        ring }
  -- Bound each averaged individual share entropy by `σ`.
  have hle_avg : ∀ i : Fin 7, avgV1 h {i.castSucc} ≤ σ := fun i => by
    unfold avgV1
    have hterm : ∀ g : Fin 16, h (({i.castSucc} : Finset (Fin 8)).image (v1AutFun g)) ≤ σ := by
      intro g
      rw [Finset.image_singleton]
      obtain ⟨j, hj⟩ := perm_fix7_castSucc (v1AutPerm g) (v1Aut_spec.fix7 g) i
      change h {v1AutPerm g i.castSucc} ≤ σ
      rw [hj]
      exact hσ j
    have hsum : ∑ g : Fin 16, h (({i.castSucc} : Finset (Fin 8)).image (v1AutFun g)) ≤ 16 * σ :=
      (Finset.sum_le_sum fun g _ => hterm g).trans (by simp)
    linarith
  exact ⟨hss_avg, hs1, hle_avg⟩

private theorem v1_orb_eq (S T : Finset (Fin 8)) (g : Fin 16)
    (heq : S.image (v1AutFun g) = T := by decide) : avgV1 h S = avgV1 h T := by
  rw [← heq]
  exact (avgV1_perm_inv h g S).symm

private theorem v1_avg_zy_reduced
    (halm : avgV1 h ∈ AlmostEntropicCone 8)
    (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h)) (hb1 : avgV1 h {secretIdx 7} = 1) :
    (2 : ℝ) ≤ 6 * avgV1 h {2, 3, 6} - 4 * avgV1 h {2, 3, 4, 5, 6} - avgV1 h {6} +
      2 * avgV1 h {0, 1, 2, 3} - avgV1 h {0, 1, 2, 3, 4, 5} - avgV1 h {0, 1, 6} -
      4 * avgV1 h {2, 3} + 3 * avgV1 h {2, 3, 4, 5} := by
  have hzy := zhangYeung_ineq_almostEntropic halm {6, 7} {0, 1} {2, 3} {4, 5}
  have ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ :
      (({6, 7} : Finset (Fin 8)) ∪ {2, 3} ∪ {4, 5} = {2, 3, 4, 5, 6, 7}) ∧
      (({0, 1} : Finset (Fin 8)) ∪ {2, 3} ∪ {4, 5} = {0, 1, 2, 3, 4, 5}) ∧
      (({6, 7} : Finset (Fin 8)) ∪ {2, 3} = {2, 3, 6, 7}) ∧
      (({6, 7} : Finset (Fin 8)) ∪ {4, 5} = {4, 5, 6, 7}) ∧
      (({0, 1} : Finset (Fin 8)) ∪ {2, 3} = {0, 1, 2, 3}) ∧
      (({0, 1} : Finset (Fin 8)) ∪ {4, 5} = {0, 1, 4, 5}) ∧
      (({2, 3} : Finset (Fin 8)) ∪ {4, 5} = {2, 3, 4, 5}) ∧
      (({6, 7} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 6, 7}) := by decide
  rw [zhangYeung_expanded, u1, u2, u3, u4, u5, u6, u7, u8] at hzy
  have u67 := port_unauth_eq hbss hb1 {6, 7} {6}
  have u0167 := port_unauth_eq hbss hb1 {0, 1, 6, 7} {0, 1, 6}
  have a2367 := port_auth_eq hbss {2, 3, 6, 7} {2, 3, 6}
  have a4567 := port_auth_eq hbss {4, 5, 6, 7} {4, 5, 6}
  have a234567 := port_auth_eq hbss {2, 3, 4, 5, 6, 7} {2, 3, 4, 5, 6}
  have o5 := v1_orb_eq (h := h) {4, 5} {2, 3} 1
  have o10 := v1_orb_eq (h := h) {4, 5, 6} {2, 3, 6} 1
  have o12 := v1_orb_eq (h := h) {0, 1, 4, 5} {0, 1, 2, 3} 1
  linarith

private theorem v1_avg_small_chain (hpm : IsPolymatroid (avgV1 h)) :
    (0 : ℝ) ≤ 5 * avgV1 h {6} + 4 * avgV1 h {2} + avgV1 h {2, 6} + 4 * avgV1 h {2, 3} +
      avgV1 h {0, 1, 6} - 6 * avgV1 h {2, 3, 6} - avgV1 h {0, 1, 2, 6} := by
  have h0 : avgV1 h ∅ = 0 := hpm.empty_eq
  have sm2 := submod_of_eq hpm {2} {0} {0, 2} ∅
  have sm3 := submod_of_eq hpm {1, 2} {0, 1} {0, 1, 2} {1}
  have sm4 := submod_of_eq hpm {0, 1, 6} {0, 1, 2} {0, 1, 2, 6} {0, 1}
  have sm10 := submod_of_eq hpm {3, 6} {2, 3} {2, 3, 6} {3}
  have sm11 := submod_of_eq hpm {2} {3} {2, 3} ∅
  have sm16 := submod_of_eq hpm {6} {2} {2, 6} ∅
  have o1 := v1_orb_eq (h := h) {1} {0} 8
  have o2 := v1_orb_eq (h := h) {3} {2} 4
  have o3 := v1_orb_eq (h := h) {1, 2} {0, 2} 8
  have o4 := v1_orb_eq (h := h) {3, 6} {2, 6} 4
  linarith

private theorem v1_avg_mid_chain
    (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h)) (hb1 : avgV1 h {secretIdx 7} = 1) :
    (2 : ℝ) ≤ avgV1 h {0, 1, 2, 6} - avgV1 h {2, 6} - avgV1 h {0, 1, 2, 3, 6} +
      avgV1 h {2, 3, 4, 5, 6} + 2 * avgV1 h {0, 2, 3, 4, 6} -
      2 * avgV1 h {0, 2, 3, 4, 5, 6} := by
  have hpm := hbss.isPolymatroid
  -- Submodularity and secret-sharing identities on 4- to 6-element coalitions.
  have sm1 := submod_of_eq hpm {2, 4, 6} {0, 4, 6} {0, 2, 4, 6} {4, 6}
  have sm12 := submod_of_eq hpm {1, 2, 3, 6, 7} {0, 1, 3, 6, 7} {0, 1, 2, 3, 6, 7} {1, 3, 6, 7}
  have sm14 := submod_of_eq hpm {2, 3, 4, 5, 6} {0, 3, 4, 5, 6} {0, 2, 3, 4, 5, 6} {3, 4, 5, 6}
  have sm15 := submod_of_eq hpm {2, 3, 4, 6, 7} {0, 3, 4, 6, 7} {0, 2, 3, 4, 6, 7} {3, 4, 6, 7}
  have sm17 := submod_of_eq hpm {0, 2, 4, 5, 6} {0, 3, 4, 5, 6} {0, 2, 3, 4, 5, 6} {0, 4, 5, 6}
  have u1367 := port_unauth_eq hbss hb1 {1, 3, 6, 7} {1, 3, 6}
  have u3467 := port_unauth_eq hbss hb1 {3, 4, 6, 7} {3, 4, 6}
  have a01367 := port_auth_eq hbss {0, 1, 3, 6, 7} {0, 1, 3, 6}
  have a03467 := port_auth_eq hbss {0, 3, 4, 6, 7} {0, 3, 4, 6}
  have a12367 := port_auth_eq hbss {1, 2, 3, 6, 7} {1, 2, 3, 6}
  have a23467 := port_auth_eq hbss {2, 3, 4, 6, 7} {2, 3, 4, 6}
  have a012367 := port_auth_eq hbss {0, 1, 2, 3, 6, 7} {0, 1, 2, 3, 6}
  have a023467 := port_auth_eq hbss {0, 2, 3, 4, 6, 7} {0, 2, 3, 4, 6}
  -- Collapse equivalent coalitions along `v1AutFun` orbits.
  have o6 := v1_orb_eq (h := h) {4, 6} {2, 6} 1
  have o7 := v1_orb_eq (h := h) {0, 4, 6} {0, 2, 6} 1
  have o8 := v1_orb_eq (h := h) {1, 3, 6} {0, 2, 6} 12
  have o9 := v1_orb_eq (h := h) {3, 4, 6} {2, 4, 6} 4
  have o11 := v1_orb_eq (h := h) {0, 1, 3, 6} {0, 1, 2, 6} 4
  have o13 := v1_orb_eq (h := h) {0, 3, 4, 6} {0, 2, 4, 6} 4
  have o14 := v1_orb_eq (h := h) {0, 4, 5, 6} {0, 2, 3, 6} 1
  have o15 := v1_orb_eq (h := h) {1, 2, 3, 6} {0, 2, 3, 6} 8
  have o16 := v1_orb_eq (h := h) {3, 4, 5, 6} {2, 3, 4, 6} 5
  have o20 := v1_orb_eq (h := h) {0, 2, 4, 5, 6} {0, 2, 3, 4, 6} 1
  have o21 := v1_orb_eq (h := h) {0, 3, 4, 5, 6} {0, 2, 3, 4, 6} 5
  linarith

private theorem v1_avg_top_chain
    (hbss : IsSecretSharingPolymatroid vamosV1Access (avgV1 h)) (hb1 : avgV1 h {secretIdx 7} = 1) :
    (5 : ℝ) ≤ 2 * avgV1 h {0, 2, 3, 4, 5, 6} - 2 * avgV1 h {0, 2, 3, 4, 6} +
      avgV1 h {0, 1, 2, 3, 6} - 2 * avgV1 h {0, 1, 2, 3} + avgV1 h {0, 1, 2, 3, 4, 5} +
      3 * avgV1 h {2, 3, 4, 5, 6} - 3 * avgV1 h {2, 3, 4, 5} := by
  have hpm := hbss.isPolymatroid
  -- Submodularity and monotonicity inequalities on 5- to 8-element coalitions.
  have sm5 := submod_of_eq hpm {1, 2, 3, 4, 5, 6} {0, 1, 3, 4, 5, 6}
    {0, 1, 2, 3, 4, 5, 6} {1, 3, 4, 5, 6}
  have sm6 := submod_of_eq hpm {0, 1, 4, 5, 6, 7} {0, 1, 2, 4, 5, 7}
    {0, 1, 2, 4, 5, 6, 7} {0, 1, 4, 5, 7}
  have sm7 := submod_of_eq hpm {0, 1, 3, 4, 5, 6, 7} {0, 1, 2, 3, 4, 5, 7}
    {0, 1, 2, 3, 4, 5, 6, 7} {0, 1, 3, 4, 5, 7}
  have sm8 := submod_of_eq hpm {2, 3, 4, 5, 6, 7} {0, 2, 3, 4, 5, 7}
    {0, 2, 3, 4, 5, 6, 7} {2, 3, 4, 5, 7}
  have sm9 := submod_of_eq hpm {1, 2, 3, 4, 5, 6} {0, 1, 2, 3, 4, 5}
    {0, 1, 2, 3, 4, 5, 6} {1, 2, 3, 4, 5}
  have sm13 := submod_of_eq hpm {0, 1, 2, 4, 5, 7} {0, 1, 3, 4, 5, 7}
    {0, 1, 2, 3, 4, 5, 7} {0, 1, 4, 5, 7}
  have mo1 : avgV1 h {0, 1, 2, 3, 4, 5, 7} ≤ avgV1 h {0, 1, 2, 3, 4, 5, 6, 7} :=
    hpm.mono (by decide)
  have mo2 : avgV1 h {0, 1, 3, 4, 5, 6, 7} ≤ avgV1 h {0, 1, 2, 3, 4, 5, 6, 7} :=
    hpm.mono (by decide)
  -- Secret-sharing reconstruction/secrecy identities and `v1AutFun` orbit equivalences.
  have u01457 := port_unauth_eq hbss hb1 {0, 1, 4, 5, 7} {0, 1, 4, 5}
  have u23457 := port_unauth_eq hbss hb1 {2, 3, 4, 5, 7} {2, 3, 4, 5}
  have a012457 := port_auth_eq hbss {0, 1, 2, 4, 5, 7} {0, 1, 2, 4, 5}
  have a013457 := port_auth_eq hbss {0, 1, 3, 4, 5, 7} {0, 1, 3, 4, 5}
  have a014567 := port_auth_eq hbss {0, 1, 4, 5, 6, 7} {0, 1, 4, 5, 6}
  have a023457 := port_auth_eq hbss {0, 2, 3, 4, 5, 7} {0, 2, 3, 4, 5}
  have a234567 := port_auth_eq hbss {2, 3, 4, 5, 6, 7} {2, 3, 4, 5, 6}
  have a0123457 := port_auth_eq hbss {0, 1, 2, 3, 4, 5, 7} {0, 1, 2, 3, 4, 5}
  have a0124567 := port_auth_eq hbss {0, 1, 2, 4, 5, 6, 7} {0, 1, 2, 4, 5, 6}
  have a0134567 := port_auth_eq hbss {0, 1, 3, 4, 5, 6, 7} {0, 1, 3, 4, 5, 6}
  have a0234567 := port_auth_eq hbss {0, 2, 3, 4, 5, 6, 7} {0, 2, 3, 4, 5, 6}
  have aAll := port_auth_eq hbss {0, 1, 2, 3, 4, 5, 6, 7} {0, 1, 2, 3, 4, 5, 6}
  have o12 := v1_orb_eq (h := h) {0, 1, 4, 5} {0, 1, 2, 3} 1
  have o17 := v1_orb_eq (h := h) {0, 1, 2, 4, 5} {0, 1, 2, 3, 4} 1
  have o18 := v1_orb_eq (h := h) {0, 1, 3, 4, 5} {0, 1, 2, 3, 4} 5
  have o19 := v1_orb_eq (h := h) {0, 1, 4, 5, 6} {0, 1, 2, 3, 6} 1
  have o22 := v1_orb_eq (h := h) {1, 2, 3, 4, 5} {0, 2, 3, 4, 5} 8
  have o23 := v1_orb_eq (h := h) {1, 3, 4, 5, 6} {0, 2, 3, 4, 6} 13
  have o24 := v1_orb_eq (h := h) {0, 1, 2, 4, 5, 6} {0, 1, 2, 3, 4, 6} 1
  have o25 := v1_orb_eq (h := h) {0, 1, 3, 4, 5, 6} {0, 1, 2, 3, 4, 6} 5
  have o26 := v1_orb_eq (h := h) {1, 2, 3, 4, 5, 6} {0, 2, 3, 4, 5, 6} 8
  linarith

private theorem v1_averaged_9_8 (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV1Access h) (h1 : h {secretIdx 7} = 1)
    {σ : ℝ} (hσ : ∀ i : Fin 7, h {i.castSucc} ≤ σ) : (9 : ℝ) ≤ 8 * σ := by
  have hbalm := avgV1_mem_almostEntropic halm
  obtain ⟨hbss, hb1, hbσ⟩ := avgV1_isSecretSharing hss h1 hσ
  have hzy := v1_avg_zy_reduced hbalm hbss hb1
  have hsmall := v1_avg_small_chain hbss.isPolymatroid
  have hmid := v1_avg_mid_chain hbss hb1
  have htop := v1_avg_top_chain hbss hb1
  have hs2 : avgV1 h {2} ≤ σ := hbσ 2
  have hs6 : avgV1 h {6} ≤ σ := hbσ 6
  linarith

/-- **Lower Bound `9 / 8` on Vámos Port `V_1`:**
Every almost-entropic secret-sharing realization `h ∈ AlmostEntropicCone 8` of the end-element
Vámos port `vamosV1Access` satisfies `9 / 8 ≤ shareRatio` and `infoRate ≤ 8 / 9`, proved via a
16-automorphism-averaged Zhang–Yeung certificate. This strictly implies both the `21 / 19`
(`infoRate ≤ 19 / 21`) bound of [MetcalfBurton2011] (`arXiv:0809.3010v1`, Section 6,
Theorem 10, pp. 8–9, and Section 7, p. 10) and the `11 / 10` (`infoRate ≤ 10 / 11`) bound of
[BeimelLivnePadro2008] (consulted via [MetcalfBurton2011], Abstract & Section 6, pp. 1–2, 8). -/
theorem vamosV1_shareRatio_ge (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV1Access h) :
    (9 : ℝ) / 8 ≤ shareRatio (by decide : 0 < 7) h ∧
      infoRate (by decide : 0 < 7) h ≤ 8 / 9 := by
  obtain ⟨hss', h1, _, _, hle, halm_fn⟩ := normalize_secretSharing (by decide : 0 < 7) hss
  have h98 := v1_averaged_9_8 (halm_fn halm) hss' h1 hle
  have hbound := shareRatio_ge_and_infoRate_le (hn := by decide) hss (r := (9 : ℝ) / 8)
    (by norm_num) (by linarith)
  simpa [inv_div] using hbound

end VamosV1Bound

/-! ## Section 5: All-Ports Bound, Seymour Non-Ideality, and `AccessScheme` Corollaries -/

section AllPortsAndAccessScheme

private def vamosOrbitAut (e : Fin 8) : Equiv.Perm (Fin 8) :=
  match e.val with
  | 0 => Equiv.swap 0 7 * Equiv.swap 1 6
  | 1 => Equiv.swap 1 7 * Equiv.swap 0 6
  | 2 => 1
  | 3 => Equiv.swap 2 3
  | 4 => Equiv.swap 2 4 * Equiv.swap 3 5
  | 5 => Equiv.swap 2 5 * Equiv.swap 3 4
  | 6 => Equiv.swap 6 7
  | _ => 1

private theorem vamosOrbitAut_circuit4_closed (e : Fin 8) (B : Finset (Fin 8))
    (hB : IsVamosCircuit4 B) : IsVamosCircuit4 (B.image (vamosOrbitAut e)) := by
  rcases hB with rfl | rfl | rfl | rfl | rfl <;> (fin_cases e <;> decide)

private theorem transport_port_shareRatio {σ ρ : Equiv.Perm (Fin 8)} {h : Finset (Fin 8) → ℝ}
    (halm : h ∈ AlmostEntropicCone 8) (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h)
    (τ : Equiv.Perm (Fin 8)) (hτ : ∀ S : Finset (Fin 8), vamosRank (S.image τ) = vamosRank S)
    (h7 : τ (σ (secretIdx 7)) = ρ (secretIdx 7)) :
    ∃ h' : Finset (Fin 8) → ℝ,
      h' ∈ AlmostEntropicCone 8 ∧
      IsSecretSharingPolymatroid (vamosPortAccess ρ) h' ∧
      shareRatio (by decide : 0 < 7) h' = shareRatio (by decide : 0 < 7) h := by
  let φ : Equiv.Perm (Fin 8) := σ.symm * τ.symm * ρ
  -- Show `φ` fixes `secretIdx 7` and intertwines the `σ`- and `ρ`-permuted Vámos ranks.
  have hφ7 : φ (secretIdx 7) = secretIdx 7 := by
    change σ.symm (τ.symm (ρ (secretIdx 7))) = secretIdx 7
    rw [← h7, τ.symm_apply_apply, σ.symm_apply_apply]
  have hrank : ∀ S : Finset (Fin 8), vamosRank ((S.image φ).image σ) = vamosRank (S.image ρ) := by
    intro S
    rw [← hτ ((S.image φ).image σ), Finset.image_image, Finset.image_image]
    congr 1
    exact Finset.image_congr fun x _ => by
      change τ (σ (σ.symm (τ.symm (ρ x)))) = ρ x
      rw [σ.apply_symm_apply, τ.apply_symm_apply]
  have hpart : ∀ X : Finset (Fin 7),
      (liftPart X).image φ = liftPart (projPart ((liftPart X).image φ)) ∧
        ((vamosPortAccess σ).authorized (projPart ((liftPart X).image φ)) ↔
          (vamosPortAccess ρ).authorized X) := fun X => by
    have hY := perm_fix7_liftPart φ hφ7 X
    refine ⟨hY, ?_⟩
    set Y := projPart ((liftPart X).image φ)
    have hu : liftPart Y ∪ {secretIdx 7} = (liftPart X ∪ {secretIdx 7}).image φ := by
      rw [Finset.image_union, Finset.image_singleton, hφ7, ← hY]
    change vamosRank ((liftPart Y ∪ {secretIdx 7}).image σ) = vamosRank ((liftPart Y).image σ) ↔
      vamosRank ((liftPart X ∪ {secretIdx 7}).image ρ) = vamosRank ((liftPart X).image ρ)
    rw [hu, ← hY, hrank, hrank]
  -- Transport secret-sharing realizability and `shareRatio` to `S ↦ h (S.image φ)`.
  have hss' : IsSecretSharingPolymatroid (vamosPortAccess ρ) (fun S => h (S.image φ)) :=
    { isPolymatroid := hss.isPolymatroid.comp_image_perm φ
      secret_pos := by simpa [Finset.image_singleton, hφ7] using hss.secret_pos
      reconstruct := fun X hX => by
        obtain ⟨hY, hauth⟩ := hpart X
        rw [Finset.image_union, Finset.image_singleton, hφ7, hY]
        exact hss.reconstruct _ (hauth.mpr hX)
      secrecy := fun X hX => by
        obtain ⟨hY, hauth⟩ := hpart X
        rw [Finset.image_union, Finset.image_singleton, hφ7, hY]
        exact hss.secrecy _ (fun hY' => hX (hauth.mp hY')) }
  have hsr : shareRatio (by decide : 0 < 7) (fun S => h (S.image φ)) =
      shareRatio (by decide : 0 < 7) h := by
    unfold shareRatio
    dsimp only
    rw [maxShare_image_perm_eq φ hφ7 h, Finset.image_singleton, hφ7]
  exact ⟨fun S => h (S.image φ), almostEntropicCone_perm_mem φ halm, hss', hsr⟩

/-- **Uniform All-Ports Bound on `V_8`:**
For *every* port `vamosPortAccess σ` of the Vámos matroid `V_8` (covering all 8 dealer choices
via orbit reduction under `Aut(V_8)` to `V_1` and `V_6`) and every almost-entropic realization
`h ∈ AlmostEntropicCone 8`, `19 / 17 ≤ shareRatio` and `infoRate ≤ 17 / 19`. -/
theorem vamosPortAccess_shareRatio_ge (σ : Equiv.Perm (Fin 8)) {h : Finset (Fin 8) → ℝ}
    (halm : h ∈ AlmostEntropicCone 8) (hss : IsSecretSharingPolymatroid (vamosPortAccess σ) h) :
    (19 : ℝ) / 17 ≤ shareRatio (by decide : 0 < 7) h ∧
      infoRate (by decide : 0 < 7) h ≤ 17 / 19 := by
  have hsr : (19 : ℝ) / 17 ≤ shareRatio (by decide : 0 < 7) h := by
    have horb_all : ∀ e : Fin 8,
        vamosOrbitAut e e = (1 : Equiv.Perm (Fin 8)) (secretIdx 7) ∨
        vamosOrbitAut e e = (Equiv.swap (2 : Fin 8) 7) (secretIdx 7) := by
      intro e
      fin_cases e <;> decide
    rcases horb_all (σ (secretIdx 7)) with hV1 | hV6
    · obtain ⟨_, halm', hss', hsr'⟩ := transport_port_shareRatio halm hss
        (vamosOrbitAut (σ (secretIdx 7)))
        (perm_preserves_vamosRank _ (vamosOrbitAut_circuit4_closed _)) hV1
      have h98 := (vamosV1_shareRatio_ge halm' hss').1
      linarith
    · obtain ⟨_, halm', hss', hsr'⟩ := transport_port_shareRatio halm hss
        (vamosOrbitAut (σ (secretIdx 7)))
        (perm_preserves_vamosRank _ (vamosOrbitAut_circuit4_closed _)) hV6
      have h19 := (vamosV6_shareRatio_ge halm' hss').1
      linarith
  have hbound := shareRatio_ge_and_infoRate_le (hn := by decide) hss (r := (19 : ℝ) / 17)
    (by norm_num) hsr
  simpa [inv_div] using hbound

/-- **Seymour (`'92`) Non-Ideality of the Vámos Matroid:**
No port `vamosPortAccess σ` of the Vámos matroid `V_8` admits an ideal (`shareRatio = 1`)
almost-entropic secret-sharing realization (`h ∈ AlmostEntropicCone 8`), even though every port
is polymatroidally (`κ`-) ideal (`vamosPortAccess_isIdeal_rankVec`) ([Seymour1992]). -/
theorem vamosPortAccess_not_ideal_almostEntropic (σ : Equiv.Perm (Fin 8))
    {h : Finset (Fin 8) → ℝ} (halm : h ∈ AlmostEntropicCone 8) :
    ¬ IsIdealSecretSharing (by decide : 0 < 7) (vamosPortAccess σ) h := fun ⟨hss, hsr⟩ => by
  have hlb := (vamosPortAccess_shareRatio_ge σ halm hss).1
  linarith

variable {Secret : Type u} {Key : Type v} {Share : Fin 7 → Type u}
  [Finite Secret] [∀ i, Fintype (Share i)]

private theorem AccessScheme.exists_large_share_of_ratio_bound {Γ : AccessStructure (Fin 7)}
    {r : ℝ} (hbound : ∀ h ∈ AlmostEntropicCone 8, IsSecretSharingPolymatroid Γ h →
      r ≤ shareRatio (by decide : 0 < 7) h)
    (scheme : AccessScheme Secret Key (Fin 7) Share) (hacc : scheme.access = Γ)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {secretDist : PMF Secret} (hpos : 0 < entropy secretDist) :
    ∃ i : Fin 7, r * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i)) := by
  have hss : IsSecretSharingPolymatroid Γ (scheme.entVec P secretDist) :=
    hacc ▸ scheme.entVec_isSecretSharingPolymatroid hP hpos
  have halm : scheme.entVec P secretDist ∈ AlmostEntropicCone 8 :=
    subset_closure (scheme.entVec_mem_entropicRegion P secretDist)
  have hratio := hbound _ halm hss
  unfold shareRatio at hratio
  rw [scheme.entVec_secret, le_div_iff₀ hpos] at hratio
  obtain ⟨i, hi⟩ := exists_eq_maxShare (by decide : 0 < 7) (scheme.entVec P secretDist)
  exact ⟨i, hratio.trans (hi ▸ scheme.entVec_share_le_log_card P secretDist i)⟩

/-- Concrete `AccessScheme` corollary for every Vámos matroid port `vamosPortAccess σ`
(including `vamosV6Access = vamosPortAccess (Equiv.swap 2 7)`): every finite-alphabet
secret-sharing scheme realizing `vamosPortAccess σ` with a positive-entropy secret prior assigns
some participant a share alphabet satisfying
`(19 / 17) * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i))` ([MetcalfBurton2011],
`arXiv:0809.3010v1`, Section 6, Theorem 9, p. 8, and Section 7, p. 10). -/
theorem AccessScheme.vamosPortAccess_exists_large_share (σ : Equiv.Perm (Fin 8))
    (scheme : AccessScheme Secret Key (Fin 7) Share)
    (hacc : scheme.access = vamosPortAccess σ)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {secretDist : PMF Secret} (hpos : 0 < entropy secretDist) :
    ∃ i : Fin 7, (19 : ℝ) / 17 * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i)) :=
  scheme.exists_large_share_of_ratio_bound
    (fun _ halm hss => (vamosPortAccess_shareRatio_ge σ halm hss).1) hacc hP hpos

/-- Concrete `AccessScheme` corollary for the end Vámos port `vamosV1Access`: every
finite-alphabet secret-sharing scheme realizing `V_1` with a positive-entropy secret prior
assigns some participant a share alphabet satisfying
`(9 / 8) * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i))`. -/
theorem AccessScheme.vamosV1_exists_large_share
    (scheme : AccessScheme Secret Key (Fin 7) Share)
    (hacc : scheme.access = vamosV1Access)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {secretDist : PMF Secret} (hpos : 0 < entropy secretDist) :
    ∃ i : Fin 7, (9 : ℝ) / 8 * entropy secretDist ≤ Real.logb 2 (Fintype.card (Share i)) :=
  scheme.exists_large_share_of_ratio_bound (fun _ halm hss => (vamosV1_shareRatio_ge halm hss).1)
    hacc hP hpos

end AllPortsAndAccessScheme

end Cslib.Crypto.Protocols.SecretSharing
