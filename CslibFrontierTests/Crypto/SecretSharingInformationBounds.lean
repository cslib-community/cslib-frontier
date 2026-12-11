/-
Copyright (c) 2026 Josh Liebow-Feeser, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.InformationBounds
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.VamosLowerBounds
import CslibFrontier.Crypto.Protocols.SecretSharing.VisualCrypto
import CslibFrontier.Probability.Entropy

/-!
# Secret-sharing information bounds, Vamos lower bounds, and visual cryptography tests
-/

set_option linter.privateModule false

/-!
## Secret-Sharing Information-Theoretic Bounds: Client Tests

Exercises the public surface of
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.InformationBounds` on concrete
instances:

1. Concrete `AccessScheme → EntropicRegion` bridge and polymatroidally ideal (`κ`-ideal) unit-share
   bounds on `additiveUniformAccessScheme 1 (ZMod 2)` (2-out-of-2 additive sharing over `ZMod 2`
   with uniform 1-bit secret).
2. Csirmaz's `Ω(n / log n)` lower bound at `d = 2` (`n = 6` participants, `shareRatio ≥ 3/2`)
   both for abstract polymatroids (`csirmaz_shareRatio_lower_bound`) and concrete finite-alphabet
   `AccessScheme`s (`AccessScheme.csirmaz_exists_large_share`).
3. Csirmaz's universal Shannon ceiling (`csirmaz_shannon_upper_bound`) instantiated on the
   nontrivial 3-party additive access structure `additiveAccessStructure 2`.
4. Sub-alphabet `AccessScheme` boundary witness (`ZMod 4` shares for `ZMod 5` secrets forcing
   `sources = ∅` via `card_le_share_of_essential_party` /
   `card_le_share_of_additiveAccessStructure`), uniform additive entropy identities
   (`entropy_additiveUniform_shareDist`, `entropy_additiveUniform_viewDist_of_ne_univ`), and
   `additiveAccessStructure_ne_threshold_of_le` (`m = 2, t = 2`).
-/
namespace CslibFrontierTests.Crypto.SecretSharingInformationBounds

open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF

/-- The 2-out-of-2 uniform additive scheme over `ZMod 2` with a uniform 1-bit secret induces an
ideal secret-sharing polymatroid in `EntropicRegion 3` with unit share entropy and unit rate. -/
example :
    let scheme := additiveUniformAccessScheme 1 (ZMod 2)
    let P : PMF (Fin 1 → ZMod 2) := uniformOfFintype (Fin 1 → ZMod 2)
    let S : PMF (ZMod 2) := uniformOfFintype (ZMod 2)
    let h := scheme.entVec P S
    h ∈ EntropicRegion 3 ∧
      IsIdealSecretSharing (by decide : 0 < 2) scheme.access h ∧
      (∀ i : Fin 2, h {i.castSucc} = 1) ∧
      infoRate (by decide : 0 < 2) h = 1 ∧
      (∀ X : Finset (Fin 2), h (liftPart X) ≤ (X.card : ℝ)) := by
  intro scheme P S h
  have hP : P ∈ scheme.sources := rfl
  have hS : entropy S = 1 := by
    change entropy (uniformOfFintype (ZMod 2)) = 1
    rw [entropy_uniform]
    norm_num [ZMod.card]
  have hsec : h {secretIdx 2} = 1 := by simpa [h] using (scheme.entVec_secret P S).trans hS
  have hpos : 0 < entropy S := by linarith
  have hmem : h ∈ EntropicRegion 3 := scheme.entVec_mem_entropicRegion P S
  have hss : IsSecretSharingPolymatroid scheme.access h :=
    scheme.entVec_isSecretSharingPolymatroid hP hpos
  have hrel : ∀ i : Fin 2, scheme.access.IsRelevant i := fun i => by
    refine ⟨Finset.univ.erase i, ?_, ?_⟩
    · rw [show scheme.access = additiveAccessStructure 1 from rfl,
        additiveAccessStructure_authorized_iff]
      intro heq
      exact Finset.notMem_erase i Finset.univ (heq.symm ▸ Finset.mem_univ i)
    · rw [show scheme.access = additiveAccessStructure 1 from rfl,
        additiveAccessStructure_authorized_iff]
      exact Finset.insert_erase (Finset.mem_univ i)
  have hle1 : maxShare (by decide : 0 < 2) h ≤ 1 := by
    rw [maxShare_le_iff]
    intro i
    have hcard := scheme.entVec_share_le_log_card P S i
    simpa [ZMod.card] using hcard
  have hge1 : 1 ≤ maxShare (by decide : 0 < 2) h := by
    have := secret_le_share_of_relevant hss (hrel 0)
    exact le_trans (by linarith) (single_le_maxShare (by decide : 0 < 2) h 0)
  have hmax : maxShare (by decide : 0 < 2) h = 1 := le_antisymm hle1 hge1
  have hideal : IsIdealSecretSharing (by decide : 0 < 2) scheme.access h := by
    refine ⟨hss, ?_⟩
    unfold shareRatio
    rw [hmax, hsec, div_one]
  exact ⟨hmem, hideal, fun i => (hideal.share_eq_secret_of_relevant (hrel i)).trans hsec,
    hideal.infoRate_eq_one, fun X => by simpa [hsec] using hideal.liftPart_le_card_mul_secret X⟩

/-- Concrete instantiation of Csirmaz's polymatroid lower bound at `d = 2` (`n = 6` participants):
`shareRatio ≥ 3/2` and `infoRate ≤ 2/3`. -/
example {h : Finset (Fin (2 + 2 ^ 2 + 1)) → ℝ}
    (hss : IsSecretSharingPolymatroid (csirmazAccess 2) h) :
    (3 : ℝ) / 2 ≤ shareRatio (by decide : 0 < 2 + 2 ^ 2) h ∧
      infoRate (by decide : 0 < 2 + 2 ^ 2) h ≤ 2 / 3 := by
  simpa using csirmaz_shareRatio_lower_bound (d := 2) (by decide) hss

/-- Concrete `AccessScheme` alphabet corollary of Csirmaz's lower bound at `d = 2`: any scheme
realizing `csirmazAccess 2` with a uniform 1-bit secret (`ZMod 2`) must give some participant a
share alphabet of size at least `2 ^ (3 / 2)` (i.e., `Real.logb 2 card ≥ 3 / 2`). -/
example {Key : Type} {Share : Fin (2 + 2 ^ 2) → Type} [∀ i, Fintype (Share i)]
    (scheme : AccessScheme (ZMod 2) Key (Fin (2 + 2 ^ 2)) Share)
    (hacc : scheme.access = csirmazAccess 2)
    {P : PMF Key} (hP : P ∈ scheme.sources) :
    ∃ i : Fin (2 + 2 ^ 2), (3 : ℝ) / 2 ≤ Real.logb 2 (Fintype.card (Share i)) := by
  have hS : entropy (uniformOfFintype (ZMod 2)) = 1 := by
    rw [entropy_uniform]
    norm_num [ZMod.card]
  obtain ⟨i, hi⟩ :=
    scheme.csirmaz_exists_large_share (by decide : 1 ≤ 2) hacc hP (by linarith : 0 < entropy _)
  refine ⟨i, ?_⟩
  rw [hS, mul_one] at hi
  simpa using hi

/-- Concrete instantiation of Csirmaz's universal Shannon ceiling on the nontrivial 3-party
additive access structure `additiveAccessStructure 2`. -/
example :
    ∃ h : Finset (Fin 4) → ℝ,
      IsSecretSharingPolymatroid (additiveAccessStructure 2) h ∧
      shareRatio (by decide : 0 < 3) h ≤ 3 ∧
      (1 : ℝ) / 3 ≤ infoRate (by decide : 0 < 3) h := by
  have hnt : (additiveAccessStructure 2).IsNontrivial := by
    refine ⟨?_, (additiveAccessStructure_authorized_iff 2 Finset.univ).mpr rfl⟩
    rw [additiveAccessStructure_authorized_iff]
    decide
  simpa using csirmaz_shannon_upper_bound (by decide : 0 < 3) hnt

/-- Explicit sub-alphabet `AccessScheme` (`Secret = ZMod 5`, `Share = ZMod 4`) realizing
`additiveAccessStructure 2` by encoding `s.val` into `(s.val / 2, s.val % 2)`, forcing
`sources = ∅` vacuously. -/
private def subAlphabetAdditiveScheme : AccessScheme (ZMod 5) Unit (Fin 3) (fun _ => ZMod 4) where
  access := additiveAccessStructure 2
  sources := ∅
  share _ s j :=
    if j = 0 then ((s.val / 2 : ℕ) : ZMod 4)
    else if j = 1 then ((s.val % 2 : ℕ) : ZMod 4)
    else 0
  reconstruct s v :=
    if h : (0 : Fin 3) ∈ s ∧ (1 : Fin 3) ∈ s then
      ((2 * (v ⟨0, h.1⟩).val + (v ⟨1, h.2⟩).val : ℕ) : ZMod 5)
    else 0
  correct _ secret s hs := by
    rw [additiveAccessStructure_authorized_iff] at hs
    subst hs
    simp only [Finset.mem_univ, and_self, ↓reduceDIte]
    fin_cases secret <;> rfl
  view_indist _ hP := absurd hP (Set.notMem_empty _)

/-- `subAlphabetAdditiveScheme` witnesses that `sources = ∅` admits a universally correct
sub-alphabet `additiveAccessStructure 2` scheme over `(ZMod 5, ZMod 4)`, whereas any such scheme
(or general essential-party scheme over `(ZMod 5, ZMod 4)`) has `sources = ∅`; by contrast,
`additiveUniformAccessScheme 2 (ZMod 5)` has nonempty sources and attains exact size equality. -/
example :
    subAlphabetAdditiveScheme.access = additiveAccessStructure 2 ∧
    subAlphabetAdditiveScheme.sources = ∅ ∧
    (∀ scheme : AccessScheme (ZMod 5) Unit (Fin 3) (fun _ => ZMod 4),
      scheme.access = additiveAccessStructure 2 → scheme.sources = ∅) ∧
    (∀ scheme : AccessScheme (ZMod 5) Unit (Fin 3) (fun _ => ZMod 4),
      ¬ scheme.access.authorized {0, 1} → scheme.access.authorized (insert 2 {0, 1}) →
        scheme.sources = ∅) ∧
    ((additiveUniformAccessScheme 2 (ZMod 5)).sources.Nonempty ∧
      Fintype.card (ZMod 5) ≤ Fintype.card (ZMod 5) ∧
      Fintype.card (ZMod 5) = 5) := by
  refine ⟨rfl, rfl, fun scheme hacc => ?_, fun scheme hs_priv hs_auth => ?_,
    ⟨_, Set.mem_singleton _⟩,
    card_le_share_of_additiveAccessStructure (additiveUniformAccessScheme 2 (ZMod 5)) rfl
      ⟨_, Set.mem_singleton _⟩ 0, by simp⟩
  · by_contra hne
    have hcard := card_le_share_of_additiveAccessStructure scheme hacc
      (Set.ne_empty_iff_nonempty.mp hne) 0
    simp only [ZMod.card] at hcard
    omega
  · by_contra hne
    obtain ⟨P, hP⟩ := Set.ne_empty_iff_nonempty.mp hne
    have hcard := scheme.card_le_share_of_essential_party hP hs_priv hs_auth
    simp only [ZMod.card] at hcard
    omega

/-- Concrete `3`-of-`3` (`ZMod 5`) threshold separation (`m = 2, t = 2`) and exact additive
Shannon-entropy progression across `∅`, `{1}`, `{0, 1}`, and `shareDist`. -/
example (secret : ZMod 5) :
    additiveAccessStructure 2 ≠ AccessStructure.threshold (Fin 3) 2 ∧
    entropy ((additiveUniformAccessScheme 2 (ZMod 5)).viewDist
        (uniformOfFintype (Fin 2 → ZMod 5)) ∅ secret) = 0 ∧
    entropy ((additiveUniformAccessScheme 2 (ZMod 5)).viewDist
        (uniformOfFintype (Fin 2 → ZMod 5)) {1} secret) + Real.logb 2 5 =
      entropy ((additiveUniformAccessScheme 2 (ZMod 5)).shareDist
        (uniformOfFintype (Fin 2 → ZMod 5)) secret) ∧
    entropy ((additiveUniformAccessScheme 2 (ZMod 5)).viewDist
        (uniformOfFintype (Fin 2 → ZMod 5)) {0, 1} secret) =
      entropy ((additiveUniformAccessScheme 2 (ZMod 5)).shareDist
        (uniformOfFintype (Fin 2 → ZMod 5)) secret) := by
  have hshare : entropy ((additiveUniformAccessScheme 2 (ZMod 5)).shareDist
      (uniformOfFintype (Fin 2 → ZMod 5)) secret) = 2 * Real.logb 2 5 := by
    rw [entropy_additiveUniform_shareDist]
    simp
  refine ⟨additiveAccessStructure_ne_threshold_of_le (m := 2) (t := 2) le_rfl, ?_, ?_, ?_⟩
  · rw [entropy_additiveUniform_viewDist_of_ne_univ 2 (ZMod 5) (s := ∅) (by decide)]
    simp
  · rw [entropy_additiveUniform_viewDist_of_ne_univ 2 (ZMod 5) (s := {1}) (by decide), hshare]
    simp [two_mul]
  · rw [entropy_additiveUniform_viewDist_of_ne_univ 2 (ZMod 5) (s := {0, 1}) (by decide), hshare]
    simp

end CslibFrontierTests.Crypto.SecretSharingInformationBounds

/-!
## Vámos Matroid Secret-Sharing Lower Bounds: Client Tests

Exercises the public surface of
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.VamosLowerBounds`:

1. Non-vacuity and polymatroidal (`κ`-) ideality of both Vámos ports `vamosV1Access` and
   `vamosV6Access`, together with boundary membership checks matching the five circuit non-bases
   of `V_8` (e.g., `{2, 3, 6}` is authorized in `V_1` while `{0, 1, 6}` is unauthorized, and
   `{0, 1, 3}` is authorized in `V_6` while `{0, 1, 4, 5}` is unauthorized).
2. Seymour non-ideality separating `vamosRankVec` (polymatroidally ideal) from
   `AlmostEntropicCone 8` across both ports.
3. Concrete `AccessScheme` share-alphabet lower bounds for 1-bit uniform secrets (`ZMod 2`) on
   `vamosV6Access` (via `AccessScheme.vamosPortAccess_exists_large_share`) and `vamosV1Access`.
-/
namespace CslibFrontierTests.Crypto.SecretSharingVamosLowerBounds

open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF

/-- Boundary coalition checks on `vamosV1Access` and `vamosV6Access` verifying that authorized
and unauthorized 3- and 4-party coalitions match the five circuit non-bases of `V_8`. -/
example :
    vamosV1Access.authorized {2, 3, 6} ∧ ¬ vamosV1Access.authorized {0, 1, 6} ∧
      ¬ vamosV1Access.authorized {0, 1, 2, 3} ∧ vamosV1Access.authorized {0, 1, 2, 6} ∧
    vamosV6Access.authorized {0, 1, 3} ∧ ¬ vamosV6Access.authorized {0, 1, 6} ∧
      ¬ vamosV6Access.authorized {0, 1, 4, 5} ∧ vamosV6Access.authorized {0, 1, 2, 6} := by
  dsimp only [vamosV1Access, vamosV6Access, vamosPortAccess]
  decide

/-- Both Vámos ports are nontrivial and polymatroidally (`κ`-) ideal via `vamosRankVec`, yet
neither admits an ideal almost-entropic realization (Seymour 1992 separation). -/
example :
    vamosV1Access.IsNontrivial ∧ vamosV6Access.IsNontrivial ∧
      IsIdealSecretSharing (by decide : 0 < 7) vamosV1Access vamosRankVec ∧
      IsIdealSecretSharing (by decide : 0 < 7) vamosV6Access
        (fun S => vamosRankVec (S.image (Equiv.swap 2 7))) ∧
      vamosRankVec ∉ AlmostEntropicCone 8 ∧
      (∀ h ∈ AlmostEntropicCone 8, ¬ IsIdealSecretSharing (by decide : 0 < 7) vamosV1Access h) ∧
      (∀ h ∈ AlmostEntropicCone 8, ¬ IsIdealSecretSharing (by decide : 0 < 7) vamosV6Access h) := by
  have h1 : IsIdealSecretSharing (by decide : 0 < 7) vamosV1Access vamosRankVec := by
    simpa using vamosPortAccess_isIdeal_rankVec 1
  have hnot1 : ∀ h ∈ AlmostEntropicCone 8,
      ¬ IsIdealSecretSharing (by decide : 0 < 7) vamosV1Access h :=
    fun _ halm => vamosPortAccess_not_ideal_almostEntropic 1 halm
  exact ⟨vamosPortAccess_isNontrivial 1, vamosPortAccess_isNontrivial (Equiv.swap 2 7),
    h1, vamosPortAccess_isIdeal_rankVec (Equiv.swap 2 7),
    fun halm => hnot1 vamosRankVec halm h1,
    hnot1, fun _ halm => vamosPortAccess_not_ideal_almostEntropic (Equiv.swap 2 7) halm⟩

/-- Concrete `AccessScheme` alphabet lower bound on `V_6` for a uniform 1-bit secret (`ZMod 2`):
some participant must have `Real.logb 2 (Fintype.card (Share i)) ≥ 19 / 17`. -/
example {Key : Type} {Share : Fin 7 → Type} [∀ i, Fintype (Share i)]
    (scheme : AccessScheme (ZMod 2) Key (Fin 7) Share)
    (hacc : scheme.access = vamosV6Access)
    {P : PMF Key} (hP : P ∈ scheme.sources) :
    ∃ i : Fin 7, (19 : ℝ) / 17 ≤ Real.logb 2 (Fintype.card (Share i)) := by
  have hS : entropy (uniformOfFintype (ZMod 2)) = 1 := by
    rw [entropy_uniform]
    norm_num [ZMod.card]
  obtain ⟨i, hi⟩ :=
    scheme.vamosPortAccess_exists_large_share (Equiv.swap 2 7) hacc hP (by linarith : 0 < entropy _)
  refine ⟨i, ?_⟩
  simpa [hS] using hi

/-- Concrete `AccessScheme` alphabet lower bound on `V_1` for a uniform 1-bit secret (`ZMod 2`):
some participant must have `Real.logb 2 (Fintype.card (Share i)) ≥ 9 / 8`. -/
example {Key : Type} {Share : Fin 7 → Type} [∀ i, Fintype (Share i)]
    (scheme : AccessScheme (ZMod 2) Key (Fin 7) Share)
    (hacc : scheme.access = vamosV1Access)
    {P : PMF Key} (hP : P ∈ scheme.sources) :
    ∃ i : Fin 7, (9 : ℝ) / 8 ≤ Real.logb 2 (Fintype.card (Share i)) := by
  have hS : entropy (uniformOfFintype (ZMod 2)) = 1 := by
    rw [entropy_uniform]
    norm_num [ZMod.card]
  obtain ⟨i, hi⟩ :=
    scheme.vamosV1_exists_large_share hacc hP (by linarith : 0 < entropy _)
  refine ⟨i, ?_⟩
  simpa [hS] using hi

end CslibFrontierTests.Crypto.SecretSharingVamosLowerBounds

/-!
## Concrete and Boundary Tests for Naor–Shamir Visual Cryptography

Concrete `stackWeight` evaluations for `twoNScheme` (`(2, 2)` and `(2, 4)`) and `kkScheme`
(`(3, 3)` and `(4, 4)`), and a negative witness showing that equal basis matrices (`S0 = S1`)
cannot satisfy `IsThresholdVisualScheme`.
-/

section

namespace CslibFrontierTests.Crypto.VisualCrypto

open Cslib.Crypto.Protocols.SecretSharing.VisualCrypto

theorem twoNScheme_stackWeight_witness :
    stackWeight Finset.univ (twoNScheme 2).S0 = 1 ∧
      stackWeight Finset.univ (twoNScheme 2).S1 = 2 ∧
      stackWeight ({1, 3} : Finset (Fin 4)) (twoNScheme 4).S0 = 1 ∧
      stackWeight ({1, 3} : Finset (Fin 4)) (twoNScheme 4).S1 = 2 := by
  decide

theorem kkScheme_stackWeight_witness :
    stackWeight Finset.univ (kkScheme 2).S0 = 3 ∧
      stackWeight Finset.univ (kkScheme 2).S1 = 4 ∧
      stackWeight Finset.univ (kkScheme 3).S0 = 7 ∧
      stackWeight Finset.univ (kkScheme 3).S1 = 8 := by
  decide

theorem degenerate_equalBasis_negative_witness :
    ∀ k ≤ 2, ∀ l h : ℕ, ¬ IsThresholdVisualScheme ⟨(twoNScheme 2).S0, (twoNScheme 2).S0⟩ k l h := by
  intro k hk l h hC
  have hw := hC.white_le Finset.univ (by simpa using hk)
  have hb := hC.black_ge Finset.univ (by simpa using hk)
  dsimp only at hw hb
  have hlt := hC.contrast_lt
  omega

end CslibFrontierTests.Crypto.VisualCrypto

end
