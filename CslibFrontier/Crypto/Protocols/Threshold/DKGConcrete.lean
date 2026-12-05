/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Threshold.DKG
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.CloseTo

/-!
# Game-level concrete security and composition for Distributed Key Generation

This module packages the simulation-based DKG security results and non-rushing `Π_sdkg` theorems of
`Cslib.Crypto.Protocols.Threshold.DKG` at the game level
(`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin`), together with
concrete `CloseTo` agreement and conditional downstream DKG composition:

1. **Game-level `ε = 0` simulation security and honest agreement
   (`sdkgStatic_indistinguishableWithin`, `sdkgStatic_disagreement_succWithin`,
   `sdkgNonRushingDisqual_indistinguishableWithin`,
   `sdkgNonRushingDisqual_disagreement_succWithin`)**:
   Game-level `ε = 0` packaging of `sdkgStaticRealExec_eq_idealExecution`,
   `sdkgStatic_perfectlySecure`, `sdkgNonRushingDisqualRealExec_eq_idealExecution`, and
   `sdkgNonRushingDisqual_perfectlySecure` over arbitrary `{Resource, Within}` (no runtime or query
   bounds; computational/ROM unforgeability and key-extraction bounds are out of scope).
2. **Concrete `CloseTo` simulation -> agreement & downstream composition
   (`dkg_indistinguishableWithin_of_closeTo`, `dkg_disagreement_succProbability_le`,
   `dkgPost_indistinguishableWithin_of_reduction_le`)**:
   Any DKG protocol whose real and ideal joint outcomes are concretely `ε n`-close achieves
   `(Within, fun n _ => ε n)` indistinguishability for arbitrary distinguishers, bounds honest
   disagreement by `ε n`, and transfers `(DistWithin, ε)` DKG simulation security to arbitrary
   downstream protocols via explicit reduction resource mapping (`_of_reduction_le`).

Boundary non-vacuity refutations for `Q = ∅` and `g = 0` are checked in
`CslibFrontierTests.Crypto.ConcreteDkgBlindSig`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Attack Game 22.7, Definition 22.16, Theorem 22.12 (`Π_sdkg`; locators as noted in
  `Cslib.Crypto.Protocols.Threshold.DKG`).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.DKG

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open Finset
open scoped ENNReal NNReal

/-! ### 1. Indexed DKG experiments and honest disagreement -/

/-- Real-world DKG Boolean experiment indexed by a distinguisher family `dist`. -/
@[expose] noncomputable def dkgRealGameFam
    {Party PK VK SK : ℕ → Type*} {Adv View : ∀ n, Finset (Party n) → Type*}
    (realExec : ∀ n, RealExecution (Party n) (PK n) (VK n) (SK n) (Adv n) (View n))
    (C : ∀ n, Finset (Party n)) (adv : ∀ n, Adv n (C n))
    (dist : ∀ n, Distinguisher (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n))
    (n : ℕ) : Game :=
  realGame (realExec n) (C n) (adv n) (dist n)

/-- Ideal-world DKG Boolean experiment indexed by a distinguisher family `dist`. -/
@[expose] noncomputable def dkgIdealGameFam
    {Party PK VK SK : ℕ → Type*} {View : ∀ n, Finset (Party n) → Type*}
    (keyGen : ∀ n, IdealKeyGen (Party n) (PK n) (VK n) (SK n))
    (C : ∀ n, Finset (Party n))
    (sim : ∀ n, Simulator (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n))
    (dist : ∀ n, Distinguisher (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n))
    (n : ℕ) : Game :=
  idealGame (keyGen n) (C n) (sim n) (dist n)

/-- Real-world honest-disagreement experiment indexed by an adversary family `adv`. -/
@[expose] noncomputable def dkgDisagreementGameFam
    {Party PK VK SK : ℕ → Type*} {Adv View : ∀ n, Finset (Party n) → Type*}
    [∀ n, DecidableEq (PK n)] [∀ n, DecidableEq (VK n)]
    (realExec : ∀ n, RealExecution (Party n) (PK n) (VK n) (SK n) (Adv n) (View n))
    (C : ∀ n, Finset (Party n))
    (i₁ i₂ : ∀ n, {i : Party n // i ∉ C n})
    (adv : ∀ n, Adv n (C n)) (n : ℕ) : Game :=
  realGame (realExec n) (C n) (adv n) (disagreementDistinguisher (i₁ n) (i₂ n))

/-! ### 2. Game-level `ε = 0` `{Resource, Within}` simulation & agreement for `Π_sdkg` steps -/

/-- Game-level `ε = 0` packaging of `sdkgStaticRealExec_eq_idealExecution`: whenever every `n`
has an honest qualified dealer `hStar n ∈ Q n \ C n` and authorized interpolation set
`(params n).threshold ≤ (L n).card`, `sdkgStaticRealExec` achieves advantage `0` against every
distinguisher family under arbitrary `{Resource, Within}` (no computational/ROM unforgeability or
key extraction is claimed). -/
theorem sdkgStatic_indistinguishableWithin
    {F Party G : ℕ → Type*} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)] [∀ n, DecidableEq (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (g h : ∀ n, G n)
    (Q C L : ∀ n, Finset (Party n)) (hStar : ∀ n, Party n)
    (hhQ : ∀ n, hStar n ∈ Q n) (hhC : ∀ n, hStar n ∉ C n)
    (hL : ∀ n, (params n).threshold ≤ (L n).card)
    (corruptCoins : ∀ n, {j : Party n // j ∈ Q n ∩ C n} → DealerCoins (params n))
    (Within : ℕ → Resource →
      (∀ n, Distinguisher (Party n) (G n) (Party n → G n) (F n)
        (SDKGView (params n) (G n) (Q n) (C n)) (C n)) → Prop) :
    Game.IndistinguishableWithin
      (dkgRealGameFam (fun n => sdkgStaticRealExec (params n) (g n) (h n) (Q n)) C corruptCoins)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C
        (fun n => sdkgStaticSimulator (params n) (g n) (h n) (Q n) (hStar n) (L n)
          (corruptCoins n)))
      Within (fun _ _ => 0) := by
  intro n _ dist _
  exact le_of_eq ((dkgAdvantage_eq_zero_iff (dlKeyGen (params n) (g n))
    (sdkgStaticRealExec (params n) (g n) (h n) (Q n)) (C n) (corruptCoins n)
    (sdkgStaticSimulator (params n) (g n) (h n) (Q n) (hStar n) (L n) (corruptCoins n))).mpr
    (sdkgStaticRealExec_eq_idealExecution (params n) (g n) (h n) (Q n) (C n)
      (hhQ n) (hhC n) (hL n) (corruptCoins n)) (dist n))

/-- Game-level `ε = 0` packaging of `sdkgStatic_perfectlySecure` (`Q = Finset.univ`): under
`(C n).card ≤ (params n).threshold`, honest parties agree with probability `1` (disagreement
probability `0`) for every corrupt adversary family under arbitrary `{Resource, Within}` (no
computational/ROM unforgeability is claimed). -/
theorem sdkgStatic_disagreement_succWithin
    {F Party G : ℕ → Type*} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (G n)]
    (params : ∀ n, Params (F n) (Party n)) (g h : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (hC : ∀ n, (C n).card ≤ (params n).threshold)
    (i₁ i₂ : ∀ n, {i : Party n // i ∉ C n})
    (Within : ℕ → Resource →
      (∀ n, {j : Party n // j ∈ Finset.univ ∩ C n} → DealerCoins (params n)) → Prop) :
    Game.SuccWithin
      (dkgDisagreementGameFam (fun n => sdkgStaticRealExec (params n) (g n) (h n) Finset.univ)
        C i₁ i₂)
      Within (fun _ _ => 0) := by
  intro n _ adv _
  obtain ⟨sim, hzero⟩ := sdkgStatic_perfectlySecure (params n) (g n) (h n) (C n) (hC n) (adv n)
  rw [dkgDisagreementGameFam,
    succProbability_disagreement_eq_dkgAdvantage (dlKeyGen (params n) (g n))
      (sdkgStaticRealExec (params n) (g n) (h n) Finset.univ) (C n) (adv n) sim (i₁ n) (i₂ n)]
  exact le_of_eq (hzero (disagreementDistinguisher (i₁ n) (i₂ n)))

/-- Game-level `ε = 0` packaging of `sdkgNonRushingDisqualRealExec_eq_idealExecution`: under
`g n ≠ 0`, `authorized (params n) (Finset.univ \ C n)`, and `hStar n ∉ C n`,
`sdkgNonRushingDisqualRealExec` achieves advantage `0` against every distinguisher family under
arbitrary `{Resource, Within}` (computational/ROM unforgeability & key extraction out of scope). -/
theorem sdkgNonRushingDisqual_indistinguishableWithin
    {F Party G : ℕ → Type*} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)] [∀ n, DecidableEq (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (h : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (hC : ∀ n, authorized (params n) (Finset.univ \ C n))
    (hStar : ∀ n, Party n) (hhC : ∀ n, hStar n ∉ C n)
    (corruptMsgs : ∀ n, {j : Party n // j ∈ C n} → DealerMessages (params n) (G n))
    (Within : ℕ → Resource →
      (∀ n, Distinguisher (Party n) (G n) (Party n → G n) (F n)
        (SDKGNonRushingDisqualFullView (params n) (G n) (C n)) (C n)) → Prop) :
    Game.IndistinguishableWithin
      (dkgRealGameFam (fun n => sdkgNonRushingDisqualRealExec (params n) (g n) (h n)) C
        corruptMsgs)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C
        (fun n => sdkgNonRushingDisqualSimulator (params n) (g n) (h n) (hStar n)
          (corruptMsgs n)))
      Within (fun _ _ => 0) := by
  intro n _ dist _
  exact le_of_eq ((dkgAdvantage_eq_zero_iff (dlKeyGen (params n) (g n))
    (sdkgNonRushingDisqualRealExec (params n) (g n) (h n)) (C n) (corruptMsgs n)
    (sdkgNonRushingDisqualSimulator (params n) (g n) (h n) (hStar n) (corruptMsgs n))).mpr
    (sdkgNonRushingDisqualRealExec_eq_idealExecution (params n) (hg n) (h n) (C n) (hC n)
      (hhC n) (corruptMsgs n)) (dist n))

/-- Game-level `ε = 0` packaging of `sdkgNonRushingDisqual_perfectlySecure`: under `g n ≠ 0` and
an honest majority `2 * (params n).threshold < Fintype.card (Party n)`, honest parties agree with
probability `1` (`Game.SuccWithin` `0`) for every corrupt message schedule `adv` with
`(C n).card ≤ (params n).threshold` under arbitrary `{Resource, Within}` (no computational/ROM
unforgeability is claimed). -/
theorem sdkgNonRushingDisqual_disagreement_succWithin
    {F Party G : ℕ → Type*} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (G n)]
    (params : ∀ n, Params (F n) (Party n)) (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (h : ∀ n, G n)
    (hn : ∀ n, 2 * (params n).threshold < Fintype.card (Party n))
    (C : ∀ n, Finset (Party n)) (hC : ∀ n, (C n).card ≤ (params n).threshold)
    (i₁ i₂ : ∀ n, {i : Party n // i ∉ C n})
    (Within : ℕ → Resource →
      (∀ n, {j : Party n // j ∈ C n} → DealerMessages (params n) (G n)) → Prop) :
    Game.SuccWithin
      (dkgDisagreementGameFam (fun n => sdkgNonRushingDisqualRealExec (params n) (g n) (h n))
        C i₁ i₂)
      Within (fun _ _ => 0) := by
  intro n _ adv _
  obtain ⟨sim, hzero⟩ :=
    sdkgNonRushingDisqual_perfectlySecure (params n) (hg n) (h n) (hn n) (C n) (hC n) (adv n)
  rw [dkgDisagreementGameFam,
    succProbability_disagreement_eq_dkgAdvantage (dlKeyGen (params n) (g n))
      (sdkgNonRushingDisqualRealExec (params n) (g n) (h n)) (C n) (adv n) sim (i₁ n) (i₂ n)]
  exact le_of_eq (hzero (disagreementDistinguisher (i₁ n) (i₂ n)))

/-! ### 3. Concrete `CloseTo` transfer and downstream DKG composition -/

/-- Any DKG protocol whose real and ideal joint outcome distributions are concretely `(ε n)`-close
satisfies `Game.IndistinguishableWithin` with bound `ε n` under arbitrary `{Resource, Within}`. -/
theorem dkg_indistinguishableWithin_of_closeTo
    {Party PK VK SK : ℕ → Type} {Adv View : ∀ n, Finset (Party n) → Type} {Resource : Type*}
    (keyGen : ∀ n, IdealKeyGen (Party n) (PK n) (VK n) (SK n))
    (realExec : ∀ n, RealExecution (Party n) (PK n) (VK n) (SK n) (Adv n) (View n))
    (C : ∀ n, Finset (Party n)) (adv : ∀ n, Adv n (C n))
    (sim : ∀ n, Simulator (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n))
    (ε : ℕ → ℝ≥0)
    (hclose : ∀ n, CloseTo (realExec n (C n) (adv n)) (idealExecution (keyGen n) (C n) (sim n))
      (ε n))
    (Within : ℕ → Resource →
      (∀ n, Distinguisher (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n)) → Prop) :
    Game.IndistinguishableWithin (dkgRealGameFam realExec C adv)
      (dkgIdealGameFam keyGen C sim) Within (fun n _ => ε n) := by
  intro n _ dist _
  exact Game.advantage_bind_le_of_closeTo (hclose n) (dist n)

/-- Concrete `(Within, ε)` DKG simulation security upper-bounds the real honest-disagreement
probability whenever `disagreementDistinguisher (i₁ n) (i₂ n)` satisfies `Within n r`. -/
theorem dkg_disagreement_succProbability_le
    {Party PK VK SK : ℕ → Type*} {Adv View : ∀ n, Finset (Party n) → Type*}
    {Resource : Type*} [∀ n, DecidableEq (PK n)] [∀ n, DecidableEq (VK n)]
    {keyGen : ∀ n, IdealKeyGen (Party n) (PK n) (VK n) (SK n)}
    {realExec : ∀ n, RealExecution (Party n) (PK n) (VK n) (SK n) (Adv n) (View n)}
    {C : ∀ n, Finset (Party n)} {adv : ∀ n, Adv n (C n)}
    {sim : ∀ n, Simulator (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n)}
    {Within : ℕ → Resource →
      (∀ n, Distinguisher (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsim : Game.IndistinguishableWithin (dkgRealGameFam realExec C adv)
      (dkgIdealGameFam keyGen C sim) Within ε)
    (i₁ i₂ : ∀ n, {i : Party n // i ∉ C n}) (r : ℕ → Resource)
    (hdis : ∀ n, Within n (r n) (fun k => disagreementDistinguisher (i₁ k) (i₂ k))) (n : ℕ) :
    Game.succProbability
        (realGame (realExec n) (C n) (adv n) (disagreementDistinguisher (i₁ n) (i₂ n))) ≤
      ε n (r n) := by
  rw [succProbability_disagreement_eq_dkgAdvantage (keyGen n) (realExec n) (C n) (adv n) (sim n)]
  exact hsim n (r n) (fun k => disagreementDistinguisher (i₁ k) (i₂ k)) (hdis n)

/-- Downstream protocol experiment running `post A n` on the real DKG outcome. -/
@[expose] noncomputable def dkgPostRealGame
    {Party PK VK SK TargetAdversary : Type*} {Adv View : Finset Party → Type*}
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party) (adv : Adv C)
    (post : TargetAdversary → ℕ → JointOutcome Party PK VK SK (View C) C → PMF Bool)
    (A : TargetAdversary) (n : ℕ) : Game :=
  (realExec C adv).bind (post A n)

/-- Downstream protocol experiment running `post A n` on the ideal DKG outcome. -/
@[expose] noncomputable def dkgPostIdealGame
    {Party PK VK SK TargetAdversary : Type*} {View : Finset Party → Type*}
    (keyGen : IdealKeyGen Party PK VK SK) (C : Finset Party)
    (sim : Simulator Party PK VK SK (View C) C)
    (post : TargetAdversary → ℕ → JointOutcome Party PK VK SK (View C) C → PMF Bool)
    (A : TargetAdversary) (n : ℕ) : Game :=
  (idealExecution keyGen C sim).bind (post A n)

/-- Conditional reduction step helper (`_of_reduction_le`): any concrete `(DistWithin, ε)` DKG
simulation bound transfers to any downstream post-DKG game `(dkgPostRealGame, dkgPostIdealGame)`
under an explicit target-to-DKG distinguisher resource map `hwithin`. -/
theorem dkgPost_indistinguishableWithin_of_reduction_le
    {Party PK VK SK TargetAdversary DistResource TargetResource : Type*}
    {Adv View : Finset Party → Type*}
    {keyGen : IdealKeyGen Party PK VK SK}
    {realExec : RealExecution Party PK VK SK Adv View}
    {C : Finset Party} {adv : Adv C}
    {sim : Simulator Party PK VK SK (View C) C}
    {post : TargetAdversary → ℕ → JointOutcome Party PK VK SK (View C) C → PMF Bool}
    {DistWithin : ℕ → DistResource →
      (ℕ → Distinguisher Party PK VK SK (View C) C) → Prop}
    {TargetWithin : ℕ → TargetResource → TargetAdversary → Prop}
    {ε : ℕ → DistResource → ℝ≥0}
    (hsim : Game.IndistinguishableWithin
      (dkgRealGameFam (fun _ => realExec) (fun _ => C) (fun _ => adv))
      (dkgIdealGameFam (fun _ => keyGen) (fun _ => C) (fun _ => sim))
      DistWithin ε)
    (mapRes : ℕ → TargetResource → DistResource)
    (hwithin : ∀ n r A, TargetWithin n r A → DistWithin n (mapRes n r) (post A)) :
    Game.IndistinguishableWithin
      (dkgPostRealGame realExec C adv post)
      (dkgPostIdealGame keyGen C sim post)
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r A hA
  exact hsim n (mapRes n r) (post A) (hwithin n r A hA)

end Cslib.Crypto.Protocols.Threshold.DKG
