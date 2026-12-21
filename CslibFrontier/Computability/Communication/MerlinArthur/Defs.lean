/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Amplification
public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import Mathlib.Tactic.Linarith

/-!
# Merlin–Arthur communication protocols: definitions and basic bridges

This module defines the two-party Merlin–Arthur (`MA`) communication complexity model
[Babai, Frankl and Simon][BabaiFranklSimon1986], together with input pullback (`comap`), Arthur
majority amplification (`amplify`), and embeddings from public-coin randomized (`ofPublicCoin`)
and nondeterministic communication protocols.

## Main definitions

* `Cslib.Communication.MAProtocol`, `.commCost`, `.totalCost`, `.acceptProb`: Merlin–Arthur
  communication protocols, costs, and witness acceptance probabilities.
* `Cslib.Communication.MAProtocol.Solves`, `.SolvesOneSided`: two-sided-error and
  perfect-completeness `MA` correctness predicates.
* `Cslib.Communication.MAProtocol.ecomplexity`, `.ecomplexityOneSided`, `.coEcomplexity`: `MA`,
  `MA₁`, and `coMA` communication complexities.
* `Cslib.Communication.MAProtocol.comap`, `.amplify`, `.ofPublicCoin`: input pullback, Arthur
  amplification, and public-coin embedding.

## Main results

* `Cslib.Communication.MAProtocol.Solves.amplify`: majority amplification of Arthur's verifier
  reduces error `ε ≤ 1 / 2` to `(4 * ε * (1 - ε)) ^ r` at `2 * r` times verifier cost.
* `Cslib.Communication.MAProtocol.ecomplexity_le_publicCoin`: `MA_ε(f) ≤ R^{pub}_ε(f)`.
* `Cslib.Communication.MAProtocol.ecomplexityOneSided_le_nondeterministic_add_two`:
  `MA₁_ε(f) ≤ N¹(f) + 2`.

## References

* [L. Babai, P. Frankl and J. Simon, *Complexity Classes in Communication Complexity Theory*]
  [BabaiFranklSimon1986]
-/

public section

namespace Cslib.Communication

open Probability

/-- A two-party **Merlin–Arthur (`MA`) communication protocol** for inputs `X × Y`: Merlin sends a
`proofBits`-bit witness `w : BitString proofBits`, and Alice and Bob run the public-coin protocol
`verifier w : PublicCoin X Y Bool`. -/
structure MAProtocol (X Y : Type*) where
  /-- Number of bits in Merlin's proof string. -/
  proofBits : ℕ
  /-- Arthur's public-coin verification protocol for each candidate proof `w`. -/
  verifier : BitString proofBits → PublicCoin X Y Bool

namespace MAProtocol

variable {X Y X' Y' : Type*}

/-- Worst-case communication cost of Arthur's verifier across all candidate proofs. -/
@[expose] noncomputable def commCost (M : MAProtocol X Y) : ℕ∞ :=
  ⨆ w : BitString M.proofBits, (M.verifier w).depth

/-- Total Merlin–Arthur communication cost: Merlin's proof length plus Arthur's communication. -/
@[expose] noncomputable def totalCost (M : MAProtocol X Y) : ℕ∞ :=
  (M.proofBits : ℕ∞) + M.commCost

/-- Acceptance probability of `(x, y)` on candidate proof `w`. -/
@[expose] noncomputable def acceptProb (M : MAProtocol X Y) (w : BitString M.proofBits)
    (x : X) (y : Y) : ℝ :=
  ((M.verifier w).toOuterMeasure {p | p.run x y = true}).toReal

/-- `M` solves `f : X → Y → Bool` with two-sided Merlin–Arthur error `ε`: every `1`-input has a
proof accepted with probability at least `1 - ε`, and every `0`-input has every proof accepted with
probability at most `ε`. -/
@[expose] def Solves (M : MAProtocol X Y) (ε : ℝ) (f : X → Y → Bool) : Prop :=
  (∀ x y, f x y = true → ∃ w, 1 - ε ≤ M.acceptProb w x y) ∧
  (∀ x y, f x y = false → ∀ w, M.acceptProb w x y ≤ ε)

/-- `M` solves `f : X → Y → Bool` with one-sided error `ε` (perfect completeness `1` on `1`-inputs
and soundness error at most `ε` on `0`-inputs). -/
@[expose] def SolvesOneSided (M : MAProtocol X Y) (ε : ℝ) (f : X → Y → Bool) : Prop :=
  (∀ x y, f x y = true → ∃ w, M.acceptProb w x y = 1) ∧
  (∀ x y, f x y = false → ∀ w, M.acceptProb w x y ≤ ε)

/-- The bounded-error Merlin–Arthur communication complexity `MA_ε(f)`: least total cost
`proofBits + commCost` over all `MA` protocols solving `f` with error `ε`. -/
@[expose] noncomputable def ecomplexity (ε : ℝ) (f : X → Y → Bool) : ℕ∞ :=
  ⨅ M : {M : MAProtocol X Y // M.Solves ε f}, M.val.totalCost

/-- The one-sided-error (perfect-completeness) Merlin–Arthur communication complexity
`MA₁_ε(f)`. -/
@[expose] noncomputable def ecomplexityOneSided (ε : ℝ) (f : X → Y → Bool) : ℕ∞ :=
  ⨅ M : {M : MAProtocol X Y // M.SolvesOneSided ε f}, M.val.totalCost

/-- The co-Merlin–Arthur communication complexity `coMA_ε(f) := MA_ε(!f)`. -/
@[expose] noncomputable def coEcomplexity (ε : ℝ) (f : X → Y → Bool) : ℕ∞ :=
  ecomplexity ε (fun x y => !f x y)

theorem commCost_le_iff {M : MAProtocol X Y} {c : ℕ∞} :
    M.commCost ≤ c ↔ ∀ w, (M.verifier w).depth ≤ c :=
  iSup_le_iff

theorem depth_verifier_le_commCost (M : MAProtocol X Y) (w : BitString M.proofBits) :
    (M.verifier w).depth ≤ M.commCost :=
  le_iSup (fun w => (M.verifier w).depth) w

theorem acceptProb_nonneg (M : MAProtocol X Y) (w : BitString M.proofBits) (x : X) (y : Y) :
    0 ≤ M.acceptProb w x y :=
  ENNReal.toReal_nonneg

theorem acceptProb_le_one (M : MAProtocol X Y) (w : BitString M.proofBits) (x : X) (y : Y) :
    M.acceptProb w x y ≤ 1 := by
  rw [acceptProb, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)

private theorem acceptProb_eq_one_sub_errorProb_true (M : MAProtocol X Y)
    (w : BitString M.proofBits) (x : X) (y : Y) :
    M.acceptProb w x y =
      1 - PublicCoin.errorProb (M.verifier w) (fun _ _ z => true = z) x y := by
  have hcompl : ({p : Protocol X Y Bool | ¬true = p.run x y}) =
      ({p : Protocol X Y Bool | p.run x y = true})ᶜ := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, eq_comm]
  rw [acceptProb, PublicCoin.errorProb, PMF.errorProb, hcompl,
    PMF.toOuterMeasure_toReal_compl, sub_sub_cancel]

private theorem acceptProb_eq_errorProb_false (M : MAProtocol X Y) (w : BitString M.proofBits)
    (x : X) (y : Y) :
    M.acceptProb w x y = PublicCoin.errorProb (M.verifier w) (fun _ _ z => false = z) x y := by
  rw [acceptProb, PublicCoin.errorProb, PMF.errorProb]
  congr 2
  ext p
  cases p.run x y <;> simp

theorem SolvesOneSided.toSolves {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (hε : 0 ≤ ε) (h : M.SolvesOneSided ε f) : M.Solves ε f :=
  ⟨fun x y hxy => let ⟨w, hw⟩ := h.1 x y hxy; ⟨w, by linarith⟩, h.2⟩

theorem Solves.mono {M : MAProtocol X Y} {ε ε' : ℝ} {f : X → Y → Bool}
    (h : M.Solves ε f) (hε : ε ≤ ε') : M.Solves ε' f :=
  ⟨fun x y hxy => let ⟨w, hw⟩ := h.1 x y hxy; ⟨w, by linarith⟩,
   fun x y hxy w => (h.2 x y hxy w).trans hε⟩

theorem ecomplexity_le_totalCost {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (h : M.Solves ε f) : ecomplexity ε f ≤ M.totalCost :=
  ENat.iInf_subtype_le h

theorem ecomplexityOneSided_le_totalCost {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (h : M.SolvesOneSided ε f) : ecomplexityOneSided ε f ≤ M.totalCost :=
  ENat.iInf_subtype_le h

theorem le_ecomplexity_iff {ε : ℝ} {f : X → Y → Bool} {k : ℕ∞} :
    k ≤ ecomplexity ε f ↔ ∀ M : MAProtocol X Y, M.Solves ε f → k ≤ M.totalCost :=
  ENat.le_iInf_subtype_iff

theorem ecomplexity_le_ecomplexityOneSided {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Bool) :
    ecomplexity ε f ≤ ecomplexityOneSided ε f :=
  ENat.le_iInf_subtype_iff.mpr fun _ h => ecomplexity_le_totalCost (h.toSolves hε)

theorem ecomplexity_anti {ε ε' : ℝ} {f : X → Y → Bool} (hε : ε ≤ ε') :
    ecomplexity ε' f ≤ ecomplexity ε f :=
  le_ecomplexity_iff.mpr fun _ h => ecomplexity_le_totalCost (h.mono hε)

/-- Precompose Alice's input with `φ` and Bob's input with `ψ`. -/
@[expose] noncomputable def comap (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y) :
    MAProtocol X' Y' where
  proofBits := M.proofBits
  verifier w := (M.verifier w).map (Protocol.comap φ ψ)

@[simp] theorem proofBits_comap (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y) :
    (M.comap φ ψ).proofBits = M.proofBits := rfl

theorem commCost_comap_le (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y) :
    (M.comap φ ψ).commCost ≤ M.commCost := by
  refine commCost_le_iff.mpr fun w => ?_
  have hle : PublicCoin.depth ((M.verifier w).map (Protocol.comap φ ψ)) ≤
      PublicCoin.depth (M.verifier w) := by
    refine PublicCoin.depth_le_iff.mpr fun p hp => ?_
    rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨q, hq, rfl⟩
    rw [Protocol.depth_comap]
    exact PublicCoin.depth_le_depth hq
  exact hle.trans (M.depth_verifier_le_commCost w)

theorem totalCost_comap_le (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y) :
    (M.comap φ ψ).totalCost ≤ M.totalCost :=
  add_le_add le_rfl (commCost_comap_le φ ψ M)

@[simp] theorem acceptProb_comap (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y)
    (w : BitString M.proofBits) (x : X') (y : Y') :
    (M.comap φ ψ).acceptProb w x y = M.acceptProb w (φ x) (ψ y) := by
  dsimp only [acceptProb, comap]
  rw [PMF.toOuterMeasure_map_apply]
  congr 2
  ext p
  simp [Protocol.run_comap]

theorem Solves.comap {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (h : M.Solves ε f) (φ : X' → X) (ψ : Y' → Y) :
    (M.comap φ ψ).Solves ε (fun x y => f (φ x) (ψ y)) := by
  refine ⟨fun x y hxy => ?_, fun x y hxy w => ?_⟩
  · obtain ⟨w, hw⟩ := h.1 (φ x) (ψ y) hxy
    exact ⟨w, (acceptProb_comap φ ψ M w x y).symm ▸ hw⟩
  · exact (acceptProb_comap φ ψ M w x y).trans_le (h.2 (φ x) (ψ y) hxy w)

theorem ecomplexity_comap_le (ε : ℝ) (f : X → Y → Bool) (φ : X' → X) (ψ : Y' → Y) :
    ecomplexity ε (fun x y => f (φ x) (ψ y)) ≤ ecomplexity ε f :=
  le_ecomplexity_iff.mpr fun M hM =>
    (ecomplexity_le_totalCost (hM.comap φ ψ)).trans (M.totalCost_comap_le φ ψ)

/-- **Arthur majority amplification**: replace each verifier `M.verifier w` by the strict majority
of `2 * r` independent runs (`PublicCoin.amplify`), keeping Merlin's proof length unchanged. -/
@[expose] noncomputable def amplify (M : MAProtocol X Y) (r : ℕ) : MAProtocol X Y where
  proofBits := M.proofBits
  verifier w := PublicCoin.amplify (M.verifier w) r

@[simp] theorem proofBits_amplify (M : MAProtocol X Y) (r : ℕ) :
    (M.amplify r).proofBits = M.proofBits := rfl

theorem commCost_amplify_le {M : MAProtocol X Y} {c : ℕ} (hM : M.commCost ≤ c) (r : ℕ) :
    (M.amplify r).commCost ≤ 2 * r * c :=
  commCost_le_iff.mpr fun w =>
    PublicCoin.depth_amplify_le ((M.depth_verifier_le_commCost w).trans hM) r

/-- Amplifying Arthur's verifier with `2 * r` independent runs reduces two-sided `MA` error
`ε ≤ 1 / 2` to `(4 * ε * (1 - ε)) ^ r`. -/
theorem Solves.amplify {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (hM : M.Solves ε f) (hε : ε ≤ 1 / 2) (r : ℕ) :
    (M.amplify r).Solves ((4 * ε * (1 - ε)) ^ r) f := by
  constructor
  · intro x y hxy
    obtain ⟨w, hw⟩ := hM.1 x y hxy
    refine ⟨w, ?_⟩
    have hsol : PublicCoin.Solves (M.verifier w) ε (fun _ _ b => true = b) {x} {y} := by
      rintro _ rfl _ rfl
      rw [acceptProb_eq_one_sub_errorProb_true] at hw
      linarith
    have hamp := (PublicCoin.Solves.amplify (f := fun _ _ => true) hsol hε r) x rfl y rfl
    rw [acceptProb_eq_one_sub_errorProb_true (M.amplify r) w x y]
    dsimp only [MAProtocol.amplify]
    linarith
  · intro x y hxy w
    have hsol : PublicCoin.Solves (M.verifier w) ε (fun _ _ b => false = b) {x} {y} := by
      rintro x' hx' y' hy'
      rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy',
        ← acceptProb_eq_errorProb_false M w x y]
      exact hM.2 x y hxy w
    have hamp := (PublicCoin.Solves.amplify (f := fun _ _ => false) hsol hε r) x rfl y rfl
    rw [acceptProb_eq_errorProb_false (M.amplify r) w x y]
    exact hamp

/-- Embed any public-coin protocol as a zero-proof-bit `MAProtocol`. -/
@[expose] noncomputable def ofPublicCoin (μ : PublicCoin X Y Bool) : MAProtocol X Y where
  proofBits := 0
  verifier _ := μ

theorem ecomplexity_le_publicCoin (ε : ℝ) (f : X → Y → Bool) :
    ecomplexity ε f ≤ PublicCoin.ecomplexityFun ε f := by
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  have hsol : (ofPublicCoin μ).Solves ε f := by
    constructor
    · intro x y hxy
      refine ⟨Fin.elim0, ?_⟩
      have h := hμ x trivial y trivial
      rw [acceptProb_eq_one_sub_errorProb_true (ofPublicCoin μ) Fin.elim0 x y]
      have heq : PublicCoin.errorProb μ (fun _ _ z => true = z) x y =
          PublicCoin.errorProb μ (fun x y z => f x y = z) x y := by
        simp [PublicCoin.errorProb, PMF.errorProb, hxy]
      dsimp only [ofPublicCoin]
      rw [heq]
      linarith
    · intro x y hxy _
      have h := hμ x trivial y trivial
      rw [acceptProb_eq_errorProb_false (ofPublicCoin μ) _ x y]
      have heq : PublicCoin.errorProb μ (fun _ _ z => false = z) x y =
          PublicCoin.errorProb μ (fun x y z => f x y = z) x y := by
        simp [PublicCoin.errorProb, PMF.errorProb, hxy]
      dsimp only [ofPublicCoin]
      rw [heq]
      exact h
  have hcost : (ofPublicCoin μ).totalCost ≤ μ.depth := by
    simp only [totalCost, ofPublicCoin, Nat.cast_zero, zero_add]
    exact commCost_le_iff.mpr fun _ => le_rfl
  exact (ecomplexity_le_totalCost hsol).trans hcost

/-- Any nondeterministic `1`-cover by `2 ^ k` rectangles yields a one-sided-error `MA` protocol
with `k` proof bits and `2` communication bits (`MA₁_ε(f) ≤ N¹(f) + 2`). -/
theorem ecomplexityOneSided_le_nondeterministic_add_two {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Bool) :
    ecomplexityOneSided ε f ≤ Nondeterministic.ecomplexityFun true f Set.univ Set.univ + 2 := by
  classical
  cases hN : Nondeterministic.ecomplexityFun true f Set.univ Set.univ using ENat.recTopCoe with
  | top => simp
  | coe k =>
      obtain ⟨cov, hcov_raw⟩ := Nondeterministic.ecomplexityFun_le_iff.mp hN.le
      have hcov_spec := Nondeterministic.isCover_fun_iff.mp hcov_raw
      let proto (w : BitString k) : Protocol X Y Bool :=
        .alice (fun x => decide (x ∈ (cov w).1)) (.output false)
          (.bob (fun y => decide (y ∈ (cov w).2)) (.output false) (.output true))
      let M : MAProtocol X Y := ⟨k, fun w => PMF.pure (proto w)⟩
      have hrun (w : BitString k) (x : X) (y : Y) :
          (proto w).run x y = decide (x ∈ (cov w).1 ∧ y ∈ (cov w).2) := by
        simp only [proto, Protocol.run_alice, Protocol.run_bob, Protocol.run_output]
        by_cases hx : x ∈ (cov w).1 <;> by_cases hy : y ∈ (cov w).2 <;> simp [hx, hy]
      have hsol : M.SolvesOneSided ε f := by
        constructor
        · intro x y hxy
          obtain ⟨w, hx, hy⟩ := hcov_spec.2 x trivial y trivial hxy
          refine ⟨w, ?_⟩
          dsimp only [acceptProb, M]
          rw [PMF.toOuterMeasure_pure_apply]
          have hmem : proto w ∈ {p : Protocol X Y Bool | p.run x y = true} := by
            simp [hrun, hx, hy]
          simp [hmem]
        · intro x y hxy w
          dsimp only [M] at w
          have hnot : ¬(x ∈ (cov w).1 ∧ y ∈ (cov w).2) := by
            rintro ⟨hx, hy⟩
            exact Bool.noConfusion ((hcov_spec.1 w x trivial hx y trivial hy).symm.trans hxy)
          dsimp only [acceptProb, M]
          rw [PMF.toOuterMeasure_pure_apply]
          have hnmem : proto w ∉ {p : Protocol X Y Bool | p.run x y = true} := by
            simp [hrun, hnot]
          simp [hnmem, hε]
      have hdepth (w : BitString k) : (proto w).depth ≤ 2 := by
        simp [proto]
      have hcost : M.totalCost ≤ (k : ℕ∞) + 2 := by
        refine add_le_add le_rfl (commCost_le_iff.mpr fun w => ?_)
        simp only [M, PublicCoin.depth_pure]
        exact Nat.cast_le.mpr (hdepth w)
      exact (ecomplexityOneSided_le_totalCost hsol).trans hcost

theorem ecomplexity_le_nondeterministic_add_two {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Bool) :
    ecomplexity ε f ≤ Nondeterministic.ecomplexityFun true f Set.univ Set.univ + 2 :=
  (ecomplexity_le_ecomplexityOneSided hε f).trans
    (ecomplexityOneSided_le_nondeterministic_add_two hε f)

end MAProtocol

end Cslib.Communication
