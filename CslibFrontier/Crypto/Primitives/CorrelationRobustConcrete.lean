/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.CorrelationRobust
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security Transfers, One-Query Uniformity, and Separations for Correlation Robustness

Provides concrete structural equivalences (`mapHash`, `mapAdversary`, `projAdversary`), key-shift
`Game.IndistinguishableWithin` invariance, exact `1`-query bijective security, and sharp computable
`0`-coin distinguisher separations for finite correlation-robust hash families
(`Cslib.Crypto.CorrelationRobust`, `#4088`).

## Main definitions

* `Cslib.Crypto.CorrelationRobust.mapHash`,
  `Cslib.Crypto.CorrelationRobust.mapAdversary`: domain and codomain reparametrization of
  families along `eK : K ≃+ K'` and per-coordinate output bijections `eL : Fin m → (L ≃ L')`.
* `Cslib.Crypto.CorrelationRobust.projAdversary`: restriction of an `m₁`-query distinguisher to
  an `m₂`-query distinguisher along an embedding `ι : Fin m₁ ↪ Fin m₂`.
* `Cslib.Crypto.CorrelationRobust.constDistinguisher`,
  `Cslib.Crypto.CorrelationRobust.smallImageDistinguisher`: computable `0`-coin distinguishers
  breaking constant and small-image coordinate hashes.
* `Cslib.Crypto.CorrelationRobust.affineDiffDistinguisher`: computable `2`-query `0`-coin
  distinguisher breaking additive/affine families `x ↦ φ x + c` (including `id`).
* `Cslib.Crypto.CorrelationRobust.sameInputEqOutputDistinguisher`: computable `2`-query `0`-coin
  collision distinguisher testing `(t 0 = t 1 ∧ y 0 = y 1)` against `H 0 = H 1`.

## Main results

* `Cslib.Crypto.CorrelationRobust.realGame_mapHash`,
  `Cslib.Crypto.CorrelationRobust.idealGame_mapAdversary`,
  `Cslib.Crypto.CorrelationRobust.advantage_mapHash_eq`: zero-loss domain/codomain advantage
  preservation.
* `Cslib.Crypto.CorrelationRobust.realGame_projAdversary`,
  `Cslib.Crypto.CorrelationRobust.idealGame_projAdversary`,
  `Cslib.Crypto.CorrelationRobust.advantage_projAdversary`: zero-loss query-embedding advantage
  restriction.
* `Cslib.Crypto.CorrelationRobust.realGame_add_const`,
  `Cslib.Crypto.CorrelationRobust.indistinguishableWithin_add_const`: zero-loss common key-shift
  invariance over arbitrary finite `[AddGroup K]`.
* `Cslib.Crypto.CorrelationRobust.realGame_oneQuery_eq_idealGame_of_bijective`,
  `Cslib.Crypto.CorrelationRobust.indistinguishableWithin_oneQuery_of_bijective`: unconditional
  `0`-advantage concrete correlation robustness for any `1`-query bijective family (including `id`).
* `Cslib.Crypto.CorrelationRobust.advantage_const_eq`,
  `Cslib.Crypto.CorrelationRobust.advantage_smallImage_eq`: exact `1 - |L|⁻¹` and `1 - |S| / |L|`
  advantages for constant and small-image coordinate hashes.
* `Cslib.Crypto.CorrelationRobust.advantage_affineDiff_eq`: exact `1 - |L|⁻¹` `2`-query break on
  affine/additive families (separating `m = 1` vs `m ≥ 2` on bijections `id`).
* `Cslib.Crypto.CorrelationRobust.advantage_sameHash_eq`: exact `(|L| - 1) / (|K| * |L|)`
  collision advantage against every single-function family `H 0 = H 1`.

## References

* [Y. Ishai, J. Kilian, K. Nissim, E. Petrank, *Extending Oblivious Transfers
  Efficiently*][IshaiKilianNissimPetrank2003], §5, Definition 1.
-/

public section

namespace Cslib.Crypto.CorrelationRobust

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

section StructuralTransfers

/-- Reparametrize a hash family `H : Fin m → K → L` along an additive equivalence `eK : K ≃+ K'`
and per-coordinate output equivalences `eL : Fin m → (L ≃ L')`. -/
@[expose] def mapHash {m : ℕ} {K K' L L' : Type} [Add K] [Add K']
    (eK : K ≃+ K') (eL : Fin m → (L ≃ L')) (H : Fin m → K → L) : Fin m → K' → L' :=
  fun j x => eL j (H j (eK.symm x))

/-- Pull back a distinguisher `A : Adversary m K L` along `eK : K ≃+ K'` and
`eL : Fin m → (L ≃ L')`. -/
@[expose] def mapAdversary {m : ℕ} {K K' L L' : Type} [Add K] [Add K']
    (eK : K ≃+ K') (eL : Fin m → (L ≃ L')) (A : Adversary m K L) : Adversary m K' L' :=
  fun p => A (eK.symm ∘ p.1, fun j => (eL j).symm (p.2 j))

/-- Evaluating `mapAdversary eK eL A` in `realGame (mapHash eK eL H)` agrees exactly with
evaluating `A` in `realGame H`. -/
theorem realGame_mapHash {m : ℕ} {K K' L L' : Type}
    [Fintype K] [Nonempty K] [Add K] [Fintype K'] [Nonempty K'] [Add K']
    (eK : K ≃+ K') (eL : Fin m → (L ≃ L')) (H : Fin m → K → L) (A : Adversary m K L) :
    realGame (mapHash eK eL H) (mapAdversary eK eL A) = realGame H A := by
  simp only [realGame, mapHash, mapAdversary, pmf_norm, ProbComp.eval_uniform]
  have heq : ∀ s' : K',
      ((PMF.uniformOfFintype (Fin m → K')).bind fun t' =>
        ProbComp.eval (A (fun x => eK.symm (t' x),
          fun j => (eL j).symm (eL j (H j (eK.symm (t' j + s'))))))) =
      ((PMF.uniformOfFintype (Fin m → K)).bind fun t =>
        ProbComp.eval (A (t, fun j => H j (t j + eK.symm s')))) := fun s' => by
    let ePi : (Fin m → K') ≃ (Fin m → K) := Equiv.piCongrRight fun _ => eK.symm.toEquiv
    relabel_uniform ePi with t'
    simp only [ePi, Equiv.piCongrRight_apply, Equiv.symm_apply_apply, map_add]
    rfl
  simp_rw [heq]
  relabel_uniform eK.symm.toEquiv with s'

/-- Evaluating `mapAdversary eK eL A` in `idealGame` agrees exactly with `idealGame A`. -/
theorem idealGame_mapAdversary {m : ℕ} {K K' L L' : Type} [Add K] [Add K']
    [Fintype K] [Nonempty K] [Fintype K'] [Nonempty K']
    [Fintype L] [Nonempty L] [Fintype L'] [Nonempty L']
    (eK : K ≃+ K') (eL : Fin m → (L ≃ L')) (A : Adversary m K L) :
    idealGame (mapAdversary eK eL A) = idealGame A := by
  simp only [idealGame, mapAdversary, pmf_norm, ProbComp.eval_uniform]
  let ePiK : (Fin m → K') ≃ (Fin m → K) := Equiv.piCongrRight fun _ => eK.symm.toEquiv
  let ePiL : (Fin m → L') ≃ (Fin m → L) := Equiv.piCongrRight fun j => (eL j).symm
  have heq : ∀ t' : Fin m → K',
      ((PMF.uniformOfFintype (Fin m → L')).bind fun u' =>
        ProbComp.eval (A (fun x => eK.symm (t' x), fun j => (eL j).symm (u' j)))) =
      ((PMF.uniformOfFintype (Fin m → L)).bind fun u =>
        ProbComp.eval (A (ePiK t', u))) := fun t' => by
    relabel_uniform ePiL with u'
  simp_rw [heq]
  relabel_uniform ePiK with t'

/-- `mapAdversary` preserves correlation-robustness advantage exactly. -/
theorem advantage_mapHash_eq {m : ℕ} {K K' L L' : Type}
    [Fintype K] [Nonempty K] [Add K] [Fintype K'] [Nonempty K'] [Add K']
    [Fintype L] [Nonempty L] [Fintype L'] [Nonempty L']
    (eK : K ≃+ K') (eL : Fin m → (L ≃ L')) (H : Fin m → K → L) (A : Adversary m K L) :
    advantage (mapHash eK eL H) (mapAdversary eK eL A) = advantage H A := by
  rw [advantage, advantage, realGame_mapHash, idealGame_mapAdversary]

/-- Lift an `m₁`-query adversary along a coordinate embedding `ι : Fin m₁ ↪ Fin m₂` by restricting
`(t, y)` to `(t ∘ ι, y ∘ ι)`. -/
@[expose] def projAdversary {m₁ m₂ : ℕ} {K L : Type} (ι : Fin m₁ ↪ Fin m₂)
    (A : Adversary m₁ K L) : Adversary m₂ K L :=
  fun p => A (p.1 ∘ ι, p.2 ∘ ι)

/-- Real-game restriction along `ι`: `realGame H (projAdversary ι A) = realGame (H ∘ ι) A`. -/
theorem realGame_projAdversary {m₁ m₂ : ℕ} {K L : Type} [Fintype K] [Nonempty K] [Add K]
    (ι : Fin m₁ ↪ Fin m₂) (H : Fin m₂ → K → L) (A : Adversary m₁ K L) :
    realGame H (projAdversary ι A) = realGame (fun j => H (ι j)) A := by
  simp only [realGame, projAdversary, pmf_norm, ProbComp.eval_uniform]
  refine congrArg (PMF.uniformOfFintype K).bind (funext fun s => ?_)
  rw [← uniformOfFintype_pi_map_comp_embedding (α := K) ι, PMF.bind_map]
  rfl

/-- Ideal-game restriction along `ι`: `idealGame (projAdversary ι A) = idealGame A`. -/
theorem idealGame_projAdversary {m₁ m₂ : ℕ} {K L : Type}
    [Fintype K] [Nonempty K] [Fintype L] [Nonempty L]
    (ι : Fin m₁ ↪ Fin m₂) (A : Adversary m₁ K L) :
    idealGame (projAdversary ι A) = idealGame A := by
  simp only [idealGame, projAdversary, pmf_norm, ProbComp.eval_uniform]
  have hinner : ∀ t : Fin m₂ → K,
      ((PMF.uniformOfFintype (Fin m₂ → L)).bind fun u =>
        ProbComp.eval (A (fun x => t (ι x), fun x => u (ι x)))) =
      ((PMF.uniformOfFintype (Fin m₁ → L)).bind fun u' =>
        ProbComp.eval (A (t ∘ ι, u'))) := fun t => by
    rw [← uniformOfFintype_pi_map_comp_embedding (α := L) ι, PMF.bind_map]
    rfl
  simp_rw [hinner]
  rw [← uniformOfFintype_pi_map_comp_embedding (α := K) ι, PMF.bind_map]
  rfl

/-- Correlation-robustness advantage of `projAdversary ι A` on `H` equals `A`'s advantage on
the subfamily `fun j => H (ι j)`. -/
theorem advantage_projAdversary {m₁ m₂ : ℕ} {K L : Type}
    [Fintype K] [Nonempty K] [Add K] [Fintype L] [Nonempty L]
    (ι : Fin m₁ ↪ Fin m₂) (H : Fin m₂ → K → L) (A : Adversary m₁ K L) :
    advantage H (projAdversary ι A) = advantage (fun j => H (ι j)) A := by
  rw [advantage, advantage, realGame_projAdversary, idealGame_projAdversary]

/-- Key-shift invariance: shifting all queries of `H` by a fixed `c : K` preserves
`realGame` identically. -/
theorem realGame_add_const {m : ℕ} {K L : Type} [AddGroup K] [Fintype K] [Nonempty K]
    (H : Fin m → K → L) (c : K) (A : Adversary m K L) :
    realGame (fun j x => H j (x + c)) A = realGame H A := by
  simp only [realGame, pmf_norm, ProbComp.eval_uniform]
  relabel_uniform (Equiv.addRight c) with s
  simp [Equiv.addRight, add_assoc]

/-- Common key-shift invariance preserves concrete `Game.IndistinguishableWithin`. -/
theorem indistinguishableWithin_add_const {Resource : Type*} {m : ℕ → ℕ} {K L : ℕ → Type}
    [∀ k, AddGroup (K k)] [∀ k, Fintype (K k)] [∀ k, Nonempty (K k)]
    [∀ k, Fintype (L k)] [∀ k, Nonempty (L k)]
    (H : ∀ k, Fin (m k) → K k → L k) (c : ∀ k, K k)
    (Within : ℕ → Resource → (∀ k, Adversary (m k) (K k) (L k)) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hsec : Game.IndistinguishableWithin (fun A k => realGame (H k) (A k))
      (fun A k => idealGame (A k)) Within ε) :
    Game.IndistinguishableWithin
      (fun A k => realGame (fun j x => H k j (x + c k)) (A k))
      (fun A k => idealGame (A k)) Within ε := by
  intro k r A hA
  change advantage (fun j x => H k j (x + c k)) (A k) ≤ ε k r
  rw [advantage, realGame_add_const (H k) (c k) (A k)]
  exact hsec k r A hA

end StructuralTransfers

section OneQuerySecurity

/-- **Exact `1`-query bijective uniformity:** when `m = 1` and `H 0` is a bijection, `realGame H A`
is identically equal to `idealGame A` for every adversary `A` (even computationally unbounded). -/
theorem realGame_oneQuery_eq_idealGame_of_bijective {K L : Type}
    [AddGroup K] [Fintype K] [Nonempty K] [Fintype L] [Nonempty L]
    (H : Fin 1 → K → L) (hbij : Function.Bijective (H 0)) (A : Adversary 1 K L) :
    realGame H A = idealGame A := by
  simp only [realGame, idealGame, pmf_norm, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.uniformOfFintype (Fin 1 → K)).bind (funext fun t => ?_)
  have hbijFn : Function.Bijective (fun s : K => fun j : Fin 1 => H j (t j + s)) := by
    let eShift : K ≃ K := Equiv.addLeft (t 0)
    let eH : K ≃ L := Equiv.ofBijective (H 0) hbij
    let ePi : L ≃ (Fin 1 → L) := (Equiv.funUnique (Fin 1) L).symm
    have heq : (fun s : K => fun j : Fin 1 => H j (t j + s)) = fun s => ePi (eH (eShift s)) := by
      ext s j
      fin_cases j
      rfl
    rw [heq]
    exact ePi.bijective.comp (eH.bijective.comp eShift.bijective)
  exact uniformOfFintype_bind_bijective hbijFn fun _ => rfl

/-- **Unconditional `0`-advantage concrete `1`-query security** for every bijective family
`H : ∀ k, Fin 1 → K k → L k` (e.g. `fun _ x => x`), uniformly across `{Resource} {Within}`. -/
theorem indistinguishableWithin_oneQuery_of_bijective {Resource : Type*} {K L : ℕ → Type}
    [∀ k, AddGroup (K k)] [∀ k, Fintype (K k)] [∀ k, Nonempty (K k)]
    [∀ k, Fintype (L k)] [∀ k, Nonempty (L k)]
    (H : ∀ k, Fin 1 → K k → L k) (hbij : ∀ k, Function.Bijective (H k 0))
    (Within : ℕ → Resource → (∀ k, Adversary 1 (K k) (L k)) → Prop) :
    Game.IndistinguishableWithin (fun A k => realGame (H k) (A k))
      (fun A k => idealGame (A k)) Within (fun _ _ => 0) := by
  intro k _ A _
  change advantage (H k) (A k) ≤ 0
  rw [advantage, realGame_oneQuery_eq_idealGame_of_bijective (H k) (hbij k) (A k),
    Game.advantage_self]

end OneQuerySecurity

section ComputableSeparations

/-- Computable `0`-coin distinguisher checking whether the first output equals `y₀`. -/
@[expose] def constDistinguisher {m : ℕ} (K : Type) {L : Type} [DecidableEq L] (y₀ : L) :
    Adversary (m + 1) K L :=
  fun p => pure (decide (p.2 0 = y₀))

/-- Computable `0`-coin distinguisher checking whether the first output lies in a subset `S`. -/
@[expose] def smallImageDistinguisher {m : ℕ} (K : Type) {L : Type} [DecidableEq L]
    (S : Finset L) : Adversary (m + 1) K L :=
  fun p => pure (decide (p.2 0 ∈ S))

/-- Computable `2`-query `0`-coin distinguisher checking `y 0 - y 1 = φ (t 0 - t 1) + d`. -/
@[expose] def affineDiffDistinguisher {m : ℕ} {K L : Type} [Sub K] [Add L] [Sub L] [DecidableEq L]
    (φ : K → L) (d : L) : Adversary (m + 2) K L :=
  fun p => pure (decide (p.2 0 - p.2 1 = φ (p.1 0 - p.1 1) + d))

/-- Computable `2`-query `0`-coin collision distinguisher checking `(t 0 = t 1 ∧ y 0 = y 1)`. -/
@[expose] def sameInputEqOutputDistinguisher {m : ℕ} {K L : Type} [DecidableEq K] [DecidableEq L] :
    Adversary (m + 2) K L :=
  fun p => pure (decide (p.1 0 = p.1 1 ∧ p.2 0 = p.2 1))

private theorem uniformOfFintype_pi_zero {m : ℕ} {L β : Type} [Fintype L] [Nonempty L]
    (f : L → PMF β) :
    ((PMF.uniformOfFintype (Fin (m + 1) → L)).bind fun u => f (u 0)) =
      (PMF.uniformOfFintype L).bind f := by
  rw [← uniformOfFintype_pi_map_eval (π := fun (_ : Fin (m + 1)) => L) 0, PMF.bind_map]
  rfl

/-- **Constant-coordinate exact advantage:** whenever `H 0` always outputs `y₀`,
`constDistinguisher` achieves exact advantage `1 - |L|⁻¹`. -/
theorem advantage_const_eq {m : ℕ} {K L : Type}
    [Fintype K] [Nonempty K] [Add K] [Fintype L] [Nonempty L] [DecidableEq L]
    (H : Fin (m + 1) → K → L) (y₀ : L) (hconst : ∀ x : K, H 0 x = y₀) :
    advantage H (constDistinguisher K y₀) = 1 - (Fintype.card L : ℝ≥0)⁻¹ := by
  have hreal : realGame H (constDistinguisher K y₀) = PMF.pure true := by
    simp only [realGame, constDistinguisher, hconst, decide_true, pmf_norm, ProbComp.eval_uniform,
      PMF.bind_const]
  have heval : idealGame (constDistinguisher (m := m) K y₀) =
      (PMF.uniformOfFintype L).bind fun y => PMF.pure (decide (y = y₀)) := by
    simp only [idealGame, constDistinguisher, pmf_norm, ProbComp.eval_uniform]
    simp_rw [uniformOfFintype_pi_zero (fun y => PMF.pure (decide (y = y₀))), PMF.bind_const]
  have hprob : (idealGame (constDistinguisher (m := m) K y₀)) true = (Fintype.card L : ℝ≥0∞)⁻¹ := by
    rw [heval, bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply]
  have hideal : Game.succProbability (idealGame (constDistinguisher (m := m) K y₀)) =
      (Fintype.card L : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hprob
  rw [advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- **Small-image concrete exact advantage:** whenever `H 0` takes values inside `S : Finset L`,
`smallImageDistinguisher` achieves exact advantage `1 - |S| / |L|`. -/
theorem advantage_smallImage_eq {m : ℕ} {K L : Type}
    [Fintype K] [Nonempty K] [Add K] [Fintype L] [Nonempty L] [DecidableEq L]
    (H : Fin (m + 1) → K → L) (S : Finset L) (himg : ∀ x : K, H 0 x ∈ S) :
    advantage H (smallImageDistinguisher K S) =
      1 - (S.card : ℝ≥0) / (Fintype.card L : ℝ≥0) := by
  have hreal : realGame H (smallImageDistinguisher K S) = PMF.pure true := by
    simp only [realGame, smallImageDistinguisher, himg, decide_true, pmf_norm,
      ProbComp.eval_uniform, PMF.bind_const]
  have heval : idealGame (smallImageDistinguisher (m := m) K S) =
      (PMF.uniformOfFintype L).bind fun y => PMF.pure (decide (y ∈ S)) := by
    simp only [idealGame, smallImageDistinguisher, pmf_norm, ProbComp.eval_uniform]
    simp_rw [uniformOfFintype_pi_zero (fun y => PMF.pure (decide (y ∈ S))), PMF.bind_const]
  have hprob : (idealGame (smallImageDistinguisher (m := m) K S)) true =
      (S.card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ := by
    rw [heval, bind_pure_decide_apply_true, toOuterMeasure_uniformOfFintype]
    have hfilt : Finset.univ.filter (fun x : L => x ∈ ({y : L | y ∈ S} : Set L)) = S := by
      ext x
      simp
    rw [hfilt]
  have hideal : Game.succProbability (idealGame (smallImageDistinguisher (m := m) K S)) =
      (S.card : ℝ≥0) / (Fintype.card L : ℝ≥0) := by
    rw [div_eq_mul_inv]
    ennreal_to_nnreal [Game.succProbability] using hprob
  rw [advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

private theorem uniformOfFintype_pi_two_coords {m : ℕ} {α β : Type} [Fintype α] [Nonempty α]
    (f : α → α → PMF β) :
    ((PMF.uniformOfFintype (Fin (m + 2) → α)).bind fun u => f (u 0) (u 1)) =
      ((PMF.uniformOfFintype α).bind fun x₀ =>
        (PMF.uniformOfFintype α).bind fun x₁ => f x₀ x₁) := by
  let ι : Fin 2 ↪ Fin (m + 2) :=
    ⟨fun i => if i = 0 then 0 else 1, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩
  calc ((PMF.uniformOfFintype (Fin (m + 2) → α)).bind fun u => f (u 0) (u 1))
      = (PMF.uniformOfFintype (Fin 2 → α)).bind fun v => f (v 0) (v 1) := by
        rw [← uniformOfFintype_pi_map_comp_embedding (α := α) ι, PMF.bind_map]
        rfl
    _ = (PMF.uniformOfFintype (α × α)).bind fun p => f p.1 p.2 := by
        relabel_uniform (finTwoArrowEquiv α).symm with p
    _ = (PMF.uniformOfFintype α).bind fun x₀ =>
          (PMF.uniformOfFintype α).bind fun x₁ => f x₀ x₁ := by
        rw [← uniformOfFintype_prod]
        simp only [pmf_norm]

/-- **Affine / additive `2`-query exact break (`1 - |L|⁻¹`):** if `H 0 x = φ x + c₀` and
`H 1 x = φ x + c₁` for an additive homomorphism `φ : K →+ L`, `affineDiffDistinguisher φ (c₀ - c₁)`
achieves exact advantage `1 - |L|⁻¹`. Together with `indistinguishableWithin_oneQuery_of_bijective`,
this separates `m = 1` (`0` advantage on `id`) from `m ≥ 2` (`1 - |K|⁻¹` advantage). -/
theorem advantage_affineDiff_eq {m : ℕ} {K L : Type}
    [AddGroup K] [Fintype K] [Nonempty K]
    [AddCommGroup L] [Fintype L] [Nonempty L] [DecidableEq L]
    (H : Fin (m + 2) → K → L) (φ : K →+ L) (c₀ c₁ : L)
    (h0 : ∀ x : K, H 0 x = φ x + c₀) (h1 : ∀ x : K, H 1 x = φ x + c₁) :
    advantage H (affineDiffDistinguisher φ (c₀ - c₁)) = 1 - (Fintype.card L : ℝ≥0)⁻¹ := by
  let D : Adversary (m + 2) K L := affineDiffDistinguisher φ (c₀ - c₁)
  have hreal : realGame H D = PMF.pure true := by
    have hpt : ∀ (s : K) (t : Fin (m + 2) → K),
        H 0 (t 0 + s) - H 1 (t 1 + s) = φ (t 0 - t 1) + (c₀ - c₁) := fun s t => by
      rw [h0, h1, map_add, map_add, map_sub]
      abel
    simp only [realGame, D, affineDiffDistinguisher, pmf_norm, ProbComp.eval_uniform, hpt,
      decide_true, PMF.bind_const]
  have hinner : ∀ rhs : L,
      ((PMF.uniformOfFintype (Fin (m + 2) → L)).bind fun u =>
        PMF.pure (decide (u 0 - u 1 = rhs))) true = (Fintype.card L : ℝ≥0∞)⁻¹ := fun rhs => by
    rw [uniformOfFintype_pi_two_coords (fun u₀ u₁ => PMF.pure (decide (u₀ - u₁ = rhs))),
      PMF.bind_comm]
    refine PMF.bind_apply_of_forall _ fun u₁ => ?_
    have heq (u₀ : L) : (u₀ - u₁ = rhs) ↔ (rhs + u₁ = u₀) := by
      constructor <;> intro h <;> rw [← h] <;> abel
    simp_rw [heq]
    exact uniformOfFintype_bind_decide_eq_apply_true (rhs + u₁)
  have hprob : (idealGame D) true = (Fintype.card L : ℝ≥0∞)⁻¹ := by
    simp only [idealGame, D, affineDiffDistinguisher, pmf_norm, ProbComp.eval_uniform]
    exact PMF.bind_apply_of_forall _ fun t => hinner (φ (t 0 - t 1) + (c₀ - c₁))
  have hideal : Game.succProbability (idealGame D) = (Fintype.card L : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hprob
  rw [advantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

private theorem uniformOfFintype_two_coord_eq_true {m : ℕ} {α : Type}
    [Fintype α] [Nonempty α] [DecidableEq α] :
    ((PMF.uniformOfFintype (Fin (m + 2) → α)).bind fun f =>
      PMF.pure (decide (f 0 = f 1))) true = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformOfFintype_pi_two_coords (fun x₀ x₁ => PMF.pure (decide (x₀ = x₁)))]
  exact PMF.bind_apply_of_forall _ fun x₀ => uniformOfFintype_bind_decide_eq_apply_true x₀

/-- **Single-hash input-collision break:** for any family `H : Fin (m + 2) → K → L` with
`H 0 = H 1` (including `CorrelationRobust.atLevel` single-hash families),
`sameInputEqOutputDistinguisher` achieves exact advantage `(|L| - 1) / (|K| * |L|)`. -/
theorem advantage_sameHash_eq {m : ℕ} {K L : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Add K]
    [Fintype L] [Nonempty L] [DecidableEq L]
    (H : Fin (m + 2) → K → L) (hsame : H 0 = H 1) :
    advantage H (sameInputEqOutputDistinguisher (m := m) (K := K) (L := L)) =
      ((Fintype.card L : ℝ≥0) - 1) / ((Fintype.card K : ℝ≥0) * Fintype.card L) := by
  let D := sameInputEqOutputDistinguisher (m := m) (K := K) (L := L)
  have hrealP : (realGame H D) true = (Fintype.card K : ℝ≥0∞)⁻¹ := by
    simp only [realGame, D, sameInputEqOutputDistinguisher, pmf_norm, ProbComp.eval_uniform]
    refine PMF.bind_apply_of_forall _ fun s => ?_
    have hcoinc : (fun t : Fin (m + 2) → K =>
        PMF.pure (decide (t 0 = t 1 ∧ H 0 (t 0 + s) = H 1 (t 1 + s)))) =
        fun t => PMF.pure (decide (t 0 = t 1)) := by
      funext t
      by_cases ht : t 0 = t 1 <;> simp [ht, hsame]
    rw [hcoinc]
    exact uniformOfFintype_two_coord_eq_true (m := m) (α := K)
  have hidealP : (idealGame D) true =
      (Fintype.card K : ℝ≥0∞)⁻¹ * (Fintype.card L : ℝ≥0∞)⁻¹ := by
    simp only [idealGame, D, sameInputEqOutputDistinguisher, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.bind_apply]
    have hrow : ∀ t : Fin (m + 2) → K,
        ((PMF.uniformOfFintype (Fin (m + 2) → L)).bind fun u =>
          PMF.pure (decide (t 0 = t 1 ∧ u 0 = u 1))) true =
          if t 0 = t 1 then (Fintype.card L : ℝ≥0∞)⁻¹ else 0 := fun t => by
      by_cases ht : t 0 = t 1
      · simp only [ht, true_and, ↓reduceIte]
        exact uniformOfFintype_two_coord_eq_true (m := m) (α := L)
      · simp [ht, PMF.bind_const]
    simp_rw [hrow, mul_ite, mul_zero]
    have hsum : (∑' t : Fin (m + 2) → K,
        if t 0 = t 1 then (PMF.uniformOfFintype (Fin (m + 2) → K)) t * (Fintype.card L : ℝ≥0∞)⁻¹
        else 0) =
        ((PMF.uniformOfFintype (Fin (m + 2) → K)).bind fun t =>
          PMF.pure (decide (t 0 = t 1))) true * (Fintype.card L : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun t => ?_
      by_cases ht : t 0 = t 1 <;> simp [ht]
    rw [hsum, uniformOfFintype_two_coord_eq_true (m := m) (α := K)]
  have hreal : Game.succProbability (realGame H D) = (Fintype.card K : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hrealP
  have hideal : Game.succProbability (idealGame D) =
      (Fintype.card K : ℝ≥0)⁻¹ * (Fintype.card L : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hidealP
  have hle : ((Fintype.card K : ℝ) * Fintype.card L)⁻¹ ≤ (Fintype.card K : ℝ)⁻¹ := by
    have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    have hL : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos (α := L)
    rw [mul_inv]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hK.le) (inv_le_one_of_one_le₀ hL)
  have hcardL : (1 : ℝ≥0) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos (α := L)
  have hneK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  have hneL : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := L)
  rw [advantage, ← NNReal.coe_inj, Game.coe_advantage, hreal, hideal]
  push_cast [hcardL]
  rw [← mul_inv, abs_of_nonneg (sub_nonneg.mpr hle)]
  field_simp [hneK, hneL]

end ComputableSeparations

end Cslib.Crypto.CorrelationRobust
