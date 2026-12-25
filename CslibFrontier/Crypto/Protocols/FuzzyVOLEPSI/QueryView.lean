/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FuzzyVOLEPSI.Soundness

import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime

/-!
# Fuzzy PSI from VOLE: the sender's decoded query table

**This is not receiver privacy, and full-view receiver privacy is false for `execDist` under
`vandermondeOKVS`.** In the cell-tagged VOLE-OPRF fuzzy matching construction
`Cslib.Crypto.Protocols.FuzzyVOLEPSI.execDist` (after [vanBaarsenPu2025]), the sender receives the
second-layer stores `Q_{k, j}` of every receiver query. This module proves only a decoded-table
uniformity bound for a single non-matching query `k`: when the sender's points lie in distinct grid
cells (`Function.Injective (fun a ↦ gridCell δ (X a))`, in particular under `IsSeparated δ X` via
`gridCell_injective_of_separated`) and no sender point is a cell-aligned match for query `k`
(`∀ a, (a, k) ∉ cellMatches δ X Y G`), the sender's Round-1 state `(e.storeP, fun j ↦ (e.vole
j).senderView)` paired with its table of decodings of `Q_{k, j}` at its own OPRF keys
(`senderQueryView`) is close to the same Round-1 state paired with an independent uniform table, in
the ideal-VOLE hybrid with a polynomial second layer.

The sender's full view also contains the raw stores `Q_{k, j}` themselves. Simulating that full
view is **not open**, it is **impossible** for `execDist` under `vandermondeOKVS` without an outer
hash `H₂` and per-key share masking:
1. `receiverOPRFKeys` uses the unhashed affine-linear `VOLE.PSI.senderOPRF` core (omitting `H₂`,
   compare `CslibFrontier.Crypto.Protocols.VOLE.PSI.Hashed`), making receiver keys affine-linear
   in `Δ_j` (`Basic.lean`, `delta_eq_of_receiverOPRFKeys`).
2. `queryDist` encodes the unmasked constant share `s_j` at all `2 * δ + 1` window keys into a
   degree-`< mQ` polynomial `Q_{k, j}`.

As formally witnessed below over `ZMod 29` (at `mQ = 6`, satisfying `2 * δ + 1 + nX = 5 ≤ mQ`), a
deterministic distinguisher inspecting only `(e.storeP 0, (e.vole 0).v, e.storeQ 0 0)` separates
two non-matching single-query inputs `Y₁` and `Y₂` (both satisfying every hypothesis of
`dist_senderQueryView_uniform_le`) with advantage at least `14 / 29` (and over `ZMod p`, advantage
`≥ 1 - 15 / p → 1` as `p → ∞`, recovering `Δ_0`; the same distinguisher also separates `Y₁` and
`Y₂` at `mQ = 5`). Even with an ideal outer hash `H₂`, encoding a constant `s_j` into a
degree-`< mQ` polynomial still leaks per-coordinate hits through the polynomial's factorization.

The positive argument conditions on a round-1 sample without OPRF-key collisions. Then in every
coordinate at most one sender point (the unique one in cell `G k`, if any) hits a receiver key, and
the other decodings are jointly uniform by joint slack
(`Cslib.Crypto.OKVS.vandermondeOKVS_rowsOutsideSpan`). Some coordinate has no hit at all, because
no sender point in cell `G k` lies within `δ` of `Y k`, so the additive shares hide the hit
coordinates' values.

These are original analyses of a construction after [vanBaarsenPu2025], not statements of the
paper's theorems.

## Scope

Tracked under `#14000`:

* **Not receiver privacy (full-view receiver privacy is false for `execDist` + `vandermondeOKVS`):**
  `dist_senderQueryView_uniform_le` bounds only the sender's Round-1 state paired with its decoded
  table `senderQueryView` at its own OPRF keys, excluding the raw second-layer stores `e.storeQ`.
  Simulating the sender's full view `(e.storeP, fun j ↦ (e.vole j).senderView, e.storeQ)` is false
  for this model (as witnessed over `ZMod 29` below); full receiver privacy requires a separate
  variant with an outer hash `H₂` and per-key share masking.
* **Single non-matching query:** `dist_senderQueryView_uniform_le` covers a single non-matching
  query `k` (not joint across queries `k : Fin nY` or matching queries).
* **Unhashed linear VOLE-OPRF core, unmasked constant shares, ideal-VOLE hybrid, and polynomial
  second layer:** `execDist` draws correlations from `voleIdealDist`, calls
  `VOLE.PSI.receiverOPRF` / `senderOPRF` without an outer hash `H₂`, encodes the constant share
  `s_j` across the `2 * δ + 1` window keys, and specializes `O_Q` to `vandermondeOKVS F mQ` with
  `2 * δ + 1 + nX ≤ mQ` slots.

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyVOLEPSI.senderQueryView`: the sender's decoded table of a query.

## Main results

* `dist_senderQueryView_uniform_le`: jointly with the sender's Round-1 state, the decoded table of
  a single non-matching query `k` is within
  `d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|` of an independent uniform
  table.

## References

* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection from VOLE*][vanBaarsenPu2025]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
-/

public section

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
  Cslib.Crypto.Protocols.StructureAwarePSI Cslib.Probability
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.FuzzyVOLEPSI

/-- The sender's decoded table of query `k`: its decoding of `Q_{k, j}` at its own OPRF key of
every point `X a`. This is only part of the sender's view, which also contains the stores. -/
@[expose] def senderQueryView {R : Type} [CommRing R] {d mP mQ nX nY : ℕ}
    (O_P : LinearOKVS (CellKey d) R mP) (O_Q : LinearOKVS R R mQ) (δ : ℕ)
    (e : FuzzyVOLEExec R d mP mQ nY) (X : Fin nX → Fin d → ℤ) (k : Fin nY) :
    Fin d → Fin nX → R :=
  fun j a ↦ O_Q.decode (e.storeQ k j) (senderOPRFKey O_P δ (e.vole j) (X a) j)

section QueryView

variable {F : Type} [Field F] [Fintype F] {d mP mQ nX nY : ℕ}

/-- Encoding a uniform constant at distinct keys `r` of the polynomial OKVS and decoding at
distinct keys `xs`, at most one of which is among the `r`, gives jointly uniform decodings. -/
private theorem bind_encodeDist_const_decode_eq_uniform {N : ℕ} {r : Fin N → F}
    (hr : Function.Injective r) {xs : Fin nX → F} (hxs : Function.Injective xs)
    (hsub : ∀ a b i i', xs a = r i → xs b = r i' → a = b) (hm : N + nX ≤ mQ) :
    (PMF.uniformOfFintype F).bind (fun t ↦
      (encodeDist ((vandermondeOKVS F mQ).rowMatrix r)
        (rightInvOrZero ((vandermondeOKVS F mQ).rowMatrix r)) fun _ ↦ t).map
          fun Q a ↦ (vandermondeOKVS F mQ).decode Q (xs a)) =
      PMF.uniformOfFintype (Fin nX → F) := by
  by_cases hhit : ∃ a i, xs a = r i
  · obtain ⟨a₀, i₀, h₀⟩ := hhit
    exact bind_encodeDist_const_decode_pi_eq_uniform _ r
      (mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hr (by omega))) h₀
      (vandermondeOKVS_rowsOutsideSpan ((Nat.add_le_add_left (Fintype.card_subtype_le _) N).trans
        (by simpa using hm)) (fun a b h ↦ Subtype.ext (hxs h))
        fun a ⟨i, hi⟩ ↦ a.property (hsub _ _ _ _ hi.symm h₀))
  · drop_uniform with t
    exact encodeDist_decode_pi_eq_uniform _ r _ _ (vandermondeOKVS_rowsOutsideSpan
      (by simpa using hm) hxs fun a ⟨i, hi⟩ ↦ hhit ⟨a, i, hi.symm⟩)

/-- If coordinate `jStar` of the shares does not matter, sharing behaves like independent uniform
values in every coordinate. -/
private theorem bind_sampleAdditiveShares_pi [NeZero d] {β : Fin d → Type} [∀ j, Finite (β j)]
    (target : F) (K : ∀ j, F → PMF (β j)) (jStar : Fin d) (hK : ∀ t t', K jStar t = K jStar t') :
    (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).bind
        (fun s ↦ PMF.pi fun j ↦ K j (s j)) =
      PMF.pi fun j ↦ (PMF.uniformOfFintype F).bind (K j) := by
  classical
  let e : ((Finset.univ.erase jStar) → F) × F ≃ (Fin d → F) :=
    { toFun := fun p ↦ ProbComp.completeSharesErase jStar p.2 p.1
      invFun := fun s ↦ ((Finset.univ.erase jStar).restrict s, ∑ j, s j)
      left_inv := fun p ↦ Prod.ext (by simp) (by simp)
      right_inv := fun s ↦ ProbComp.completeSharesErase_restrict_erase jStar rfl }
  have hT (sub : (Finset.univ.erase jStar) → F) (t : F) :
      (PMF.pi fun j ↦ K j (ProbComp.completeSharesErase jStar target sub j)) =
        PMF.pi fun j ↦ K j (e (sub, t) j) := by
    congr 1
    funext j
    by_cases hj : j = jStar
    · subst hj
      exact hK _ _
    · simp [e, ProbComp.completeSharesErase, hj]
  have h1 : (fun sub ↦ PMF.pi fun j ↦ K j (ProbComp.completeSharesErase jStar target sub j)) =
      fun sub ↦ (PMF.uniformOfFintype F).bind fun t ↦ PMF.pi fun j ↦ K j (e (sub, t) j) :=
    funext fun sub ↦ by simp only [← hT sub, PMF.bind_const]
  rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jStar, PMF.bind_map,
    Function.comp_def, h1, PMF.pi_bind, PMF.pi_uniformOfFintype]
  relabel_uniform e

variable {O_P : LinearOKVS (CellKey d) F mP} {H : CellKey d → F} {δ : ℕ}
  {X : Fin nX → Fin d → ℤ} {Y G : Fin nY → Fin d → ℤ} {targets : Fin nY → F}

/-- The single-coordinate collision-free event for query `(y, g)` at coordinate `j`: the
receiver's keys are distinct, the sender's keys are distinct, and a sender key equals a receiver
key only when the underlying cell keys are equal. -/
private def GoodCoord (O_P : LinearOKVS (CellKey d) F mP) (H : CellKey d → F) (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (y g : Fin d → ℤ) (j : Fin d)
    (P : Fin mP → F) (c : VOLECorrelation F mP) : Prop :=
  Function.Injective (receiverOPRFKeys O_P H δ c P g (y j)) ∧
  Function.Injective (fun a ↦ senderOPRFKey O_P δ c (X a) j) ∧
  ∀ a i, receiverOPRFKeys O_P H δ c P g (y j) i = senderOPRFKey O_P δ c (X a) j →
    cellKey δ (X a) j = ⟨g, coordWindow δ (y j) i⟩

/-- If the sender's points lie in distinct grid cells and none in cell `g` lies within `δ` of `y`,
some coordinate has no sender cell key among the receiver's window keys. -/
private theorem exists_coord_no_hit [NeZero d] {y g : Fin d → ℤ}
    (hinj : Function.Injective fun a ↦ gridCell δ (X a))
    (hno : ∀ a, gridCell δ (X a) = g → δ < distLinf (X a) y) :
    ∃ j, ∀ a i, cellKey δ (X a) j ≠ ⟨g, coordWindow δ (y j) i⟩ := by
  by_cases hcell : ∃ a₀, gridCell δ (X a₀) = g
  · obtain ⟨a₀, ha₀⟩ := hcell
    obtain ⟨j, hj⟩ := not_forall.1 (mt distLinf_le_iff.2 (not_le.2 (hno a₀ ha₀)))
    refine ⟨j, fun a i hi ↦ ?_⟩
    obtain rfl : a = a₀ := hinj ((congrArg CellKey.cell hi).trans ha₀.symm)
    exact hj ((exists_coordWindow_eq_iff δ (y j) (X a j)).1 ⟨i, (congrArg CellKey.coord hi).symm⟩)
  · exact ⟨0, fun a _ hi ↦ hcell ⟨a, congrArg CellKey.cell hi⟩⟩

/-- On a collision-free round-1 sample, round 2 makes the sender's decoded table exactly
uniform. -/
private theorem queryDist_map_view_eq_uniform [NeZero d] (hm : 2 * δ + 1 + nX ≤ mQ)
    (hinj : Function.Injective fun a ↦ gridCell δ (X a)) {y g : Fin d → ℤ}
    (hno : ∀ a, gridCell δ (X a) = g → δ < distLinf (X a) y) (target : F)
    {pc : (Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)}
    (hgood : ∀ j, GoodCoord O_P H δ X y g j (pc.1 j) (pc.2 j)) :
    (queryDist O_P H (vandermondeOKVS F mQ) δ y g target pc.1 pc.2).map (fun sq j a ↦
        (vandermondeOKVS F mQ).decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)) =
      PMF.uniformOfFintype (Fin d → Fin nX → F) := by
  set O := vandermondeOKVS F mQ
  let K (j : Fin d) (t : F) : PMF (Fin nX → F) :=
    (encodeDist (O.rowMatrix (receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j)))
      (rightInvOrZero (O.rowMatrix (receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j))))
      fun _ ↦ t).map fun Q a ↦ O.decode Q (senderOPRFKey O_P δ (pc.2 j) (X a) j)
  have hq : (queryDist O_P H O δ y g target pc.1 pc.2).map (fun sq j a ↦
      O.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)) =
      (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).bind fun s ↦
        PMF.pi fun j ↦ K j (s j) := by
    rw [queryDist, PMF.map_bind]
    refine congrArg _ (funext fun s ↦ ?_)
    rw [PMF.map_comp, PMF.pi_map]
    rfl
  obtain ⟨jStar, hjStar⟩ := exists_coord_no_hit (g := g) hinj hno
  obtain ⟨_, hxsStar, hcrossStar⟩ := hgood jStar
  have hmiss (t : F) : K jStar t = PMF.uniformOfFintype (Fin nX → F) :=
    encodeDist_decode_pi_eq_uniform O _ _ _ (vandermondeOKVS_rowsOutsideSpan
      (by simpa using hm) hxsStar fun a ⟨i, hi⟩ ↦ hjStar a i (hcrossStar a i hi))
  rw [hq, bind_sampleAdditiveShares_pi target K jStar fun t t' ↦ (hmiss t).trans (hmiss t').symm]
  refine (congrArg PMF.pi (funext fun j ↦ ?_)).trans PMF.pi_uniformOfFintype
  obtain ⟨hr, hxs, hcross⟩ := hgood j
  refine bind_encodeDist_const_decode_eq_uniform hr hxs (fun a b i i' ha hb ↦ ?_) hm
  exact hinj ((congrArg CellKey.cell (hcross a i ha.symm)).trans
    (congrArg CellKey.cell (hcross b i' hb.symm)).symm)

/-- Over `voleIdealDist`, the receiver's `2 * δ + 1` window OPRF keys fail to be distinct with
probability at most `(2 * δ + 1).choose 2 / |F|` whenever the window keys have distinct rows. -/
private theorem voleIdealDist_not_injective_receiverOPRFKeys_le
    {g : Fin d → ℤ} {t : ℤ} {P : Fin mP → F}
    (hrow : Function.Injective fun i : Fin (2 * δ + 1) ↦ O_P.row ⟨g, coordWindow δ t i⟩) :
    (voleIdealDist F mP).toOuterMeasure
        {c | ¬ Function.Injective (receiverOPRFKeys O_P H δ c P g t)} ≤
      ((2 * δ + 1).choose 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hset : {c | ¬ Function.Injective (receiverOPRFKeys O_P H δ c P g t)} =
      {c | ∃ i ∈ Finset.univ, ∃ i' ∈ Finset.univ, i ≠ i' ∧
        receiverOPRFKeys O_P H δ c P g t i = receiverOPRFKeys O_P H δ c P g t i'} := by
    ext c
    simp only [Set.mem_ofPred_eq, Function.not_injective_iff, Finset.mem_univ, true_and, and_comm]
  rw [hset]
  refine (PMF.toOuterMeasure_exists_pair_le _ Finset.univ
    (fun c i i' ↦ receiverOPRFKeys O_P H δ c P g t i = receiverOPRFKeys O_P H δ c P g t i')
    (fun _ _ _ h ↦ h.symm) fun i _ i' _ hne ↦
      (voleIdealDist_senderOPRF_eq_senderOPRF_prob O_P H (hrow.ne hne)).le).trans_eq (by simp)

/-- Over round 1, coordinate `j` has an OPRF-key collision for query `k` with probability at most
`((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|`. -/
private theorem round1_not_goodCoord_le (hinj : Function.Injective fun a ↦ gridCell δ (X a))
    (hOP : ActiveRowsInjective O_P δ X Y G) (k : Fin nY) (j : Fin d) :
    (round1Dist O_P H δ X).toOuterMeasure
        {pc | ¬ GoodCoord O_P H δ X (Y k) (G k) j (pc.1 j) (pc.2 j)} ≤
      (((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  refine toOuterMeasure_round1Dist_le j
    (E := fun P c ↦ ¬ GoodCoord O_P H δ X (Y k) (G k) j P c) fun P ↦ ?_
  set S := Set.range (senderCellKeys δ X j) ∪
    Set.range fun p : Fin nY × Fin (2 * δ + 1) ↦ ⟨G p.1, coordWindow δ (Y p.1 j) p.2⟩
  have hkey {k₁ k₂} (h₁ : k₁ ∈ S) (h₂ : k₂ ∈ S) (hne : k₁ ≠ k₂) : O_P.row k₁ ≠ O_P.row k₂ :=
    fun heq ↦ hne (hOP j h₁ h₂ heq)
  let r (c : VOLECorrelation F mP) := receiverOPRFKeys O_P H δ c P (G k) (Y k j)
  let xs (c : VOLECorrelation F mP) (a : Fin nX) := senderOPRFKey O_P δ c (X a) j
  let E₁ := {c | ¬ Function.Injective (r c)}
  let E₂ := {c | ∃ a ∈ Finset.univ, ∃ b ∈ Finset.univ, a ≠ b ∧ xs c a = xs c b}
  let E₃ := ⋃ p : Fin nX × Fin (2 * δ + 1),
    {c | cellKey δ (X p.1) j ≠ ⟨G k, coordWindow δ (Y k j) p.2⟩ ∧ r c p.2 = xs c p.1}
  have hsub : {c | ¬ GoodCoord O_P H δ X (Y k) (G k) j P c} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro c hc
    simp only [GoodCoord, Set.mem_ofPred_eq, not_and_or, Function.not_injective_iff,
      not_forall, exists_prop] at hc
    rcases hc with ⟨i, i', h, hne⟩ | ⟨a, b, h, hne⟩ | ⟨a, i, h, hne⟩
    · exact Or.inl (Or.inl fun hinj' ↦ hne (hinj' h))
    · exact Or.inl (Or.inr ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, hne, h⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨(a, i), hne, h⟩)
  have h₁ : (voleIdealDist F mP).toOuterMeasure E₁ ≤
      ((2 * δ + 1).choose 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ :=
    voleIdealDist_not_injective_receiverOPRFKeys_le (O_P := O_P) (H := H) fun i i' h ↦ by
      have hk := hOP j (Or.inr ⟨(k, i), rfl⟩) (Or.inr ⟨(k, i'), rfl⟩) h
      have hc := congrArg CellKey.coord hk
      simp only [coordWindow] at hc
      exact Fin.ext (by omega)
  have h₂ : (voleIdealDist F mP).toOuterMeasure E₂ ≤
      (nX.choose 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ :=
    (PMF.toOuterMeasure_exists_pair_le _ Finset.univ (fun c a b ↦ xs c a = xs c b)
      (fun _ _ _ h ↦ h.symm) fun a _ b _ hne ↦
        (voleIdealDist_receiverOPRF_eq_receiverOPRF_prob O_P (hkey (Or.inl ⟨a, rfl⟩)
          (Or.inl ⟨b, rfl⟩) fun h ↦
            hne (hinj (congrArg CellKey.cell h)))).le).trans_eq
      (by simp)
  have h₃ : (voleIdealDist F mP).toOuterMeasure E₃ ≤
      ((nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
    refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (Fintype.card F : ℝ≥0∞)⁻¹) fun p _ ↦ ?_).trans_eq
        (by simp))
    by_cases hk : cellKey δ (X p.1) j = ⟨G k, coordWindow δ (Y k j) p.2⟩
    · simp [hk]
    exact ((voleIdealDist F mP).toOuterMeasure.mono fun _ ↦ And.right).trans_eq
      (voleIdealDist_senderOPRF_eq_receiverOPRF_prob O_P H
        (Or.inr (hkey (Or.inr ⟨(k, p.2), rfl⟩) (Or.inl ⟨p.1, rfl⟩) (Ne.symm hk))))
  calc _ ≤ (voleIdealDist F mP).toOuterMeasure (E₁ ∪ E₂ ∪ E₃) :=
        (voleIdealDist F mP).toOuterMeasure.mono hsub
    _ ≤ _ := (MeasureTheory.measure_union_le _ _).trans
        (add_le_add_left (MeasureTheory.measure_union_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by simp only [div_eq_mul_inv, Nat.cast_add, add_mul]

/-- **Not receiver privacy.** In the ideal-VOLE hybrid with the unhashed linear VOLE-OPRF core and
a polynomial second layer of `mQ ≥ 2 * δ + 1 + nX` slots encoding constant shares `s_j`: if the
sender's points lie in distinct grid cells (for instance from `IsSeparated δ X` via
`gridCell_injective_of_separated`), the first-layer rows separate the active keys, and no sender
point is a cell-aligned match for query `k`, then the sender's Round-1 state
`(e.storeP, fun j ↦ (e.vole j).senderView)` paired with its decoded table of query `k`
(`senderQueryView`) is within
`d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|` of the same Round-1 state
paired with an independent uniform table. This covers a single non-matching query `k` and excludes
the raw stores `Q_{k, j}`; full-view receiver privacy (including `e.storeQ`) is false for
`execDist` under `vandermondeOKVS` without an outer hash `H₂` and per-key share masking (witnessed
over `ZMod 29` below). -/
theorem dist_senderQueryView_uniform_le (hm : 2 * δ + 1 + nX ≤ mQ)
    (hinj : Function.Injective fun a ↦ gridCell δ (X a)) (hOP : ActiveRowsInjective O_P δ X Y G)
    {k : Fin nY} (hno : ∀ a, (a, k) ∉ cellMatches δ X Y G) :
    dist ((execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).map fun e ↦
          (e.storeP, fun j ↦ (e.vole j).senderView,
            senderQueryView O_P (vandermondeOKVS F mQ) δ e X k))
        ((execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).bind fun e ↦
          (PMF.uniformOfFintype (Fin d → Fin nX → F)).map fun t ↦
            (e.storeP, fun j ↦ (e.vole j).senderView, t)) ≤
      d * ((((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ) /
        Fintype.card F) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have heq : (execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).bind (fun e ↦
        (PMF.uniformOfFintype (Fin 0 → Fin nX → F)).map fun t ↦
          (e.storeP, fun j ↦ (e.vole j).senderView, t)) =
        (execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).map fun e ↦
          (e.storeP, fun j ↦ (e.vole j).senderView,
            senderQueryView O_P (vandermondeOKVS F mQ) δ e X k) := by
      refine congrArg (PMF.bind _) (funext fun e ↦ ?_)
      have hfn : (fun t : Fin 0 → Fin nX → F ↦ (e.storeP, fun j ↦ (e.vole j).senderView, t)) =
          Function.const _ (e.storeP, fun j ↦ (e.vole j).senderView,
            senderQueryView O_P (vandermondeOKVS F mQ) δ e X k) :=
        funext fun _ ↦ Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
      rw [hfn, PMF.map_const]
      rfl
    simp [heq]
  have : NeZero d := ⟨hd.ne'⟩
  let good : Set ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) :=
    {pc | ∀ j, GoodCoord O_P H δ X (Y k) (G k) j (pc.1 j) (pc.2 j)}
  have hbad : ((round1Dist O_P H δ X).toOuterMeasure goodᶜ).toReal ≤
      d * ((((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ) /
        Fintype.card F) := by
    refine (PMF.toOuterMeasure_toReal_le_card_mul _ Finset.univ
      (fun j ↦ {pc | ¬ GoodCoord O_P H δ X (Y k) (G k) j (pc.1 j) (pc.2 j)})
      (c := (((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ) / Fintype.card F)
      (fun pc hpc ↦ by simpa [good] using hpc) fun j _ ↦ ?_).trans_eq (by simp)
    ennreal_to_real using round1_not_goodCoord_le (H := H) hinj hOP k j
  let reassoc : ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) × (Fin d → Fin nX → F) →
      (Fin d → Fin mP → F) × (Fin d → (Fin mP → F) × (Fin mP → F)) × (Fin d → Fin nX → F) :=
    fun p ↦ (p.1.1, fun j ↦ (p.1.2 j).senderView, p.2)
  have hreal : (execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).map (fun e ↦
        (e.storeP, fun j ↦ (e.vole j).senderView,
          senderQueryView O_P (vandermondeOKVS F mQ) δ e X k)) =
      ((round1Dist O_P H δ X).bind fun pc ↦
        ((queryDist O_P H (vandermondeOKVS F mQ) δ (Y k) (G k) (targets k) pc.1 pc.2).map
          fun sq j a ↦ (vandermondeOKVS F mQ).decode (sq.2 j)
            (senderOPRFKey O_P δ (pc.2 j) (X a) j)).map (pc, ·)).map reassoc := by
    rw [PMF.map_bind]
    refine (execDist_map_query k fun pc sq ↦ (pc.1, fun j ↦ (pc.2 j).senderView, fun j a ↦
      (vandermondeOKVS F mQ).decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j))).trans
        (congrArg _ (funext fun pc ↦ ?_))
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  have hideal : (execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).bind (fun e ↦
        (PMF.uniformOfFintype (Fin d → Fin nX → F)).map fun t ↦
          (e.storeP, fun j ↦ (e.vole j).senderView, t)) =
      ((round1Dist O_P H δ X).bind fun pc ↦
        (PMF.uniformOfFintype (Fin d → Fin nX → F)).map (pc, ·)).map reassoc := by
    rw [execDist, PMF.bind_bind, PMF.map_bind]
    refine congrArg _ (funext fun pc ↦ ?_)
    rw [PMF.bind_map, PMF.map_comp]
    simp only [Function.comp_def, reassoc, PMF.bind_const]
  rw [hreal, hideal]
  refine (PMF.dist_map_le _ _ reassoc).trans ((PMF.dist_bind_pair_le_of_compl_le
    (round1Dist O_P H δ X) _ _ good le_rfl hbad fun pc hpc _ ↦ ?_).trans_eq (add_zero _))
  have hno' : ∀ a, gridCell δ (X a) = G k → δ < distLinf (X a) (Y k) := fun a hcell ↦
    lt_of_not_ge (by simpa [cellMatches, hcell] using hno a)
  rw [queryDist_map_view_eq_uniform hm hinj hno' _ hpc, dist_self]

end QueryView

/-! ### Concrete positive and negative witnesses -/

section Witness

/-- Key hash into `ZMod 29` separating active keys of the concrete witnesses below. -/
private def witnessHash29 (p : CellKey 2) : ZMod 29 :=
  ((5 * p.cell 0 + 11 * p.cell 1 + p.coord : ℤ) : ZMod 29)

/-- First-layer two-slot polynomial OKVS over `ZMod 29` keyed through `witnessHash29`. -/
private def witnessOP29 : LinearOKVS (CellKey 2) (ZMod 29) 2 where
  row p j := witnessHash29 p ^ (j : ℕ)

/-- Quadratic key embedding `H k = witnessHash29 k ^ 2` for the `ZMod 29` witnesses. -/
private def witnessH29 (p : CellKey 2) : ZMod 29 := witnessHash29 p ^ 2

/-- Sender point set `{(0, 0), (4, 4)}` in distinct grid cells for the `ZMod 29` witnesses. -/
private def witnessX29 : Fin 2 → Fin 2 → ℤ := ![![0, 0], ![4, 4]]

/-- Helper showing `ActiveRowsInjective witnessOP29 1 witnessX29 Y G` from hash injectivity. -/
private theorem witnessOP29_activeRowsInjective {nY : ℕ} {Y G : Fin nY → Fin 2 → ℤ}
    (h : ∀ j k₁ k₂,
      k₁ ∈ Set.range (senderCellKeys 1 witnessX29 j) ∪
        Set.range (fun p : Fin nY × Fin 3 ↦ ⟨G p.1, coordWindow 1 (Y p.1 j) p.2⟩) →
      k₂ ∈ Set.range (senderCellKeys 1 witnessX29 j) ∪
        Set.range (fun p : Fin nY × Fin 3 ↦ ⟨G p.1, coordWindow 1 (Y p.1 j) p.2⟩) →
      witnessHash29 k₁ = witnessHash29 k₂ → k₁ = k₂) :
    ActiveRowsInjective witnessOP29 1 witnessX29 Y G := fun j k₁ hk₁ k₂ hk₂ hrow ↦
  h j k₁ k₂ hk₁ hk₂ (by simpa [witnessOP29] using congrFun hrow 1)

/-- Positive non-vacuity witness on the `ZMod 29` instance from `Soundness.lean`, with a five-slot
second layer: `d = 2`, `δ = 1` over `ZMod 29`, sender points `(0, 0), (4, 4)` in distinct grid
cells, neither a cell-aligned match for the second query `(2, 2)`, and a first-layer polynomial
OKVS keyed through a hash that separates the active keys. Jointly with the sender's Round-1 state,
the decoded table is within `2 * (3 + 1 + 6) / 29 = 20 / 29 < 1` of an independent uniform table. -/
private example :
    dist ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 5) 1 witnessX29
        ![![1, 1], ![2, 2]] ![0, 0] ![7, 13]).map fun e ↦
          (e.storeP, fun j ↦ (e.vole j).senderView,
            senderQueryView witnessOP29 (vandermondeOKVS (ZMod 29) 5) 1 e witnessX29 1))
        ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 5) 1 witnessX29
        ![![1, 1], ![2, 2]] ![0, 0] ![7, 13]).bind fun e ↦
          (PMF.uniformOfFintype (Fin 2 → Fin 2 → ZMod 29)).map fun t ↦
            (e.storeP, fun j ↦ (e.vole j).senderView, t)) ≤ 20 / 29 := by
  have hOP : ActiveRowsInjective witnessOP29 1 witnessX29 ![![1, 1], ![2, 2]] ![0, 0] :=
    witnessOP29_activeRowsInjective fun j k₁ k₂ hk₁ hk₂ hh ↦ by
      rw [CellKey.ext_iff]
      revert hh
      rcases hk₁ with ⟨a, rfl⟩ | ⟨⟨k, i⟩, rfl⟩ <;> rcases hk₂ with ⟨b, rfl⟩ | ⟨⟨k', i'⟩, rfl⟩ <;>
        decide +revert
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  refine (dist_senderQueryView_uniform_le (by norm_num) (fun a b hab ↦ ?_) hOP
    fun a ↦ ?_).trans_eq ?_
  · revert a b hab
    decide
  · revert a
    decide
  · rw [ZMod.card]
    norm_num [Nat.choose]

/-- Coordinate-0 unhashed OPRF key predicted by the sender at offset `-1` for a candidate `Δ`. -/
private def witnessU (P0 v0 : Fin 2 → ZMod 29) (Δ : ZMod 29) : ZMod 29 :=
  witnessOP29.decode v0 ⟨0, -1⟩ + Δ * (witnessOP29.decode P0 ⟨0, -1⟩ - witnessH29 ⟨0, -1⟩)

/-- Coordinate-0 unhashed OPRF key predicted by the sender at offset `+1` for a candidate `Δ`. -/
private def witnessW (P0 v0 : Fin 2 → ZMod 29) (Δ : ZMod 29) : ZMod 29 :=
  witnessOP29.decode v0 ⟨0, 1⟩ + Δ * (witnessOP29.decode P0 ⟨0, 1⟩ - witnessH29 ⟨0, 1⟩)

/-- Deterministic semi-honest sender distinguisher on `(P_0, v_0, Q_{0, 0})` over `ZMod 29`
(`mQ = 6`): searches for `Δ ∈ ZMod 29` whose predicted unhashed coord-0 window keys around `0`
(`t = -1, 0, 1`) are pairwise distinct and all decode `Q_{0, 0}` to the same value. -/
private def witnessDistinguisher
    (view : (Fin 2 → ZMod 29) × (Fin 2 → ZMod 29) × (Fin 6 → ZMod 29)) : Bool :=
  let z0 := witnessOP29.decode view.2.1 ⟨0, 0⟩
  decide (∃ Δ : ZMod 29,
    witnessU view.1 view.2.1 Δ ≠ z0 ∧
    witnessW view.1 view.2.1 Δ ≠ z0 ∧
    witnessU view.1 view.2.1 Δ ≠ witnessW view.1 view.2.1 Δ ∧
    (vandermondeOKVS (ZMod 29) 6).decode view.2.2 (witnessU view.1 view.2.1 Δ) =
      (vandermondeOKVS (ZMod 29) 6).decode view.2.2 z0 ∧
    (vandermondeOKVS (ZMod 29) 6).decode view.2.2 (witnessW view.1 view.2.1 Δ) =
      (vandermondeOKVS (ZMod 29) 6).decode view.2.2 z0)

/-- With `6` slots and `3` encoded keys `r`, three pairwise distinct unencoded keys `x₀, x₁, x₂`
decode to the same value with probability at most `|F| / |F| ^ 3 = 1 / |F| ^ 2`. -/
private theorem encodeDist_vandermonde6_triple_eq_le {F : Type*} [Field F] [Fintype F]
    {r : Fin 3 → F} {Rinv : Matrix (Fin 6) (Fin 3) F} {s x₀ x₁ x₂ : F}
    (h01 : x₁ ≠ x₀) (h02 : x₂ ≠ x₀) (h12 : x₁ ≠ x₂)
    (h0 : x₀ ∉ Set.range r) (h1 : x₁ ∉ Set.range r) (h2 : x₂ ∉ Set.range r) :
    (encodeDist ((vandermondeOKVS F 6).rowMatrix r) Rinv fun _ ↦ s).toOuterMeasure
        {Q | (vandermondeOKVS F 6).decode Q x₁ = (vandermondeOKVS F 6).decode Q x₀ ∧
          (vandermondeOKVS F 6).decode Q x₂ = (vandermondeOKVS F 6).decode Q x₀} ≤
      (Fintype.card F : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 3 := by
  classical
  let xs : Fin 3 → F := ![x₀, x₁, x₂]
  have hxs : Function.Injective xs := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [xs, h01, h01.symm, h02, h02.symm, h12, h12.symm] at hab ⊢
  have hcard : (Finset.univ.filter fun f : Fin 3 → F ↦ f 1 = f 0 ∧ f 2 = f 0).card ≤
      Fintype.card F := (Finset.card_le_card (t := Finset.univ.image (Function.const (Fin 3)))
    fun f hf ↦ Finset.mem_image.2 ⟨f 0, Finset.mem_univ _, funext fun i ↦ by
      fin_cases i <;> simp [(Finset.mem_filter.1 hf).2]⟩).trans Finset.card_image_le
  have hmap := congrArg (PMF.toOuterMeasure · {f : Fin 3 → F | f 1 = f 0 ∧ f 2 = f 0})
    (encodeDist_decode_pi_eq_uniform (vandermondeOKVS F 6) r Rinv (fun _ ↦ s)
      (vandermondeOKVS_rowsOutsideSpan (by simp) hxs fun a ↦ by fin_cases a <;> assumption))
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype] at hmap
  simpa [xs, Fintype.card_fun, div_eq_mul_inv] using
    hmap.le.trans (ENNReal.div_le_div_right (Nat.cast_le.2 hcard) _)

/-- Coordinate-0 cell key of the first witness sender point `(0, 0)` is `⟨0, 0⟩`. -/
private theorem witnessCell0 : cellKey 1 (witnessX29 0) 0 = ⟨0, 0⟩ :=
  CellKey.ext_iff.2 ⟨by decide, rfl⟩

/-- Factoring the acceptance probability of `witnessDistinguisher` through Round 1 and
coordinate 0 of `queryDist`. -/
private theorem execDist_toOuterMeasure_witnessDistinguisher (Y G : Fin 1 → Fin 2 → ℤ)
    (targets : Fin 1 → ZMod 29) :
    (execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y G
        targets).toOuterMeasure
      {e | witnessDistinguisher (e.storeP 0, (e.vole 0).v, e.storeQ 0 0) = true} =
      ((round1Dist witnessOP29 witnessH29 1 witnessX29).bind fun pc ↦
        (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (targets 0))).bind fun s ↦
          (encodeDist
            ((vandermondeOKVS (ZMod 29) 6).rowMatrix
              (receiverOPRFKeys witnessOP29 witnessH29 1 (pc.2 0) (pc.1 0) (G 0) (Y 0 0)))
            (rightInvOrZero ((vandermondeOKVS (ZMod 29) 6).rowMatrix
              (receiverOPRFKeys witnessOP29 witnessH29 1 (pc.2 0) (pc.1 0) (G 0) (Y 0 0))))
            fun _ ↦ s 0).map fun Q ↦ (pc.1 0, (pc.2 0).v, Q)).toOuterMeasure
        {v | witnessDistinguisher v = true} := by
  let view (e : FuzzyVOLEExec (ZMod 29) 2 2 6 1) := (e.storeP 0, (e.vole 0).v, e.storeQ 0 0)
  rw [show {e | witnessDistinguisher (view e) = true} =
      view ⁻¹' {v | witnessDistinguisher v = true} from rfl,
    ← PMF.toOuterMeasure_map_apply, execDist_map_query 0 fun pc sq ↦ (pc.1 0, (pc.2 0).v, sq.2 0)]
  refine congrArg (PMF.toOuterMeasure · _) (congrArg (PMF.bind _) (funext fun pc ↦ ?_))
  rw [queryDist, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun s ↦ ?_)
  rw [PMF.map_comp, show ((fun sq : (Fin 2 → ZMod 29) × (Fin 2 → Fin 6 → ZMod 29) ↦
      (pc.1 0, (pc.2 0).v, sq.2 0)) ∘ (s, ·)) =
      (fun Q ↦ (pc.1 0, (pc.2 0).v, Q)) ∘ (fun f : Fin 2 → Fin 6 → ZMod 29 ↦ f 0) from rfl,
    ← PMF.map_comp, PMF.pi_map_eval]

/-- Under `Y₁ = ![![0, 2]]`, `witnessDistinguisher` accepts with probability at least `26 / 29`. -/
private theorem prob_witnessDistinguisher_Y1_ge :
    (26 / 29 : ℝ) ≤
      ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29
          ![![0, 2]] ![0] ![7]).toOuterMeasure
        {e | witnessDistinguisher (e.storeP 0, (e.vole 0).v, e.storeQ 0 0) = true}).toReal := by
  have hhash : ∀ i j : Fin 3, witnessHash29 ⟨0, coordWindow 1 0 i⟩ =
      witnessHash29 ⟨0, coordWindow 1 0 j⟩ → i = j := by decide
  have hrow0 : Function.Injective fun i : Fin 3 ↦ witnessOP29.row ⟨0, coordWindow 1 0 i⟩ :=
    fun i i' hi ↦ hhash i i' (by simpa [witnessOP29] using congrFun hi 1)
  have hkeys : Function.Injective (witnessHash29 ∘ senderCellKeys 1 witnessX29 0) := by decide
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  rw [execDist_toOuterMeasure_witnessDistinguisher]
  simp only [Matrix.cons_val_zero]
  let good : Set ((Fin 2 → Fin 2 → ZMod 29) × (Fin 2 → VOLECorrelation (ZMod 29) 2)) :=
    {pc | Function.Injective (receiverOPRFKeys witnessOP29 witnessH29 1 (pc.2 0) (pc.1 0) 0 0)}
  have hbad : (round1Dist witnessOP29 witnessH29 1 witnessX29).toOuterMeasure goodᶜ ≤ 3 / 29 := by
    refine (toOuterMeasure_round1Dist_le (O_P := witnessOP29) (H := witnessH29) (δ := 1)
      (X := witnessX29) 0 fun P ↦ voleIdealDist_not_injective_receiverOPRFKeys_le
        (O_P := witnessOP29) (H := witnessH29) (g := 0) (t := 0) (P := P) hrow0).trans_eq ?_
    rw [ZMod.card, div_eq_mul_inv]
    norm_num [Nat.choose]
  have hgood_ge : (26 / 29 : ℝ≥0∞) ≤
      (round1Dist witnessOP29 witnessH29 1 witnessX29).toOuterMeasure good := by
    have hsum : (26 / 29 : ℝ≥0∞) + 3 / 29 = 1 := by
      rw [← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)
    refine le_trans ?_ (PMF.one_sub_le_toOuterMeasure_of_compl_le _ good hbad)
    rw [ENNReal.le_sub_iff_add_le_right (by simp) (le_of_add_le_right hsum.le), hsum]
  rw [show (26 / 29 : ℝ) = (26 / 29 : ℝ≥0∞).toReal by simp [ENNReal.toReal_div]]
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ good _ hgood_ge fun pc hpc hgd ↦ ?_
      ).trans_eq' (mul_one _))
  simp only [round1Dist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pi_iff] at hpc
  obtain ⟨P, hPs, c, hc, rfl⟩ := hpc
  have hV0 := valid_of_mem_support_voleIdealDist (hc 0)
  have h00 : witnessOP29.decode (P 0) ⟨0, 0⟩ = witnessH29 ⟨0, 0⟩ :=
    witnessCell0 ▸ encodeDist_correct witnessOP29 (senderCellKeys 1 witnessX29 0)
      (mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hkeys le_rfl))
      (witnessH29 ∘ senderCellKeys 1 witnessX29 0) (P 0) (hPs 0) 0
  refine (PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ Set.univ _
    (by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]) fun s _ _ ↦
      ?_).trans_eq' (one_mul 1)
  rw [PMF.toOuterMeasure_map_apply]
  set r := receiverOPRFKeys witnessOP29 witnessH29 1 (c 0) (P 0) 0 0
  have hR := mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hgd (by norm_num : 3 ≤ 6))
  refine le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun Q hQ ↦ ?_).symm
  have hdec := encodeDist_correct (vandermondeOKVS (ZMod 29) 6) r hR (fun _ ↦ s 0) Q hQ
  have hr0 : r 0 = witnessU (P 0) (c 0).v (c 0).delta := by
    simpa [r, witnessU, receiverOPRFKeys, receiverOPRF, coordWindow] using
      senderOPRF_eq witnessOP29 witnessH29 hV0 (P 0) ⟨0, -1⟩
  have hr1 : r 1 = witnessOP29.decode (c 0).v ⟨0, 0⟩ := by
    simpa [r, receiverOPRFKeys, receiverOPRF, coordWindow] using
      voleOPRF_eq_of_decode_eq witnessOP29 witnessH29 hV0 h00
  have hr2 : r 2 = witnessW (P 0) (c 0).v (c 0).delta := by
    simpa [r, witnessW, receiverOPRFKeys, receiverOPRF, coordWindow] using
      senderOPRF_eq witnessOP29 witnessH29 hV0 (P 0) ⟨0, 1⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, witnessDistinguisher, decide_eq_true_eq]
  refine ⟨(c 0).delta, ?_⟩
  rw [← hr0, ← hr1, ← hr2]
  exact ⟨hgd.ne (by decide), hgd.ne (by decide), hgd.ne (by decide),
    (hdec 0).trans (hdec 1).symm, (hdec 2).trans (hdec 1).symm⟩

/-- Under `Y₂ = ![![2, 2]]`, `witnessDistinguisher` accepts with probability at most `12 / 29`. -/
private theorem prob_witnessDistinguisher_Y2_le
    (hinjX : Function.Injective fun a ↦ gridCell 1 (witnessX29 a))
    (hOP : ActiveRowsInjective witnessOP29 1 witnessX29 ![![2, 2]] ![0]) :
    ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29
        ![![2, 2]] ![0] ![7]).toOuterMeasure
      {e | witnessDistinguisher (e.storeP 0, (e.vole 0).v, e.storeQ 0 0) = true}).toReal ≤
      12 / 29 := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  rw [execDist_toOuterMeasure_witnessDistinguisher]
  simp only [Matrix.cons_val_zero]
  let good : Set ((Fin 2 → Fin 2 → ZMod 29) × (Fin 2 → VOLECorrelation (ZMod 29) 2)) :=
    {pc | GoodCoord witnessOP29 witnessH29 1 witnessX29 ![2, 2] 0 0 (pc.1 0) (pc.2 0)}
  have hbad : (round1Dist witnessOP29 witnessH29 1 witnessX29).toOuterMeasure goodᶜ ≤ 10 / 29 :=
    (round1_not_goodCoord_le (H := witnessH29) hinjX hOP 0 0).trans_eq
      (by norm_num [ZMod.card, Nat.choose, div_eq_mul_inv])
  rw [show (12 / 29 : ℝ) = (12 / 29 : ℝ≥0∞).toReal by simp [ENNReal.toReal_div]]
  refine ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by norm_num))
    ((PMF.toOuterMeasure_bind_failure_le _ _ good _ (2 / 29) fun pc _ hgood ↦ ?_).trans
      ((add_le_add hbad le_rfl).trans_eq ?_))
  · set r := receiverOPRFKeys witnessOP29 witnessH29 1 (pc.2 0) (pc.1 0) 0 2
    set O := vandermondeOKVS (ZMod 29) 6
    set z0 := witnessOP29.decode (pc.2 0).v ⟨0, 0⟩
    let u := witnessU (pc.1 0) (pc.2 0).v
    let w := witnessW (pc.1 0) (pc.2 0).v
    have hz : z0 ∉ Set.range r := fun ⟨i, hi⟩ ↦
      (by decide : ∀ i : Fin 3, (0 : ℤ) ≠ coordWindow 1 2 i) i (congrArg CellKey.coord
        (hgood.2.2 0 i (by simpa [r, z0, senderOPRFKey, receiverOPRF, witnessCell0] using hi)))
    have hR := mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hgood.1 (by norm_num : 3 ≤ 6))
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    set μ := encodeDist (O.rowMatrix r) (rightInvOrZero (O.rowMatrix r)) fun _ ↦ s 0
    let E (Δ : ZMod 29) : Set (Fin 6 → ZMod 29) :=
      if u Δ ≠ z0 ∧ w Δ ≠ z0 ∧ u Δ ≠ w Δ ∧ u Δ ∉ Set.range r ∧ w Δ ∉ Set.range r then
        {Q | O.decode Q (u Δ) = O.decode Q z0 ∧ O.decode Q (w Δ) = O.decode Q z0} else ∅
    have h1 := congrArg (PMF.toOuterMeasure · {s 0}) (encodeDist_decode_eq_uniform O r
      (rightInvOrZero (O.rowMatrix r)) (fun _ ↦ s 0) (vandermondeOKVS_rowOutsideSpan (by simp) hz))
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, ← one_div] at h1
    have h2 : μ.toOuterMeasure (⋃ Δ : ZMod 29, E Δ) ≤ 1 / 29 := by
      refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ : ZMod 29 ↦ (29 : ℝ≥0∞) / 29 ^ 3) fun Δ _ ↦ by
          dsimp only [E]
          split_ifs with h
          · exact (encodeDist_vandermonde6_triple_eq_le h.1 h.2.1 h.2.2.1 hz h.2.2.2.1
              h.2.2.2.2).trans_eq (by simp [ZMod.card])
          · simp).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat,
        ← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top]) (by simp)]
      norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow]
    refine (μ.toOuterMeasure_mono ?_).trans ((MeasureTheory.measure_union_le _ _).trans
      ((add_le_add h1.le h2).trans_eq ?_))
    · rintro Q ⟨hQ, hsupp⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, witnessDistinguisher, decide_eq_true_eq] at hQ
      obtain ⟨Δ, hu, hw, huw, hQu, hQw⟩ := hQ
      have hdec := encodeDist_correct O r hR (fun _ ↦ s 0) Q hsupp
      rcases em (u Δ ∈ Set.range r) with ⟨i, hi⟩ | hur
      · exact Or.inl (hQu.symm.trans ((congrArg (O.decode Q) hi.symm).trans (hdec i)))
      rcases em (w Δ ∈ Set.range r) with ⟨i, hi⟩ | hwr
      · exact Or.inl (hQw.symm.trans ((congrArg (O.decode Q) hi.symm).trans (hdec i)))
      exact Or.inr (Set.mem_iUnion.2 ⟨Δ, Eq.mpr (congrArg (Q ∈ ·)
        (ite_eq_left_of_eq_true _ _ (eq_true ⟨hu, hw, huw, hur, hwr⟩))) ⟨hQu, hQw⟩⟩)
    · rw [← ENNReal.add_div]
      norm_num
  · rw [← ENNReal.add_div]
    norm_num

/-- Negative witness refuting full-view receiver privacy for `execDist` + `vandermondeOKVS`: on the
`ZMod 29` instance (`d = 2`, `δ = 1`, `nX = 2`, `nY = 1`, `mP = 2`, `mQ = 6`, satisfying
`2 * δ + 1 + nX = 5 ≤ mQ`), both single-query inputs `Y₁ = ![![0, 2]]` and `Y₂ = ![![2, 2]]`
satisfy every hypothesis of `dist_senderQueryView_uniform_le` (injective `gridCell`,
`ActiveRowsInjective`, and no cell-aligned matches), yet the deterministic sender-view
distinguisher `witnessDistinguisher` inspecting only `(e.storeP 0, (e.vole 0).v, e.storeQ 0 0)`
separates them with advantage at least `14 / 29`, so the statistical distance between their sender
views is at least `14 / 29`. -/
private example :
    let Y₁ : Fin 1 → Fin 2 → ℤ := ![![0, 2]]
    let Y₂ : Fin 1 → Fin 2 → ℤ := ![![2, 2]]
    let G : Fin 1 → Fin 2 → ℤ := ![0]
    let targets : Fin 1 → ZMod 29 := ![7]
    let view (e : FuzzyVOLEExec (ZMod 29) 2 2 6 1) := (e.storeP 0, (e.vole 0).v, e.storeQ 0 0)
    2 * 1 + 1 + 2 ≤ 6 ∧
    Function.Injective (fun a ↦ gridCell 1 (witnessX29 a)) ∧
    ActiveRowsInjective witnessOP29 1 witnessX29 Y₁ G ∧
    ActiveRowsInjective witnessOP29 1 witnessX29 Y₂ G ∧
    (∀ a, (a, (0 : Fin 1)) ∉ cellMatches 1 witnessX29 Y₁ G) ∧
    (∀ a, (a, (0 : Fin 1)) ∉ cellMatches 1 witnessX29 Y₂ G) ∧
    ∃ D : (Fin 2 → ZMod 29) × (Fin 2 → ZMod 29) × (Fin 6 → ZMod 29) → Bool,
      (14 / 29 : ℝ) ≤
        |((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₁ G
            targets).toOuterMeasure {e | D (view e) = true}).toReal -
          ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₂ G
            targets).toOuterMeasure {e | D (view e) = true}).toReal| ∧
      (14 / 29 : ℝ) ≤
        dist ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₁ G
            targets).map view)
          ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₂ G
            targets).map view) := by
  intro Y₁ Y₂ G targets view
  have hinj : Function.Injective (fun a ↦ gridCell 1 (witnessX29 a)) := fun a b hab ↦ by
    revert a b hab
    decide
  have hOP1 : ActiveRowsInjective witnessOP29 1 witnessX29 Y₁ G :=
    witnessOP29_activeRowsInjective fun j k₁ k₂ hk₁ hk₂ hh ↦ by
      clear hinj
      rw [CellKey.ext_iff]
      revert hh
      rcases hk₁ with ⟨a, rfl⟩ | ⟨⟨k, i⟩, rfl⟩ <;> rcases hk₂ with ⟨b, rfl⟩ | ⟨⟨k', i'⟩, rfl⟩ <;>
        decide +revert
  have hOP2 : ActiveRowsInjective witnessOP29 1 witnessX29 Y₂ G :=
    witnessOP29_activeRowsInjective fun j k₁ k₂ hk₁ hk₂ hh ↦ by
      clear hinj hOP1
      rw [CellKey.ext_iff]
      revert hh
      rcases hk₁ with ⟨a, rfl⟩ | ⟨⟨k, i⟩, rfl⟩ <;> rcases hk₂ with ⟨b, rfl⟩ | ⟨⟨k', i'⟩, rfl⟩ <;>
        decide +revert
  have hno1 : ∀ a, (a, (0 : Fin 1)) ∉ cellMatches 1 witnessX29 Y₁ G := by decide
  have hno2 : ∀ a, (a, (0 : Fin 1)) ∉ cellMatches 1 witnessX29 Y₂ G := by decide
  have hadv : (14 / 29 : ℝ) ≤
      |((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₁ G
          targets).toOuterMeasure {e | witnessDistinguisher (view e) = true}).toReal -
        ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₂ G
          targets).toOuterMeasure {e | witnessDistinguisher (view e) = true}).toReal| := by
    have h1 := prob_witnessDistinguisher_Y1_ge
    have h2 := prob_witnessDistinguisher_Y2_le hinj hOP2
    exact (by linarith : (14 / 29 : ℝ) ≤ _).trans (le_abs_self _)
  refine ⟨by norm_num, hinj, hOP1, hOP2, hno1, hno2, witnessDistinguisher, hadv, hadv.trans ?_⟩
  have hdist := PMF.abs_toOuterMeasure_toReal_sub_le_dist
    ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₁ G
      targets).map view)
    ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₂ G
      targets).map view) {v | witnessDistinguisher v = true}
  simpa only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] using hdist

end Witness

end Cslib.Crypto.Protocols.FuzzyVOLEPSI
