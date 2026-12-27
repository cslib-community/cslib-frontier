/-
Copyright (c) 2026 Peter Rindal, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.Recording
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Collision
import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.CollisionProgress
import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedCollision
import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Support
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt

/-!
# Late missed hits and collision bounds for compressed-oracle extraction

This module bounds the probability that a classical read in the second stage of the two-stage
quantum UC first-hit recording experiment returns the target value `t` at an address `x` that
disagrees with the first-hit address recorded between stages.

The argument splits late disagreement on any basis state into two events: either the compressed
database fails to hold `t` at some read-hit address `x` (bounded per address by `2 / 2 ^ n` via
the single-register compression operator `F` on `|some t⟩` and union-bounded over at most `r`
read hits), or the compressed database contains a value collision (bounded by `(32 / 9) * q ^ 3 /
2 ^ n` over `q`-local database programs). Combining this late-measurement bound with the
measurement-reordering estimate from `Recording.lean` gives the full late-disagreement bound for
the wire-level recording experiment.

## Main definitions

No new public definitions; all results are stated over `DBLocal`, `recordFirstHitStep`,
`OracleLayout.DBLayout`, `RoutedOracle.Coupled`, and `Cslib.Quantum.CompressedOracle.collisionProj`.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.DBLocal.collisionMass_le`: a `q`-bounded
  `DBLocal` program starting from a `0`-sparse state produces collision mass at most
  `(32 / 9) * q ^ 3 / 2 ^ n * ‖φ‖ ^ 2`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.norm_sq_not_valueHit_typedBridge_le`: a purified
  table state supported on `T x = t` has squared norm at most `(2 / 2 ^ n) * ‖χ‖ ^ 2` outside
  `valueHit t x` after applying `DBLayout.typedBridge`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.massLast_lateDisagree_le`: when the first-hit
  measurement is deferred to the end of the two-stage experiment, late disagreement has mass at
  most `(2 * r / 2 ^ n + (32 / 9) * q ^ 3 / 2 ^ n) * ‖ψ‖ ^ 2`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.histMass_recordFirstHit_lateDisagree_le`:
  wire-level `recordFirstHitStep` late disagreement has `histMass` at most
  `(q * (8 * √(2 / 2 ^ n)) + 2 * r / 2 ^ n + (32 / 9) * q ^ 3 / 2 ^ n) * ‖ψ‖ ^ 2`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.expect_recordFirstHit_lateDisagree_le`:
  expected late-disagreement probability on a pure unit state `ψ` under `ProbOracleComp.runWith`.

## References

* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum
  Random-Oracle Model*][DonFehrMajenzSchaffner2022]
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

open Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle OracleHistory
open scoped Kronecker Matrix

/-! ### Internal helpers for `DBLocal` collision growth -/

/-- Collision projector on the decoded dense database wires of `L`. -/
private noncomputable abbrev dbCollisionProj {V : Type} [Wires V] {X : Type} [Fintype X]
    [DecidableEq X] {n : ℕ} (L : OracleLayout.DBLayout V X n) (Ref : Type) [DecidableEq Ref] :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  collisionProj (fun z : ClosedDev V Ref => dbDec (L.dbWires z.1)) (fun _ v => v)

/-- Collision-free `k`-sparse projector on the decoded dense database wires of `L`. -/
private noncomputable abbrev dbCollisionFreeProj {V : Type} [Wires V] {X : Type} [Fintype X]
    [DecidableEq X] {n : ℕ} (L : OracleLayout.DBLayout V X n) (Ref : Type) [DecidableEq Ref]
    (k : ℕ) : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  collisionFreeProj (fun z : ClosedDev V Ref => dbDec (L.dbWires z.1)) (fun _ v => v) k

private theorem commute_dbCollisionProj_of_keepsDB {V : Type} [Wires V] {X : Type} [Fintype X]
    [DecidableEq X] {n : ℕ} {L : OracleLayout.DBLayout V X n} {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] {A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (hA : L.KeepsDB Ref A) :
    Commute A (dbCollisionProj L Ref) :=
  mul_diagonal_eq_diagonal_mul_of_apply_ne_zero fun i j hij => by simp only [hA i j hij]

private theorem placed_collisionTransition_bound {V : Type} [Wires V] {X : Type} [Fintype X]
    [DecidableEq X] {n : ℕ} (L : OracleLayout.DBLayout V X n) (Ref : Type) [Fintype Ref]
    [DecidableEq Ref] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    (e : ClosedDev V Ref ≃ ι × κ) (G : Matrix ι ι ℂ) (db : ι → DenseDB X n)
    (hdb : ∀ z, db (e z).1 = dbDec (L.dbWires z.1)) (k : ℕ) {b : ℝ}
    (hG : NormBound
      (collisionProj db (fun _ v => v) * G * collisionFreeProj db (fun _ v => v) k) b) :
    let A := (G ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix e e
    NormBound (dbCollisionProj L Ref * A * dbCollisionFreeProj L Ref k) b := by
  have : Fintype κ := Fintype.ofFinite κ
  have hdiag (f : DenseDB X n → ℂ) :
      (Matrix.diagonal fun z : ClosedDev V Ref => f (dbDec (L.dbWires z.1))) =
        (Matrix.diagonal (fun i : ι => f (db i)) ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix e e := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, Matrix.submatrix_diagonal_equiv]
    exact congrArg Matrix.diagonal <| funext fun z => by simp only [Function.comp_def, mul_one, hdb]
  dsimp only
  rw [show dbCollisionProj L Ref =
        (collisionProj db (fun _ v => v) ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix e e from
        hdiag (fun d => if HasCollision (fun _ v => v) d then 1 else 0),
    show dbCollisionFreeProj L Ref k =
        (collisionFreeProj db (fun _ v => v) k ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix e e from
        hdiag (fun d => if ¬ HasCollision (fun _ v => v) d ∧ dbSize d ≤ k then 1 else 0),
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one]
  exact hG.kronecker_one.submatrix e

private theorem normBound_collision_query {V : Type} [Wires V] {X : Type} [Fintype X]
    [DecidableEq X] {n a : ℕ} (L : OracleLayout.DBLayout V X n) (Ref : Type) [Fintype Ref]
    [DecidableEq Ref] (aw : Fin a ↪ V) (ow : Fin n ↪ V) (hq : L.QueryWires aw ow)
    (addr : (Fin a → Bool) → Option X) (k : ℕ) :
    let G := placedGate Ref (L.queryEmb aw ow hq) (typedQueryGate (fun _ => .refl _) addr)
    NormBound (dbCollisionProj L Ref * G * dbCollisionFreeProj L Ref k)
      (2 * √(2 * (k : ℝ) / 2 ^ n)) := by
  dsimp only
  rw [OracleLayout.placedGate_eq_submatrix, typedQueryGate_coe]
  let e := (OracleLayout.gateSplit Ref (L.queryEmb aw ow hq)).trans
    ((queryWiresEquiv X a n).prodCongr (Equiv.refl _))
  refine placed_collisionTransition_bound L Ref e
    (typedDenseQuery Unit (fun _ => .refl _) addr) (dbDec ∘ queryDatabase) (fun z => ?_) k ?_
  · change dbDec (queryDatabase (queryWiresEquiv X a n
      (OracleLayout.gateSplit Ref (L.queryEmb aw ow hq) z).1)) = dbDec (L.dbWires z.1)
    rw [OracleLayout.gateSplit_apply, L.queryWiresEquiv_comp_queryEmb]
  · have h := normBound_collisionProj_typedDenseQuery_collisionFreeProj
      Unit (fun _ : X => Function.Embedding.refl (Fin n → Bool)) addr dbDec
      (fun b => funext fun x => by
        rw [dbDec, typedDbEmbed_apply]
        cases b x with
        | none => simp [typedRegEmbed_none, regDec]
        | some v => simp [typedRegEmbed_some, regDec_regEmbed])
      (fun _ v => v) (Γ := 1) (κ := 2 ^ n)
      (fun _ _ _ u => by simp [Finset.filter_eq']) (by positivity) (fun _ => by simp) k
    simpa only [Nat.cast_one, mul_one, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem normBound_collision_read {V : Type} [Wires V] {X : Type} [Fintype X]
    [DecidableEq X] {n : ℕ} (L : OracleLayout.DBLayout V X n) (Ref : Type) [Fintype Ref]
    [DecidableEq Ref] (x : X) (k : ℕ) :
    let G := placedGate Ref (L.readEmb x) (typedReadGate (Function.Embedding.refl _))
    NormBound (dbCollisionProj L Ref * G * dbCollisionFreeProj L Ref k)
      (2 * √(2 * (k : ℝ) / 2 ^ n)) := by
  dsimp only
  rw [OracleLayout.DBLayout.placed_typedRead Ref (fun _ => Function.Embedding.refl _) x]
  refine placed_collisionTransition_bound L Ref (L.readSplit Ref) _
    (fun i => dbDec i.2) (fun _ => rfl) k ?_
  have h := normBound_collisionProj_typedReadReg_collisionFreeProj x
    (Function.Embedding.refl (Fin n → Bool)) (fun _ => regDec)
    (fun o => by
      cases o with
      | none => simp [typedRegEmbed_none, regDec]
      | some v => simp [typedRegEmbed_some, regDec_regEmbed])
    (fun _ v => v) (Γ := 1) (fun _ _ u => by simp [Finset.filter_eq']) k
  simp only [Nat.cast_one, mul_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

private theorem sqrt_collisionMass_le_of_split {V : Type} [Wires V] {X : Type} [Fintype X]
    [DecidableEq X] {n : ℕ} (L : OracleLayout.DBLayout V X n) (Ref : Type) [Fintype Ref]
    [DecidableEq Ref] {α R : Type} [Fintype R]
    (G : R → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (hG : ∀ v : EuclideanSpace ℂ (ClosedDev V Ref), ∑ r, ‖(G r).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2)
    (hK : ∀ r, L.KeepsDB Ref (G r)) (Y' : R → ProbOracleComp (ClosedPorts V) α)
    {B : ℝ} (hB : 0 ≤ B) (φ : EuclideanSpace ℂ (ClosedDev V Ref))
    (ih : ∀ r, √(massLast (fun _ : Unit => dbCollisionProj L Ref) (Y' r)
        ((G r).toEuclideanLin φ) (fun _ _ => 1)) ≤
      ‖(dbCollisionProj L Ref).toEuclideanLin ((G r).toEuclideanLin φ)‖ +
        B * ‖(G r).toEuclideanLin φ‖) :
    √(∑ r, massLast (fun _ : Unit => dbCollisionProj L Ref) (Y' r)
        ((G r).toEuclideanLin φ) (fun _ _ => 1)) ≤
      ‖(dbCollisionProj L Ref).toEuclideanLin φ‖ + B * ‖φ‖ := by
  let P := dbCollisionProj L Ref
  let a : R → ℝ := fun r => ‖P.toEuclideanLin ((G r).toEuclideanLin φ)‖
  let b : R → ℝ := fun r => ‖(G r).toEuclideanLin φ‖
  have ha : ∑ r, a r ^ 2 = ‖P.toEuclideanLin φ‖ ^ 2 := by
    rw [← hG (P.toEuclideanLin φ)]
    exact Finset.sum_congr rfl fun r _ => by
      dsimp only [a]
      rw [toEuclideanLin_comm_apply (commute_dbCollisionProj_of_keepsDB (hK r)).symm]
  have hcs : ∑ r, a r * b r ≤ ‖P.toEuclideanLin φ‖ * ‖φ‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (∑ r, a r * b r) ^ 2
        ≤ (∑ r, a r ^ 2) * ∑ r, b r ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      _ = (‖P.toEuclideanLin φ‖ * ‖φ‖) ^ 2 := by rw [ha, hG φ]; ring
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ r, massLast (fun _ : Unit => dbCollisionProj L Ref) (Y' r)
        ((G r).toEuclideanLin φ) (fun _ _ => 1)
      ≤ ∑ r, (a r + B * b r) ^ 2 :=
        Finset.sum_le_sum fun r _ => (Real.sqrt_le_left (by positivity)).mp (ih r)
    _ = ∑ r, a r ^ 2 + 2 * B * ∑ r, a r * b r + B ^ 2 * ∑ r, b r ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (‖P.toEuclideanLin φ‖ + B * ‖φ‖) ^ 2 := by rw [ha, hG φ]; nlinarith

private theorem sqrt_collisionMass_le_of_dbLocal {V : Type} [Wires V] {X : Type} [Fintype X]
    [LinearOrder X] {n q : ℕ} {L : OracleLayout.DBLayout V X n} (Ref : Type) [Fintype Ref]
    [DecidableEq Ref] {α : Type} {Y : ProbOracleComp (ClosedPorts V) α} (hY : DBLocal L q Y)
    (k : ℕ) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (hφ : L.CSparse Ref k φ) :
    √(massLast (fun _ : Unit => dbCollisionProj L Ref) Y φ (fun _ _ => 1)) ≤
      ‖(dbCollisionProj L Ref).toEuclideanLin φ‖ +
        (∑ j ∈ Finset.Ico k (k + q), 2 * √(2 * (j : ℝ) / 2 ^ n)) * ‖φ‖ := by
  let P := dbCollisionProj L Ref
  let S (k m : ℕ) : ℝ := ∑ j ∈ Finset.Ico k (k + m), 2 * √(2 * (j : ℝ) / 2 ^ n)
  have hS0 (k m : ℕ) : 0 ≤ S k m := Finset.sum_nonneg fun _ _ => by positivity
  have hcost {q' k m : ℕ} {φ : EuclideanSpace ℂ (ClosedDev V Ref)} (hφ : L.CSparse Ref k φ)
      {w : Fin m ↪ V} {U : Gate m} {mass : ℝ}
      (ht : NormBound (P * placedGate Ref w U * dbCollisionFreeProj L Ref k)
        (2 * √(2 * (k : ℝ) / 2 ^ n)))
      (hcont : √mass ≤ ‖P.toEuclideanLin ((placedGate Ref w U).toEuclideanLin φ)‖ +
        S (k + 1) q' * ‖(placedGate Ref w U).toEuclideanLin φ‖) :
      √mass ≤ ‖P.toEuclideanLin φ‖ + S k (q' + 1) * ‖φ‖ := by
    have hstep := SparseOn.norm_collisionProj_apply_le hφ
      (fun v => by rw [one_mul, norm_placedGate]) ht
    rw [norm_placedGate] at hcont
    refine hcont.trans ((add_le_add hstep le_rfl).trans_eq ?_)
    simp only [S, show k + (q' + 1) = (k + 1) + q' by omega,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : k < (k + 1) + q')]
    ring
  induction hY generalizing k φ with
  | pure a =>
    rw [massLast_pure, Fintype.sum_unique, one_mul, Real.sqrt_sq (norm_nonneg _)]
    exact le_add_of_nonneg_right (mul_nonneg (hS0 k _) (norm_nonneg _))
  | @mono q q' _ hq _ ih =>
    exact (ih k φ hφ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        fun _ _ _ => by positivity) (norm_nonneg _)))
  | @sample q m cont _ ih =>
    have hB := hS0 k q
    rw [massLast_sample, Real.sqrt_le_left (by positivity)]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_left (by positivity)).mp (ih i k φ hφ)) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  | @measure q m w _ cont _ ih =>
    rw [massLast_measure]
    exact sqrt_collisionMass_le_of_split L Ref (placedOutcome Ref w) (sum_norm_sq_placedOutcome w)
      (fun x => L.keepsDB_placedOutcome Ref w x) cont (hS0 k q) φ
      (fun x => ih x k _ ((L.keepsDB_placedOutcome Ref w x).cSparse_apply hφ))
  | @same q m w hw U cont _ ih =>
    have hK := L.keepsDB_placedGate Ref hw.1 U
    simpa only [massLast_unitary, norm_placedGate,
      toEuclideanLin_comm_apply (commute_dbCollisionProj_of_keepsDB hK).symm] using
      ih k _ (hK.cSparse_apply hφ)
  | @query q a aw ow hq addr cont _ ih =>
    rw [massLast_unitary]
    exact hcost hφ (normBound_collision_query L Ref aw ow hq addr k)
      (ih (k + 1) _ (RoutedOracle.cSparse_query_of_dbWires (fun _ => .refl _)
        (L.queryEmb aw ow hq) (L.queryWiresEquiv_comp_queryEmb aw ow hq) addr hφ))
  | @read q x cont _ ih =>
    rw [RoutedOracle.readStep, massLast_unitary, massLast_measure]
    refine hcost hφ (normBound_collision_read L Ref x k)
      (sqrt_collisionMass_le_of_split L Ref (placedOutcome Ref L.scr)
        (sum_norm_sq_placedOutcome L.scr) (fun s => L.keepsDB_placedOutcome Ref L.scr s) _
        (hS0 (k + 1) q) _ fun s => ?_)
    have hKs := L.keepsDB_placedGate Ref L.missesDB_scr (OracleLayout.xorConstGate s)
    simpa only [massLast_unitary, norm_placedGate,
      toEuclideanLin_comm_apply (commute_dbCollisionProj_of_keepsDB hKs).symm] using
      ih _ (k + 1) _ (hKs.cSparse_apply ((L.keepsDB_placedOutcome Ref L.scr s).cSparse_apply
        (RoutedOracle.cSparse_readGate (fun _ => .refl _) x hφ)))

/-! ### Internal helpers for single-register missed-hit bound -/

private theorem norm_sq_not_valueHit_eq {W V : Type} [Wires W] [Wires V] {X : Type}
    [Fintype X] [DecidableEq X] {n : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V}
    (hι : L.Avoids ι) (Ref : Type) [Fintype Ref] [DecidableEq Ref] (x : X) (t : Fin n → Bool)
    (χ : EuclideanSpace ℂ (ClosedDev W Ref ×
      Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool))) :
    ‖(Cslib.Quantum.outcomeProjection
        (fun z : ClosedDev V Ref => decide (OracleLayout.DBLayout.valueHit t x (L.dbWires z.1)))
        false).toEuclideanLin
      (OracleLayout.DBLayout.typedBridge Ref (fun _ => Function.Embedding.refl _) hι χ)‖ ^ 2 =
      ‖(Cslib.Quantum.TableRegister.onRegister (D := ClosedDev W Ref)
          (W := fun _ : X => Option (Fin n → Bool)) x
          (Matrix.diagonal fun o : Option (Fin n → Bool) =>
            if o = some t then (0 : ℂ) else 1)).toEuclideanLin
        ((J (ClosedDev W Ref) (fun _ : X => Fin n → Bool)).toEuclideanLin χ)‖ ^ 2 := by
  let e := OracleLayout.DBLayout.typedBridgeEmb Ref (fun _ => Function.Embedding.refl _) hι
  let B := Cslib.Quantum.outcomeProjection
      (fun z : ClosedDev V Ref => decide (OracleLayout.DBLayout.valueHit t x (L.dbWires z.1)))
      false
  let M := Cslib.Quantum.TableRegister.onRegister (D := ClosedDev W Ref)
      (W := fun _ : X => Option (Fin n → Bool)) x
      (Matrix.diagonal fun o : Option (Fin n → Bool) => if o = some t then (0 : ℂ) else 1)
  have hBM : B.toEuclideanLin (embedVec e
        ((J (ClosedDev W Ref) (fun _ : X => Fin n → Bool)).toEuclideanLin χ)) =
      embedVec e (M.toEuclideanLin
        ((J (ClosedDev W Ref) (fun _ : X => Fin n → Bool)).toEuclideanLin χ)) := by
    refine toEuclideanLin_embedVec_of_apply ?_ ?_ _
    · intro p p'
      rw [show M = TableRegister.ctrl fun b => (if b x = some t then (0 : ℂ) else 1) • 1 from
          onRegister_diagonal x _]
      simp only [B, outcomeProjection_eq_diagonal, Matrix.diagonal_apply, TableRegister.ctrl_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hpp : p = p'
      · subst hpp
        have hval : OracleLayout.DBLayout.valueHit t x (L.dbWires (e p).1) ↔ p.2 x = some t := by
          simp only [OracleLayout.DBLayout.valueHit, e,
            OracleLayout.DBLayout.typedBridgeEmb_apply, hι.dbWires_assemble, typedDbEmbed_apply]
          cases p.2 x with
          | none => simp [typedRegEmbed_none, regDec]
          | some v => simp [typedRegEmbed_some, regDec_regEmbed]
        simp [hval]
      · simp only [e.injective.ne hpp, ↓reduceIte]
        by_cases h2 : p.2 = p'.2
        · have h1 : p.1 ≠ p'.1 := fun h1 => hpp (Prod.ext h1 h2)
          simp [h2, h1]
        · simp [h2]
    · intro c p'
      have hne : c.val ≠ e p' := fun h => c.property ⟨p', h.symm⟩
      simp [B, outcomeProjection_eq_diagonal, hne]
  -- `typedBridge` unfolds to `embedVec e ∘ J.toEuclideanLin`.
  change ‖B.toEuclideanLin (embedVec e
      ((J (ClosedDev W Ref) (fun _ : X => Fin n → Bool)).toEuclideanLin χ))‖ ^ 2 = _
  rw [hBM, norm_embedVec]

/-! ### Internal helpers for late-disagreement event decomposition -/

private theorem lateDisagree_imp_miss_or_coll {X : Type} [Fintype X] [LinearOrder X]
    {n : ℕ} (t : Fin n → Bool) (S : Finset X) (y : DenseWires X n)
    (h : ∃ x ∈ S, some x ≠ firstHit (OracleLayout.DBLayout.valueHit t) y) :
    (∃ x ∈ S, ¬ OracleLayout.DBLayout.valueHit t x y) ∨
      HasCollision (fun _ v => v) (dbDec y) := by
  by_cases hmiss : ∃ x ∈ S, ¬ OracleLayout.DBLayout.valueHit t x y
  · exact Or.inl hmiss
  · right
    obtain ⟨x, hxS, hne⟩ := h
    have hx : OracleLayout.DBLayout.valueHit t x y :=
      not_not.mp fun hnx => hmiss ⟨x, hxS, hnx⟩
    cases hfh : firstHit (OracleLayout.DBLayout.valueHit t) y with
    | none => exact absurd hx (firstHit_eq_none_iff.mp hfh x)
    | some ξ =>
      exact ⟨x, ξ, fun heq => hne (by rw [hfh, heq]), t, t, hx,
        (firstHit_eq_some_iff.mp hfh).1, rfl⟩

private theorem sum_firstHitMeas_lateDisagree_le {V : Type} [Wires V] {X : Type} [Fintype X]
    [LinearOrder X] {n : ℕ} (L : OracleLayout.DBLayout V X n) (Ref : Type) [Fintype Ref]
    [DecidableEq Ref] (t : Fin n → Bool) (S : Finset X)
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ ξ, (if ∃ x ∈ S, some x ≠ ξ then (1 : ℝ) else 0) *
        ‖(L.firstHitMeas Ref t ξ).toEuclideanLin v‖ ^ 2 ≤
      (∑ x ∈ S, ‖(Cslib.Quantum.outcomeProjection
          (fun z : ClosedDev V Ref => decide (OracleLayout.DBLayout.valueHit t x (L.dbWires z.1)))
          false).toEuclideanLin v‖ ^ 2) +
        ‖(dbCollisionProj L Ref).toEuclideanLin v‖ ^ 2 := by
  simp only [OracleLayout.DBLayout.firstHitMeas, outcomeProjection_toEuclideanLin,
    EuclideanSpace.norm_sq_eq, projOutcomes_apply, decide_eq_false_iff_not, dbCollisionProj,
    collisionProj, Matrix.ofLp_toLpLin, Matrix.mulVec_diagonal,
    apply_ite (fun c : ℂ => ‖c‖ ^ 2), norm_zero, zero_pow two_ne_zero, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, one_mul,
    zero_mul, apply_ite (fun c : ℂ => ‖c‖ ^ 2), norm_zero, zero_pow two_ne_zero]
  have h0 : 0 ≤ ∑ x ∈ S, if ¬ OracleLayout.DBLayout.valueHit t x (L.dbWires z.1)
      then ‖v.ofLp z‖ ^ 2 else 0 := Finset.sum_nonneg fun _ _ => by positivity
  by_cases h : ∃ x ∈ S, some x ≠ firstHit (OracleLayout.DBLayout.valueHit t) (L.dbWires z.1)
  · simp only [h, ↓reduceIte]
    rcases lateDisagree_imp_miss_or_coll t S (L.dbWires z.1) h with ⟨x, hxS, hnx⟩ | hc
    · refine le_add_of_le_of_nonneg ?_ (by split_ifs <;> positivity)
      simpa only [hnx, not_false_eq_true, ↓reduceIte] using Finset.single_le_sum
        (f := fun x' => if ¬ OracleLayout.DBLayout.valueHit t x' (L.dbWires z.1)
          then ‖v.ofLp z‖ ^ 2 else 0) (fun _ _ => by positivity) hxS
    · simp only [hc, ↓reduceIte, le_add_iff_nonneg_left, h0]
  · simp only [h, ↓reduceIte]
    exact add_nonneg h0 (by split_ifs <;> positivity)

private theorem sum_weight_mul_le_mul_norm_sq_add {V : Type} [Wires V]
    {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Y : ProbOracleComp (ClosedPorts V) α) (v : EuclideanSpace ℂ (ClosedDev V Ref))
    (c : ℝ) (f g : History Y → ℝ)
    (hfg : ∀ h, f h ≤ c * ‖(OracleLayout.placedKraus Ref Y h).toEuclideanLin v‖ ^ 2 + g h) :
    ∑ h, History.weight Y h * f h ≤ c * ‖v‖ ^ 2 + ∑ h, History.weight Y h * g h := by
  refine (Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left (hfg h) (History.weight_nonneg Y h)).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← History.sum_weight_mul_norm_sq Y v,
    Finset.mul_sum, OracleLayout.placedKraus]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)

/-! ### Public headline theorems -/

/-- A `q`-bounded `DBLocal` program starting from a `0`-sparse state produces collision mass at
most `(32 / 9) * q ^ 3 / 2 ^ n * ‖φ‖ ^ 2`. -/
theorem DBLocal.collisionMass_le {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X]
    {n q : ℕ} {L : OracleLayout.DBLayout V X n} (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    {α : Type} {Y : ProbOracleComp (ClosedPorts V) α} (hY : DBLocal L q Y)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (hφ : L.CSparse Ref 0 φ) :
    ∑ h : History Y, History.weight Y h *
      ‖(Cslib.Quantum.CompressedOracle.collisionProj
          (fun z : ClosedDev V Ref => Cslib.Quantum.CompressedOracle.dbDec (L.dbWires z.1))
          (fun _ v => v)).toEuclideanLin
        ((OracleLayout.placedKraus Ref Y h).toEuclideanLin φ)‖ ^ 2 ≤
      (32 / 9 : ℝ) * (q : ℝ) ^ 3 / 2 ^ n * ‖φ‖ ^ 2 := by
  have hsqrt := sqrt_collisionMass_le_of_dbLocal Ref hY 0 φ hφ
  simp only [massLast_eq_sum, Fintype.sum_unique, one_mul,
    SparseOn.collisionProj_eq_zero hφ (fun _ v => v), norm_zero, zero_add,
    Nat.Ico_zero_eq_range] at hsqrt
  have hsum : ∑ j ∈ Finset.range q, 2 * √(2 * (j : ℝ) / 2 ^ n) ≤
      4 / 3 * √(2 / 2 ^ n) * ((q : ℝ) * √(q : ℝ)) := by
    rw [show ∑ j ∈ Finset.range q, 2 * √(2 * (j : ℝ) / 2 ^ n) =
        2 * √(2 / 2 ^ n) * ∑ j ∈ Finset.range q, √(j : ℝ) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [show 2 * (j : ℝ) / 2 ^ n = (2 / 2 ^ n) * (j : ℝ) by ring,
          Real.sqrt_mul (by positivity)]
        ring]
    exact (mul_le_mul_of_nonneg_left (ForMathlib.Finset.sum_range_sqrt_le q)
      (by positivity)).trans_eq (by ring)
  refine ((Real.sqrt_le_left (by positivity)).mp
    (hsqrt.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)))).trans_eq ?_
  calc (4 / 3 * √(2 / 2 ^ n) * ((q : ℝ) * √(q : ℝ)) * ‖φ‖) ^ 2
      = 16 / 9 * √(2 / 2 ^ n) ^ 2 * ((q : ℝ) ^ 2 * √(q : ℝ) ^ 2) * ‖φ‖ ^ 2 := by ring
    _ = _ := by
        rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / 2 ^ n), Real.sq_sqrt (Nat.cast_nonneg q)]
        ring

/-- If a purified table state is supported on tables with `T x = t`, its image under
`DBLayout.typedBridge` has squared norm at most `(2 / 2 ^ n) * ‖χ‖ ^ 2` on basis states where
register `x` fails `valueHit t`. -/
theorem norm_sq_not_valueHit_typedBridge_le {W V : Type} [Wires W] [Wires V] {X : Type}
    [Fintype X] [DecidableEq X] {n : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V}
    (hι : L.Avoids ι) (Ref : Type) [Fintype Ref] [DecidableEq Ref] (x : X) (t : Fin n → Bool)
    (χ : EuclideanSpace ℂ (ClosedDev W Ref ×
      Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool)))
    (hχ : ∀ p, χ.ofLp p ≠ 0 → p.2 x = t) :
    ‖(Cslib.Quantum.outcomeProjection
        (fun z : ClosedDev V Ref => decide (OracleLayout.DBLayout.valueHit t x (L.dbWires z.1)))
        false).toEuclideanLin
      (OracleLayout.DBLayout.typedBridge Ref (fun _ => Function.Embedding.refl _) hι χ)‖ ^ 2 ≤
      (2 / 2 ^ n : ℝ) * ‖χ‖ ^ 2 := by
  rw [norm_sq_not_valueHit_eq hι Ref x t χ, norm_sq_onRegister_ne_some_J_eq x t χ hχ]
  have h := Cslib.Crypto.QROM.norm_sq_projOutcomes_ne_localDecomp_ket_some (Fin n → Bool) t
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

private theorem massLast_lateDisagree_stage2_le {W V : Type} [Wires W] [Wires V] {X : Type}
    [Fintype X] [LinearOrder X] {n r : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V}
    (hι : L.Avoids ι) (Ref : Type) [Fintype Ref] [DecidableEq Ref] {β : Type}
    (t : Fin n → Bool)
    {Y₂ : Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) β}
    {Y₂' : ProbOracleComp (ClosedPorts V) β}
    (hC₂ : RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι Y₂ Y₂')
    (readHits : β → Finset X) (hr : ∀ b, (readHits b).card ≤ r)
    (hsound : ∀ T (h : History (Y₂ T)),
      ∀ x ∈ readHits (History.output (Y₂ T) h), T x = t)
    (χ : EuclideanSpace ℂ (ClosedDev W Ref ×
      Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool))) :
    let v := OracleLayout.DBLayout.typedBridge Ref (fun _ => Function.Embedding.refl _) hι χ
    OracleHistory.massLast (L.firstHitMeas Ref t) Y₂' v
        (fun b ξ => if ∃ x ∈ readHits b, some x ≠ ξ then 1 else 0) ≤
      2 * (r : ℝ) / 2 ^ n * ‖v‖ ^ 2 +
        massLast (fun _ : Unit => dbCollisionProj L Ref) Y₂' v (fun _ _ => 1) := by
  intro v
  rw [massLast_eq_sum, massLast_eq_sum]
  simp only [Fintype.sum_unique, one_mul]
  refine sum_weight_mul_le_mul_norm_sq_add Y₂' v (2 * (r : ℝ) / 2 ^ n) _ _ fun h => ?_
  let S := readHits (History.output Y₂' h)
  let w := (OracleLayout.placedKraus Ref Y₂' h).toEuclideanLin v
  refine (sum_firstHitMeas_lateDisagree_le L Ref t S w).trans (add_le_add ?_ le_rfl)
  obtain ⟨χh, hχh_eq, hχh_supp⟩ := hC₂.exists_typedBridge_placedKraus_of_support hι χ
    (fun _ => True) (fun _ _ => trivial) (fun T b => ∀ x ∈ readHits b, T x = t)
    (fun T _ => hsound T) h
  have hS : ∑ x ∈ S, ‖(Cslib.Quantum.outcomeProjection
        (fun z : ClosedDev V Ref => decide (OracleLayout.DBLayout.valueHit t x (L.dbWires z.1)))
        false).toEuclideanLin w‖ ^ 2 ≤ (S.card : ℝ) * ((2 / 2 ^ n : ℝ) * ‖w‖ ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => by
      rw [show w = OracleLayout.DBLayout.typedBridge Ref
          (fun _ => Function.Embedding.refl _) hι χh from hχh_eq,
        OracleLayout.DBLayout.norm_typedBridge]
      exact norm_sq_not_valueHit_typedBridge_le hι Ref x t χh (fun p hp => hχh_supp p hp x hx)
  exact hS.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hr (History.output Y₂' h))) (by positivity)).trans_eq (by ring))

/-- In the deferred-measurement two-stage experiment, the weighted mass of histories where some
read-hit address disagrees with the final first-hit measurement is at most
`(2 * r / 2 ^ n + (32 / 9) * q ^ 3 / 2 ^ n) * ‖ψ‖ ^ 2`. -/
theorem massLast_lateDisagree_le {W V : Type} [Wires W] [Wires V] {X : Type} [Fintype X]
    [LinearOrder X] {n q r : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V}
    (hι : L.Avoids ι) (Ref : Type) [Fintype Ref] [DecidableEq Ref] {β γ : Type}
    {Y₁ : Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) (β ⊕ (Fin n → Bool) × γ)}
    {Y₁' : ProbOracleComp (ClosedPorts V) (β ⊕ (Fin n → Bool) × γ)}
    (hC₁ : RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι Y₁ Y₁')
    {Y₂ : (Fin n → Bool) → γ → Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) β}
    {Y₂' : (Fin n → Bool) → γ → ProbOracleComp (ClosedPorts V) β}
    (hC₂ : ∀ t c, RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι (Y₂ t c) (Y₂' t c))
    (hD : DBLocal L q (Y₁' >>= Sum.elim pure fun p => Y₂' p.1 p.2))
    (readHits : β → Finset X) (hr : ∀ b, (readHits b).card ≤ r)
    (hsound : ∀ t c T (h : History (Y₂ t c T)),
      ∀ x ∈ readHits (History.output (Y₂ t c T) h), T x = t)
    (ψ : EuclideanSpace ℂ (ClosedDev W Ref)) :
    let u := OracleLayout.DBLayout.typedBridge Ref (fun _ => Function.Embedding.refl _) hι
      (Cslib.Quantum.PurifiedOracle.allPlus ψ)
    ∑ h : History Y₁', History.weight Y₁' h *
      (match History.output Y₁' h with
      | .inl _ => (0 : ℝ)
      | .inr p => OracleHistory.massLast (L.firstHitMeas Ref p.1) (Y₂' p.1 p.2)
          ((OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u)
          (fun b ξ => if ∃ x ∈ readHits b, some x ≠ ξ then 1 else 0)) ≤
      (2 * (r : ℝ) / 2 ^ n + (32 / 9 : ℝ) * (q : ℝ) ^ 3 / 2 ^ n) * ‖ψ‖ ^ 2 := by
  intro u
  have hu_eq : u = embedVec (OracleLayout.DBLayout.devEmb Ref L ι) ψ :=
    OracleLayout.DBLayout.typedBridge_allPlus Ref (fun _ => Function.Embedding.refl _) hι ψ
  refine (sum_weight_mul_le_mul_norm_sq_add Y₁' u (2 * (r : ℝ) / 2 ^ n) _
    (fun h => massLast (fun _ : Unit => dbCollisionProj L Ref)
      (Sum.elim pure (fun p => Y₂' p.1 p.2) (History.output Y₁' h))
      ((OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u) (fun _ _ => 1)) fun h => ?_).trans ?_
  · cases ho : History.output Y₁' h with
    | inl b =>
      rw [Sum.elim_inl,
        show (pure b : ProbOracleComp (ClosedPorts V) β) = PFunctor.FreeM.pure b from rfl,
        massLast_pure, Fintype.sum_unique, one_mul]
      positivity
    | inr p =>
      obtain ⟨χ, hχ⟩ := hC₁.exists_typedBridge_placedKraus hι (PurifiedOracle.allPlus ψ) h
      simpa only [Sum.elim_inr,
        show (OracleLayout.placedKraus Ref Y₁' h).toEuclideanLin u = _ from hχ] using
        massLast_lateDisagree_stage2_le hι Ref p.1 (hC₂ p.1 p.2) readHits hr (hsound p.1 p.2) χ
  · rw [← massLast_bind, massLast_eq_sum]
    simp only [Fintype.sum_unique, one_mul]
    have hcoll := DBLocal.collisionMass_le Ref hD u (hu_eq ▸ hι.cSparse_embedVec_devEmb Ref ψ)
    refine (add_le_add le_rfl hcoll).trans_eq ?_
    rw [hu_eq, norm_embedVec]; ring

/-! ### Internal helpers for deriving stage-2 `DBLocal` on reachable outputs -/

private theorem nonempty_of_closedComp {V α : Type} :
    ProbOracleComp (ClosedPorts V) α → Nonempty α
  | .pure a => ⟨a⟩
  | .liftBind (.inl _) cont => nonempty_of_closedComp (cont 0)
  | .liftBind (.inr (.inl ⟨_, _, .unitary _⟩)) cont => nonempty_of_closedComp (cont ())
  | .liftBind (.inr (.inl ⟨_, _, .measure⟩)) cont => nonempty_of_closedComp (cont fun _ => false)
  | .liftBind (.inr (.inr ⟨g, _⟩)) _ => g.elim

private theorem dbLocal_inv_sample {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X]
    {n q k : ℕ} {L : OracleLayout.DBLayout V X n} {α : Type}
    {cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α}
    (h : DBLocal L q (PFunctor.FreeM.liftBind (Sum.inl k) cont)) :
    ∀ i, DBLocal L q (cont i) := by
  generalize hY : (PFunctor.FreeM.liftBind (Sum.inl k) cont :
    ProbOracleComp (ClosedPorts V) α) = Y at h
  induction h with
  | mono hq _ ih => exact fun i => (ih hY i).mono hq
  | sample _ _ hc => cases hY; exact hc
  | read _ _ _ => dsimp only [RoutedOracle.readStep] at hY; cases hY
  | _ => cases hY

private theorem dbLocal_inv_measure {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X]
    {n q k : ℕ} {L : OracleLayout.DBLayout V X n} {α : Type} {w : Fin k ↪ V}
    {cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α}
    (h : DBLocal L q (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont)) :
    L.OwnsNot w ∧ ∀ x, DBLocal L q (cont x) := by
  generalize hY : (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
    ProbOracleComp (ClosedPorts V) α) = Y at h
  induction h with
  | mono hq _ ih => exact ⟨(ih hY).1, fun x => ((ih hY).2 x).mono hq⟩
  | measure _ hw _ hc => cases hY; exact ⟨hw, hc⟩
  | read _ _ _ => dsimp only [RoutedOracle.readStep] at hY; cases hY
  | _ => cases hY

private theorem dbLocal_inv_unitary {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X]
    {n q k : ℕ} {L : OracleLayout.DBLayout V X n} {α : Type}
    {w : Fin k ↪ V} (hw : ∀ i j, w i ≠ L.scr j) {U : Gate k}
    {cont : Unit → ProbOracleComp (ClosedPorts V) α}
    (h : DBLocal L q (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont)) :
    DBLocal L q (cont ()) := by
  generalize hY : (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
    ProbOracleComp (ClosedPorts V) α) = Y at h
  induction h with
  | mono hq _ ih => exact (ih hY).mono hq
  | same _ _ _ _ hc => cases hY; exact hc
  | query _ _ _ _ _ hc => cases hY; exact hc.mono (Nat.le_succ _)
  | read x _ hc =>
    dsimp only [RoutedOracle.readStep] at hY
    cases hY
    cases n with
    | zero =>
      have h0 : L.OwnsNot L.scr := ⟨fun i => i.elim0, fun i => i.elim0⟩
      exact (DBLocal.measure L.scr h0 _ fun s =>
        DBLocal.same L.scr h0 (OracleLayout.xorConstGate s) _ (hc _)).mono (Nat.le_succ _)
    | succ m =>
      exact absurd (OracleLayout.appendEmb_castAdd ..) (hw (Fin.castAdd (m + 2) 0) 0)
  | _ => cases hY

private theorem dbLocal_inv_readStep {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X]
    {n q : ℕ} {L : OracleLayout.DBLayout V X n} {α : Type} {x : X}
    {cont : (Fin n → Bool) → ProbOracleComp (ClosedPorts V) α}
    (h : DBLocal L q (RoutedOracle.readStep (fun _ => .refl _) L x cont)) :
    ∀ v, DBLocal L q (cont v) := by
  have hv (v : Fin n → Bool) : typedDecode (Function.Embedding.refl _) v = v :=
    typedDecode_apply (Function.Embedding.refl _) v
  unfold RoutedOracle.readStep at h
  generalize hY : (PFunctor.FreeM.liftBind _ _ : ProbOracleComp (ClosedPorts V) α) = Y at h
  induction h with
  | mono hq _ ih => exact fun v => (ih hY v).mono hq
  | same _ _ _ _ hc =>
    intro v
    injection hY with _ h1
    rw [← congrFun h1 ()] at hc
    have ⟨hscr, hm⟩ := dbLocal_inv_measure hc
    simpa only [hv] using dbLocal_inv_unitary hscr.2 (hm v)
  | query _ _ _ _ _ hc =>
    intro v
    injection hY with _ h1
    rw [← congrFun h1 ()] at hc
    have ⟨hscr, hm⟩ := dbLocal_inv_measure hc
    simpa only [hv] using (dbLocal_inv_unitary hscr.2 (hm v)).mono (Nat.le_succ _)
  | read _ _ hc =>
    intro v
    dsimp only [RoutedOracle.readStep] at hY
    injection hY with _ h1; have h1 := congrFun h1 ()
    injection h1 with _ h2; have h2 := congrFun h2 v
    injection h2 with _ h3; have h3 := congrFun h3 ()
    rw [hv] at h3
    exact h3.symm ▸ (hc v).mono (Nat.le_succ _)
  | _ => cases hY

private theorem dbLocal_of_coupled_bind {W V : Type} [Wires V] {X : Type} [Fintype X]
    [LinearOrder X] {n q : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V} (hι : L.Avoids ι)
    {α β : Type}
    {Y₁ : Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) α}
    {Y₁' : ProbOracleComp (ClosedPorts V) α}
    (hC₁ : RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι Y₁ Y₁')
    {K : α → ProbOracleComp (ClosedPorts V) β} (hD : DBLocal L q (Y₁' >>= K))
    (h : History Y₁') : DBLocal L q (K (History.output Y₁' h)) := by
  induction hC₁ with
  | pure a => exact hD
  | sample _ _ _ _ ih => exact ih h.1 (dbLocal_inv_sample hD h.1) h.2
  | measure _ _ _ _ ih => exact ih h.1 ((dbLocal_inv_measure hD).2 h.1) h.2
  | same w _ _ _ _ ih => exact ih (dbLocal_inv_unitary (fun i j => (hι (w i)).2 j) hD) h
  | query aw ow hq _ _ _ _ ih =>
    refine ih (dbLocal_inv_unitary (fun i j => ?_) hD) h
    induction i using Fin.addCases with
    | left i =>
      rw [OracleLayout.DBLayout.queryEmb, OracleLayout.appendEmb_castAdd]
      induction i using Fin.addCases with
      | left i => rw [OracleLayout.appendEmb_castAdd]; exact hq.1.2 i j
      | right i => rw [OracleLayout.appendEmb_natAdd]; exact hq.2.1.2 i j
    | right i =>
      rw [OracleLayout.DBLayout.queryEmb, OracleLayout.appendEmb_natAdd]
      exact L.db_ne_scr _ j
  | read _ _ cont' _ ih =>
    exact ih _ (dbLocal_inv_readStep (cont := fun v => cont' v >>= K) hD _) h.2

/-- In the wire-level two-stage first-hit recording experiment, the `histMass` of late
disagreement between the recorded first-hit address and any read-hit address is at most
`(q * (8 * √(2 / 2 ^ n)) + 2 * r / 2 ^ n + (32 / 9) * q ^ 3 / 2 ^ n) * ‖ψ‖ ^ 2`. -/
theorem histMass_recordFirstHit_lateDisagree_le {W V : Type} [Wires W] [Wires V] {X : Type}
    [Fintype X] [LinearOrder X] {n m q r : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V}
    (hι : L.Avoids ι) (rec : Fin m ↪ V) (hrec : L.MissesDB rec) (hrec_ι : ∀ i j, rec i ≠ ι j)
    (recEnc : Option X ↪ (Fin m → Bool)) (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    {β γ : Type}
    {Y₁ : Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) (β ⊕ (Fin n → Bool) × γ)}
    {Y₁' : ProbOracleComp (ClosedPorts V) (β ⊕ (Fin n → Bool) × γ)}
    (hC₁ : RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι Y₁ Y₁')
    {Y₂ : (Fin n → Bool) → γ → Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) β}
    {Y₂' : (Fin n → Bool) → γ → ProbOracleComp (ClosedPorts V) β}
    (hC₂ : ∀ t c, RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι (Y₂ t c) (Y₂' t c))
    (hD : DBLocal L q (Y₁' >>= Sum.elim pure fun p => Y₂' p.1 p.2))
    (readHits : β → Finset X) (hr : ∀ b, (readHits b).card ≤ r)
    (hsound : ∀ t c T (h : History (Y₂ t c T)),
      ∀ x ∈ readHits (History.output (Y₂ t c T) h), T x = t)
    (ψ : EuclideanSpace ℂ (ClosedDev W Ref)) :
    OracleHistory.histMass
      (Y₁' >>= Sum.elim (fun b => pure (b, none)) (fun p =>
        recordFirstHitStep L rec hrec recEnc p.1 fun ξ => (fun b => (b, some ξ)) <$> Y₂' p.1 p.2))
      (OracleLayout.DBLayout.typedBridge Ref (fun _ => Function.Embedding.refl _) hι
        (Cslib.Quantum.PurifiedOracle.allPlus ψ))
      (fun p => match p.2 with
        | none => (0 : ℝ)
        | some ξ => if ∃ x ∈ readHits p.1, some x ≠ ξ then 1 else 0) ≤
      (q * (8 * √(2 / 2 ^ n)) + 2 * (r : ℝ) / 2 ^ n + (32 / 9 : ℝ) * (q : ℝ) ^ 3 / 2 ^ n) *
        ‖ψ‖ ^ 2 := by
  classical
  have hY₂'' : ∃ Y₂'' : (Fin n → Bool) → γ → ProbOracleComp (ClosedPorts V) β,
      (∀ t c, DBLocal L q (Y₂'' t c)) ∧
        ∀ h : History Y₁', ∀ p, History.output Y₁' h = Sum.inr p → Y₂'' p.1 p.2 = Y₂' p.1 p.2 := by
    by_cases hβ : Nonempty β
    · obtain ⟨b₀⟩ := hβ
      refine ⟨fun t c => if ∃ h : History Y₁', History.output Y₁' h = Sum.inr (t, c)
          then Y₂' t c else PFunctor.FreeM.pure b₀, fun t c => ?_, fun h p hp => ?_⟩
      · dsimp only
        split_ifs with h
        · obtain ⟨h, hh⟩ := h
          simpa only [hh, Sum.elim_inr] using dbLocal_of_coupled_bind hι hC₁ hD h
        · exact .pure b₀
      · simp only [show ∃ h' : History Y₁', History.output Y₁' h' = Sum.inr (p.1, p.2) from
          ⟨h, hp⟩, ↓reduceIte]
    · exact ⟨Y₂', fun t c => (hβ (nonempty_of_closedComp (Y₂' t c))).elim, fun _ _ _ => rfl⟩
  obtain ⟨Y₂'', hD₂'', hY₂''_eq⟩ := hY₂''
  let f : β → Option (Option X) → ℝ := fun b o =>
    match o with
    | none => 0
    | some ξ => if ∃ x ∈ readHits b, some x ≠ ξ then 1 else 0
  have hrec_diff := abs_histMass_recordFirstHit_sub_massLast_le hι rec hrec hrec_ι recEnc Ref
    hC₁ hD₂'' (Cslib.Quantum.PurifiedOracle.allPlus ψ) f
    (fun b o => by
      cases o with | none => exact le_rfl | some _ => dsimp only [f]; split_ifs <;> norm_num)
    (fun b o => by
      cases o with | none => exact zero_le_one | some _ => dsimp only [f]; split_ifs <;> norm_num)
  rw [Cslib.Quantum.PurifiedOracle.norm_allPlus] at hrec_diff
  simp only [f, zero_mul] at hrec_diff
  have hlast := massLast_lateDisagree_le hι Ref hC₁ hC₂ hD readHits hr hsound ψ
  dsimp only at hrec_diff hlast
  refine (le_of_eq ?_).trans ((sub_le_iff_le_add.mp (abs_sub_le_iff.mp hrec_diff).1).trans ?_)
  · rw [histMass_bind, histMass_bind]
    refine Finset.sum_congr rfl fun h _ => ?_
    cases ho : History.output Y₁' h with
    | inl _ => rfl
    | inr p => simp only [Sum.elim_inr, hY₂''_eq h p ho]
  · refine (add_le_add le_rfl (le_trans (le_of_eq ?_) hlast)).trans_eq (by ring)
    refine Finset.sum_congr rfl fun h _ => ?_
    cases ho : History.output Y₁' h with
    | inl _ => rfl
    | inr p => simp only [hY₂''_eq h p ho]

/-- On any pure unit state `ψ`, the expected probability that the wire-level two-stage first-hit
recording experiment outputs a read-hit address disagreeing with the recorded first-hit address is
at most `q * (8 * √(2 / 2 ^ n)) + 2 * r / 2 ^ n + (32 / 9) * q ^ 3 / 2 ^ n`. -/
theorem expect_recordFirstHit_lateDisagree_le {W V : Type} [Wires W] [Wires V] {X : Type}
    [Fintype X] [LinearOrder X] {n m q r : ℕ} {L : OracleLayout.DBLayout V X n} {ι : W ↪ V}
    (hι : L.Avoids ι) (rec : Fin m ↪ V) (hrec : L.MissesDB rec) (hrec_ι : ∀ i j, rec i ≠ ι j)
    (recEnc : Option X ↪ (Fin m → Bool)) (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    {β γ : Type} [Fintype β]
    {Y₁ : Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) (β ⊕ (Fin n → Bool) × γ)}
    {Y₁' : ProbOracleComp (ClosedPorts V) (β ⊕ (Fin n → Bool) × γ)}
    (hC₁ : RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι Y₁ Y₁')
    {Y₂ : (Fin n → Bool) → γ → Cslib.Quantum.TableRegister.Table (fun _ : X => Fin n → Bool) →
      ProbOracleComp (ClosedPorts W) β}
    {Y₂' : (Fin n → Bool) → γ → ProbOracleComp (ClosedPorts V) β}
    (hC₂ : ∀ t c, RoutedOracle.Coupled (fun _ => Function.Embedding.refl _) L ι (Y₂ t c) (Y₂' t c))
    (hD : DBLocal L q (Y₁' >>= Sum.elim pure fun p => Y₂' p.1 p.2))
    (readHits : β → Finset X) (hr : ∀ b, (readHits b).card ≤ r)
    (hsound : ∀ t c T (h : History (Y₂ t c T)),
      ∀ x ∈ readHits (History.output (Y₂ t c T) h), T x = t)
    (ψ : EuclideanSpace ℂ (ClosedDev W Ref)) (hψ : ‖ψ‖ = 1) :
    ∑ p : β × Option (Option X),
      (match p.2 with
      | none => (0 : ℝ)
      | some ξ => if ∃ x ∈ readHits p.1, some x ≠ ξ then 1 else 0) *
      ((ProbOracleComp.runWith (closedHandler V)
        (Y₁' >>= Sum.elim (fun b => pure (b, none))
          (fun p => recordFirstHitStep L rec hrec recEnc p.1
            fun ξ => (fun b => (b, some ξ)) <$> Y₂' p.1 p.2))
        (pureDeviceState (embedVec (OracleLayout.DBLayout.devEmb Ref L ι) ψ)
          ((norm_embedVec ψ).trans hψ))).map Prod.fst p).toReal ≤
      q * (8 * √(2 / 2 ^ n)) + 2 * (r : ℝ) / 2 ^ n + (32 / 9 : ℝ) * (q : ℝ) ^ 3 / 2 ^ n := by
  have h := histMass_recordFirstHit_lateDisagree_le hι rec hrec hrec_ι recEnc Ref
    hC₁ hC₂ hD readHits hr hsound ψ
  rw [OracleLayout.DBLayout.typedBridge_allPlus,
    histMass_eq_sum_runWith (V := V) _ _ ((norm_embedVec ψ).trans hψ)] at h
  exact h.trans_eq (by rw [hψ, one_pow, mul_one])

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
