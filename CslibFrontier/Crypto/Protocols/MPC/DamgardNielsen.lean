/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.AllToAll
public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Product
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Damgård–Nielsen Random Double-Sharing and 1-Round Online Multiplication

This module formalizes the core building blocks of the Damgård–Nielsen (CRYPTO 2007)
perfectly secure multiparty computation protocol over a finite field `F`, building directly
on `Cslib.Crypto.Protocols.SecretSharing.Shamir` and `Cslib.Crypto.Protocols.MPC`:

1. **Random `(t, 2t)` Double-Sharings (`DoubleShare`, `doubleParams`, `DealtDoubleShare`,
   `sampleDoubleShare`, `doubleShareSpec`, `doubleShareWorld`):** a pair `([r]_t, [r]_{2t})` of
   independent Shamir sharings ([Shamir1979]) of the same secret `r : F` at degrees `t` and
   `2t` whenever `2 * t < Fintype.card Party`. We prove consistency (`reconstruct_degT =
   reconstruct_deg2T`), marginal uniformity of the shared secret `r`, and `t`-threshold
   joint-view independence (`I.card ≤ params.threshold`) showing that `(r, I.restrict sh)` is
   jointly uniform on `F × (I → DoubleShare F)`.
2. **Vandermonde Batch Extraction (`vandermondeExtractMatrix`, `vandermondeExtract`,
   `dealWithCorrupt`, `eval_map_vandermondeExtract_dealWithCorrupt`):** combining `m`
   party-dealt double-sharings via the `(m - t) × m` Vandermonde matrix over `params.point`
   extracts `m - t` independent uniform double-sharings whenever at most `t` corrupted parties
   supply arbitrary (possibly non-random) valid double-sharings. Every `(m - t) × (m - t)`
   column submatrix of `vandermondeExtractMatrix` is invertible by
   `Matrix.det_vandermonde_ne_zero_iff`, yielding exact distributional equality with `m - t`
   independent draws of `sampleDoubleShare` as well as correctness (`degT` and `deg2T`
   reconstruct identically) and joint uniformity of extracted secrets and coalition views.
3. **DN07 1-Round Online Multiplication (`dn07MulStep`, `dn07MulFinish`, `dn07MulSchedule`,
   `dn07MulProtocol`, `dn07MulFunctionality`, `dn07MulSim`):** given degree-`t` shares of
   `x` and `y` and a double-sharing `([r]_t, [r]_{2t})` from `doubleShareWorld`, parties
   locally compute `[x * y - r]_{2t}`, open `d = x * y - r` in one broadcast round, and locally
   output `[z]_t = d + [r]_t`. We prove exact output reconstruction `a * b` for all `2 * t < m`,
   exact simulation privacy on valid degree-`t` input shares for all `2 * t < m`, and
   unconditional `PerfectSemiHonestPrivateLe params.threshold` at the tight threshold
   `2 * t + 1 = m`.
4. **Additive-to-Shamir Share Conversion (`additiveToShamirSchedule`, `additiveToShamirProtocol`,
   `additiveToShamirFunctionality`, `additiveToShamirSim`,
   `perfectSemiHonestPrivateLe_additiveToShamir`):** a 1-round all-to-all protocol converting
   additive shares `x_i` into a fresh degree-`t` Shamir sharing `[∑ i, x_i]_t`, proved both
   algebraically correct and `PerfectSemiHonestPrivateLe params.threshold`.

## References

* Ivan Damgård and Jesper Buus Nielsen, "Scalable and Unconditionally Secure Multiparty
  Computation", CRYPTO 2007.
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC.DamgardNielsen

open Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.MPC

theorem h2tFin {F : Type*} [Field F] {m : ℕ} {params : Shamir.Params F (Fin m)}
    (h2t : 2 * params.threshold < m) : 2 * params.threshold < Fintype.card (Fin m) :=
  (Fintype.card_fin m).symm ▸ h2t

private theorem share_sub {F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (r₁ r₂ : Shamir.Randomness params) (s₁ s₂ : F)
    (i : Party) :
    Shamir.share params (r₁ - r₂) (s₁ - s₂) i =
      Shamir.share params r₁ s₁ i - Shamir.share params r₂ s₂ i := by
  have h1 := Shamir.share_add params (r₁ - r₂) r₂ (s₁ - s₂) s₂ i
  rw [sub_add_cancel, sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

/-! ### 1. Random `(t, 2t)` Double-Sharings -/

/-- Shamir parameters at degree `2 * params.threshold` sharing the exact same evaluation points
as `params`, valid whenever `2 * params.threshold < Fintype.card Party`. -/
@[reducible] def doubleParams {F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party) :
    Shamir.Params F Party where
  threshold := 2 * params.threshold
  threshold_lt_card := h2t
  point := params.point
  point_injective := params.point_injective
  point_nonzero := params.point_nonzero

/-- One party's share pair in a Damgård–Nielsen `(t, 2t)` double-sharing. -/
structure DoubleShare (F : Type*) where
  /-- Degree-`t` Shamir share `[r]_t`. -/
  degT : F
  /-- Degree-`2t` Shamir share `[r]_{2t}` of the same secret `r`. -/
  deg2T : F
  deriving DecidableEq, Repr

namespace DoubleShare

/-- Extensionality for `DoubleShare`. -/
@[ext] theorem ext {F : Type*} {x y : DoubleShare F} (h1 : x.degT = y.degT)
    (h2 : x.deg2T = y.deg2T) : x = y := by
  cases x; cases y; congr

/-- Coordinate equivalence between `DoubleShare F` and `F × F`. -/
def equivProd (F : Type*) : DoubleShare F ≃ F × F where
  toFun s := (s.degT, s.deg2T)
  invFun p := ⟨p.fst, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {F : Type*} [Fintype F] : Fintype (DoubleShare F) :=
  Fintype.ofEquiv (F × F) (equivProd F).symm

instance {F : Type*} [Zero F] : Zero (DoubleShare F) :=
  ⟨⟨0, 0⟩⟩

instance {F : Type*} [Zero F] : Nonempty (DoubleShare F) :=
  ⟨0⟩

instance {F : Type*} [Add F] : Add (DoubleShare F) :=
  ⟨fun x y => ⟨x.degT + y.degT, x.deg2T + y.deg2T⟩⟩

instance {F : Type*} [Neg F] : Neg (DoubleShare F) :=
  ⟨fun x => ⟨-x.degT, -x.deg2T⟩⟩

instance {F : Type*} [Sub F] : Sub (DoubleShare F) :=
  ⟨fun x y => ⟨x.degT - y.degT, x.deg2T - y.deg2T⟩⟩

instance {F : Type*} [SMul F F] : SMul F (DoubleShare F) :=
  ⟨fun c x => ⟨c • x.degT, c • x.deg2T⟩⟩

@[simp] theorem zero_degT {F : Type*} [Zero F] : (0 : DoubleShare F).degT = 0 := rfl
@[simp] theorem zero_deg2T {F : Type*} [Zero F] : (0 : DoubleShare F).deg2T = 0 := rfl
@[simp] theorem add_degT {F : Type*} [Add F] (x y : DoubleShare F) :
    (x + y).degT = x.degT + y.degT := rfl
@[simp] theorem add_deg2T {F : Type*} [Add F] (x y : DoubleShare F) :
    (x + y).deg2T = x.deg2T + y.deg2T := rfl
@[simp] theorem neg_degT {F : Type*} [Neg F] (x : DoubleShare F) : (-x).degT = -x.degT := rfl
@[simp] theorem neg_deg2T {F : Type*} [Neg F] (x : DoubleShare F) : (-x).deg2T = -x.deg2T := rfl
@[simp] theorem sub_degT {F : Type*} [Sub F] (x y : DoubleShare F) :
    (x - y).degT = x.degT - y.degT := rfl
@[simp] theorem sub_deg2T {F : Type*} [Sub F] (x y : DoubleShare F) :
    (x - y).deg2T = x.deg2T - y.deg2T := rfl
@[simp] theorem smul_degT {F : Type*} [SMul F F] (c : F) (x : DoubleShare F) :
    (c • x).degT = c • x.degT := rfl
@[simp] theorem smul_deg2T {F : Type*} [SMul F F] (c : F) (x : DoubleShare F) :
    (c • x).deg2T = c • x.deg2T := rfl

instance {F : Type*} [AddCommGroup F] : AddCommGroup (DoubleShare F) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance {F : Type*} [Field F] : Module F (DoubleShare F) where
  one_smul a := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

@[simp] theorem sum_degT {ι F : Type*} [AddCommGroup F] (S : Finset ι)
    (f : ι → DoubleShare F) : (∑ j ∈ S, f j).degT = ∑ j ∈ S, (f j).degT := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

@[simp] theorem sum_deg2T {ι F : Type*} [AddCommGroup F] (S : Finset ι)
    (f : ι → DoubleShare F) : (∑ j ∈ S, f j).deg2T = ∑ j ∈ S, (f j).deg2T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

end DoubleShare

/-- Extract the degree-`t` share vector from a double-sharing across all parties. -/
def degTShares {F Party : Type*} (sh : Party → DoubleShare F) : Party → F :=
  fun i => (sh i).degT

/-- Extract the degree-`2t` share vector from a double-sharing across all parties. -/
def deg2TShares {F Party : Type*} (sh : Party → DoubleShare F) : Party → F :=
  fun i => (sh i).deg2T

@[simp] theorem degTShares_apply {F Party : Type*} (sh : Party → DoubleShare F) (i : Party) :
    degTShares sh i = (sh i).degT := rfl

@[simp] theorem deg2TShares_apply {F Party : Type*} (sh : Party → DoubleShare F) (i : Party) :
    deg2TShares sh i = (sh i).deg2T := rfl

/-- Complete witness data (secret and both Shamir tail randomness vectors) for a valid `(t, 2t)`
double-sharing. -/
structure DealtDoubleShare {F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party) where
  /-- Shared field secret `r`. -/
  secret : F
  /-- Degree-`< t` tail coefficients for `[r]_t`. -/
  randT : Shamir.Randomness params
  /-- Degree-`< 2t` tail coefficients for `[r]_{2t}`. -/
  rand2T : Shamir.Randomness (doubleParams params h2t)

namespace DealtDoubleShare

section
variable {F Party : Type*} [Field F] [Fintype Party]
  {params : Shamir.Params F Party} {h2t : 2 * params.threshold < Fintype.card Party}

@[ext] theorem ext {x y : DealtDoubleShare params h2t} (hs : x.secret = y.secret)
    (hT : x.randT = y.randT) (h2 : x.rand2T = y.rand2T) : x = y := by
  cases x; cases y; congr

/-- Coordinate equivalence unpacking `DealtDoubleShare params h2t` into its secret and two
randomness vectors. -/
def equivProd (params : Shamir.Params F Party)
    (h2t : 2 * params.threshold < Fintype.card Party) :
    DealtDoubleShare params h2t ≃
      F × Shamir.Randomness params × Shamir.Randomness (doubleParams params h2t) where
  toFun d := (d.secret, d.randT, d.rand2T)
  invFun := fun (sec, rT, r2T) => ⟨sec, rT, r2T⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype F] : Fintype (DealtDoubleShare params h2t) :=
  Fintype.ofEquiv
    (F × Shamir.Randomness params × Shamir.Randomness (doubleParams params h2t))
    (equivProd params h2t).symm

/-- Deal party shares from a `DealtDoubleShare`. -/
noncomputable def deal (d : DealtDoubleShare params h2t) (i : Party) : DoubleShare F where
  degT := Shamir.share params d.randT d.secret i
  deg2T := Shamir.share (doubleParams params h2t) d.rand2T d.secret i

@[simp] theorem deal_degT (d : DealtDoubleShare params h2t) (i : Party) :
    (d.deal i).degT = Shamir.share params d.randT d.secret i := rfl

@[simp] theorem deal_deg2T (d : DealtDoubleShare params h2t) (i : Party) :
    (d.deal i).deg2T = Shamir.share (doubleParams params h2t) d.rand2T d.secret i := rfl

/-- Reconstructing all degree-`t` shares of `d.deal` recovers `d.secret`. -/
@[simp] theorem reconstruct_degT_deal (d : DealtDoubleShare params h2t) :
    Shamir.Polynomial.reconstruct params.point (degTShares d.deal) = d.secret :=
  Shamir.Polynomial.reconstruct_share_eq_secret params d.randT d.secret

/-- Reconstructing all degree-`2t` shares of `d.deal` recovers `d.secret`. -/
@[simp] theorem reconstruct_deg2T_deal (d : DealtDoubleShare params h2t) :
    Shamir.Polynomial.reconstruct params.point (deg2TShares d.deal) = d.secret :=
  Shamir.Polynomial.reconstruct_share_eq_secret (doubleParams params h2t) d.rand2T d.secret

/-- Degree-`t` and degree-`2t` reconstructions of `d.deal` agree identically. -/
theorem reconstruct_degT_eq_deg2T_deal (d : DealtDoubleShare params h2t) :
    Shamir.Polynomial.reconstruct params.point (degTShares d.deal) =
      Shamir.Polynomial.reconstruct params.point (deg2TShares d.deal) := by
  simp

/-- Reconstructing degree-`t` shares of `d.deal` over any authorized coalition `s`
(`params.threshold + 1 ≤ s.card`) recovers `d.secret`. -/
theorem reconstruct_degT_deal_coalition (d : DealtDoubleShare params h2t)
    {s : Finset Party} (hs : Shamir.authorized params s) :
    Shamir.reconstruct params s (fun i : s => (d.deal i.val).degT) = d.secret :=
  Shamir.reconstruct_share_eq_secret params d.randT d.secret hs

/-- Reconstructing degree-`2t` shares of `d.deal` over any `2t`-authorized coalition `s`
(`2 * params.threshold + 1 ≤ s.card`) recovers `d.secret`. -/
theorem reconstruct_deg2T_deal_coalition (d : DealtDoubleShare params h2t)
    {s : Finset Party} (hs : Shamir.authorized (doubleParams params h2t) s) :
    Shamir.reconstruct (doubleParams params h2t) s (fun i : s => (d.deal i.val).deg2T) =
      d.secret :=
  Shamir.reconstruct_share_eq_secret (doubleParams params h2t) d.rand2T d.secret hs

instance : Zero (DealtDoubleShare params h2t) := ⟨⟨0, 0, 0⟩⟩
instance : Nonempty (DealtDoubleShare params h2t) := ⟨0⟩
instance : Add (DealtDoubleShare params h2t) :=
  ⟨fun x y => ⟨x.secret + y.secret, x.randT + y.randT, x.rand2T + y.rand2T⟩⟩
instance : Neg (DealtDoubleShare params h2t) :=
  ⟨fun x => ⟨-x.secret, -x.randT, -x.rand2T⟩⟩
instance : Sub (DealtDoubleShare params h2t) :=
  ⟨fun x y => ⟨x.secret - y.secret, x.randT - y.randT, x.rand2T - y.rand2T⟩⟩
instance : SMul F (DealtDoubleShare params h2t) :=
  ⟨fun c x => ⟨c * x.secret, c • x.randT, c • x.rand2T⟩⟩

@[simp] theorem zero_secret : (0 : DealtDoubleShare params h2t).secret = 0 := rfl
@[simp] theorem zero_randT : (0 : DealtDoubleShare params h2t).randT = 0 := rfl
@[simp] theorem zero_rand2T : (0 : DealtDoubleShare params h2t).rand2T = 0 := rfl
@[simp] theorem add_secret (x y : DealtDoubleShare params h2t) :
    (x + y).secret = x.secret + y.secret := rfl
@[simp] theorem add_randT (x y : DealtDoubleShare params h2t) :
    (x + y).randT = x.randT + y.randT := rfl
@[simp] theorem add_rand2T (x y : DealtDoubleShare params h2t) :
    (x + y).rand2T = x.rand2T + y.rand2T := rfl
@[simp] theorem neg_secret (x : DealtDoubleShare params h2t) : (-x).secret = -x.secret := rfl
@[simp] theorem neg_randT (x : DealtDoubleShare params h2t) : (-x).randT = -x.randT := rfl
@[simp] theorem neg_rand2T (x : DealtDoubleShare params h2t) : (-x).rand2T = -x.rand2T := rfl
@[simp] theorem sub_secret (x y : DealtDoubleShare params h2t) :
    (x - y).secret = x.secret - y.secret := rfl
@[simp] theorem sub_randT (x y : DealtDoubleShare params h2t) :
    (x - y).randT = x.randT - y.randT := rfl
@[simp] theorem sub_rand2T (x y : DealtDoubleShare params h2t) :
    (x - y).rand2T = x.rand2T - y.rand2T := rfl
@[simp] theorem smul_secret (c : F) (x : DealtDoubleShare params h2t) :
    (c • x).secret = c * x.secret := rfl
@[simp] theorem smul_randT (c : F) (x : DealtDoubleShare params h2t) :
    (c • x).randT = c • x.randT := rfl
@[simp] theorem smul_rand2T (c : F) (x : DealtDoubleShare params h2t) :
    (c • x).rand2T = c • x.rand2T := rfl

instance : AddCommGroup (DealtDoubleShare params h2t) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module F (DealtDoubleShare params h2t) where
  one_smul a := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

theorem deal_zero (i : Party) : (0 : DealtDoubleShare params h2t).deal i = 0 := by
  ext
  · exact Shamir.share_zero params i
  · exact Shamir.share_zero (doubleParams params h2t) i

theorem deal_add (x y : DealtDoubleShare params h2t) (i : Party) :
    (x + y).deal i = x.deal i + y.deal i := by
  ext
  · exact Shamir.share_add params x.randT y.randT x.secret y.secret i
  · exact Shamir.share_add (doubleParams params h2t) x.rand2T y.rand2T x.secret y.secret i

theorem deal_smul (c : F) (x : DealtDoubleShare params h2t) (i : Party) :
    (c • x).deal i = c • x.deal i := by
  ext
  · exact Shamir.share_smul params c x.randT x.secret i
  · exact Shamir.share_smul (doubleParams params h2t) c x.rand2T x.secret i

theorem deal_sum {κ : Type*} (S : Finset κ) (f : κ → DealtDoubleShare params h2t)
    (i : Party) : (∑ j ∈ S, f j).deal i = ∑ j ∈ S, (f j).deal i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [deal_zero]
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, deal_add, ih]

@[simp] theorem sum_secret {κ : Type*} (S : Finset κ) (f : κ → DealtDoubleShare params h2t) :
    (∑ j ∈ S, f j).secret = ∑ j ∈ S, (f j).secret := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

@[simp] theorem sum_randT {κ : Type*} (S : Finset κ) (f : κ → DealtDoubleShare params h2t) :
    (∑ j ∈ S, f j).randT = ∑ j ∈ S, (f j).randT := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

@[simp] theorem sum_rand2T {κ : Type*} (S : Finset κ) (f : κ → DealtDoubleShare params h2t) :
    (∑ j ∈ S, f j).rand2T = ∑ j ∈ S, (f j).rand2T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

end
end DealtDoubleShare

/-- Sample a uniformly random `(t, 2t)` double-sharing `([r]_t, [r]_{2t})` over `F`. -/
noncomputable def sampleDoubleShare {F Party : Type} [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party) :
    ProbComp (Party → DoubleShare F) := do
  let d ← ProbComp.uniform (DealtDoubleShare params h2t)
  return DealtDoubleShare.deal d

theorem eval_sampleDoubleShare {F Party : Type} [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party) :
    ProbComp.eval (sampleDoubleShare params h2t) =
      (PMF.uniformOfFintype (DealtDoubleShare params h2t)).map DealtDoubleShare.deal := by
  simp only [sampleDoubleShare, pmf_norm, ProbComp.eval_uniform]
  rfl

theorem mem_support_sampleDoubleShare_iff {F Party : Type} [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party)
    {sh : Party → DoubleShare F} :
    sh ∈ (ProbComp.eval (sampleDoubleShare params h2t)).support ↔
      ∃ d : DealtDoubleShare params h2t, sh = d.deal := by
  rw [eval_sampleDoubleShare, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨d, _, rfl⟩; exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩; exact ⟨d, PMF.mem_support_uniformOfFintype d, rfl⟩

/-- Every double-sharing in the support of `sampleDoubleShare` reconstructs identically at degrees
`t` and `2t`. -/
theorem reconstruct_degT_eq_deg2T_of_mem_support_sampleDoubleShare {F Party : Type}
    [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party)
    {sh : Party → DoubleShare F}
    (hsh : sh ∈ (ProbComp.eval (sampleDoubleShare params h2t)).support) :
    Shamir.Polynomial.reconstruct params.point (degTShares sh) =
      Shamir.Polynomial.reconstruct params.point (deg2TShares sh) := by
  obtain ⟨d, rfl⟩ := (mem_support_sampleDoubleShare_iff params h2t).mp hsh
  exact d.reconstruct_degT_eq_deg2T_deal

/-- Marginal uniformity of the secret shared by `sampleDoubleShare`. -/
theorem eval_map_secret_sampleDoubleShare {F Party : Type}
    [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party) :
    (ProbComp.eval (sampleDoubleShare params h2t)).map
        (fun sh => Shamir.Polynomial.reconstruct params.point (degTShares sh)) =
      PMF.uniformOfFintype F := by
  rw [eval_sampleDoubleShare,
    ← PMF.uniformOfFintype_map_equiv (DealtDoubleShare.equivProd params h2t).symm,
    PMF.map_comp, PMF.map_comp]
  have hmap :
      (PMF.uniformOfFintype
        (F × Shamir.Randomness params × Shamir.Randomness (doubleParams params h2t))).map
          (((fun sh => Shamir.Polynomial.reconstruct params.point (degTShares sh)) ∘
            DealtDoubleShare.deal) ∘ (DealtDoubleShare.equivProd params h2t).symm) =
        (PMF.uniformOfFintype
          (F × Shamir.Randomness params × Shamir.Randomness (doubleParams params h2t))).map
            Prod.fst := by
    refine congrArg (PMF.map · _) (funext fun p => ?_)
    exact DealtDoubleShare.reconstruct_degT_deal _
  rw [hmap, PMF.uniformOfFintype_prod_map_fst]

/-- **`t`-Threshold Joint-View Independence for Double-Sharings:** for every unauthorized
coalition `I` (`I.card ≤ params.threshold`), the reconstructed secret and the coalition's
`DoubleShare` view `(r, I.restrict sh)` under `sampleDoubleShare` are jointly uniform (hence
the coalition view reveals zero information about `r` and is marginally uniform). -/
theorem eval_map_secret_and_restrict_sampleDoubleShare {F Party : Type}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold) :
    (ProbComp.eval (sampleDoubleShare params h2t)).map
        (fun sh => (Shamir.Polynomial.reconstruct params.point (degTShares sh), I.restrict sh)) =
      PMF.uniformOfFintype (F × (I → DoubleShare F)) := by
  have hI2 : I.card ≤ (doubleParams params h2t).threshold := by
    change I.card ≤ 2 * params.threshold
    omega
  rw [eval_sampleDoubleShare,
    ← PMF.uniformOfFintype_map_equiv (DealtDoubleShare.equivProd params h2t).symm,
    PMF.map_comp, PMF.map_comp]
  have hmap :
      (PMF.uniformOfFintype
        (F × Shamir.Randomness params × Shamir.Randomness (doubleParams params h2t))).map
          (((fun sh =>
              (Shamir.Polynomial.reconstruct params.point (degTShares sh), I.restrict sh)) ∘
            DealtDoubleShare.deal) ∘ (DealtDoubleShare.equivProd params h2t).symm) =
        (PMF.uniformOfFintype
          (F × Shamir.Randomness params × Shamir.Randomness (doubleParams params h2t))).map
            (fun p => (p.fst, fun i : I =>
              DoubleShare.mk
                (Shamir.share params p.snd.fst p.fst i)
                (Shamir.share (doubleParams params h2t) p.snd.snd p.fst i))) := by
    refine congrArg (PMF.map · _) (funext fun p => ?_)
    refine Prod.ext (DealtDoubleShare.reconstruct_degT_deal _) rfl
  rw [hmap]
  rw [← PMF.uniformOfFintype_bind_map (f := fun (r : F)
      (rr : Shamir.Randomness params × Shamir.Randomness (doubleParams params h2t)) =>
    (r, fun i : I =>
      DoubleShare.mk
        (Shamir.share params rr.fst r i)
        (Shamir.share (doubleParams params h2t) rr.snd r i)))]
  have hinner : ∀ r : F,
      (PMF.uniformOfFintype
        (Shamir.Randomness params × Shamir.Randomness (doubleParams params h2t))).map
          (fun rr => (r, fun i : I =>
            DoubleShare.mk
              (Shamir.share params rr.fst r i)
              (Shamir.share (doubleParams params h2t) rr.snd r i))) =
        (PMF.uniformOfFintype (I → DoubleShare F)).map (fun view => (r, view)) := by
    intro r
    have h1 := Shamir.uniformOfFintype_map_restrict_share params I hI r
    have h2 := Shamir.uniformOfFintype_map_restrict_share (doubleParams params h2t) I hI2 r
    rw [← PMF.uniformOfFintype_bind_map (α := Shamir.Randomness params)
        (β := Shamir.Randomness (doubleParams params h2t))
        (fun rT r2T => (r, fun i : I =>
          DoubleShare.mk (Shamir.share params rT r i)
            (Shamir.share (doubleParams params h2t) r2T r i)))]
    have hstep1 : ∀ rT : Shamir.Randomness params,
        (PMF.uniformOfFintype (Shamir.Randomness (doubleParams params h2t))).map
            (fun r2T => (r, fun i : I =>
              DoubleShare.mk (Shamir.share params rT r i)
                (Shamir.share (doubleParams params h2t) r2T r i))) =
          (PMF.uniformOfFintype (I → F)).map
            (fun s2 => (r, fun i : I =>
              DoubleShare.mk (Shamir.share params rT r i) (s2 i))) := by
      intro rT
      rw [← h2, PMF.map_comp]
      rfl
    simp_rw [hstep1]
    have hswap :
        ((PMF.uniformOfFintype (Shamir.Randomness params)).bind fun rT =>
            (PMF.uniformOfFintype (I → F)).map fun s2 =>
              (r, fun i : I => DoubleShare.mk (Shamir.share params rT r i) (s2 i))) =
          (PMF.uniformOfFintype (I → F)).bind fun s1 =>
            (PMF.uniformOfFintype (I → F)).map fun s2 =>
              (r, fun i : I => DoubleShare.mk (s1 i) (s2 i)) := by
      rw [← h1, PMF.bind_map]
      rfl
    rw [hswap, PMF.uniformOfFintype_bind_map]
    let ePack : ((I → F) × (I → F)) ≃ (I → DoubleShare F) :=
      { toFun := fun p i => ⟨p.fst i, p.snd i⟩
        invFun := fun f => (fun i => (f i).degT, fun i => (f i).deg2T)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change (PMF.uniformOfFintype ((I → F) × (I → F))).map (fun p => (r, ePack p)) =
      (PMF.uniformOfFintype (I → DoubleShare F)).map (fun view => (r, view))
    rw [← PMF.uniformOfFintype_map_equiv ePack, PMF.map_comp]
    rfl
  simp_rw [hinner]
  rw [PMF.uniformOfFintype_bind_map]
  exact PMF.map_id _

/-- Marginal uniformity of an unauthorized coalition's view of `sampleDoubleShare`. -/
theorem eval_map_restrict_sampleDoubleShare {F Party : Type}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold) :
    (ProbComp.eval (sampleDoubleShare params h2t)).map I.restrict =
      PMF.uniformOfFintype (I → DoubleShare F) := by
  have h := congrArg (PMF.map Prod.snd)
    (eval_map_secret_and_restrict_sampleDoubleShare params h2t I hI)
  rw [PMF.map_comp, PMF.uniformOfFintype_prod_map_snd] at h
  exact h

/-- `m`-party ideal oracle specification for a `(t, 2t)` double-sharing. -/
@[reducible] def doubleShareSpec (F : Type) (m : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := m
  Query _ _ := Unit
  Answer _ _ := DoubleShare F

/-- Memoryless multi-oracle world answering `.doubleShare` queries via `sampleDoubleShare`. -/
noncomputable def doubleShareWorld {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m) :
    MultiOracleWorld (doubleShareSpec F m) :=
  fun () _ => sampleDoubleShare params (h2tFin h2t)

/-! ### 2. Vandermonde / Hyper-Invertible Batch Extraction -/

/-- The `(m - t) × m` Vandermonde extraction matrix with entry `(params.point j) ^ (i : ℕ)`.
Every `(m - t) × (m - t)` column submatrix is invertible over `F`. -/
def vandermondeExtractMatrix {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) :
    Matrix (Fin (m - params.threshold)) (Fin m) F :=
  fun i j => (params.point j) ^ (i : ℕ)

/-- Apply `vandermondeExtractMatrix` linearly across `m` party-dealt double-sharings to produce
`m - t` extracted double-sharings. -/
def vandermondeExtract {F : Type*} [Field F] {m : ℕ} (params : Shamir.Params F (Fin m))
    (sh : Fin m → Fin m → DoubleShare F) :
    Fin (m - params.threshold) → Fin m → DoubleShare F :=
  fun i p => ∑ j : Fin m, vandermondeExtractMatrix params i j • sh j p

/-- Extracted `DealtDoubleShare` witness corresponding to `vandermondeExtract`. -/
def vandermondeExtractDealt {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (d : Fin m → DealtDoubleShare params (h2tFin h2t)) (i : Fin (m - params.threshold)) :
    DealtDoubleShare params (h2tFin h2t) where
  secret := ∑ j : Fin m, vandermondeExtractMatrix params i j * (d j).secret
  randT := ∑ j : Fin m, vandermondeExtractMatrix params i j • (d j).randT
  rand2T := ∑ j : Fin m, vandermondeExtractMatrix params i j • (d j).rand2T

theorem vandermondeExtractDealt_eq_sum {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (d : Fin m → DealtDoubleShare params (h2tFin h2t)) (i : Fin (m - params.threshold)) :
    vandermondeExtractDealt params h2t d i =
      ∑ j : Fin m, vandermondeExtractMatrix params i j • d j := by
  ext <;> simp [vandermondeExtractDealt]

theorem vandermondeExtract_deal {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (d : Fin m → DealtDoubleShare params (h2tFin h2t)) (i : Fin (m - params.threshold)) :
    vandermondeExtract params (fun j => (d j).deal) i =
      (vandermondeExtractDealt params h2t d i).deal := by
  ext p : 1
  rw [vandermondeExtractDealt_eq_sum params h2t d i, DealtDoubleShare.deal_sum]
  simp [vandermondeExtract, DealtDoubleShare.deal_smul]

/-- Correctness of Vandermonde batch extraction: for any `m` valid dealt double-sharings (even
if adversarially chosen), every extracted slot reconstructs identically at degrees `t` and `2t`.
-/
theorem reconstruct_degT_eq_deg2T_vandermondeExtract {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (d : Fin m → DealtDoubleShare params (h2tFin h2t)) (i : Fin (m - params.threshold)) :
    Shamir.Polynomial.reconstruct params.point
        (degTShares (vandermondeExtract params (fun j => (d j).deal) i)) =
      Shamir.Polynomial.reconstruct params.point
        (deg2TShares (vandermondeExtract params (fun j => (d j).deal) i)) := by
  rw [vandermondeExtract_deal params h2t d i]
  exact (vandermondeExtractDealt params h2t d i).reconstruct_degT_eq_deg2T_deal

/-- Any `(m - t) × (m - t)` column submatrix of `vandermondeExtractMatrix`, indexed by a
subset equivalence `e : Fin (m - t) ≃ H₀`. -/
def extractSubmatrix {F : Type*} [Field F] {m : ℕ} (params : Shamir.Params F (Fin m))
    {H₀ : Finset (Fin m)} (e : Fin (m - params.threshold) ≃ H₀) :
    Matrix (Fin (m - params.threshold)) (Fin (m - params.threshold)) F :=
  (vandermondeExtractMatrix params).submatrix id (fun c => (e c).val)

theorem isUnit_extractSubmatrix {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) {H₀ : Finset (Fin m)}
    (e : Fin (m - params.threshold) ≃ H₀) :
    IsUnit (extractSubmatrix params e) := by
  have heq :
      extractSubmatrix params e =
        Matrix.transpose (Matrix.vandermonde (fun c => params.point (e c).val)) := by
    ext i c
    simp [extractSubmatrix, vandermondeExtractMatrix, Matrix.vandermonde_apply]
  have hinj : Function.Injective (fun c : Fin (m - params.threshold) => params.point (e c).val) :=
    params.point_injective.comp (Subtype.val_injective.comp e.injective)
  have hdet : (extractSubmatrix params e).det ≠ 0 := by
    rw [heq, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hinj
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Linear bijection on `Fin k → (κ → F)` induced by left multiplication by an invertible
`k × k` matrix `A` coordinatewise in `κ`. -/
private noncomputable def matrixMulVecPiEquiv {F κ : Type*} {k : ℕ} [Field F]
    (A : Matrix (Fin k) (Fin k) F) (hA : IsUnit A) :
    (Fin k → (κ → F)) ≃ (Fin k → (κ → F)) where
  toFun f i a := ∑ c : Fin k, A i c * f c a
  invFun g i a := ∑ c : Fin k, A⁻¹ i c * g c a
  left_inv f := by
    ext i a
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hmul := congrFun (Matrix.mulVec_mulVec (fun c => f c a) A⁻¹ A) i
    rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec] at hmul
    simpa [Matrix.mulVec, dotProduct] using hmul
  right_inv g := by
    ext i a
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hmul := congrFun (Matrix.mulVec_mulVec (fun c => g c a) A A⁻¹) i
    rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec] at hmul
    simpa [Matrix.mulVec, dotProduct] using hmul

/-- Equivalence on `Fin k → F` induced by left multiplication by an invertible matrix `A`. -/
private noncomputable def matrixMulVecEquiv {F : Type*} {k : ℕ} [Field F]
    (A : Matrix (Fin k) (Fin k) F) (hA : IsUnit A) :
    (Fin k → F) ≃ (Fin k → F) where
  toFun := A.mulVec
  invFun := A⁻¹.mulVec
  left_inv v := by
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  right_inv w := by
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- Bijection between `H₀`-indexed dealt double-sharings and extracted dealt double-sharings for
any fixed offset `rest` (from corrupted / non-`H₀` parties). -/
private noncomputable def dealtSubmatrixEquiv {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    {H₀ : Finset (Fin m)} (e : Fin (m - params.threshold) ≃ H₀)
    (rest : Fin (m - params.threshold) → DealtDoubleShare params (h2tFin h2t)) :
    (Fin (m - params.threshold) → DealtDoubleShare params (h2tFin h2t)) ≃
      (Fin (m - params.threshold) → DealtDoubleShare params (h2tFin h2t)) :=
  let hA := isUnit_extractSubmatrix params e
  let A := extractSubmatrix params e
  { toFun := fun dH i => (∑ c : Fin (m - params.threshold), A i c • dH c) + rest i
    invFun := fun out =>
      let sec := (matrixMulVecEquiv A hA).symm (fun i => (out i).secret - (rest i).secret)
      let rT := (matrixMulVecPiEquiv A hA).symm (fun i => (out i).randT - (rest i).randT)
      let r2T := (matrixMulVecPiEquiv A hA).symm (fun i => (out i).rand2T - (rest i).rand2T)
      fun c => ⟨sec c, rT c, r2T c⟩
    left_inv := fun dH => by
      funext c
      dsimp only
      refine DealtDoubleShare.ext ?_ ?_ ?_
      · simp only [DealtDoubleShare.add_secret, DealtDoubleShare.sum_secret,
          DealtDoubleShare.smul_secret, add_sub_cancel_right]
        have h := congrFun ((matrixMulVecEquiv A hA).left_inv (fun j => (dH j).secret)) c
        simpa [matrixMulVecEquiv, Matrix.mulVec, dotProduct] using h
      · have hEq :
            (fun i => ((∑ j : Fin (m - params.threshold), A i j • dH j) + rest i).randT -
                (rest i).randT) =
              (matrixMulVecPiEquiv A hA) (fun j => (dH j).randT) := by
          ext i a
          simp [matrixMulVecPiEquiv, Finset.sum_apply]
        rw [hEq]
        exact congrFun ((matrixMulVecPiEquiv A hA).left_inv (fun j => (dH j).randT)) c
      · have hEq :
            (fun i => ((∑ j : Fin (m - params.threshold), A i j • dH j) + rest i).rand2T -
                (rest i).rand2T) =
              (matrixMulVecPiEquiv A hA) (fun j => (dH j).rand2T) := by
          ext i a
          simp [matrixMulVecPiEquiv, Finset.sum_apply]
        rw [hEq]
        exact congrFun ((matrixMulVecPiEquiv A hA).left_inv (fun j => (dH j).rand2T)) c
    right_inv := fun out => by
      funext i
      dsimp only
      refine DealtDoubleShare.ext ?_ ?_ ?_
      · simp only [DealtDoubleShare.add_secret, DealtDoubleShare.sum_secret,
          DealtDoubleShare.smul_secret]
        have h := congrFun
          ((matrixMulVecEquiv A hA).right_inv (fun r => (out r).secret - (rest r).secret)) i
        have hmul :
            A.mulVec ((matrixMulVecEquiv A hA).symm
              (fun r => (out r).secret - (rest r).secret)) i =
              (out i).secret - (rest i).secret := h
        simpa [matrixMulVecEquiv, Matrix.mulVec, dotProduct] using
          congrArg (· + (rest i).secret) hmul
      · simp only [DealtDoubleShare.add_randT, DealtDoubleShare.sum_randT,
          DealtDoubleShare.smul_randT]
        have hEq :
            (fun r => ∑ j : Fin (m - params.threshold),
              A r j • ((matrixMulVecPiEquiv A hA).symm
                (fun s => (out s).randT - (rest s).randT)) j) =
              (matrixMulVecPiEquiv A hA) ((matrixMulVecPiEquiv A hA).symm
                (fun s => (out s).randT - (rest s).randT)) := by
          ext r a; simp [matrixMulVecPiEquiv, Finset.sum_apply]
        rw [congrFun hEq i, (matrixMulVecPiEquiv A hA).apply_symm_apply]
        exact sub_add_cancel _ _
      · simp only [DealtDoubleShare.add_rand2T, DealtDoubleShare.sum_rand2T,
          DealtDoubleShare.smul_rand2T]
        have hEq :
            (fun r => ∑ j : Fin (m - params.threshold),
              A r j • ((matrixMulVecPiEquiv A hA).symm
                (fun s => (out s).rand2T - (rest s).rand2T)) j) =
              (matrixMulVecPiEquiv A hA) ((matrixMulVecPiEquiv A hA).symm
                (fun s => (out s).rand2T - (rest s).rand2T)) := by
          ext r a; simp [matrixMulVecPiEquiv, Finset.sum_apply]
        rw [congrFun hEq i, (matrixMulVecPiEquiv A hA).apply_symm_apply]
        exact sub_add_cancel _ _ }

/-- Sample `k` independent uniform `(t, 2t)` double-sharings. -/
noncomputable def sampleDoubleShareBatch {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m) (k : ℕ) :
    ProbComp (Fin k → Fin m → DoubleShare F) := do
  let ds ← ProbComp.uniform (Fin k → DealtDoubleShare params (h2tFin h2t))
  return fun i => (ds i).deal

theorem eval_sampleDoubleShareBatch_eq_pi {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m) (k : ℕ) :
    ProbComp.eval (sampleDoubleShareBatch params h2t k) =
      PMF.pi (fun _ : Fin k => ProbComp.eval (sampleDoubleShare params (h2tFin h2t))) := by
  simp only [sampleDoubleShareBatch, eval_sampleDoubleShare, pmf_norm, ProbComp.eval_uniform]
  change (PMF.uniformOfFintype (Fin k → DealtDoubleShare params (h2tFin h2t))).map
      (fun ds i => (ds i).deal) =
    PMF.pi (fun _ : Fin k =>
      (PMF.uniformOfFintype (DealtDoubleShare params (h2tFin h2t))).map DealtDoubleShare.deal)
  rw [← PMF.pi_uniformOfFintype, ← PMF.pi_map]

/-- Experiment where honest parties `j ∈ Iᶜ` deal independent uniform double-sharings and
corrupted parties `i ∈ I` supply arbitrary fixed valid double-sharings `adv i`. -/
noncomputable def dealWithCorrupt {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (adv : (i : I) → DealtDoubleShare params (h2tFin h2t)) :
    ProbComp (Fin m → Fin m → DoubleShare F) := do
  let hon ←
    ProbComp.uniform ((j : (Iᶜ : Finset (Fin m))) → DealtDoubleShare params (h2tFin h2t))
  return fun j =>
    if hj : j ∈ I then (adv ⟨j, hj⟩).deal else (hon ⟨j, Finset.mem_compl.mpr hj⟩).deal

/-- **Vandermonde Batch Extraction Uniformity and Independence:** when `I.card ≤ params.threshold`
and corrupted parties `I` deal arbitrary deterministic valid double-sharings `adv`, applying
`vandermondeExtract` yields a distribution of `m - params.threshold` double-sharings identical to
`sampleDoubleShareBatch` (`m - params.threshold` independent uniform `sampleDoubleShare`s). -/
theorem eval_map_vandermondeExtract_dealWithCorrupt {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold)
    (adv : (i : I) → DealtDoubleShare params (h2tFin h2t)) :
    (ProbComp.eval (dealWithCorrupt params h2t I adv)).map (vandermondeExtract params) =
      ProbComp.eval (sampleDoubleShareBatch params h2t (m - params.threshold)) := by
  classical
  have hIc : m - params.threshold ≤ (Iᶜ : Finset (Fin m)).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨H₀, hH₀sub, hH₀card⟩ := Finset.exists_subset_card_eq hIc
  let eH : Fin (m - params.threshold) ≃ H₀ :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hH₀card)).symm
  let K : Finset (Fin m) := Iᶜ \ H₀
  let eSplit :
      ((j : (Iᶜ : Finset (Fin m))) → DealtDoubleShare params (h2tFin h2t)) ≃
        ((k : K) → DealtDoubleShare params (h2tFin h2t)) ×
          ((c : Fin (m - params.threshold)) → DealtDoubleShare params (h2tFin h2t)) :=
    { toFun := fun hon =>
        (fun k => hon ⟨k.val, (Finset.sdiff_subset k.property)⟩,
         fun c => hon ⟨(eH c).val, hH₀sub (eH c).property⟩)
      invFun := fun ⟨hK, hH⟩ j =>
        if hj : j.val ∈ H₀ then hH (eH.symm ⟨j.val, hj⟩)
        else hK ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, hj⟩⟩
      left_inv := fun hon => by
        funext ⟨j, hj⟩
        by_cases hjH : j ∈ H₀ <;> simp [hjH]
      right_inv := fun ⟨hK, hH⟩ => by
        refine Prod.ext (funext fun ⟨k, hk⟩ => ?_) (funext fun c => ?_)
        · have hknot : k ∉ H₀ := (Finset.mem_sdiff.mp hk).right
          simp [hknot]
        · simp [(eH c).property] }
  let comb (dH : Fin (m - params.threshold) → DealtDoubleShare params (h2tFin h2t))
      (dK : K → DealtDoubleShare params (h2tFin h2t)) (j : Fin m) :
      DealtDoubleShare params (h2tFin h2t) :=
    if hjI : j ∈ I then adv ⟨j, hjI⟩
    else if hjH : j ∈ H₀ then dH (eH.symm ⟨j, hjH⟩)
    else dK ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hjI, hjH⟩⟩
  have hdeal :
      (ProbComp.eval (dealWithCorrupt params h2t I adv)).map (vandermondeExtract params) =
        (PMF.uniformOfFintype (K → DealtDoubleShare params (h2tFin h2t))).bind fun dK =>
          (PMF.uniformOfFintype
            ((c : Fin (m - params.threshold)) → DealtDoubleShare params (h2tFin h2t))).map
              (fun dH => vandermondeExtract params (fun j => (comb dH dK j).deal)) := by
    simp only [dealWithCorrupt, pmf_norm, ProbComp.eval_uniform]
    rw [← PMF.uniformOfFintype_map_equiv eSplit.symm]
    change PMF.map (fun hon => vandermondeExtract params (fun j =>
          if hj : j ∈ I then (adv ⟨j, hj⟩).deal else (hon ⟨j, Finset.mem_compl.mpr hj⟩).deal))
        (PMF.map eSplit.symm (PMF.uniformOfFintype
          (((k : K) → DealtDoubleShare params (h2tFin h2t)) ×
            ((c : Fin (m - params.threshold)) → DealtDoubleShare params (h2tFin h2t))))) = _
    rw [PMF.map_comp]
    have hcomb :
        (PMF.uniformOfFintype
          (((k : K) → DealtDoubleShare params (h2tFin h2t)) ×
            ((c : Fin (m - params.threshold)) → DealtDoubleShare params (h2tFin h2t)))).map
          ((fun hon => vandermondeExtract params (fun j =>
              if hj : j ∈ I then (adv ⟨j, hj⟩).deal else (hon ⟨j, Finset.mem_compl.mpr hj⟩).deal)) ∘
            ⇑eSplit.symm) =
          (PMF.uniformOfFintype
            (((k : K) → DealtDoubleShare params (h2tFin h2t)) ×
              ((c : Fin (m - params.threshold)) → DealtDoubleShare params (h2tFin h2t)))).map
            (fun p => vandermondeExtract params (fun j => (comb p.snd p.fst j).deal)) := by
      refine congrArg (PMF.map · _) (funext fun ⟨dK, dH⟩ => ?_)
      refine congrArg (vandermondeExtract params) (funext fun j => ?_)
      dsimp only [Function.comp_def, eSplit, comb]
      by_cases hjI : j ∈ I
      · simp [hjI]
      · by_cases hjH : j ∈ H₀ <;> simp [hjI, hjH]
    rw [hcomb, ← PMF.uniformOfFintype_bind_map (f := fun dK dH =>
      vandermondeExtract params (fun j => (comb dH dK j).deal))]
  rw [hdeal]
  have hinner : ∀ dK : K → DealtDoubleShare params (h2tFin h2t),
      (PMF.uniformOfFintype
        ((c : Fin (m - params.threshold)) → DealtDoubleShare params (h2tFin h2t))).map
          (fun dH => vandermondeExtract params (fun j => (comb dH dK j).deal)) =
        ProbComp.eval (sampleDoubleShareBatch params h2t (m - params.threshold)) := by
    intro dK
    let rest (i : Fin (m - params.threshold)) : DealtDoubleShare params (h2tFin h2t) :=
      ∑ j ∈ (H₀ᶜ : Finset (Fin m)).attach, vandermondeExtractMatrix params i j.val •
        if hjI : j.val ∈ I then adv ⟨j.val, hjI⟩
        else dK ⟨j.val, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hjI,
          Finset.mem_compl.mp j.property⟩⟩
    have hcomp :
        (fun dH => vandermondeExtract params (fun j => (comb dH dK j).deal)) =
          (fun (ds : Fin (m - params.threshold) → DealtDoubleShare params (h2tFin h2t)) i =>
              (ds i).deal) ∘
            (dealtSubmatrixEquiv params h2t eH rest) := by
      refine funext fun dH => funext fun i => ?_
      change vandermondeExtract params (fun j => (comb dH dK j).deal) i =
        (dealtSubmatrixEquiv params h2t eH rest dH i).deal
      rw [vandermondeExtract_deal params h2t (comb dH dK) i]
      refine congrArg DealtDoubleShare.deal ?_
      rw [vandermondeExtractDealt_eq_sum]
      change (∑ j : Fin m, vandermondeExtractMatrix params i j • comb dH dK j) =
        (∑ c : Fin (m - params.threshold),
          extractSubmatrix params eH i c • dH c) + rest i
      rw [← Finset.sum_add_sum_compl H₀]
      congr 1
      · refine (Finset.sum_coe_sort H₀
          (fun j => vandermondeExtractMatrix params i j • comb dH dK j)).symm.trans ?_
        refine (eH.sum_comp (fun x : H₀ =>
          vandermondeExtractMatrix params i x.val • comb dH dK x.val)).symm.trans ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        have hnotI : (eH c).val ∉ I := Finset.mem_compl.mp (hH₀sub (eH c).property)
        have hmemH : (eH c).val ∈ H₀ := (eH c).property
        simp [extractSubmatrix, comb, hnotI, hmemH]
      · rw [← Finset.sum_attach (H₀ᶜ : Finset (Fin m))]
        refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => ?_
        have hjnotH : j ∉ H₀ := Finset.mem_compl.mp hj
        by_cases hjI : j ∈ I <;> simp [comb, hjI, hjnotH]
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
    simp only [sampleDoubleShareBatch, pmf_norm, ProbComp.eval_uniform]
    rfl
  simp_rw [hinner]
  exact PMF.bind_const _ _

/-- **Batch Joint-View Independence for `sampleDoubleShareBatch`:** for any unauthorized
coalition `I` (`I.card ≤ params.threshold`), the `k` secrets and the `k` coalition share views
are jointly uniform on `(Fin k → F) × (Fin k → (I → DoubleShare F))`. -/
theorem eval_map_secrets_and_restrict_sampleDoubleShareBatch {F : Type} [Field F] [Fintype F]
    {m k : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold) :
    (ProbComp.eval (sampleDoubleShareBatch params h2t k)).map
        (fun sh =>
          (fun l => Shamir.Polynomial.reconstruct params.point (degTShares (sh l)),
           fun l => I.restrict (sh l))) =
      PMF.uniformOfFintype ((Fin k → F) × (Fin k → (I → DoubleShare F))) := by
  have hsingle := eval_map_secret_and_restrict_sampleDoubleShare params (h2tFin h2t) I hI
  rw [eval_sampleDoubleShareBatch_eq_pi]
  let f (sh : Fin m → DoubleShare F) : F × (I → DoubleShare F) :=
    (Shamir.Polynomial.reconstruct params.point (degTShares sh), I.restrict sh)
  let eProd : (Fin k → F × (I → DoubleShare F)) ≃
      ((Fin k → F) × (Fin k → (I → DoubleShare F))) :=
    { toFun := fun g => (fun l => (g l).fst, fun l => (g l).snd)
      invFun := fun p l => (p.fst l, p.snd l)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcomp :
      (fun (sh : Fin k → Fin m → DoubleShare F) =>
          (fun l => Shamir.Polynomial.reconstruct params.point (degTShares (sh l)),
           fun l => I.restrict (sh l))) =
        eProd ∘ (fun sh l => f (sh l)) := rfl
  rw [hcomp, ← PMF.map_comp, ← PMF.pi_map]
  have hconst : (fun _ : Fin k => (ProbComp.eval (sampleDoubleShare params (h2tFin h2t))).map f) =
      fun _ : Fin k => PMF.uniformOfFintype (F × (I → DoubleShare F)) := funext fun _ => hsingle
  rw [hconst, PMF.pi_uniformOfFintype, PMF.uniformOfFintype_map_equiv]

/-- Joint uniformity of the `m - t` extracted secrets and corrupted coalition views after
Vandermonde batch extraction with up to `t` adversarial inputs `adv`. -/
theorem eval_map_secrets_and_restrict_vandermondeExtract {F : Type} [Field F] [Fintype F]
    {m : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold)
    (adv : (i : I) → DealtDoubleShare params (h2tFin h2t)) :
    ((ProbComp.eval (dealWithCorrupt params h2t I adv)).map (vandermondeExtract params)).map
        (fun sh =>
          (fun l => Shamir.Polynomial.reconstruct params.point (degTShares (sh l)),
           fun l => I.restrict (sh l))) =
      PMF.uniformOfFintype
        ((Fin (m - params.threshold) → F) ×
          (Fin (m - params.threshold) → (I → DoubleShare F))) := by
  rw [eval_map_vandermondeExtract_dealWithCorrupt params h2t I hI adv]
  exact eval_map_secrets_and_restrict_sampleDoubleShareBatch params h2t I hI

/-! ### 3. Damgård–Nielsen 1-Round Online Multiplication -/

/-- Local masked degree-`2t` difference computed by each party in DN07 multiplication:
`x_i * y_i - [r]_{2t, i}`. -/
def dn07MulStep {F : Type*} [Ring F] (xy_i : F × F) (r2T_i : F) : F :=
  xy_i.fst * xy_i.snd - r2T_i

/-- Local degree-`t` output share computed by each party from the opened difference `u`
(`d = reconstruct u`): `d + [r]_{t, i}`. -/
noncomputable def dn07MulFinish {F : Type*} [Field F] {m : ℕ} (params : Shamir.Params F (Fin m))
    (u : Fin m → F) (rT_i : F) : F :=
  Shamir.Polynomial.reconstruct params.point u + rT_i

/-- Schedule for DN07 1-round online multiplication: one joint query to `doubleShareSpec F m`,
followed by one broadcast round exchanging field elements `F`. -/
@[reducible] def dn07MulSchedule (F : Type) (m : ℕ) :
    Schedule m (doubleShareSpec F m) :=
  .oracle () (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := doubleShareSpec F m) F

/-- Damgård–Nielsen 1-round online multiplication protocol in the `doubleShareSpec F m`-hybrid
model:
1. All `m` parties query `doubleShareSpec F m` to receive `ds_i = ([r]_{t, i}, [r]_{2t, i})`.
2. Each party `i` broadcasts `dn07MulStep xy_i ds_i.deg2T = x_i * y_i - [r]_{2t, i}`.
3. Each party `i` reconstructs `d = reconstruct msgs` and outputs `d + ds_i.degT`. -/
noncomputable def dn07MulProtocol {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) :
    Protocol m (doubleShareSpec F m) (dn07MulSchedule F m)
      (fun _ => F × F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := doubleShareSpec F m)
      (State := fun _ => (F × F) × Unit)
      (Out := fun _ => F)
      (op := ()) (parties := Function.Embedding.refl (Fin m))
      (sc := allToAllSchedule m (spec := doubleShareSpec F m) F)
      (fun _ _ => ())
      (broadcastSteps m (spec := doubleShareSpec F m)
        (Msg := F)
        (State := fun i => ((F × F) × Unit) ×
          (Round.oracle (spec := doubleShareSpec F m) ()
            (Function.Embedding.refl (Fin m))).Received i)
        (Out := fun _ => F)
        (fun i ((xy_i, _), recv) => dn07MulStep xy_i (recv i rfl).deg2T)
        (fun i (_, recv) msgs => dn07MulFinish params msgs (recv i rfl).degT))

/-- Party `i`'s oracle-round received record in `dn07MulProtocol` determined by its double-share
`dsi`. -/
def receivedDoubleShare {F : Type} {m : ℕ} (i : Fin m) (dsi : DoubleShare F) :
    (Round.oracle (spec := doubleShareSpec F m) ()
      (Function.Embedding.refl (Fin m))).Received i :=
  fun _ _ => dsi

private theorem deliverOracle_refl_eq_receivedDoubleShare {F : Type} {m : ℕ}
    (sh : Fin m → DoubleShare F) (i : Fin m) :
    Round.deliverOracle (spec := doubleShareSpec F m) (op := ())
      (Function.Embedding.refl (Fin m)) sh i = receivedDoubleShare i (sh i) :=
  Round.received_oracle_ext fun _ hs => congrArg sh hs

/-- Complete `PartyView` in `dn07MulProtocol` from local input `xy_i`, double-share `ds_i`, and
broadcast messages `msgs`. -/
def dn07ViewOf {F : Type} {m : ℕ} (i : Fin m) (xy_i : F × F)
    (ds_i : DoubleShare F) (msgs : Fin m → F) :
    PartyView (fun _ => F × F) (fun _ => Unit) (dn07MulSchedule F m) i where
  input := xy_i
  coins := ()
  received := (receivedDoubleShare i ds_i,
    receivedScheduleOfInbox (spec := doubleShareSpec F m) i msgs (allPairs m))

private theorem evalWith_dn07MulProtocol {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (xy : Fin m → F × F) :
    (dn07MulProtocol params).evalWith (doubleShareWorld params h2t) xy =
      (PMF.uniformOfFintype (DealtDoubleShare params (h2tFin h2t))).map fun d =>
        let sh : Fin m → DoubleShare F := d.deal
        let msgs : Fin m → F := fun j => dn07MulStep (xy j) (sh j).deg2T
        (fun i => dn07ViewOf i (xy i) (sh i) msgs,
         fun i => dn07MulFinish params msgs (sh i).degT) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [dn07MulProtocol, doubleShareWorld, Steps.evalWith_oracle,
    evalWith_broadcastSteps, eval_sampleDoubleShare, Function.comp_def, PMF.map_bind,
    PMF.pure_map, PMF.bind_map]
  simp only [PMF.map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (DealtDoubleShare params (h2tFin h2t))))
    (funext fun d => congrArg PMF.pure ?_)
  have hdeliv : ∀ i : Fin m,
      Round.deliverOracle (spec := doubleShareSpec F m) (op := ())
        (Function.Embedding.refl (Fin m)) d.deal i = receivedDoubleShare i (d.deal i) :=
    deliverOracle_refl_eq_receivedDoubleShare d.deal
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine PartyView.ext rfl rfl (Prod.ext (hdeliv i) rfl)
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps]
    rfl

private theorem dn07MulStep_deg2T_eq {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (xy : Fin m → F × F) (rW : Shamir.Randomness (doubleParams params (h2tFin h2t)))
    (sec : F) (hxy : ∀ j, (xy j).fst * (xy j).snd =
      Shamir.share (doubleParams params (h2tFin h2t)) rW sec j)
    (d : DealtDoubleShare params (h2tFin h2t)) (j : Fin m) :
    dn07MulStep (xy j) (d.deal j).deg2T =
      Shamir.share (doubleParams params (h2tFin h2t)) (rW - d.rand2T) (sec - d.secret) j := by
  simp only [dn07MulStep, hxy j, DealtDoubleShare.deal_deg2T]
  exact (share_sub (doubleParams params (h2tFin h2t)) rW d.rand2T sec d.secret j).symm

/-- Algebraic step invariance for DN07 multiplication: whenever the pointwise product
`xy₁ * xy₂` lies in the degree-`2t` sharing of `sec` with tail `rW`, every party's output share
equals `Shamir.share params d.randT sec i` (the double-sharing secret cancels cleanly). -/
theorem dn07MulFinish_eq_share_of_deg2T {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (xy : Fin m → F × F) (rW : Shamir.Randomness (doubleParams params (h2tFin h2t)))
    (sec : F) (hxy : ∀ j, (xy j).fst * (xy j).snd =
      Shamir.share (doubleParams params (h2tFin h2t)) rW sec j)
    (d : DealtDoubleShare params (h2tFin h2t)) (i : Fin m) :
    dn07MulFinish params (fun j => dn07MulStep (xy j) (d.deal j).deg2T) (d.deal i).degT =
      Shamir.share params d.randT sec i := by
  have hcongr :
      (fun j => dn07MulStep (xy j) (d.deal j).deg2T) =
        fun j => Shamir.share (doubleParams params (h2tFin h2t))
          (rW - d.rand2T) (sec - d.secret) j :=
    funext (dn07MulStep_deg2T_eq params h2t xy rW sec hxy d)
  rw [dn07MulFinish, hcongr,
    Shamir.Polynomial.reconstruct_share_eq_secret (doubleParams params (h2tFin h2t))
      (rW - d.rand2T) (sec - d.secret)]
  simp only [DealtDoubleShare.deal_degT]
  have hadd := Shamir.share_add_const params d.randT d.secret (sec - d.secret) i
  rw [add_sub_cancel] at hadd
  rw [add_comm, ← hadd]

/-- Output correctness of `dn07MulProtocol` on degree-`t` Shamir inputs: every execution in the
support of `doubleShareWorld` outputs fresh degree-`t` shares reconstructing to `a * b`. -/
theorem reconstruct_output_dn07MulProtocol {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (r₁ r₂ : Shamir.Randomness params) (a b : F)
    {res : ((i : Fin m) → PartyView (fun _ => F × F) (fun _ => Unit) (dn07MulSchedule F m) i) ×
      ((i : Fin m) → F)}
    (hres : res ∈ ((dn07MulProtocol params).evalWith (doubleShareWorld params h2t)
      (fun j => (Shamir.share params r₁ a j, Shamir.share params r₂ b j))).support) :
    Shamir.Polynomial.reconstruct params.point res.snd = a * b := by
  rw [evalWith_dn07MulProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨d, _, rfl⟩ := hres
  have hmul : ∀ j,
      (Shamir.share params r₁ a j, Shamir.share params r₂ b j).fst *
        (Shamir.share params r₁ a j, Shamir.share params r₂ b j).snd =
      Shamir.share (doubleParams params (h2tFin h2t))
        (Shamir.mulTailCoeffs a r₁ b r₂) (a * b) j := fun j =>
    (Shamir.eval_sharingPolynomial_mul params r₁ r₂ a b j).symm
  have hout :
      (fun i => dn07MulFinish params
        (fun j => dn07MulStep
          (Shamir.share params r₁ a j, Shamir.share params r₂ b j) (d.deal j).deg2T)
        (d.deal i).degT) =
        fun i => Shamir.share params d.randT (a * b) i :=
    funext (dn07MulFinish_eq_share_of_deg2T params h2t _ _ _ hmul d)
  dsimp only
  rw [hout]
  exact Shamir.Polynomial.reconstruct_share_eq_secret params d.randT (a * b)

/-- Ideal randomized DN07 multiplication functionality: outputs a fresh uniform degree-`t`
Shamir sharing of `Shamir.Polynomial.reconstruct params.point (fun j => (xy j).fst * (xy j).snd)`
(which equals `a * b` whenever `xy` are degree-`t` shares of `a` and `b`). -/
noncomputable def dn07MulFunctionality {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (xy : Fin m → F × F) : ProbComp (Fin m → F) := do
  let rOut ← ProbComp.uniform (Shamir.Randomness params)
  return Shamir.share params rOut
    (Shamir.Polynomial.reconstruct params.point (fun j => (xy j).fst * (xy j).snd))

/-- Coalition simulator for `dn07MulProtocol` in `doubleShareWorld`: samples a uniformly
random opened masked value `d` and degree-`2t` polynomial tail `rU` for `u = [d]_{2t}`, then
programs each corrupted party `i ∈ I`'s double-share as `([z_i]_t - d, x_i * y_i - u_i)`. -/
noncomputable def dn07MulSim {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) :
    CoalitionSimulator (dn07MulSchedule F m)
      (fun _ => F × F) (fun _ => Unit) (fun _ => F) I :=
  fun xyI outI => do
    let d ← ProbComp.uniform F
    let rU ← ProbComp.uniform (Shamir.Randomness (doubleParams params (h2tFin h2t)))
    let u : Fin m → F := fun j => Shamir.share (doubleParams params (h2tFin h2t)) rU d j
    return fun i =>
      dn07ViewOf i.val (xyI i)
        { degT := outI i - d
          deg2T := (xyI i).fst * (xyI i).snd - u i.val }
        u

private theorem realJoint_dn07MulProtocol_eq_idealJoint_of_deg2T {F : Type} [Field F] [Fintype F]
    {m : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (xy : Fin m → F × F)
    (rW : Shamir.Randomness (doubleParams params (h2tFin h2t))) (sec : F)
    (hxy : ∀ j, (xy j).fst * (xy j).snd =
      Shamir.share (doubleParams params (h2tFin h2t)) rW sec j) :
    ProbComp.eval (idealJoint (dn07MulFunctionality params) I (dn07MulSim params h2t I) xy) =
      (dn07MulProtocol params).realJoint (doubleShareWorld params h2t) I xy := by
  have hrec :
      Shamir.Polynomial.reconstruct params.point (fun j => (xy j).fst * (xy j).snd) = sec := by
    have hcongr : (fun j => (xy j).fst * (xy j).snd) =
        fun j => Shamir.share (doubleParams params (h2tFin h2t)) rW sec j := funext hxy
    rw [hcongr]
    exact Shamir.Polynomial.reconstruct_share_eq_secret (doubleParams params (h2tFin h2t)) rW sec
  let e :
      (F × Shamir.Randomness params × Shamir.Randomness (doubleParams params (h2tFin h2t))) ≃
      (Shamir.Randomness params × F × Shamir.Randomness (doubleParams params (h2tFin h2t))) :=
    { toFun := fun p => (p.snd.fst, sec - p.fst, rW - p.snd.snd)
      invFun := fun q => (sec - q.snd.fst, q.fst, rW - q.snd.snd)
      left_inv := fun ⟨r, rT, r2T⟩ => by
        simp only [sub_sub_cancel]
      right_inv := fun ⟨rOut, d, rU⟩ => by
        simp only [sub_sub_cancel] }
  have hreal :
      (dn07MulProtocol params).realJoint (doubleShareWorld params h2t) I xy =
        (PMF.uniformOfFintype
          (F × Shamir.Randomness params × Shamir.Randomness (doubleParams params (h2tFin h2t)))).map
          fun p =>
            let d : DealtDoubleShare params (h2tFin h2t) :=
              (DealtDoubleShare.equivProd params _).symm p
            let msgs : Fin m → F := fun j => dn07MulStep (xy j) (d.deal j).deg2T
            (fun i : I => dn07ViewOf i.val (xy i.val) (d.deal i.val) msgs,
             fun i : Fin m => dn07MulFinish params msgs (d.deal i).degT) := by
    simp only [Protocol.realJoint, evalWith_dn07MulProtocol, PMF.map_comp]
    rw [← PMF.uniformOfFintype_map_equiv (DealtDoubleShare.equivProd params _).symm, PMF.map_comp]
    rfl
  have hideal :
      ProbComp.eval (idealJoint (dn07MulFunctionality params) I (dn07MulSim params h2t I) xy) =
        (PMF.uniformOfFintype
          (Shamir.Randomness params × F × Shamir.Randomness (doubleParams params (h2tFin h2t)))).map
          fun q =>
            let rOut := q.fst
            let d := q.snd.fst
            let rU := q.snd.snd
            let z : Fin m → F := Shamir.share params rOut sec
            let u : Fin m → F :=
              fun j => Shamir.share (doubleParams params (h2tFin h2t)) rU d j
            (fun i : I =>
              dn07ViewOf i.val (xy i.val)
                { degT := z i.val - d
                  deg2T := (xy i.val).fst * (xy i.val).snd - u i.val } u,
             z) := by
    simp only [idealJoint, dn07MulFunctionality, dn07MulSim, hrec, Finset.restrict, pmf_norm,
      ProbComp.eval_uniform]
    have hinner : ∀ rOut : Shamir.Randomness params,
        (PMF.uniformOfFintype F).bind (fun d =>
          (PMF.uniformOfFintype (Shamir.Randomness (doubleParams params (h2tFin h2t)))).bind
            (fun rU => PMF.pure
              (fun i : I =>
                dn07ViewOf i.val (xy i.val)
                  { degT := Shamir.share params rOut sec i.val - d
                    deg2T := (xy i.val).fst * (xy i.val).snd -
                      Shamir.share (doubleParams params (h2tFin h2t)) rU d i.val }
                  (fun j => Shamir.share (doubleParams params (h2tFin h2t)) rU d j),
               Shamir.share params rOut sec))) =
          (PMF.uniformOfFintype (F × Shamir.Randomness (doubleParams params (h2tFin h2t)))).map
            fun du =>
              let d := du.fst
              let rU := du.snd
              let z : Fin m → F := Shamir.share params rOut sec
              let u : Fin m → F :=
                fun j => Shamir.share (doubleParams params (h2tFin h2t)) rU d j
              (fun i : I =>
                dn07ViewOf i.val (xy i.val)
                  { degT := z i.val - d
                    deg2T := (xy i.val).fst * (xy i.val).snd - u i.val } u,
               z) := by
      intro rOut
      exact PMF.uniformOfFintype_bind_map _
    simp_rw [hinner]
    rw [PMF.uniformOfFintype_bind_map]
  rw [hideal, hreal, ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨r, rT, r2T⟩ => ?_)
  let dd : DealtDoubleShare params (h2tFin h2t) := ⟨r, rT, r2T⟩
  have hdd : (DealtDoubleShare.equivProd params (h2tFin h2t)).symm (r, rT, r2T) = dd := rfl
  have he : e (r, rT, r2T) = (rT, sec - r, rW - r2T) := rfl
  have hmsgs :
      (fun j => dn07MulStep (xy j) (dd.deal j).deg2T) =
        fun j => Shamir.share (doubleParams params (h2tFin h2t)) (rW - r2T) (sec - r) j :=
    funext (dn07MulStep_deg2T_eq params h2t xy rW sec hxy dd)
  have hout :
      (fun i => dn07MulFinish params (fun j => dn07MulStep (xy j) (dd.deal j).deg2T)
        (dd.deal i).degT) =
        Shamir.share params rT sec :=
    funext (dn07MulFinish_eq_share_of_deg2T params h2t xy rW sec hxy dd)
  refine Prod.ext (funext fun i => ?_) ?_
  · dsimp only [Function.comp_def]
    rw [he, hdd, ← hmsgs]
    have hdegT : Shamir.share params rT sec i.val - (sec - r) = (dd.deal i.val).degT := by
      have hadd := Shamir.share_add_const params rT r (sec - r) i.val
      rw [add_sub_cancel] at hadd
      rw [hadd, add_sub_cancel_right]
      rfl
    have hdeg2T : (xy i.val).fst * (xy i.val).snd -
        Shamir.share (doubleParams params (h2tFin h2t)) (rW - r2T) (sec - r) i.val =
        (dd.deal i.val).deg2T := by
      have hs := congrFun hmsgs i.val
      dsimp only [dn07MulStep] at hs
      rw [← hs, sub_sub_cancel]
    refine congrArg (fun x => dn07ViewOf i.val (xy i.val) x _) ?_
    ext
    · exact hdegT
    · exact hdeg2T
  · dsimp only [Function.comp_def]
    rw [he, hdd, hout]

/-- **DN07 Online Privacy on Degree-`t` Shamir Inputs:** for any `2 * params.threshold < m`
and any degree-`t` Shamir input shares `(x, y)`, the ideal joint distribution under
`dn07MulFunctionality` and `dn07MulSim` equals the real joint view-and-output distribution of
`dn07MulProtocol` for every static coalition `I`. -/
theorem idealJoint_eq_realJoint_dn07MulProtocol_of_shares {F : Type} [Field F] [Fintype F]
    {m : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (r₁ r₂ : Shamir.Randomness params) (a b : F) :
    ProbComp.eval (idealJoint (dn07MulFunctionality params) I (dn07MulSim params h2t I)
        (fun j => (Shamir.share params r₁ a j, Shamir.share params r₂ b j))) =
      (dn07MulProtocol params).realJoint (doubleShareWorld params h2t) I
        (fun j => (Shamir.share params r₁ a j, Shamir.share params r₂ b j)) :=
  realJoint_dn07MulProtocol_eq_idealJoint_of_deg2T params h2t I _
    (Shamir.mulTailCoeffs a r₁ b r₂) (a * b)
    (fun j => (Shamir.eval_sharingPolynomial_mul params r₁ r₂ a b j).symm)

private theorem exists_deg2T_of_card_eq {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (h2t1 : 2 * params.threshold + 1 = m) (w : Fin m → F) :
    ∃ rW : Shamir.Randomness (doubleParams params (h2tFin h2t)),
      ∀ j : Fin m,
        w j = Shamir.share (doubleParams params (h2tFin h2t)) rW
          (Shamir.Polynomial.reconstruct params.point w) j := by
  have hmpos : 0 < m := by omega
  let j₀ : Fin m := ⟨0, hmpos⟩
  let E : Finset (Fin m) := Finset.univ.erase j₀
  have hE : E.card ≤ (doubleParams params (h2tFin h2t)).threshold := by
    have hcard : E.card = m - 1 := by simp [E]
    change E.card ≤ 2 * params.threshold
    omega
  let sec := Shamir.Polynomial.reconstruct params.point w
  let rW := Shamir.interpCoeffs (doubleParams params (h2tFin h2t)) E hE sec (fun i : E => w i.val)
  refine ⟨rW, fun j => ?_⟩
  by_cases hj : j = j₀
  · subst hj
    have hrec :
        Shamir.Polynomial.reconstruct params.point
            (fun i => Shamir.share (doubleParams params (h2tFin h2t)) rW sec i) =
          Shamir.Polynomial.reconstruct params.point w :=
      Shamir.Polynomial.reconstruct_share_eq_secret (doubleParams params (h2tFin h2t)) rW sec
    rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
      Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hrec
    have hsum :
        ∑ i ∈ Finset.univ.erase j₀,
            Shamir.share (doubleParams params (h2tFin h2t)) rW sec i *
              Shamir.Polynomial.lagrangeWeightAtZero params.point i =
          ∑ i ∈ Finset.univ.erase j₀,
            w i * Shamir.Polynomial.lagrangeWeightAtZero params.point i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiE : i ∈ E := hi
      congr 1
      exact Shamir.share_interpCoeffs (doubleParams params (h2tFin h2t)) E hE sec
        (fun x : E => w x.val) ⟨i, hiE⟩
    rw [hsum] at hrec
    have hterm := add_right_cancel hrec
    have hwt : Shamir.Polynomial.lagrangeWeightAtZero params.point j₀ ≠ 0 :=
      Shamir.Polynomial.lagrangeWeightAtZero_ne_zero params.point_injective params.point_nonzero j₀
    exact (mul_right_cancel₀ hwt hterm).symm
  · have hjE : j ∈ E := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    exact (Shamir.share_interpCoeffs (doubleParams params (h2tFin h2t)) E hE sec
      (fun x : E => w x.val) ⟨j, hjE⟩).symm

/-- **Unconditional DN07 Multiplication Privacy at Tight Threshold `2 * t + 1 = m`:**
every `m`-vector uniquely determines a degree-`≤ 2t` polynomial, so `dn07MulProtocol` is
perfectly semi-honest private against all static coalitions (and in particular every coalition
`I.card ≤ params.threshold`). -/
theorem perfectSemiHonestPrivate_dn07Mul {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (h2t1 : 2 * params.threshold + 1 = m) :
    PerfectSemiHonestPrivate (dn07MulProtocol params) (doubleShareWorld params h2t)
      (dn07MulFunctionality params) (dn07MulSim params h2t) := by
  intro I xy
  obtain ⟨rW, hrW⟩ := exists_deg2T_of_card_eq params h2t h2t1 (fun j => (xy j).fst * (xy j).snd)
  exact realJoint_dn07MulProtocol_eq_idealJoint_of_deg2T params h2t I xy rW
    (Shamir.Polynomial.reconstruct params.point (fun j => (xy j).fst * (xy j).snd)) hrW

/-- **`t`-Threshold Perfect Semi-Honest Privacy for `dn07MulProtocol`** at `2 * t + 1 = m`. -/
theorem perfectSemiHonestPrivateLe_dn07Mul {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (h2t1 : 2 * params.threshold + 1 = m) :
    PerfectSemiHonestPrivateLe params.threshold (dn07MulProtocol params)
      (doubleShareWorld params h2t) (dn07MulFunctionality params) (dn07MulSim params h2t) :=
  (perfectSemiHonestPrivate_dn07Mul params h2t h2t1).le params.threshold

/-! ### 4. 1-Round Additive-to-Shamir Share Conversion -/

/-- Schedule for `additiveToShamirProtocol`: one round of all-to-all private messages in `F`. -/
@[reducible] def additiveToShamirSchedule (F : Type) (m : ℕ) :
    Schedule m noOracleSpec :=
  allToAllSchedule m F

/-- 1-round protocol converting additive input shares `x_s : F` into a degree-`t` Shamir
sharing of `∑ s, x_s`: each party `s` Shamir-shares `x_s` with fresh randomness `r_s` and sends
party `i` its share; party `i` sums all received shares. -/
noncomputable def additiveToShamirProtocol {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) :
    Protocol m noOracleSpec (additiveToShamirSchedule F m)
      (fun _ => F) (fun _ => Shamir.Randomness params) (fun _ => F) where
  sampleCoins _ := ProbComp.uniform (Shamir.Randomness params)
  steps :=
    allToAllStepsWith m (fun _ st => Shamir.share params st.snd st.fst)
      (fun _ _ inc => ∑ s : Fin m, inc s)

/-- Complete `PartyView` in `additiveToShamirProtocol` from local input `x_i`, coins `r_i`, and
received shares `inbox`. -/
def additiveToShamirViewOf {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (i : Fin m) (x_i : F) (r_i : Shamir.Randomness params)
    (inbox : Fin m → F) :
    PartyView (fun _ => F) (fun _ => Shamir.Randomness params)
      (additiveToShamirSchedule F m) i where
  input := x_i
  coins := r_i
  received := receivedScheduleOfInbox i inbox (allPairs m)

private theorem evalWith_additiveToShamirProtocol {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (x : Fin m → F) :
    (additiveToShamirProtocol params).evalWith noOracleWorld x =
      (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)).map fun r =>
        (fun i => additiveToShamirViewOf params i (x i) (r i)
          (fun s => Shamir.share params (r s) (x s) i),
         fun i => Shamir.share params (∑ s : Fin m, r s) (∑ s : Fin m, x s) i) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin m =>
    ProbComp.uniform (Shamir.Randomness params)))).bind _ = _
  rw [ProbComp.eval_pi]
  simp_rw [ProbComp.eval_uniform]
  rw [PMF.pi_uniformOfFintype]
  simp only [additiveToShamirProtocol, additiveToShamirSchedule, evalWith_allToAllStepsWith,
    PMF.pure_bind, PMF.map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin m → Shamir.Randomness params)))
    (funext fun r => congrArg PMF.pure ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact PartyView.ext rfl rfl rfl
  · simp only [Protocol.outputOfView, outputAt_allToAllStepsWith]
    exact (Shamir.share_sum Finset.univ params r x i).symm

/-- Output correctness of `additiveToShamirProtocol`: every execution outputs degree-`t`
Shamir shares reconstructing to `∑ s, x s` over any authorized set (and over all parties). -/
theorem reconstruct_output_additiveToShamirProtocol {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (x : Fin m → F)
    {res : ((i : Fin m) → PartyView (fun _ => F) (fun _ => Shamir.Randomness params)
      (additiveToShamirSchedule F m) i) × ((i : Fin m) → F)}
    (hres : res ∈ ((additiveToShamirProtocol params).evalWith noOracleWorld x).support) :
    Shamir.Polynomial.reconstruct params.point res.snd = ∑ s : Fin m, x s := by
  rw [evalWith_additiveToShamirProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨r, _, rfl⟩ := hres
  exact Shamir.Polynomial.reconstruct_share_eq_secret params (∑ s : Fin m, r s) (∑ s : Fin m, x s)

/-- Ideal randomized functionality for `additiveToShamirProtocol`: samples fresh uniform
degree-`t` Shamir randomness `rOut` and shares `∑ s, x s`. -/
noncomputable def additiveToShamirFunctionality {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (x : Fin m → F) : ProbComp (Fin m → F) := do
  let rOut ← ProbComp.uniform (Shamir.Randomness params)
  return Shamir.share params rOut (∑ s : Fin m, x s)

/-- Coalition simulator for `additiveToShamirProtocol` against coalitions `I` with
`I.card ≤ params.threshold < m`: picks an honest pivot party `j₀ ∈ Iᶜ`, simulates uniform
coins for `i ∈ I` and uniform Shamir shares for `s ∈ Iᶜ \ {j₀}`, and sets `j₀`'s message to
`i ∈ I` to `outI i - (∑ s ∈ I, share s i + ∑ s ∈ Iᶜ \ {j₀}, msg s i)`. -/
noncomputable def additiveToShamirSim {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (I : Finset (Fin m)) :
    CoalitionSimulator (additiveToShamirSchedule F m)
      (fun _ => F) (fun _ => Shamir.Randomness params) (fun _ => F) I :=
  fun xI outI => do
    let rI ← ProbComp.uniform ((i : I) → Shamir.Randomness params)
    if hIc : (Iᶜ : Finset (Fin m)).Nonempty then
      let j₀ := hIc.choose
      let M : Finset (Fin m) := Iᶜ.erase j₀
      let msgsM ← ProbComp.uniform ((s : M) → (i : I) → F)
      let inbox (i : I) (s : Fin m) : F :=
        if hsI : s ∈ I then Shamir.share params (rI ⟨s, hsI⟩) (xI ⟨s, hsI⟩) i.val
        else if hsM : s ∈ M then msgsM ⟨s, hsM⟩ i
        else outI i - (∑ sI : I, Shamir.share params (rI sI) (xI sI) i.val +
          ∑ sM : M, msgsM sM i)
      return fun i => additiveToShamirViewOf params i.val (xI i) (rI i) (inbox i)
    else
      return fun i => additiveToShamirViewOf params i.val (xI i) (rI i)
        (fun s => if hsI : s ∈ I then Shamir.share params (rI ⟨s, hsI⟩) (xI ⟨s, hsI⟩) i.val else 0)

/-- **`t`-Threshold Perfect Semi-Honest Privacy for `additiveToShamirProtocol`:** for every
coalition `I` with `I.card ≤ params.threshold`, the real joint view-and-output distribution equals
the ideal distribution under `additiveToShamirFunctionality` and `additiveToShamirSim`. -/
theorem perfectSemiHonestPrivateLe_additiveToShamir {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) :
    PerfectSemiHonestPrivateLe params.threshold (additiveToShamirProtocol params)
      noOracleWorld (additiveToShamirFunctionality params) (additiveToShamirSim params) := by
  classical
  intro I hI x
  have hIcCard : 0 < (Iᶜ : Finset (Fin m)).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have hlt := params.threshold_lt_card
    rw [Fintype.card_fin] at hlt
    omega
  have hIc : (Iᶜ : Finset (Fin m)).Nonempty := Finset.card_pos.mp hIcCard
  let j₀ : Fin m := hIc.choose
  have hj₀ : j₀ ∉ I := Finset.mem_compl.mp hIc.choose_spec
  let E : Finset (Fin m) := Finset.univ.erase j₀
  let M : Finset (Fin m) := Iᶜ.erase j₀
  let eSum :
      (Fin m → Shamir.Randomness params) ≃
        (Shamir.Randomness params × ((e : E) → Shamir.Randomness params)) :=
    { toFun := fun r => (∑ s : Fin m, r s, fun e => r e.val)
      invFun := fun ⟨rTot, rE⟩ s =>
        if hs : s = j₀ then rTot - ∑ e : E, rE e
        else rE ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩⟩
      left_inv := fun r => by
        ext s
        by_cases hs : s = j₀
        · subst hs
          have hsum := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j₀)
          rw [← Finset.sum_coe_sort E] at hsum
          simp only [↓reduceDIte]
          exact congrFun (eq_sub_of_add_eq hsum).symm _
        · simp [hs]
      right_inv := fun ⟨rTot, rE⟩ => by
        refine Prod.ext ?_ (funext fun ⟨e, he⟩ => ?_)
        · change ∑ s : Fin m,
              (if hs : s = j₀ then rTot - ∑ e : E, rE e
                else rE ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩⟩) = rTot
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          simp only [↓reduceDIte]
          have hsum :
              ∑ s ∈ E, (if hs : s = j₀ then rTot - ∑ e : E, rE e
                else rE ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩⟩) =
                ∑ e : E, rE e := by
            rw [← Finset.sum_coe_sort E]
            refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
            have hnej : e ≠ j₀ := (Finset.mem_erase.mp he).left
            simp [hnej]
          change (rTot - ∑ e : E, rE e) +
              ∑ s ∈ E, (if hs : s = j₀ then rTot - ∑ e : E, rE e
                else rE ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩⟩) = rTot
          rw [hsum, sub_add_cancel]
        · have hne : e ≠ j₀ := (Finset.mem_erase.mp he).left
          simp [hne] }
  let ePart :
      ((e : E) → Shamir.Randomness params) ≃
        (((i : I) → Shamir.Randomness params) × ((s : M) → Shamir.Randomness params)) :=
    { toFun := fun rE =>
        (fun i => rE ⟨i.val, Finset.mem_erase.mpr
            ⟨fun h => hj₀ (h ▸ i.property), Finset.mem_univ i.val⟩⟩,
         fun s => rE ⟨s.val, Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp s.property).left, Finset.mem_univ s.val⟩⟩)
      invFun := fun ⟨rI, rM⟩ e =>
        if heI : e.val ∈ I then rI ⟨e.val, heI⟩
        else rM ⟨e.val, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp e.property).left, Finset.mem_compl.mpr heI⟩⟩
      left_inv := fun rE => by
        funext ⟨e, he⟩
        by_cases heI : e ∈ I <;> simp [heI]
      right_inv := fun ⟨rI, rM⟩ => by
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨s, hs⟩ => ?_)
        · simp [hi]
        · have hsnotI : s ∉ I := Finset.mem_compl.mp (Finset.mem_erase.mp hs).right
          simp [hsnotI] }
  have hreal :
      (additiveToShamirProtocol params).realJoint noOracleWorld I x =
        (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun rTot =>
          (PMF.uniformOfFintype ((i : I) → Shamir.Randomness params)).bind fun rI =>
            (PMF.uniformOfFintype ((s : M) → Shamir.Randomness params)).map fun rM =>
              let r := eSum.symm (rTot, ePart.symm (rI, rM))
              (fun i : I => additiveToShamirViewOf params i.val (x i.val) (r i.val)
                (fun s => Shamir.share params (r s) (x s) i.val),
               fun i : Fin m => Shamir.share params rTot (∑ s : Fin m, x s) i) := by
    simp only [Protocol.realJoint, evalWith_additiveToShamirProtocol, PMF.map_comp]
    rw [← PMF.uniformOfFintype_map_equiv eSum.symm, PMF.map_comp]
    have hsum1 :
        (PMF.uniformOfFintype
          (Shamir.Randomness params × ((e : E) → Shamir.Randomness params))).map
            ((Prod.map I.restrict id ∘ fun r =>
              (fun i => additiveToShamirViewOf params i (x i) (r i)
                (fun s => Shamir.share params (r s) (x s) i),
               fun i => Shamir.share params (∑ s, r s) (∑ s, x s) i)) ∘ ⇑eSum.symm) =
          (PMF.uniformOfFintype
            (Shamir.Randomness params × ((e : E) → Shamir.Randomness params))).map
              (fun p =>
                (fun i : I => additiveToShamirViewOf params i.val (x i.val)
                    (eSum.symm (p.fst, p.snd) i.val)
                    (fun s => Shamir.share params (eSum.symm (p.fst, p.snd) s) (x s) i.val),
                 fun i : Fin m => Shamir.share params p.fst (∑ s : Fin m, x s) i)) := by
      refine congrArg (PMF.map · _) (funext fun ⟨rTot, rE⟩ => ?_)
      have htot := congrArg Prod.fst (eSum.right_inv (rTot, rE))
      refine Prod.ext rfl (funext fun i => ?_)
      exact congrArg (fun a => Shamir.share params a (∑ s : Fin m, x s) i) htot
    rw [hsum1, ← PMF.uniformOfFintype_bind_map (f := fun rTot rE =>
      (fun i : I => additiveToShamirViewOf params i.val (x i.val)
          (eSum.symm (rTot, rE) i.val)
          (fun s => Shamir.share params (eSum.symm (rTot, rE) s) (x s) i.val),
       fun i : Fin m => Shamir.share params rTot (∑ s : Fin m, x s) i))]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Shamir.Randomness params)))
      (funext fun rTot => ?_)
    rw [← PMF.uniformOfFintype_map_equiv ePart.symm, PMF.map_comp]
    dsimp only [Function.comp_def]
    rw [← PMF.uniformOfFintype_bind_map (f := fun rI rM =>
        let r := eSum.symm (rTot, ePart.symm (rI, rM))
        (fun i : I => additiveToShamirViewOf params i.val (x i.val) (r i.val)
          (fun s => Shamir.share params (r s) (x s) i.val),
         fun i : Fin m => Shamir.share params rTot (∑ s : Fin m, x s) i))]
  have hrealStep :
      (additiveToShamirProtocol params).realJoint noOracleWorld I x =
        (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun rTot =>
          (PMF.uniformOfFintype ((i : I) → Shamir.Randomness params)).bind fun rI =>
            (PMF.uniformOfFintype ((s : M) → I → F)).map fun msgsM =>
              let z := Shamir.share params rTot (∑ s : Fin m, x s)
              let inbox (i : I) (s : Fin m) : F :=
                if hsI : s ∈ I then Shamir.share params (rI ⟨s, hsI⟩) (x s) i.val
                else if hsM : s ∈ M then msgsM ⟨s, hsM⟩ i
                else z i.val - (∑ sI : I, Shamir.share params (rI sI) (x sI.val) i.val +
                  ∑ sM : M, msgsM sM i)
              (fun i : I => additiveToShamirViewOf params i.val (x i.val) (rI i) (inbox i), z) := by
    rw [hreal]
    have hpiShamir :
        (PMF.uniformOfFintype ((s : M) → Shamir.Randomness params)).map
            (fun (rM : M → Shamir.Randomness params) (s : M) (i : I) =>
              Shamir.share params (rM s) (x s.val) i.val) =
          PMF.uniformOfFintype ((s : M) → I → F) := by
      have hpi := Shamir.uniformOfFintype_map_restrict_share_pi params I hI (fun s : M => x s.val)
      have hcomm :
          (fun (rM : M → Shamir.Randomness params) (s : M) (i : I) =>
            Shamir.share params (rM s) (x s.val) i.val) =
          (Equiv.piComm fun (_ : I) (_ : M) => F) ∘
            (fun (rM : M → Shamir.Randomness params) (i : I) (s : M) =>
              Shamir.share params (rM s) (x s.val) i.val) := rfl
      rw [hcomm, ← PMF.map_comp, hpi, PMF.uniformOfFintype_map_equiv]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Shamir.Randomness params)))
      (funext fun rTot =>
        congrArg (PMF.bind (PMF.uniformOfFintype ((i : I) → Shamir.Randomness params)))
          (funext fun rI => ?_))
    rw [← hpiShamir, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun rM => ?_)
    let r := eSum.symm (rTot, ePart.symm (rI, rM))
    have hri : ∀ i : I, r i.val = rI i := fun ⟨i, hi⟩ => by
      have hnei : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
      dsimp only [r, eSum, ePart]
      simp [hnei, hi]
    have hrsI : ∀ (s : Fin m) (hs : s ∈ I), r s = rI ⟨s, hs⟩ := fun s hs => hri ⟨s, hs⟩
    have hrsM : ∀ (s : Fin m) (hs : s ∈ M), r s = rM ⟨s, hs⟩ := fun s hs => by
      have hne : s ≠ j₀ := (Finset.mem_erase.mp hs).left
      have hnotI : s ∉ I := Finset.mem_compl.mp (Finset.mem_erase.mp hs).right
      dsimp only [r, eSum, ePart]
      simp [hne, hnotI]
    refine Prod.ext (funext fun i => ?_) rfl
    refine congrArg (fun a => additiveToShamirViewOf params i.val (x i.val) a _) (hri i) |>.trans ?_
    refine congrArg (additiveToShamirViewOf params i.val (x i.val) (rI i)) (funext fun s => ?_)
    dsimp only [Function.comp_def]
    by_cases hsI : s ∈ I
    · simp only [hsI, ↓reduceDIte]
      exact congrArg (fun a => Shamir.share params a (x s) i.val) (hrsI s hsI)
    · by_cases hsM : s ∈ M
      · simp only [hsI, ↓reduceDIte, hsM]
        exact congrArg (fun a => Shamir.share params a (x s) i.val) (hrsM s hsM)
      · have hsEq : s = j₀ := by
          by_contra hne
          exact hsM (Finset.mem_erase.mpr ⟨hne, Finset.mem_compl.mpr hsI⟩)
        subst hsEq
        simp only [hsI, ↓reduceDIte, hsM]
        have htot :
            ∑ t : Fin m, Shamir.share params (r t) (x t) i.val =
              Shamir.share params rTot (∑ t : Fin m, x t) i.val := by
          rw [← Shamir.share_sum Finset.univ params r x i.val]
          congr 1
          exact congrArg Prod.fst (eSum.right_inv (rTot, ePart.symm (rI, rM)))
        have hpart :
            ∑ t : Fin m, Shamir.share params (r t) (x t) i.val =
              Shamir.share params (r j₀) (x j₀) i.val +
                (∑ sI : I, Shamir.share params (rI sI) (x sI.val) i.val +
                  ∑ sM : M, Shamir.share params (rM sM) (x sM.val) i.val) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          congr 1
          have hEM : I ∪ M = E := by
            ext t
            simp only [Finset.mem_union, M, E, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ,
              and_true]
            constructor
            · rintro (htI | ⟨htne, _⟩)
              · exact fun h => hj₀ (h ▸ htI)
              · exact htne
            · intro htne
              by_cases htI : t ∈ I
              · exact Or.inl htI
              · exact Or.inr ⟨htne, htI⟩
          have hdisj : Disjoint I M := by
            rw [Finset.disjoint_left]
            intro t htI htM
            exact (Finset.mem_compl.mp (Finset.mem_erase.mp htM).right) htI
          change ∑ t ∈ E, Shamir.share params (r t) (x t) i.val = _
          rw [← hEM, Finset.sum_union hdisj]
          congr 1
          · rw [← Finset.sum_coe_sort I]
            refine Finset.sum_congr rfl fun ⟨s, hs⟩ _ => ?_
            rw [hrsI s hs]
          · rw [← Finset.sum_coe_sort M]
            refine Finset.sum_congr rfl fun ⟨s, hs⟩ _ => ?_
            rw [hrsM s hs]
        exact eq_sub_of_add_eq (hpart.symm.trans htot)
  have hideal :
      ProbComp.eval (idealJoint (additiveToShamirFunctionality params)
          I (additiveToShamirSim params I) x) =
        (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun rTot =>
          (PMF.uniformOfFintype ((i : I) → Shamir.Randomness params)).bind fun rI =>
            (PMF.uniformOfFintype ((s : M) → I → F)).map fun msgsM =>
              let z := Shamir.share params rTot (∑ s : Fin m, x s)
              let inbox (i : I) (s : Fin m) : F :=
                if hsI : s ∈ I then Shamir.share params (rI ⟨s, hsI⟩) (x s) i.val
                else if hsM : s ∈ M then msgsM ⟨s, hsM⟩ i
                else z i.val - (∑ sI : I, Shamir.share params (rI sI) (x sI.val) i.val +
                  ∑ sM : M, msgsM sM i)
              (fun i : I => additiveToShamirViewOf params i.val (x i.val) (rI i) (inbox i), z) := by
    simp only [idealJoint, additiveToShamirFunctionality, additiveToShamirSim, hIc, ↓reduceDIte,
      pmf_norm, ProbComp.eval_uniform]
    rfl
  exact hideal.trans hrealStep.symm

end Cslib.Crypto.Protocols.MPC.DamgardNielsen
