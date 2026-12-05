/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BGN
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.Uniform

/-!
# Concrete Security for Boneh–Goh–Nissim 2-DNF Evaluation and Re-Randomization

This module builds resource-indexed concrete games (`Game.IndistinguishableWithin`) on top of
`CslibFrontier/Crypto/Computational/BGN.lean`:

1. **Exact `0`-advantage circuit and re-randomization privacy (`bgnEvalDNF_indistinguishableWithin`,
   `bgnMul_indistinguishableWithin`, `bgnReRand_indistinguishableWithin`):**
   Evaluating any two 2-DNF formulas `φ₁ n, φ₂ n` on assignments `x₁ n, x₂ n` with the same
   satisfied clause count (modulo `k n`), or homomorphically multiplying/re-randomizing ciphertexts
   with fresh randomness, yields identical output distributions (`advantage = 0`), even against
   unbounded distinguishers that know the secret key `q₁`.
2. **Conditional Subgroup-Decision to ciphertext indistinguishability step helper
   (`bgnEnc_indistinguishableWithin_of_reduction_le`):**
   Algebraic `2`-hop step helper bounding the ciphertext-distinguishing advantage between `m₀ n`
   and `m₁ n` by the sum of subgroup-decision advantages (`r • P.h` vs. `u • P.g`) of the two
   explicit message-shift distinguishers `bgnShiftDistinguisher`. It makes no PPT /
   resource-preservation claim on `bgnShiftDistinguisher`, and per `#11120` / `#5285`
   transition-only `Within` predicates cannot satisfy non-trivial computational subgroup-decision
   premises until shared description-size budgets exist (`#5285`).
3. **Non-vacuity refutations (`not_bgnEvalDNF_indistinguishableWithin_ne_count`,
   `not_bgnEnc_indistinguishableWithin_trivial_blinding`):**
   Decrypting via `P.decryptT` distinguishes formulas with different satisfied counts below `q₂`
   with advantage `1`, and setting `a = 0` (`h = 0`) breaks ciphertext privacy with advantage `1`.

## Main definitions

* `Cslib.Crypto.BGN.bgnEvalDNFGame`: re-randomized 2-DNF evaluation experiment.
* `Cslib.Crypto.BGN.bgnEncGame`, `Cslib.Crypto.BGN.bgnSubgroupRealGame`,
  `Cslib.Crypto.BGN.bgnSubgroupIdealGame`, `Cslib.Crypto.BGN.bgnShiftDistinguisher`: BGN
  ciphertext and subgroup-decision games with explicit message-shift distinguisher.

## Main results

* `Cslib.Crypto.BGN.bgnEvalDNF_indistinguishableWithin`,
  `Cslib.Crypto.BGN.bgnReRand_indistinguishableWithin`,
  `Cslib.Crypto.BGN.bgnMul_indistinguishableWithin`: game-level exact `0`-error packagings of the
  `PMF` 2-DNF evaluation, re-randomization, and product privacy identities.
* `Cslib.Crypto.BGN.bgnEnc_indistinguishableWithin_of_reduction_le`: conditional `2`-hop
  subgroup-decision transfer helper (makes no PPT claim on `bgnShiftDistinguisher`).
* `Cslib.Crypto.BGN.not_bgnEvalDNF_indistinguishableWithin_ne_count`,
  `Cslib.Crypto.BGN.not_bgnEnc_indistinguishableWithin_trivial_blinding`: boundary refutations.
-/

public section

namespace Cslib.Crypto.BGN

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Exact `0`-advantage circuit and re-randomization privacy -/

section ExactPrivacy

/-- Re-randomized BGN 2-DNF evaluation experiment. -/
@[expose] noncomputable def bgnEvalDNFGame (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) {ι : ℕ → Type*}
    (φ : ∀ n, List (Clause (ι n))) (x : ∀ n, ι n → Bool) (ρ : ∀ n, ι n → ZMod (k n))
    {Adversary : Type*} (D : Adversary → ∀ n, GT n → Game) (A : Adversary) (n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod (k n))).map
    ((P n).evalDNF (φ n) fun i => (P n).enc ((x n i).toNat : ZMod (k n)) (ρ n i))).bind (D A n)

/-- **Exact `0`-advantage 2-DNF evaluation circuit privacy:** if two formulas and assignments agree
on their satisfied clause count modulo `k n` (in particular whenever `satisfiedCount` is equal),
their re-randomized `evalDNF` outputs have distinguishing advantage `0` against arbitrary
adversaries. -/
theorem bgnEvalDNF_indistinguishableWithin (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) {ι₁ ι₂ : ℕ → Type*}
    (φ₁ : ∀ n, List (Clause (ι₁ n))) (x₁ : ∀ n, ι₁ n → Bool) (ρ₁ : ∀ n, ι₁ n → ZMod (k n))
    (φ₂ : ∀ n, List (Clause (ι₂ n))) (x₂ : ∀ n, ι₂ n → Bool) (ρ₂ : ∀ n, ι₂ n → ZMod (k n))
    (hcnt : ∀ n, (satisfiedCount (φ₁ n) (x₁ n) : ZMod (k n)) =
      (satisfiedCount (φ₂ n) (x₂ n) : ZMod (k n)))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, GT n → Game) :
    Game.IndistinguishableWithin
      (bgnEvalDNFGame k G GT P φ₁ x₁ ρ₁ D) (bgnEvalDNFGame k G GT P φ₂ x₂ ρ₂ D) Within
      (fun _ _ => 0) := by
  intro n _ A _
  rw [bgnEvalDNFGame, bgnEvalDNFGame, (P n).map_evalDNF, (P n).map_evalDNF, hcnt n,
    Game.advantage_self]

/-- BGN encryption experiment sampling uniform `r : ZMod (k n)`. -/
@[expose] noncomputable def bgnEncGame (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) (m : ∀ n, ZMod (k n)) {Adversary : Type*}
    (D : Adversary → ∀ n, G n → Game) (A : Adversary) (n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod (k n))).map ((P n).enc (m n))).bind (D A n)

/-- **Exact `0`-advantage ciphertext re-randomization privacy:** adding a uniform multiple of `P.h`
to `P.enc (m n) (r₀ n)` gives the exact distribution of a fresh encryption of `m n`. -/
theorem bgnReRand_indistinguishableWithin (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) (m r₀ : ∀ n, ZMod (k n))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, G n → Game) :
    Game.IndistinguishableWithin
      (fun A n => ((PMF.uniformOfFintype (ZMod (k n))).map
        (fun r => (P n).enc (m n) (r₀ n) + r • (P n).h)).bind (D A n))
      (bgnEncGame k G GT P m D) Within (fun _ _ => 0) := by
  intro n _ A _
  dsimp only
  rw [bgnEncGame, (P n).map_enc_add_smul_h, Game.advantage_self]

/-- **Exact `0`-advantage product re-randomization privacy:** `P.mul (P.enc m₁ r₁) (P.enc m₂ r₂)`
with fresh `r` is identically distributed to a fresh target encryption `P.encT (m₁ * m₂)`. -/
theorem bgnMul_indistinguishableWithin (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) (m₁ r₁ m₂ r₂ : ∀ n, ZMod (k n))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, GT n → Game) :
    Game.IndistinguishableWithin
      (fun A n => ((PMF.uniformOfFintype (ZMod (k n))).map
        ((P n).mul ((P n).enc (m₁ n) (r₁ n)) ((P n).enc (m₂ n) (r₂ n)))).bind (D A n))
      (fun A n => ((PMF.uniformOfFintype (ZMod (k n))).map
        ((P n).encT (m₁ n * m₂ n))).bind (D A n)) Within (fun _ _ => 0) := by
  intro n _ A _
  dsimp only
  rw [(P n).map_mul_enc_enc, Game.advantage_self]

end ExactPrivacy

/-! ### Conditional subgroup-decision semantic-security transfer helper -/

section SubgroupTransfer

/-- Real subgroup-decision experiment: passes `r • P.h` for uniform `r : ZMod (k n)`. -/
@[expose] noncomputable def bgnSubgroupRealGame (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) {Adversary : Type*}
    (D : Adversary → ∀ n, G n → Game) (A : Adversary) (n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod (k n))).map (fun r => r • (P n).h)).bind (D A n)

/-- Ideal subgroup-decision experiment: passes `u • P.g` for uniform `u : ZMod (k n)`. -/
@[expose] noncomputable def bgnSubgroupIdealGame (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) {Adversary : Type*}
    (D : Adversary → ∀ n, G n → Game) (A : Adversary) (n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod (k n))).map (fun u => u • (P n).g)).bind (D A n)

/-- Explicit message-shift distinguisher `z ↦ D A n (m n • P.g + z)`. -/
@[expose] def bgnShiftDistinguisher (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) (m : ∀ n, ZMod (k n)) {Adversary : Type*}
    (D : Adversary → ∀ n, G n → Game) (A : Adversary) (n : ℕ) (z : G n) : Game :=
  D A n (m n • (P n).g + z)

/-- **Conditional BGN semantic-security step helper (`…_of_reduction_le`):** if the two explicit
message-shift distinguishers `bgnShiftDistinguisher P m₀ D` and `bgnShiftDistinguisher P m₁ D`
have concrete subgroup-decision advantages at most `ε₀` and `ε₁` under `Within`, then `bgnEncGame`
has concrete distinguishing advantage at most `ε₀ + ε₁` under `Within`. Makes no PPT claim. -/
theorem bgnEnc_indistinguishableWithin_of_reduction_le (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) (m₀ m₁ : ∀ n, ZMod (k n))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, G n → Game) {ε₀ ε₁ : ℕ → Resource → ℝ≥0}
    (h₀ : Game.IndistinguishableWithin
      (bgnSubgroupRealGame k G GT P (bgnShiftDistinguisher k G GT P m₀ D))
      (bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₀ D)) Within ε₀)
    (h₁ : Game.IndistinguishableWithin
      (bgnSubgroupRealGame k G GT P (bgnShiftDistinguisher k G GT P m₁ D))
      (bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₁ D)) Within ε₁) :
    Game.IndistinguishableWithin
      (bgnEncGame k G GT P m₀ D) (bgnEncGame k G GT P m₁ D) Within
      (fun n r => ε₀ n r + ε₁ n r) := by
  intro n r A hw
  have henc_eq : ∀ m : ∀ n, ZMod (k n), bgnEncGame k G GT P m D A n =
      bgnSubgroupRealGame k G GT P (bgnShiftDistinguisher k G GT P m D) A n := fun m => by
    rw [bgnEncGame, bgnSubgroupRealGame, PMF.bind_map, PMF.bind_map]
    dsimp only [Function.comp_def, bgnShiftDistinguisher]
    rfl
  have hid_eq :
      bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₀ D) A n =
        bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₁ D) A n := by
    have hshift : ∀ m : ZMod (k n),
        ((PMF.uniformOfFintype (ZMod (k n))).map fun u => m • (P n).g + u • (P n).g) =
          (PMF.uniformOfFintype (ZMod (k n))).map fun u => u • (P n).g := fun m => by
      conv_rhs => rw [← PMF.uniformOfFintype_map_add_left m, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun u => ?_)
      simp only [Function.comp_def, add_smul]
    rw [bgnSubgroupIdealGame, bgnSubgroupIdealGame, PMF.bind_map, PMF.bind_map]
    have hbind : ∀ m : ZMod (k n),
        ((PMF.uniformOfFintype (ZMod (k n))).bind fun u =>
          D A n (m • (P n).g + u • (P n).g)) =
          ((PMF.uniformOfFintype (ZMod (k n))).map fun u => u • (P n).g).bind (D A n) :=
      fun m => by rw [← hshift m, PMF.bind_map]; rfl
    dsimp only [Function.comp_def, bgnShiftDistinguisher]
    rw [hbind (m₀ n), hbind (m₁ n)]
  rw [henc_eq m₀, henc_eq m₁]
  refine (Game.advantage_triangle _
    (bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₀ D) A n) _).trans ?_
  have h1' := h₁ n r A hw
  rw [← hid_eq, Game.advantage_comm] at h1'
  exact add_le_add (h₀ n r A hw) h1'

end SubgroupTransfer

/-! ### Non-vacuity boundary refutations -/

section NonVacuity

/-- **Distinct satisfied-count refutation:** when `(P 0).gT` has order `k 0`, both formulas have
fewer than `q₂` clauses, and `satisfiedCount (φ₁ 0) (x₁ 0) ≠ satisfiedCount (φ₂ 0) (x₂ 0)`,
decryption via `P.decryptT` distinguishes `bgnEvalDNFGame` with advantage `1 > 2⁻¹`. -/
theorem not_bgnEvalDNF_indistinguishableWithin_ne_count (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) {ι₁ ι₂ : ℕ → Type*}
    (φ₁ : ∀ n, List (Clause (ι₁ n))) (x₁ : ∀ n, ι₁ n → Bool) (ρ₁ : ∀ n, ι₁ n → ZMod (k n))
    (φ₂ : ∀ n, List (Clause (ι₂ n))) (x₂ : ∀ n, ι₂ n → Bool) (ρ₂ : ∀ n, ι₂ n → ZMod (k n))
    (hgT : Function.Injective fun z : ZMod (k 0) => z • (P 0).gT)
    (hφ₁ : (φ₁ 0).length < (P 0).q₂) (hφ₂ : (φ₂ 0).length < (P 0).q₂)
    (hne : satisfiedCount (φ₁ 0) (x₁ 0) ≠ satisfiedCount (φ₂ 0) (x₂ 0)) :
    ¬ Game.IndistinguishableWithin
        (bgnEvalDNFGame k G GT P φ₁ x₁ ρ₁
          (fun (_ : Unit) n c =>
            PMF.pure (decide (((P n).decryptT c).map Fin.val =
              some (satisfiedCount (φ₁ n) (x₁ n))))))
        (bgnEvalDNFGame k G GT P φ₂ x₂ ρ₂
          (fun (_ : Unit) n c =>
            PMF.pure (decide (((P n).decryptT c).map Fin.val =
              some (satisfiedCount (φ₁ n) (x₁ n))))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  intro h
  have hw := h 0 () () trivial
  have hlt₁ : satisfiedCount (φ₁ 0) (x₁ 0) < (P 0).q₂ :=
    lt_of_le_of_lt List.countP_le_length hφ₁
  have hlt₂ : satisfiedCount (φ₂ 0) (x₂ 0) < (P 0).q₂ :=
    lt_of_le_of_lt List.countP_le_length hφ₂
  have hL : bgnEvalDNFGame k G GT P φ₁ x₁ ρ₁
      (fun _ n c =>
        PMF.pure (decide (((P n).decryptT c).map Fin.val = some (satisfiedCount (φ₁ n) (x₁ n)))))
      () 0 = PMF.pure true := by
    rw [bgnEvalDNFGame, (P 0).map_evalDNF, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hfun : (fun r : ZMod (k 0) =>
        PMF.pure (decide (((P 0).decryptT ((P 0).encT (satisfiedCount (φ₁ 0) (x₁ 0)) r)).map
          Fin.val = some (satisfiedCount (φ₁ 0) (x₁ 0))))) = fun _ => PMF.pure true := by
      funext r
      simp [(P 0).decryptT_encT hgT, Nat.mod_eq_of_lt hlt₁]
    rw [hfun, PMF.bind_const]
  have hR : bgnEvalDNFGame k G GT P φ₂ x₂ ρ₂
      (fun _ n c =>
        PMF.pure (decide (((P n).decryptT c).map Fin.val = some (satisfiedCount (φ₁ n) (x₁ n)))))
      () 0 = PMF.pure false := by
    rw [bgnEvalDNFGame, (P 0).map_evalDNF, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hfun : (fun r : ZMod (k 0) =>
        PMF.pure (decide (((P 0).decryptT ((P 0).encT (satisfiedCount (φ₂ 0) (x₂ 0)) r)).map
          Fin.val = some (satisfiedCount (φ₁ 0) (x₁ 0))))) = fun _ => PMF.pure false := by
      funext r
      simp [(P 0).decryptT_encT hgT, Nat.mod_eq_of_lt hlt₂, hne.symm]
    rw [hfun, PMF.bind_const]
  rw [hL, hR, Game.advantage_pure_false, Game.succProbability] at hw
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hw
  rw [← NNReal.coe_le_coe] at hw
  norm_num at hw

/-- **Trivial-blinding refutation (`a = 0`):** when `P.a = 0` (so `h = 0`), `P.enc m r = m • P.g`
deterministically, so two plaintexts with `(m₀ 0) • g ≠ (m₁ 0) • g` are distinguished with
advantage `1 > 2⁻¹`. -/
theorem not_bgnEnc_indistinguishableWithin_trivial_blinding (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, DecidableEq (G n)] [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) (m₀ m₁ : ∀ n, ZMod (k n))
    (ha : (P 0).a = 0) (hne : m₀ 0 • (P 0).g ≠ m₁ 0 • (P 0).g) :
    ¬ Game.IndistinguishableWithin
        (bgnEncGame k G GT P m₀
          (fun (_ : Unit) n c => PMF.pure (decide (c = m₀ n • (P n).g))))
        (bgnEncGame k G GT P m₁
          (fun (_ : Unit) n c => PMF.pure (decide (c = m₀ n • (P n).g))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  intro h
  have hw := h 0 () () trivial
  have hh0 : (P 0).h = 0 := by simp [Params.h, ha]
  have henc : ∀ m : ZMod (k 0), ∀ r : ZMod (k 0), (P 0).enc m r = m • (P 0).g := fun m r => by
    simp [Params.enc, hh0]
  have hL : bgnEncGame k G GT P m₀
      (fun _ n c => PMF.pure (decide (c = m₀ n • (P n).g))) () 0 = PMF.pure true := by
    rw [bgnEncGame, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hfun : (fun r : ZMod (k 0) => PMF.pure (decide ((P 0).enc (m₀ 0) r = m₀ 0 • (P 0).g))) =
        fun _ => PMF.pure true := by
      funext r; simp [henc]
    rw [hfun, PMF.bind_const]
  have hR : bgnEncGame k G GT P m₁
      (fun _ n c => PMF.pure (decide (c = m₀ n • (P n).g))) () 0 = PMF.pure false := by
    rw [bgnEncGame, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hfun : (fun r : ZMod (k 0) => PMF.pure (decide ((P 0).enc (m₁ 0) r = m₀ 0 • (P 0).g))) =
        fun _ => PMF.pure false := by
      funext r; simp [henc, hne.symm]
    rw [hfun, PMF.bind_const]
  rw [hL, hR, Game.advantage_pure_false, Game.succProbability] at hw
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hw
  rw [← NNReal.coe_le_coe] at hw
  norm_num at hw

end NonVacuity

end Cslib.Crypto.BGN
