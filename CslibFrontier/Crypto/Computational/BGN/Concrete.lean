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
2. **Pointwise Subgroup-Decision to ciphertext advantage step helper
   (`bgnEncAdvantage_le_subgroupAdvantage`):**
   Algebraic `2`-hop step helper (not the cited IND-CPA security theorem; see `#4088`, `#5285`,
   `#5293`) bounding the ciphertext-distinguishing advantage between `m₀ n` and `m₁ n` by the sum
   of subgroup-decision advantages (`r • P.h` vs. `u • P.g`) of the two explicit message-shift
   distinguishers `bgnShiftDistinguisher`. It makes no PPT / resource-preservation claim on
   `bgnShiftDistinguisher`.
3. **Non-vacuity witnesses (`advantage_bgnEvalDNFGame_ne_count`,
   `advantage_bgnEncGame_trivial_blinding`):**
   Decrypting via `P.decryptT` distinguishes formulas with different satisfied counts modulo `q₂`
   with exact advantage `1`, and setting `a = 0` (`h = 0`) breaks ciphertext privacy with exact
   advantage `1`, refuting `Game.IndistinguishableWithin` at any `(Within, ε)` with `ε n r < 1`.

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
* `Cslib.Crypto.BGN.bgnEncAdvantage_le_subgroupAdvantage`: unconditional pointwise `2`-hop
  subgroup-decision advantage bound (step helper, makes no PPT claim on `bgnShiftDistinguisher`).
* `Cslib.Crypto.BGN.advantage_bgnEvalDNFGame_ne_count`,
  `Cslib.Crypto.BGN.advantage_bgnEncGame_trivial_blinding`: exact `advantage = 1` boundary
  witnesses.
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

/-- **Pointwise BGN subgroup-decision advantage bound (`bgnEncAdvantage_le_subgroupAdvantage`):**
fixed-parameter algebraic triangle-inequality step helper (not the cited IND-CPA security theorem;
see `#4088`, `#5285`, `#5293`). Bounds `bgnEncGame P m₀` vs. `bgnEncGame P m₁` at `(A, n)` by the
sum of subgroup-decision advantages of `bgnShiftDistinguisher k G GT P m₀ D` and
`bgnShiftDistinguisher k G GT P m₁ D`. Makes no PPT claim; compose with
`Game.IndistinguishableWithin.of_reduction` for arbitrary `(SourceWithin, mapRes)`. -/
theorem bgnEncAdvantage_le_subgroupAdvantage (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) (m₀ m₁ : ∀ n, ZMod (k n))
    {Adversary : Type*} (D : Adversary → ∀ n, G n → Game) (A : Adversary) (n : ℕ) :
    Game.advantage (bgnEncGame k G GT P m₀ D A n) (bgnEncGame k G GT P m₁ D A n) ≤
      Game.advantage
        (bgnSubgroupRealGame k G GT P (bgnShiftDistinguisher k G GT P m₀ D) A n)
        (bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₀ D) A n) +
      Game.advantage
        (bgnSubgroupRealGame k G GT P (bgnShiftDistinguisher k G GT P m₁ D) A n)
        (bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₁ D) A n) := by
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
    (bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₀ D) A n) _).trans_eq ?_
  rw [← hid_eq, Game.advantage_comm (bgnSubgroupIdealGame k G GT P _ A n)]

end SubgroupTransfer

/-! ### Non-vacuity boundary refutations (`Game.advantage = 1`) -/

section NonVacuity

private theorem eval_bgnEvalDNFGame_ne_count (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) {ι : ℕ → Type*}
    (φ : ∀ n, List (Clause (ι n))) (x : ∀ n, ι n → Bool) (ρ : ∀ n, ι n → ZMod (k n))
    (target : ℕ → ℕ) {n : ℕ} (hgT : Function.Injective fun z : ZMod (k n) => z • (P n).gT) :
    bgnEvalDNFGame k G GT P φ x ρ
      (fun (_ : Unit) j c => PMF.pure (decide (((P j).decryptT c).map Fin.val = some (target j))))
      () n =
      PMF.pure (decide (satisfiedCount (φ n) (x n) % (P n).q₂ = target n)) := by
  rw [bgnEvalDNFGame, (P n).map_evalDNF, PMF.bind_map]
  dsimp only [Function.comp_def]
  have hfun : (fun r : ZMod (k n) =>
      PMF.pure (decide (((P n).decryptT ((P n).encT (satisfiedCount (φ n) (x n)) r)).map
        Fin.val = some (target n)))) = fun _ =>
      PMF.pure (decide (satisfiedCount (φ n) (x n) % (P n).q₂ = target n)) := by
    funext r
    simp only [(P n).decryptT_encT hgT, Option.some.injEq]
  rw [hfun, PMF.bind_const]

/-- **Distinct satisfied-count witness (`satisfiedCount % q₂`):** when `(P n).gT` has order `k n`
and `satisfiedCount (φ₁ n) (x₁ n) % (P n).q₂ ≠ satisfiedCount (φ₂ n) (x₂ n) % (P n).q₂`,
decryption via `P.decryptT` distinguishes `bgnEvalDNFGame` with exact advantage `1`, refuting
`Game.IndistinguishableWithin` for any `(Within, ε)` with `ε n r < 1` via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_bgnEvalDNFGame_ne_count (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) {ι₁ ι₂ : ℕ → Type*}
    (φ₁ : ∀ n, List (Clause (ι₁ n))) (x₁ : ∀ n, ι₁ n → Bool) (ρ₁ : ∀ n, ι₁ n → ZMod (k n))
    (φ₂ : ∀ n, List (Clause (ι₂ n))) (x₂ : ∀ n, ι₂ n → Bool) (ρ₂ : ∀ n, ι₂ n → ZMod (k n))
    {n : ℕ} (hgT : Function.Injective fun z : ZMod (k n) => z • (P n).gT)
    (hne : satisfiedCount (φ₁ n) (x₁ n) % (P n).q₂ ≠
      satisfiedCount (φ₂ n) (x₂ n) % (P n).q₂) :
    Game.advantage
      (bgnEvalDNFGame k G GT P φ₁ x₁ ρ₁
        (fun (_ : Unit) j c =>
          PMF.pure (decide (((P j).decryptT c).map Fin.val =
            some (satisfiedCount (φ₁ j) (x₁ j) % (P j).q₂)))) () n)
      (bgnEvalDNFGame k G GT P φ₂ x₂ ρ₂
        (fun (_ : Unit) j c =>
          PMF.pure (decide (((P j).decryptT c).map Fin.val =
            some (satisfiedCount (φ₁ j) (x₁ j) % (P j).q₂)))) () n) = 1 := by
  have hL := eval_bgnEvalDNFGame_ne_count k G GT P φ₁ x₁ ρ₁
    (fun j => satisfiedCount (φ₁ j) (x₁ j) % (P j).q₂) hgT
  have hR := eval_bgnEvalDNFGame_ne_count k G GT P φ₂ x₂ ρ₂
    (fun j => satisfiedCount (φ₁ j) (x₁ j) % (P j).q₂) hgT
  simp only [decide_true] at hL
  simp only [hne.symm, decide_false] at hR
  rw [hL, hR, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- **Trivial-blinding witness (`a = 0`):** when `(P n).a = 0` (so `h = 0`), `P.enc m r = m • P.g`
deterministically, so two plaintexts with `(m₀ n) • g ≠ (m₁ n) • g` are distinguished with exact
advantage `1`, refuting `Game.IndistinguishableWithin` for any `(Within, ε)` with `ε n r < 1` via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_bgnEncGame_trivial_blinding (k : ℕ → ℕ) (G GT : ℕ → Type*)
    [∀ n, NeZero (k n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, DecidableEq (G n)] [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) (m₀ m₁ : ∀ n, ZMod (k n))
    {n : ℕ} (ha : (P n).a = 0) (hne : m₀ n • (P n).g ≠ m₁ n • (P n).g) :
    Game.advantage
      (bgnEncGame k G GT P m₀
        (fun (_ : Unit) j c => PMF.pure (decide (c = m₀ j • (P j).g))) () n)
      (bgnEncGame k G GT P m₁
        (fun (_ : Unit) j c => PMF.pure (decide (c = m₀ j • (P j).g))) () n) = 1 := by
  have hh0 : (P n).h = 0 := by simp [Params.h, ha]
  have henc : ∀ m r : ZMod (k n), (P n).enc m r = m • (P n).g := fun m r => by
    simp [Params.enc, hh0]
  have heval (m : ∀ j, ZMod (k j)) :
      bgnEncGame k G GT P m
        (fun (_ : Unit) j c => PMF.pure (decide (c = m₀ j • (P j).g))) () n =
        PMF.pure (decide (m n • (P n).g = m₀ n • (P n).g)) := by
    rw [bgnEncGame, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hfun : (fun r : ZMod (k n) =>
        PMF.pure (decide ((P n).enc (m n) r = m₀ n • (P n).g))) = fun _ =>
        PMF.pure (decide (m n • (P n).g = m₀ n • (P n).g)) := by
      funext r
      rw [henc]
    rw [hfun, PMF.bind_const]
  have hL := heval m₀
  have hR := heval m₁
  simp only [decide_true] at hL
  simp only [hne.symm, decide_false] at hR
  rw [hL, hR, Game.advantage_pure_false]
  simp [Game.succProbability]

end NonVacuity

end Cslib.Crypto.BGN
