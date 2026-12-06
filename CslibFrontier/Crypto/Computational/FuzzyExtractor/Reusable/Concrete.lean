/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Reusable.Encrypt
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Probability.HashFamily.Matrix
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.PPT

/-!
# Concrete uniform-source bounds and leakage attacks for reusable fuzzy extractors

This module records concrete uniform-source and attack-advantage results complementing the
computational weak- and strong-reusability transfers in
`CslibFrontier/Crypto/Computational/FuzzyExtractor/Concrete.lean`:

* **Common-matrix uniform-source boundary**:
  * `weakReuse_indistinguishableWithin_commonMatrix_uniform`: exact `0`-error concrete weak
    reusability of `commonMatrixFuzzyExtractor` on the uniform source over any resource class
    `Within`, for arbitrary `[∀ κ, NeZero (q κ)]`.
* **Common-matrix `1`-query strong-reuse leakage attack** (valid for **all** sources and decoders):
  * `commonMatrixWordQuery`, `isQueryBounded_commonMatrixWordQuery`,
    `commonMatrixWordStrongAttack`, `strongReuseRealGame_commonMatrixWordStrongAttack_eq_pure_true`,
    `strongReuseIdealGame_commonMatrixWordStrongAttack_le`, and
    `strongReuseAdvantage_commonMatrixWordStrongAttack_ge`.
  * `commonMatrixWordZeroLeftoverAttack`, `isPPT_commonMatrixWordZeroLeftoverAttack`, and
    `not_stronglyReusable_commonMatrix_zero_leftover`: uniform strict PPT `1`-query break at `l = 0`
    refuting `StronglyReusable` even on the uniform source whenever eventually `1 ≤ w κ`,
    `1 ≤ k κ`, and `2 ≤ m κ`.
* **Section 5 deterministic/zero-noise boundary**:
  * `lweEncryptZeroNoiseAttack`, `strongReuseRealGame_lweEncryptZeroNoiseAttack_eq_pure_true`,
    `strongReuseIdealGame_lweEncryptZeroNoiseAttack_le`, and
    `strongReuseAdvantage_lweEncryptZeroNoiseAttack_ge`: `0`-query strong-reuse attack and
    advantage lower bound against constant/zero-noise `lweEncryptFuzzyExtractor`, nontrivial
    whenever `1 ≤ w κ` and `1 + (2 ^ w κ) ^ n κ < 2 ^ l κ`.

## Main definitions

* `Cslib.Crypto.FuzzyExtractor.commonMatrixWordQuery`
* `Cslib.Crypto.FuzzyExtractor.commonMatrixWordStrongAttack`
* `Cslib.Crypto.FuzzyExtractor.commonMatrixWordZeroLeftoverAttack`
* `Cslib.Crypto.FuzzyExtractor.lweEncryptZeroNoiseAttack`

## Main results

* `Cslib.Crypto.FuzzyExtractor.weakReuse_indistinguishableWithin_commonMatrix_uniform`
* `Cslib.Crypto.FuzzyExtractor.isQueryBounded_commonMatrixWordQuery`
* `Cslib.Crypto.FuzzyExtractor.strongReuseRealGame_commonMatrixWordStrongAttack_eq_pure_true`
* `Cslib.Crypto.FuzzyExtractor.strongReuseIdealGame_commonMatrixWordStrongAttack_le`
* `Cslib.Crypto.FuzzyExtractor.strongReuseAdvantage_commonMatrixWordStrongAttack_ge`
* `Cslib.Crypto.FuzzyExtractor.isPPT_commonMatrixWordZeroLeftoverAttack`
* `Cslib.Crypto.FuzzyExtractor.not_stronglyReusable_commonMatrix_zero_leftover`
* `Cslib.Crypto.FuzzyExtractor.strongReuseRealGame_lweEncryptZeroNoiseAttack_eq_pure_true`
* `Cslib.Crypto.FuzzyExtractor.strongReuseIdealGame_lweEncryptZeroNoiseAttack_le`
* `Cslib.Crypto.FuzzyExtractor.strongReuseAdvantage_lweEncryptZeroNoiseAttack_ge`
-/

public section

namespace Cslib.Crypto.FuzzyExtractor

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Common-matrix uniform-source weak-reusability boundary -/

section WeakReuseBoundary

/-- Unconditional `0`-error concrete weak reusability of `commonMatrixFuzzyExtractor` on the
uniform source `PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))` over any resource class
`Within` and modulus family `[∀ κ, NeZero (q κ)]`. -/
theorem weakReuse_indistinguishableWithin_commonMatrix_uniform
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {σ : ℕ → Type} {Resource : Type*}
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (t : ℕ → ℕ)
    (Within : ℕ → Resource →
      (∀ κ, WeakReuseAdversary (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)))
        (m κ) (q κ) (Fin (k κ) → ZMod (q κ)) (Fin (m κ) → ZMod (q κ)) (σ κ)) → Prop) :
    Game.IndistinguishableWithin
      (fun adv κ => weakReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ))
        (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (t κ) (adv κ))
      (fun adv κ => weakReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ))
        (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (t κ) (adv κ))
      Within (fun _ _ => 0) := fun κ _ adv _ =>
  le_of_eq (weakReuseAdvantage_commonMatrixFuzzyExtractor_uniform_eq_zero (decode κ) (t κ) (adv κ))

end WeakReuseBoundary

/-! ### Shared `ENNReal`-to-`NNReal` probability bound helper -/

private theorem succProbability_le_toNNReal_add {G : Game} {a b : ℝ≥0∞}
    (hcoe : G true ≤ a + b) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    Game.succProbability G ≤ a.toNNReal + b.toNNReal :=
  (ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) hcoe).trans_eq
    (ENNReal.toNNReal_add ha hb)

/-! ### Common-matrix `1`-query strong-reuse attack for any source and decoder -/

section CommonMatrixWordStrongAttack

/-- Shared `1`-query word-level oracle program for `commonMatrixFuzzyExtractor`: submits the
zero-shift codeword `List.replicate (m κ * w κ) false` and pairs `(view, leak)`. -/
@[expose] def commonMatrixWordQuery (m k w : ℕ → ℕ) :
    ℕ → List Bool → WordOracleComp Unit (List Bool) :=
  fun κ view => do
    let leak ← List.take (2 * (m κ * w κ) + 1 + k κ * w κ) <$>
      ProbOracleComp.query ((), List.replicate (m κ * w κ) false)
    pure (Encoding.encProd encBits encBits (view, leak))

/-- `commonMatrixWordQuery` makes at most `1` external oracle query on every execution. -/
theorem isQueryBounded_commonMatrixWordQuery (m k w : ℕ → ℕ) (κ : ℕ) (view : List Bool) :
    (commonMatrixWordQuery m k w κ view).IsQueryBounded 1 := by
  unfold commonMatrixWordQuery
  rw [show (List.take (2 * (m κ * w κ) + 1 + k κ * w κ) <$>
      ProbOracleComp.query ((), List.replicate (m κ * w κ) false) :
      WordOracleComp Unit (List Bool)) =
    ProbOracleComp.query ((), List.replicate (m κ * w κ) false) >>= fun leak =>
      pure (List.take (2 * (m κ * w κ) + 1 + k κ * w κ) leak) from rfl]
  rw [bind_assoc]
  exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _)
    (fun _ => OracleComp.IsCostBounded.pure _ 0)

/-- Word-level `1`-query strong-reuse adversary against `commonMatrixFuzzyExtractor` (valid for
every source `W` and every decoder): cancels the enrolled witness `w` between the challenge cipher
`c*` and the `0`-shift oracle cipher `c₁` and checks linear consistency in `A`. -/
@[expose] noncomputable def commonMatrixWordStrongAttack (m k l w : ℕ → ℕ) :
    WordReuseAdversary where
  query := commonMatrixWordQuery m k w
  guess κ state keyWord :=
    let view := Encoding.undelimit state
    let leak := Encoding.dropDelimited state
    let c₁ := Cslib.Matrix.ofBinary 1 (m κ) (w κ) (Encoding.undelimit leak) 0
    let r₁ := Cslib.Matrix.ofBinary 1 (k κ) (w κ) (Encoding.dropDelimited leak) 0
    let aug := Cslib.Matrix.ofBinary (m κ) (k κ + l κ + 1) (w κ) view
    let cStar : Fin (m κ) → ZMod (2 ^ w κ) := fun i => aug i 0
    let A : _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) :=
      fun i j => aug i j.succ
    let r := Cslib.Matrix.ofBinary 1 (k κ) (w κ) keyWord 0
    pure (decide (∃ Δx : Fin (l κ) → ZMod (2 ^ w κ),
      cStar - c₁ = A.mulVec (Fin.append (r - r₁) Δx)))

private theorem keyWord_zero_eq_replicate (m w : ℕ) :
    LWEFamily.keyWord (0 : Fin m → ZMod (2 ^ w)) = List.replicate (m * w) false := by
  simp [LWEFamily.keyWord, Cslib.Matrix.toBinary]

private theorem length_keyWord (m w : ℕ) (v : Fin m → ZMod (2 ^ w)) :
    (LWEFamily.keyWord v).length = m * w := by
  simp [LWEFamily.keyWord, Cslib.Matrix.toBinary]

private theorem length_encVector (m w : ℕ) (v : Fin m → ZMod (2 ^ w)) :
    (LWEFamily.encVector m w v).length = m * w :=
  length_keyWord m w v

private theorem run_commonMatrixWordQuery_strongReuse
    {m k l w : ℕ → ℕ}
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ))))
    (t : ℕ → ℕ) (κ : ℕ)
    (A : _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)))
    (cStar : Fin (m κ) → ZMod (2 ^ w κ))
    (w₀ : Fin (m κ) → ZMod (2 ^ w κ)) :
    ((shiftCodec (m κ) (w κ)
        (Encoding.encProd (LWEFamily.encVector (m κ) (w κ))
          (LWEFamily.encVector (k κ) (w κ)))).adapt
        (commonMatrixWordQuery m k w κ
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ) (A, cStar)))).run
        (strongReuseOracle (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ))
          (t κ) A w₀) =
      (ProbComp.uniform (Fin (k κ + l κ) → ZMod (2 ^ w κ)) >>= fun s' =>
        pure (Encoding.encProd encBits encBits
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ) (A, cStar),
            Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ))
              (A.mulVec s' + w₀, fun i => s' (Fin.castAdd (l κ) i))))) := by
  let encLeak := Encoding.encProd (LWEFamily.encVector (m κ) (w κ))
    (LWEFamily.encVector (k κ) (w κ))
  have hdec : (shiftCodec (m κ) (w κ) encLeak).decodeQuery
      ((), List.replicate (m κ * w κ) false) = some 0 := by
    rw [← keyWord_zero_eq_replicate, (shiftCodec (m κ) (w κ) encLeak).decodeQuery_eq_some_iff]
    rfl
  rw [OracleCodec.run_adapt]
  simp only [commonMatrixWordQuery, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, OracleCodec.wordOracle]
  rw [hdec]
  simp only [strongReuseOracle, clampShift_zero, add_zero, commonMatrixFuzzyExtractor,
    map_bind, bind_assoc, pure_bind]
  refine congrArg (ProbComp.uniform (Fin (k κ + l κ) → ZMod (2 ^ w κ)) >>= ·) (funext fun s' => ?_)
  have hlen : (encLeak (A.mulVec s' + w₀, fun i => s' (Fin.castAdd (l κ) i))).length =
      2 * (m κ * w κ) + 1 + k κ * w κ := by
    simp only [encLeak, Encoding.encProd_apply, List.length_append, length_delimit,
      length_encVector]
  dsimp only [shiftCodec]
  simp only [map_pure, pure_bind]
  rw [List.take_of_length_le (le_of_eq hlen)]

private theorem ofBinary_augmented_cipher {m n w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (c : Fin m → ZMod (2 ^ w)) :
    (fun i => Cslib.Matrix.ofBinary m (n + 1) w
      (LWEFamily.encView m n w (A, c)) i 0) = c := by
  change (fun i => Cslib.Matrix.ofBinary m (n + 1) w
    (Cslib.Matrix.toBinary (LWE.augmentedMatrix A c)) i 0) = c
  rw [Cslib.Matrix.ofBinary_toBinary]
  rfl

private theorem ofBinary_augmented_matrix {m n w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (c : Fin m → ZMod (2 ^ w)) :
    (fun i (j : Fin n) => Cslib.Matrix.ofBinary m (n + 1) w
      (LWEFamily.encView m n w (A, c)) i j.succ) = A := by
  change (fun i (j : Fin n) => Cslib.Matrix.ofBinary m (n + 1) w
    (Cslib.Matrix.toBinary (LWE.augmentedMatrix A c)) i j.succ) = A
  rw [Cslib.Matrix.ofBinary_toBinary]
  rfl

private theorem ofBinary_keyWord {k w : ℕ} (v : Fin k → ZMod (2 ^ w)) :
    Cslib.Matrix.ofBinary 1 k w (LWEFamily.encVector k w v) 0 = v := by
  change Cslib.Matrix.ofBinary 1 k w (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v))
    0 = v
  rw [Cslib.Matrix.ofBinary_toBinary]
  rfl

private theorem commonMatrixWordStrongAttack_guess_eval
    {m k l w : ℕ → ℕ} {κ : ℕ}
    (A : _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)))
    (cStar c₁ : Fin (m κ) → ZMod (2 ^ w κ))
    (r r₁ : Fin (k κ) → ZMod (2 ^ w κ)) :
    (commonMatrixWordStrongAttack m k l w).guess κ
        (Encoding.encProd encBits encBits
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ) (A, cStar),
            Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ))
              (c₁, r₁)))
        (LWEFamily.encVector (k κ) (w κ) r) =
      pure (decide (∃ Δx : Fin (l κ) → ZMod (2 ^ w κ),
        cStar - c₁ = A.mulVec (Fin.append (r - r₁) Δx))) := by
  simp only [commonMatrixWordStrongAttack, Encoding.encProd_apply, encBits_apply,
    Encoding.undelimit_delimit_append, Encoding.dropDelimited_delimit_append,
    ofBinary_augmented_cipher, ofBinary_augmented_matrix, ofBinary_keyWord]

private theorem strongReuseRealGame_commonMatrixWordQuery_eq_pure_true
    {m k l w : ℕ → ℕ} (t : ℕ → ℕ)
    (G : ℕ → List Bool → List Bool → ProbComp Bool)
    (hG : ∀ (κ : ℕ) (A : _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)))
      (cStar c₁ : Fin (m κ) → ZMod (2 ^ w κ)) (r r₁ : Fin (k κ) → ZMod (2 ^ w κ)),
      G κ (Encoding.encProd encBits encBits
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ) (A, cStar),
            Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ))
              (c₁, r₁)))
        (LWEFamily.encVector (k κ) (w κ) r) =
      pure (decide (∃ Δx : Fin (l κ) → ZMod (2 ^ w κ),
        cStar - c₁ = A.mulVec (Fin.append (r - r₁) Δx))))
    (κ : ℕ) (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ)))) :
    strongReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
        (({ query := commonMatrixWordQuery m k w, guess := G } :
          WordReuseAdversary).toReuseAdversary (m κ) (w κ)
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
          (LWEFamily.encVector (k κ) (w κ)) κ) =
      PMF.pure true := by
  simp only [strongReuseRealGame, Game.withSetup, strongReuseRealExperiment,
    WordReuseAdversary.toReuseAdversary, commonMatrixFuzzyExtractor, bind_assoc, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun A _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun w₀ _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s _ => ?_).trans
    (PMF.bind_const _ _)
  rw [run_commonMatrixWordQuery_strongReuse (decode := decode) (t := t)]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, _root_.PMF.bind_bind,
    _root_.PMF.pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s' _ => ?_).trans
    (PMF.bind_const _ _)
  rw [hG κ A (A.mulVec s + w₀) (A.mulVec s' + w₀), ProbComp.eval_pure]
  have hwit : (A.mulVec s + w₀) - (A.mulVec s' + w₀) =
      A.mulVec (Fin.append (fun i => s (Fin.castAdd (l κ) i) - s' (Fin.castAdd (l κ) i))
        (fun j => s (Fin.natAdd (k κ) j) - s' (Fin.natAdd (k κ) j))) := by
    have hdiff : Fin.append (fun i => s (Fin.castAdd (l κ) i) - s' (Fin.castAdd (l κ) i))
        (fun j => s (Fin.natAdd (k κ) j) - s' (Fin.natAdd (k κ) j)) = s - s' := by
      ext idx
      exact Fin.addCases (fun i => by simp) (fun j => by simp) idx
    rw [hdiff, _root_.Matrix.mulVec_sub]
    abel
  exact congrArg PMF.pure (decide_eq_true ⟨_, hwit⟩)

/-- On **every** source `W`, **every** shift bound `t`, and **every** decoder `decode`,
`commonMatrixWordStrongAttack` wins the strong-reusability real game with exact probability `1`. -/
theorem strongReuseRealGame_commonMatrixWordStrongAttack_eq_pure_true
    {m k l w : ℕ → ℕ} (t : ℕ → ℕ) (κ : ℕ)
    (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ)))) :
    strongReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
        ((commonMatrixWordStrongAttack m k l w).toReuseAdversary (m κ) (w κ)
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
          (LWEFamily.encVector (k κ) (w κ)) κ) =
      PMF.pure true :=
  strongReuseRealGame_commonMatrixWordQuery_eq_pure_true t _
    (fun _ A cStar c₁ r r₁ => commonMatrixWordStrongAttack_guess_eval A cStar c₁ r r₁)
    κ W decode

private theorem ideal_commonMatrixStrong_fixed_s
    {m k l w : ℕ} (s s' : Fin (k + l) → ZMod (2 ^ w))
    (u : Fin k → ZMod (2 ^ w)) (hne : u ≠ fun i => s (Fin.castAdd l i)) :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l)) (ZMod (2 ^ w)))).bind fun A =>
      PMF.pure (decide (∃ Δx : Fin l → ZMod (2 ^ w),
        A.mulVec (s - s') = A.mulVec (Fin.append (u - fun i => s' (Fin.castAdd l i)) Δx)))) true ≤
      ((2 ^ w : ℝ≥0∞) ^ l) * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  let s₁ : Fin k → ZMod (2 ^ w) := fun i => s (Fin.castAdd l i)
  let s₂ : Fin l → ZMod (2 ^ w) := fun j => s (Fin.natAdd k j)
  let s'₁ : Fin k → ZMod (2 ^ w) := fun i => s' (Fin.castAdd l i)
  let s'₂ : Fin l → ZMod (2 ^ w) := fun j => s' (Fin.natAdd k j)
  have hdiff_s : s - s' = Fin.append (s₁ - s'₁) (s₂ - s'₂) := by
    ext idx
    exact Fin.addCases (fun i => by simp [s₁, s'₁]) (fun j => by simp [s₂, s'₂]) idx
  have hstep (Δx' : Fin l → ZMod (2 ^ w)) :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l)) (ZMod (2 ^ w)))).bind fun A =>
        PMF.pure (decide (A.mulVec (Fin.append (s₁ - u) Δx') = 0))) true ≤
        ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    refine Probability.prob_uniform_matrix_mulVec_eq_le ?_ 0
    intro hzero
    exact hne (funext fun i => by
      simpa [sub_eq_zero, s₁, eq_comm] using congrFun hzero (Fin.castAdd l i))
  have hf (A : _root_.Matrix (Fin m) (Fin (k + l)) (ZMod (2 ^ w)))
      (h : decide (∃ Δx : Fin l → ZMod (2 ^ w),
        A.mulVec (s - s') = A.mulVec (Fin.append (u - s'₁) Δx)) = true) :
      ∃ Δx' : Fin l → ZMod (2 ^ w),
        decide (A.mulVec (Fin.append (s₁ - u) Δx') = 0) = true := by
    rw [decide_eq_true_eq] at h
    obtain ⟨Δx, hΔx⟩ := h
    refine ⟨s₂ - s'₂ - Δx, decide_eq_true ?_⟩
    have hlin : Fin.append (s₁ - u) (s₂ - s'₂ - Δx) =
        (s - s') - Fin.append (u - s'₁) Δx := by
      rw [hdiff_s]
      ext idx
      refine Fin.addCases ?_ ?_ idx
      · intro i; simp only [Fin.append_left, Pi.sub_apply, s₁, s'₁]; abel
      · intro j; simp only [Fin.append_right, Pi.sub_apply]
    rw [hlin, _root_.Matrix.mulVec_sub, hΔx, sub_self]
  refine (Probability.PMF.sum_exists_eq_true_bind_le _ _ _ hf).trans ?_
  refine (Finset.sum_le_sum fun Δx' _ => hstep Δx').trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow]
  simp

private theorem strongReuseIdealGame_commonMatrixWordQuery_le
    {m k l w : ℕ → ℕ} (t : ℕ → ℕ)
    (G : ℕ → List Bool → List Bool → ProbComp Bool)
    (hG : ∀ (κ : ℕ) (A : _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)))
      (cStar c₁ : Fin (m κ) → ZMod (2 ^ w κ)) (r r₁ : Fin (k κ) → ZMod (2 ^ w κ)),
      G κ (Encoding.encProd encBits encBits
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ) (A, cStar),
            Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ))
              (c₁, r₁)))
        (LWEFamily.encVector (k κ) (w κ) r) =
      pure (decide (∃ Δx : Fin (l κ) → ZMod (2 ^ w κ),
        cStar - c₁ = A.mulVec (Fin.append (r - r₁) Δx))))
    (κ : ℕ) (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ)))) :
    Game.succProbability
      (strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
        (({ query := commonMatrixWordQuery m k w, guess := G } :
          WordReuseAdversary).toReuseAdversary (m κ) (w κ)
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
          (LWEFamily.encVector (k κ) (w κ)) κ)) ≤
      ((2 ^ w κ : ℝ≥0) ^ k κ)⁻¹ + (2 ^ w κ : ℝ≥0) ^ l κ * ((2 : ℝ≥0) ^ m κ)⁻¹ := by
  have hne0 : (2 ^ w κ : ℝ≥0∞) ^ k κ ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  have hcoe :
      (strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
        (({ query := commonMatrixWordQuery m k w, guess := G } :
          WordReuseAdversary).toReuseAdversary (m κ) (w κ)
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
          (LWEFamily.encVector (k κ) (w κ)) κ)) true ≤
      ((2 ^ w κ : ℝ≥0∞) ^ k κ)⁻¹ + (2 ^ w κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹ := by
    simp only [strongReuseIdealGame, Game.withSetup, strongReuseIdealExperiment,
      WordReuseAdversary.toReuseAdversary, commonMatrixFuzzyExtractor, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun w₀ _ => ?_
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun s _ => ?_
    simp_rw [run_commonMatrixWordQuery_strongReuse (decode := decode) (t := t)]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, _root_.PMF.bind_bind,
      _root_.PMF.pure_bind]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_le_on_support _ fun s' _ => ?_
    simp_rw [hG, ProbComp.eval_pure, add_sub_add_right_eq_sub, ← _root_.Matrix.mulVec_sub]
    rw [PMF.bind_comm]
    let s₁ : Fin (k κ) → ZMod (2 ^ w κ) := fun i => s (Fin.castAdd (l κ) i)
    let μ := PMF.uniformOfFintype (Fin (k κ) → ZMod (2 ^ w κ))
    have hbind := Probability.PMF.bind_apply_le_add_of_ne μ
      (fun u => (PMF.uniformOfFintype (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ))
        (ZMod (2 ^ w κ)))).bind fun A => PMF.pure (decide (∃ Δx : Fin (l κ) → ZMod (2 ^ w κ),
          A.mulVec (s - s') = A.mulVec (Fin.append (u - fun i => s' (Fin.castAdd (l κ) i)) Δx))))
      (fun _ => PMF.pure false) true s₁
      (ε := (2 ^ w κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹)
      (fun u hu => by simpa using ideal_commonMatrixStrong_fixed_s s s' u hu)
    simpa [μ, s₁, PMF.bind_const, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, add_comm] using hbind
  have htop1 : ((2 ^ w κ : ℝ≥0∞) ^ k κ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hne0
  have htop2 : (2 ^ w κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by simp)))
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero))
  refine (succProbability_le_toNNReal_add hcoe htop1 htop2).trans_eq ?_
  simp [ENNReal.toNNReal_ofNat]

/-- In the strong-reusability ideal game on any source `W`, shift bound `t`, and decoder `decode`,
`commonMatrixWordStrongAttack` outputs `true` with probability at most
`((2 ^ w κ) ^ k κ)⁻¹ + (2 ^ w κ) ^ l κ * (2 ^ m κ)⁻¹`. -/
theorem strongReuseIdealGame_commonMatrixWordStrongAttack_le
    {m k l w : ℕ → ℕ} (t : ℕ → ℕ) (κ : ℕ)
    (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ)))) :
    Game.succProbability
      (strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
        (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
        ((commonMatrixWordStrongAttack m k l w).toReuseAdversary (m κ) (w κ)
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
          (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
          (LWEFamily.encVector (k κ) (w κ)) κ)) ≤
      ((2 ^ w κ : ℝ≥0) ^ k κ)⁻¹ + (2 ^ w κ : ℝ≥0) ^ l κ * ((2 : ℝ≥0) ^ m κ)⁻¹ :=
  strongReuseIdealGame_commonMatrixWordQuery_le t _
    (fun _ A cStar c₁ r r₁ => commonMatrixWordStrongAttack_guess_eval A cStar c₁ r r₁)
    κ W decode

private theorem strongReuseAdvantage_commonMatrixWordQuery_ge
    {m k l w : ℕ → ℕ} (t : ℕ → ℕ)
    (G : ℕ → List Bool → List Bool → ProbComp Bool)
    (hG : ∀ (κ : ℕ) (A : _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)))
      (cStar c₁ : Fin (m κ) → ZMod (2 ^ w κ)) (r r₁ : Fin (k κ) → ZMod (2 ^ w κ)),
      G κ (Encoding.encProd encBits encBits
          (LWEFamily.encView (m κ) (k κ + l κ) (w κ) (A, cStar),
            Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ))
              (c₁, r₁)))
        (LWEFamily.encVector (k κ) (w κ) r) =
      pure (decide (∃ Δx : Fin (l κ) → ZMod (2 ^ w κ),
        cStar - c₁ = A.mulVec (Fin.append (r - r₁) Δx))))
    (κ : ℕ) (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ)))) :
    1 - ((2 ^ w κ : ℝ) ^ k κ)⁻¹ - (2 ^ w κ : ℝ) ^ l κ * ((2 : ℝ) ^ m κ)⁻¹ ≤
      (Game.advantage
        (strongReuseRealGame
          (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
          (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
          (({ query := commonMatrixWordQuery m k w, guess := G } :
            WordReuseAdversary).toReuseAdversary (m κ) (w κ)
            (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
            (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
            (LWEFamily.encVector (k κ) (w κ)) κ))
        (strongReuseIdealGame
          (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
          (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
          (({ query := commonMatrixWordQuery m k w, guess := G } :
            WordReuseAdversary).toReuseAdversary (m κ) (w κ)
            (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
            (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
            (LWEFamily.encVector (k κ) (w κ)) κ)) : ℝ) := by
  have hreal : Game.succProbability (strongReuseRealGame
      (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
      (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
      (({ query := commonMatrixWordQuery m k w, guess := G } :
        WordReuseAdversary).toReuseAdversary (m κ) (w κ)
        (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
        (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
        (LWEFamily.encVector (k κ) (w κ)) κ)) = 1 := by
    rw [strongReuseRealGame_commonMatrixWordQuery_eq_pure_true t G hG κ W decode]
    simp [Game.succProbability]
  have hideal : (Game.succProbability (strongReuseIdealGame
      (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
      (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
      (({ query := commonMatrixWordQuery m k w, guess := G } :
        WordReuseAdversary).toReuseAdversary (m κ) (w κ)
        (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
        (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
        (LWEFamily.encVector (k κ) (w κ)) κ)) : ℝ) ≤
      ((2 ^ w κ : ℝ) ^ k κ)⁻¹ + (2 ^ w κ : ℝ) ^ l κ * ((2 : ℝ) ^ m κ)⁻¹ := by
    exact_mod_cast strongReuseIdealGame_commonMatrixWordQuery_le t G hG κ W decode
  rw [Game.coe_advantage, hreal, NNReal.coe_one]
  exact ((sub_le_sub_left hideal 1).trans (le_abs_self _)).trans' (by ring_nf; rfl)

/-- Concrete strong-reuse distinguishing advantage lower bound for
`commonMatrixWordStrongAttack`. Combine with `Game.IndistinguishableWithin.not_of_lt` to refute
concrete strong reusability for any source `W`, shift bound `t`, and decoder `decode`. -/
theorem strongReuseAdvantage_commonMatrixWordStrongAttack_ge
    {m k l w : ℕ → ℕ} (t : ℕ → ℕ) (κ : ℕ)
    (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (2 ^ w κ)))) :
    1 - ((2 ^ w κ : ℝ) ^ k κ)⁻¹ - (2 ^ w κ : ℝ) ^ l κ * ((2 : ℝ) ^ m κ)⁻¹ ≤
      (Game.advantage
        (strongReuseRealGame
          (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
          (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
          ((commonMatrixWordStrongAttack m k l w).toReuseAdversary (m κ) (w κ)
            (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
            (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
            (LWEFamily.encVector (k κ) (w κ)) κ))
        (strongReuseIdealGame
          (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (2 ^ w κ))))
          (commonMatrixFuzzyExtractor (m κ) (k κ) (l κ) (2 ^ w κ) (decode κ)) W (t κ)
          ((commonMatrixWordStrongAttack m k l w).toReuseAdversary (m κ) (w κ)
            (LWEFamily.encView (m κ) (k κ + l κ) (w κ))
            (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
            (LWEFamily.encVector (k κ) (w κ)) κ)) : ℝ) :=
  strongReuseAdvantage_commonMatrixWordQuery_ge t _
    (fun _ A cStar c₁ r r₁ => commonMatrixWordStrongAttack_guess_eval A cStar c₁ r r₁)
    κ W decode

end CommonMatrixWordStrongAttack

/-! ### Uniform strict PPT `1`-query strong-reuse attack at `l = 0` -/

section CommonMatrixWordZeroLeftover

private def commonMatrixWordZeroCheck (m k w : ℕ) (state keyWord : List Bool) : Bool :=
  let view := Encoding.undelimit state
  let leak := Encoding.dropDelimited state
  let c₁Word := Encoding.undelimit leak
  let r₁Word := Encoding.dropDelimited leak
  (List.range m).all fun i =>
    let lhs := (Cslib.Matrix.binaryEntry (k + 1) w view i 0 +
      ((List.range k).map fun j =>
        Cslib.Matrix.binaryEntry (k + 1) w view i (j + 1) *
          Cslib.Matrix.binaryEntry k w r₁Word 0 j).sum) % 2 ^ w
    let rhs := (Cslib.Matrix.binaryEntry m w c₁Word 0 i +
      ((List.range k).map fun j =>
        Cslib.Matrix.binaryEntry (k + 1) w view i (j + 1) *
          Cslib.Matrix.binaryEntry k w keyWord 0 j).sum) % 2 ^ w
    decide (lhs = rhs)

/-- Uniform strict PPT `1`-query strong-reuse adversary against `commonMatrixFuzzyExtractor` at
`l = fun _ => 0`: checks `c* + A r₁ = c₁ + A r` using only `Matrix.binaryEntry`, additions, and
modulus `2 ^ w κ`. -/
def commonMatrixWordZeroLeftoverAttack (m k w : ℕ → ℕ) : WordReuseAdversary where
  query := commonMatrixWordQuery m k w
  guess κ state keyWord := pure (commonMatrixWordZeroCheck (m κ) (k κ) (w κ) state keyWord)

private theorem isOraclePPT_commonMatrixWordQuery {m k w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsOraclePPT encBits (commonMatrixWordQuery m k w) := by
  let encIn := encProd encUnary encBits
  have hreq : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate (m p.1 * w p.1) false)
      encIn encBits := by
    have hmw : ComputableInPolyTime (fun p : ℕ × List Bool => m p.1 * w p.1) encIn encUnary := by
      polytime
    exact (ComputableInPolyTime.bitsReplicate false).comp hmw
  have hlim : ComputableInPolyTime
      (fun p : ℕ × List Bool => 2 * (m p.1 * w p.1) + 1 + k p.1 * w p.1) encIn encUnary := by
    polytime
  have hq : IsOraclePPTOn encIn encBits
      (fun p : ℕ × List Bool =>
        List.take (2 * (m p.1 * w p.1) + 1 + k p.1 * w p.1) <$>
          ProbOracleComp.query ((), List.replicate (m p.1 * w p.1) false)) :=
    IsOraclePPTOn.query_take () hreq hlim
  have hret : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => Encoding.encProd encBits encBits (p.1.2, p.2))
      (encProd encIn encBits) encBits := by
    have hpair : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => (p.1.2, p.2))
        (encProd encIn encBits) (encProd encBits encBits) := by polytime
    exact (ComputableInPolyTime.of_eq (encIn := encProd encBits encBits) (encOut := encBits)
      (f := fun q : List Bool × List Bool => Encoding.encProd encBits encBits q)
      fun _ => by simp [Encoding.encProd_apply]).comp hpair
  change IsOraclePPTOn encIn encBits (fun p => commonMatrixWordQuery m k w p.1 p.2)
  ppt [commonMatrixWordQuery]

private theorem isPPT_commonMatrixWordZeroGuess {m k w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBool
      (fun x : ℕ × List Bool × List Bool =>
        pure (commonMatrixWordZeroCheck (m x.1) (k x.1) (w x.1) x.2.1 x.2.2)) := by
  let encIn := encProd encUnary (encProd encBits encBits)
  have hdot₁ : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        ((List.range (k q.1.1)).map fun j =>
          Cslib.Matrix.binaryEntry (k q.1.1 + 1) (w q.1.1)
            (Encoding.undelimit q.1.2.1) q.2 (j + 1) *
            Cslib.Matrix.binaryEntry (k q.1.1) (w q.1.1)
              (Encoding.dropDelimited (Encoding.dropDelimited q.1.2.1)) 0 j).sum)
      (encProd encIn encUnary) encNat := by
    refine ComputableInPolyTime.matrixBinaryRowDot ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> polytime
  have hdot₂ : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        ((List.range (k q.1.1)).map fun j =>
          Cslib.Matrix.binaryEntry (k q.1.1 + 1) (w q.1.1)
            (Encoding.undelimit q.1.2.1) q.2 (j + 1) *
            Cslib.Matrix.binaryEntry (k q.1.1) (w q.1.1) q.1.2.2 0 j).sum)
      (encProd encIn encUnary) encNat := by
    refine ComputableInPolyTime.matrixBinaryRowDot ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> polytime
  have hc : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        Cslib.Matrix.binaryEntry (k q.1.1 + 1) (w q.1.1) (Encoding.undelimit q.1.2.1) q.2 0)
      (encProd encIn encUnary) encNat := by
    refine ComputableInPolyTime.matrixBinaryEntry ?_ ?_ ?_ ?_ ?_ <;> polytime
  have hc₁ : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        Cslib.Matrix.binaryEntry (m q.1.1) (w q.1.1)
          (Encoding.undelimit (Encoding.dropDelimited q.1.2.1)) 0 q.2)
      (encProd encIn encUnary) encNat := by
    refine ComputableInPolyTime.matrixBinaryEntry ?_ ?_ ?_ ?_ ?_ <;> polytime
  have hpow : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => 2 ^ w q.1.1)
      (encProd encIn encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by polytime)
  have hlhs := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hc hdot₁) hpow
  have hrhs := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hc₁ hdot₂) hpow
  have hdec : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        commonMatrixWordZeroCheck (m x.1) (k x.1) (w x.1) x.2.1 x.2.2) encIn encBool := by
    change ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
      (List.range (m x.1)).all fun i => decide _) encIn encBool
    exact ComputableInPolyTime.allWith (encP := encIn) (encA := encUnary)
      (ComputableInPolyTime.decide_eq' hlhs hrhs) ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (by polytime))
  exact hdec.isPPTOn

/-- `commonMatrixWordZeroLeftoverAttack` is uniform strict PPT (`WordReuseAdversary.IsPPT`)
whenever `m, k, w` are polynomial-time computable in unary. -/
theorem isPPT_commonMatrixWordZeroLeftoverAttack {m k w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    (commonMatrixWordZeroLeftoverAttack m k w).IsPPT :=
  ⟨isOraclePPT_commonMatrixWordQuery hm hk hw, isPPT_commonMatrixWordZeroGuess hm hk hw⟩

private theorem binaryEntry_encVector {k w : ℕ} (v : Fin k → ZMod (2 ^ w)) (j : Fin k) :
    (Cslib.Matrix.binaryEntry k w (LWEFamily.encVector k w v) 0 j.val : ZMod (2 ^ w)) = v j := by
  change (Cslib.Matrix.binaryEntry k w
    (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v)) 0 j.val : ZMod (2 ^ w)) = v j
  exact Cslib.Matrix.binaryEntry_toBinary (_root_.Matrix.of fun _ : Fin 1 => v) 0 j

private theorem commonMatrixWordZeroCheck_row_iff
    {m k w : ℕ → ℕ} {κ : ℕ}
    (A : _root_.Matrix (Fin (m κ)) (Fin (k κ + 0)) (ZMod (2 ^ w κ)))
    (cStar c₁ : Fin (m κ) → ZMod (2 ^ w κ))
    (r r₁ : Fin (k κ) → ZMod (2 ^ w κ)) (i : Fin (m κ)) :
    ((Cslib.Matrix.binaryEntry (k κ + 1) (w κ)
        (LWEFamily.encView (m κ) (k κ + 0) (w κ) (A, cStar)) i.val 0 +
      ((List.range (k κ)).map fun j =>
        Cslib.Matrix.binaryEntry (k κ + 1) (w κ)
          (LWEFamily.encView (m κ) (k κ + 0) (w κ) (A, cStar)) i.val (j + 1) *
        Cslib.Matrix.binaryEntry (k κ) (w κ)
          (LWEFamily.encVector (k κ) (w κ) r₁) 0 j).sum) % 2 ^ w κ =
    (Cslib.Matrix.binaryEntry (m κ) (w κ)
        (LWEFamily.encVector (m κ) (w κ) c₁) 0 i.val +
      ((List.range (k κ)).map fun j =>
        Cslib.Matrix.binaryEntry (k κ + 1) (w κ)
          (LWEFamily.encView (m κ) (k κ + 0) (w κ) (A, cStar)) i.val (j + 1) *
        Cslib.Matrix.binaryEntry (k κ) (w κ)
          (LWEFamily.encVector (k κ) (w κ) r) 0 j).sum) % 2 ^ w κ) ↔
    cStar i - c₁ i = (A.mulVec (r - r₁)) i := by
  have hc :
      (Cslib.Matrix.binaryEntry (k κ + 1) (w κ)
        (LWEFamily.encView (m κ) (k κ + 0) (w κ) (A, cStar)) i.val 0 : ZMod (2 ^ w κ)) =
        cStar i := LWE.binaryEntry_toBinary_augmentedMatrix_zero A cStar i
  have hA (j : Fin (k κ)) :
      (Cslib.Matrix.binaryEntry (k κ + 1) (w κ)
        (LWEFamily.encView (m κ) (k κ + 0) (w κ) (A, cStar)) i.val (j.val + 1) :
          ZMod (2 ^ w κ)) = A i j :=
    LWE.binaryEntry_toBinary_augmentedMatrix_succ A cStar i j
  rw [← ZMod.natCast_eq_natCast_iff' _ _ (2 ^ w κ)]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, List.sum_map_range, hc, hA,
    binaryEntry_encVector, _root_.Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  rw [add_comm (c₁ i)]
  exact Iff.rfl

private theorem commonMatrixWordZeroCheck_eq
    {m k w : ℕ → ℕ} {κ : ℕ}
    (A : _root_.Matrix (Fin (m κ)) (Fin (k κ + 0)) (ZMod (2 ^ w κ)))
    (cStar c₁ : Fin (m κ) → ZMod (2 ^ w κ))
    (r r₁ : Fin (k κ) → ZMod (2 ^ w κ)) :
    commonMatrixWordZeroCheck (m κ) (k κ) (w κ)
        (Encoding.encProd encBits encBits
          (LWEFamily.encView (m κ) (k κ + 0) (w κ) (A, cStar),
            Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ))
              (c₁, r₁)))
        (LWEFamily.encVector (k κ) (w κ) r) =
      decide (∃ Δx : Fin 0 → ZMod (2 ^ w κ), cStar - c₁ = A.mulVec (Fin.append (r - r₁) Δx)) := by
  have heq :
      (∃ Δx : Fin 0 → ZMod (2 ^ w κ), cStar - c₁ = A.mulVec (Fin.append (r - r₁) Δx)) ↔
        ∀ i : Fin (m κ), cStar i - c₁ i = (A.mulVec (r - r₁)) i := by
    have h0 (Δx : Fin 0 → ZMod (2 ^ w κ)) : Fin.append (r - r₁) Δx = r - r₁ := by
      ext idx
      exact Fin.addCases (fun i => Fin.append_left (r - r₁) Δx i)
        (fun i => absurd i.isLt (Nat.not_lt_zero _)) idx
    exact ⟨fun ⟨Δx, h⟩ i => by simpa [h0 Δx] using congrFun h i,
      fun h => ⟨Fin.elim0, by rw [h0]; exact funext h⟩⟩
  rw [eq_comm]
  refine Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq, heq]
  simp only [commonMatrixWordZeroCheck, Encoding.encProd_apply, encBits_apply,
    Encoding.undelimit_delimit_append, Encoding.dropDelimited_delimit_append,
    List.all_eq_true, decide_eq_true_eq, List.mem_range]
  exact ⟨fun h x hx => (commonMatrixWordZeroCheck_row_iff A cStar c₁ r r₁ ⟨x, hx⟩).mpr (h ⟨x, hx⟩),
    fun h i => (commonMatrixWordZeroCheck_row_iff A cStar c₁ r r₁ i).mp (h i.val i.isLt)⟩

/-- Unconditional asymptotic PPT `1`-query refutation of `StronglyReusable` for
`commonMatrixFuzzyExtractor` at `l = 0`, valid for **every** source `W` (including the uniform
source), **every** shift bound `t`, and **every** decoder `decode`, whenever eventually `1 ≤ w κ`,
`1 ≤ k κ`, and `2 ≤ m κ`. -/
theorem not_stronglyReusable_commonMatrix_zero_leftover
    {m k w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hwpos : ∀ᶠ κ in Filter.atTop, 1 ≤ w κ)
    (hkpos : ∀ᶠ κ in Filter.atTop, 1 ≤ k κ)
    (hm2 : ∀ᶠ κ in Filter.atTop, 2 ≤ m κ)
    (t : ℕ → ℕ) (W : ∀ κ, PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + 0)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + 0) → ZMod (2 ^ w κ)))) :
    ¬ StronglyReusable
      (fun κ => ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + 0)) (ZMod (2 ^ w κ))))
      (fun κ => commonMatrixFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ))
      t {W}
      (fun κ => LWEFamily.encView (m κ) (k κ + 0) (w κ))
      (fun κ => LWEFamily.encVector (m κ) (w κ))
      (fun κ => LWEFamily.encVector (k κ) (w κ))
      (fun A => A.IsPPT ∧ ∀ κ view, (A.query κ view).IsQueryBounded 1) := by
  intro hsec
  let A := commonMatrixWordZeroLeftoverAttack m k w
  have hneg := hsec W rfl A
    ⟨isPPT_commonMatrixWordZeroLeftoverAttack hm hk hw,
      isQueryBounded_commonMatrixWordQuery m k w⟩
  let adv (κ : ℕ) := A.toReuseAdversary (m κ) (w κ) (LWEFamily.encView (m κ) (k κ + 0) (w κ))
    (Encoding.encProd (LWEFamily.encVector (m κ) (w κ)) (LWEFamily.encVector (k κ) (w κ)))
    (LWEFamily.encVector (k κ) (w κ)) κ
  let gm (κ : ℕ) := ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (k κ + 0)) (ZMod (2 ^ w κ)))
  have hge : ∀ᶠ κ in Filter.atTop, (1 / 4 : ℝ≥0) ≤
      Game.advantage
        (strongReuseRealGame (gm κ) (commonMatrixFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ))
          (W κ) (t κ) (adv κ))
        (strongReuseIdealGame (gm κ) (commonMatrixFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ))
          (W κ) (t κ) (adv κ)) := by
    refine (hwpos.and (hkpos.and hm2)).mono fun κ ⟨hwκ, hkκ, hmκ⟩ => ?_
    have hadv : 1 - (((2 ^ w κ : ℕ) : ℝ) ^ k κ)⁻¹ - ((2 : ℝ) ^ m κ)⁻¹ ≤
        (Game.advantage
          (strongReuseRealGame (gm κ)
            (commonMatrixFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ)) (W κ) (t κ) (adv κ))
          (strongReuseIdealGame (gm κ)
            (commonMatrixFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ))
            (W κ) (t κ) (adv κ)) : ℝ) := by
      have h0 :
          ({ query := commonMatrixWordQuery m k w, guess := A.guess } : WordReuseAdversary) = A :=
        rfl
      simpa only [pow_zero, one_mul, Nat.cast_pow, Nat.cast_ofNat, h0] using
        strongReuseAdvantage_commonMatrixWordQuery_ge (l := fun _ => 0) t A.guess
          (fun _ B cStar c₁ r r₁ => by simp only [A, commonMatrixWordZeroLeftoverAttack,
            commonMatrixWordZeroCheck_eq])
          κ (W κ) decode
    have hpow : (2 : ℝ) ≤ ((2 ^ w κ : ℕ) : ℝ) ^ k κ := by
      simpa using (Nat.cast_le (α := ℝ)).mpr
        ((Nat.pow_le_pow_right (by decide : 0 < 2) hwκ).trans
          (Nat.le_self_pow (Nat.ne_of_gt hkκ) _))
    have hm4 : (4 : ℝ) ≤ (2 : ℝ) ^ m κ :=
      (by norm_num : (4 : ℝ) = 2 ^ 2) ▸ pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmκ
    have hq : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    exact NNReal.coe_le_coe.mp (by
      linarith [inv_anti₀ (by positivity : (0 : ℝ) < 2) hpow,
        inv_anti₀ (by positivity : (0 : ℝ) < 4) hm4])
  exact absurd (negligible_of_eventually_le hneg hge)
    (not_negligible_const (by positivity : (1 / 4 : ℝ≥0) ≠ 0))

end CommonMatrixWordZeroLeftover

/-! ### Section 5 deterministic/zero-noise boundary -/

section EncryptBoundary

/-- Concrete `0`-query strong-reuse distinguisher against deterministic/constant-noise
`lweEncryptFuzzyExtractor` (`E = fun κ => pure (e₀ κ)`): extracts `(B, h*)` from `view` and checks
whether `B s + e₀ κ + encodeHalfBits (2 ^ w κ) r = h*` admits a secret `s`. -/
@[expose] noncomputable def lweEncryptZeroNoiseAttack (n l w : ℕ → ℕ)
    (e₀ : ∀ κ, Fin (l κ) → ZMod (2 ^ w κ)) : WordReuseAdversary where
  query _ view := pure view
  guess κ view keyWord :=
    let helperWord := Encoding.dropDelimited view
    let BWord := Encoding.undelimit (Encoding.dropDelimited helperWord)
    let hWord := Encoding.dropDelimited (Encoding.dropDelimited helperWord)
    let B := Cslib.Matrix.ofBinary (l κ) (n κ) (w κ) BWord
    let hStar := Cslib.Matrix.ofBinary 1 (l κ) (w κ) hWord 0
    let r : Fin (l κ) → Bool := fun j => keyWord.getD j.val false
    pure (decide (∃ s : Fin (n κ) → ZMod (2 ^ w κ),
      B.mulVec s + e₀ κ + encodeHalfBits (2 ^ w κ) r = hStar))

private theorem ofBinary_encBinary {m n w : ℕ}
    (B : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    Cslib.Matrix.ofBinary m n w (Cslib.Matrix.encBinary m n w B) = B := by
  change Cslib.Matrix.ofBinary m n w (Cslib.Matrix.toBinary B) = B
  exact Cslib.Matrix.ofBinary_toBinary B

private theorem lweEncryptZeroNoiseAttack_guess_eval
    {m n l w : ℕ → ℕ} {e₀ : ∀ κ, Fin (l κ) → ZMod (2 ^ w κ)} {κ : ℕ}
    (A : _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (codeOffset : Fin (m κ) → ZMod (2 ^ w κ))
    (B : _root_.Matrix (Fin (l κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (hStar : Fin (l κ) → ZMod (2 ^ w κ))
    (r : Fin (l κ) → Bool) :
    (lweEncryptZeroNoiseAttack n l w e₀).guess κ
        (Encoding.encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
            (encEncryptHelper (m κ) (n κ) (l κ) (w κ))
          (A, ⟨codeOffset, B, hStar⟩))
        (encBitString (l κ) r) =
      pure (decide (∃ s : Fin (n κ) → ZMod (2 ^ w κ),
        B.mulVec s + e₀ κ + encodeHalfBits (2 ^ w κ) r = hStar)) := by
  have hget : (fun j : Fin (l κ) => (encBitString (l κ) r).getD j.val false) = r := by
    funext j
    simp [encBitString]
  dsimp only [lweEncryptZeroNoiseAttack]
  rw [Encoding.encProd_apply, encEncryptHelper_apply]
  simp only [encEncryptHelperFields, Encoding.encProd_apply,
    Encoding.undelimit_delimit_append, Encoding.dropDelimited_delimit_append,
    ofBinary_encBinary, ofBinary_keyWord, hget]

private theorem eval_lweEncrypt_gen_pure
    {m n l q : ℕ} [NeZero q] (e₀ : Fin l → ZMod q)
    (decode : _root_.Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) →
      ProbComp (Option (Fin n → ZMod q)))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod q)) (w₀ : Fin m → ZMod q) :
    ProbComp.eval ((lweEncryptFuzzyExtractor m n l q (pure e₀) decode A).gen w₀) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (Fin l → Bool)).bind fun r =>
          (PMF.uniformOfFintype (_root_.Matrix (Fin l) (Fin n) (ZMod q))).bind fun B =>
            PMF.pure (r, EncryptHelper.mk (A.mulVec s + w₀) B
              (B.mulVec s + e₀ + encodeHalfBits q r)) := by
  simp only [lweEncryptFuzzyExtractor, symEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, _root_.PMF.pure_bind]
  refine congrArg ((PMF.uniformOfFintype (Fin n → ZMod q)).bind ·) (funext fun s => ?_)
  refine congrArg ((PMF.uniformOfFintype (Fin l → Bool)).bind ·) (funext fun r => ?_)
  rw [_root_.PMF.bind_bind]
  simp only [_root_.PMF.pure_bind]

/-- On **every** source `W`, shift bound `t`, and decoder `decode`,
`lweEncryptZeroNoiseAttack` wins the strong-reusability real game against constant-noise
`lweEncryptFuzzyExtractor` with exact probability `1`. -/
theorem strongReuseRealGame_lweEncryptZeroNoiseAttack_eq_pure_true
    {m n l w : ℕ → ℕ} (e₀ : ∀ κ, Fin (l κ) → ZMod (2 ^ w κ)) (t : ℕ → ℕ) (κ : ℕ)
    (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ)))) :
    strongReuseRealGame
        (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (fun A => lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (pure (e₀ κ)) (decode κ) A)
        W (t κ) (LWEFamily.typedAdversary m n l w (lweEncryptZeroNoiseAttack n l w e₀) κ) =
      PMF.pure true := by
  have hq : ∀ v, (lweEncryptZeroNoiseAttack n l w e₀).query κ v = pure v := fun _ => rfl
  simp only [strongReuseRealGame, Game.withSetup, strongReuseRealExperiment,
    LWEFamily.typedAdversary, WordReuseAdversary.toReuseAdversary, hq,
    OracleCodec.run_adapt, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
    pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun A _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun w₀ _ => ?_).trans
    (PMF.bind_const _ _)
  rw [eval_lweEncrypt_gen_pure (e₀ κ) (decode κ) A w₀, _root_.PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s _ => ?_).trans
    (PMF.bind_const _ _)
  rw [_root_.PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r _ => ?_).trans
    (PMF.bind_const _ _)
  rw [_root_.PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun B _ => ?_).trans
    (PMF.bind_const _ _)
  rw [_root_.PMF.pure_bind]
  dsimp only
  rw [lweEncryptZeroNoiseAttack_guess_eval, ProbComp.eval_pure]
  exact congrArg PMF.pure (decide_eq_true ⟨s, rfl⟩)

private theorem encodeHalfBits_injective {l w : ℕ} (hw : 1 ≤ w) :
    Function.Injective (encodeHalfBits (2 ^ w) (l := l)) := by
  intro r₁ r₂ h
  funext i
  have hi := congrFun h i
  have h2pow : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num : 0 < 2) hw
  have hne : ((2 ^ w / 2 : ℕ) : ZMod (2 ^ w)) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  by_cases h1 : r₁ i = true <;> by_cases h2 : r₂ i = true
  · simp [h1, h2]
  · simp [encodeHalfBits, encodeHalfBit, h1, h2, hne] at hi
  · simp [encodeHalfBits, encodeHalfBit, h1, h2, hne.symm] at hi
  · simp [h1, h2]

private theorem ideal_lweEncryptZeroNoise_fixed {n l w : ℕ} (hw : 1 ≤ w)
    (e₀ : Fin l → ZMod (2 ^ w)) (sTrue : Fin n → ZMod (2 ^ w))
    (rTrue u : Fin l → Bool) (hne : u ≠ rTrue) :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin l) (Fin n) (ZMod (2 ^ w)))).bind fun B =>
      PMF.pure (decide (∃ s : Fin n → ZMod (2 ^ w),
        B.mulVec s + e₀ + encodeHalfBits (2 ^ w) u =
          B.mulVec sTrue + e₀ + encodeHalfBits (2 ^ w) rTrue))) true ≤
      (2 ^ w : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ l)⁻¹ := by
  have hdiff_ne : encodeHalfBits (2 ^ w) rTrue - encodeHalfBits (2 ^ w) u ≠ 0 := by
    intro hzero
    exact hne ((encodeHalfBits_injective hw) (sub_eq_zero.mp hzero).symm)
  have hstep (s' : Fin n → ZMod (2 ^ w)) :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin l) (Fin n) (ZMod (2 ^ w)))).bind fun B =>
        PMF.pure (decide (B.mulVec s' =
          encodeHalfBits (2 ^ w) rTrue - encodeHalfBits (2 ^ w) u))) true ≤
        ((2 : ℝ≥0∞) ^ l)⁻¹ := by
    by_cases hs0 : s' = 0
    · simp [hs0, hdiff_ne.symm]
    · exact Probability.prob_uniform_matrix_mulVec_eq_le hs0 _
  have hf (B : _root_.Matrix (Fin l) (Fin n) (ZMod (2 ^ w)))
      (h : decide (∃ s : Fin n → ZMod (2 ^ w),
        B.mulVec s + e₀ + encodeHalfBits (2 ^ w) u =
          B.mulVec sTrue + e₀ + encodeHalfBits (2 ^ w) rTrue) = true) :
      ∃ s' : Fin n → ZMod (2 ^ w),
        decide (B.mulVec s' =
          encodeHalfBits (2 ^ w) rTrue - encodeHalfBits (2 ^ w) u) = true := by
    rw [decide_eq_true_eq] at h
    obtain ⟨s, hs⟩ := h
    refine ⟨s - sTrue, decide_eq_true ?_⟩
    rw [_root_.Matrix.mulVec_sub, sub_eq_iff_eq_add]
    have hs' : B.mulVec s + encodeHalfBits (2 ^ w) u =
        B.mulVec sTrue + encodeHalfBits (2 ^ w) rTrue := by
      simpa [add_assoc, add_left_comm, add_comm] using hs
    linear_combination hs'
  refine (Probability.PMF.sum_exists_eq_true_bind_le _ _ _ hf).trans ?_
  refine (Finset.sum_le_sum fun s' _ => hstep s').trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul]

private theorem strongReuseIdealGame_lweEncryptZeroNoise_coe_le
    {m n l w : ℕ → ℕ} (κ : ℕ) (hw : 1 ≤ w κ) (e₀ : ∀ κ, Fin (l κ) → ZMod (2 ^ w κ))
    (t : ℕ → ℕ) (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ)))) :
    (strongReuseIdealGame
      (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
      (fun A => lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (pure (e₀ κ)) (decode κ) A)
      W (t κ) (LWEFamily.typedAdversary m n l w (lweEncryptZeroNoiseAttack n l w e₀) κ)) true ≤
      ((2 : ℝ≥0∞) ^ l κ)⁻¹ + (2 ^ w κ : ℝ≥0∞) ^ n κ * ((2 : ℝ≥0∞) ^ l κ)⁻¹ := by
  have hq : ∀ v, (lweEncryptZeroNoiseAttack n l w e₀).query κ v = pure v := fun _ => rfl
  simp only [strongReuseIdealGame, Game.withSetup, strongReuseIdealExperiment,
    LWEFamily.typedAdversary, WordReuseAdversary.toReuseAdversary, hq,
    OracleCodec.run_adapt, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
    pure_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun A _ => ?_
  refine Probability.PMF.bind_apply_le_on_support _ fun w₀ _ => ?_
  rw [eval_lweEncrypt_gen_pure (e₀ κ) (decode κ) A w₀, _root_.PMF.bind_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun sTrue _ => ?_
  rw [_root_.PMF.bind_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun rTrue _ => ?_
  rw [_root_.PMF.bind_bind]
  have hguess (B : _root_.Matrix (Fin (l κ)) (Fin (n κ)) (ZMod (2 ^ w κ)))
      (u : Fin (l κ) → Bool) :
      ProbComp.eval ((lweEncryptZeroNoiseAttack n l w e₀).guess κ
        (Encoding.encProd (Cslib.Matrix.encBinary (m κ) (n κ) (w κ))
            (encEncryptHelper (m κ) (n κ) (l κ) (w κ))
          (A, ⟨A.mulVec sTrue + w₀, B, B.mulVec sTrue + e₀ κ + encodeHalfBits (2 ^ w κ) rTrue⟩))
        (encBitString (l κ) u)) =
        PMF.pure (decide (∃ s : Fin (n κ) → ZMod (2 ^ w κ),
          B.mulVec s + e₀ κ + encodeHalfBits (2 ^ w κ) u =
            B.mulVec sTrue + e₀ κ + encodeHalfBits (2 ^ w κ) rTrue)) := by
    rw [lweEncryptZeroNoiseAttack_guess_eval, ProbComp.eval_pure]
  simp_rw [_root_.PMF.pure_bind, hguess]
  rw [PMF.bind_comm]
  let μ := PMF.uniformOfFintype (Fin (l κ) → Bool)
  have hbind := Probability.PMF.bind_apply_le_add_of_ne μ
    (fun u => (PMF.uniformOfFintype (_root_.Matrix (Fin (l κ)) (Fin (n κ))
      (ZMod (2 ^ w κ)))).bind fun B => PMF.pure (decide (∃ s : Fin (n κ) → ZMod (2 ^ w κ),
        B.mulVec s + e₀ κ + encodeHalfBits (2 ^ w κ) u =
          B.mulVec sTrue + e₀ κ + encodeHalfBits (2 ^ w κ) rTrue)))
    (fun _ => PMF.pure false) true rTrue
    (ε := (2 ^ w κ : ℝ≥0∞) ^ n κ * ((2 : ℝ≥0∞) ^ l κ)⁻¹)
    (fun u hu => by simpa using ideal_lweEncryptZeroNoise_fixed hw (e₀ κ) sTrue rTrue u hu)
  simpa [μ, PMF.bind_const, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, add_comm] using hbind

/-- In the strong-reusability ideal game on any source `W`, shift bound `t`, and decoder `decode`,
`lweEncryptZeroNoiseAttack` outputs `true` with probability at most
`((2 : ℝ≥0) ^ l κ)⁻¹ + (2 ^ w κ) ^ n κ * ((2 : ℝ≥0) ^ l κ)⁻¹` whenever `1 ≤ w κ`. -/
theorem strongReuseIdealGame_lweEncryptZeroNoiseAttack_le
    {m n l w : ℕ → ℕ} (κ : ℕ) (hw : 1 ≤ w κ) (e₀ : ∀ κ, Fin (l κ) → ZMod (2 ^ w κ))
    (t : ℕ → ℕ) (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ)))) :
    Game.succProbability
      (strongReuseIdealGame
        (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
        (fun A => lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (pure (e₀ κ)) (decode κ) A)
        W (t κ) (LWEFamily.typedAdversary m n l w (lweEncryptZeroNoiseAttack n l w e₀) κ)) ≤
      ((2 : ℝ≥0) ^ l κ)⁻¹ + (2 ^ w κ : ℝ≥0) ^ n κ * ((2 : ℝ≥0) ^ l κ)⁻¹ := by
  have hne0 : (2 : ℝ≥0∞) ^ l κ ≠ 0 := pow_ne_zero _ two_ne_zero
  have htop1 : ((2 : ℝ≥0∞) ^ l κ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hne0
  have htop2 : (2 ^ w κ : ℝ≥0∞) ^ n κ * ((2 : ℝ≥0∞) ^ l κ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by simp)))
      (ENNReal.inv_ne_top.mpr hne0)
  refine (succProbability_le_toNNReal_add
    (strongReuseIdealGame_lweEncryptZeroNoise_coe_le κ hw e₀ t W decode) htop1 htop2).trans_eq ?_
  simp [ENNReal.toNNReal_ofNat]

/-- Concrete strong-reuse distinguishing advantage lower bound for `lweEncryptZeroNoiseAttack`
against constant/zero-noise `lweEncryptFuzzyExtractor` when `1 ≤ w κ` (nontrivial whenever
`1 + (2 ^ w κ) ^ n κ < 2 ^ l κ`). Combine with `Game.IndistinguishableWithin.not_of_lt` to refute
concrete strong reusability. -/
theorem strongReuseAdvantage_lweEncryptZeroNoiseAttack_ge
    {m n l w : ℕ → ℕ} (κ : ℕ) (hw : 1 ≤ w κ) (e₀ : ∀ κ, Fin (l κ) → ZMod (2 ^ w κ))
    (t : ℕ → ℕ) (W : PMF (Fin (m κ) → ZMod (2 ^ w κ)))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (n κ) → ZMod (2 ^ w κ)))) :
    1 - ((2 : ℝ) ^ l κ)⁻¹ - (2 ^ w κ : ℝ) ^ n κ * ((2 : ℝ) ^ l κ)⁻¹ ≤
      (Game.advantage
        (strongReuseRealGame
          (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
          (fun A => lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (pure (e₀ κ))
            (decode κ) A)
          W (t κ) (LWEFamily.typedAdversary m n l w (lweEncryptZeroNoiseAttack n l w e₀) κ))
        (strongReuseIdealGame
          (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
          (fun A => lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (pure (e₀ κ))
            (decode κ) A)
          W (t κ)
            (LWEFamily.typedAdversary m n l w (lweEncryptZeroNoiseAttack n l w e₀) κ)) : ℝ) := by
  have hreal : Game.succProbability (strongReuseRealGame
      (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
      (fun A => lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (pure (e₀ κ)) (decode κ) A)
      W (t κ) (LWEFamily.typedAdversary m n l w (lweEncryptZeroNoiseAttack n l w e₀) κ)) = 1 := by
    rw [strongReuseRealGame_lweEncryptZeroNoiseAttack_eq_pure_true e₀ t κ W decode]
    simp [Game.succProbability]
  have hideal : (Game.succProbability (strongReuseIdealGame
      (ProbComp.uniform (_root_.Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (2 ^ w κ))))
      (fun A => lweEncryptFuzzyExtractor (m κ) (n κ) (l κ) (2 ^ w κ) (pure (e₀ κ)) (decode κ) A)
      W (t κ) (LWEFamily.typedAdversary m n l w (lweEncryptZeroNoiseAttack n l w e₀) κ)) : ℝ) ≤
      ((2 : ℝ) ^ l κ)⁻¹ + (2 ^ w κ : ℝ) ^ n κ * ((2 : ℝ) ^ l κ)⁻¹ := by
    exact_mod_cast strongReuseIdealGame_lweEncryptZeroNoiseAttack_le κ hw e₀ t W decode
  rw [Game.coe_advantage, hreal, NNReal.coe_one]
  exact ((sub_le_sub_left hideal 1).trans (le_abs_self _)).trans' (by ring_nf; rfl)

end EncryptBoundary

end Cslib.Crypto.FuzzyExtractor
