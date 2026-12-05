/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate
public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Concrete Security Games and Attacks for Symmetric Bivariate Shamir Sharing

This module packages the exact-`PMF` privacy and pairwise-consistency properties from
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate` into resource-indexed
`Game.IndistinguishableWithin` and `Game.SuccWithin` bounds over arbitrary resource predicates
`Within`, paired with matching concrete sharpness attacks:

1. **Concrete `t`-threshold sub-share privacy & `(t + 1)`-party recovery break:**
   - `symBivarPrivacy_indistinguishableWithin` and
     `symBivarPrivacy_unconditioned_indistinguishableWithin` establish `0`-error concrete
     indistinguishability of sub-share polynomial views `{rowPoly (params.point i) : i ∈ T}`
     whenever `(T n).card ≤ (params n).threshold`.
   - `symBivarReconstructDistinguisher` achieves exact advantage `= 1` whenever
     `(params n₀).threshold + 1 ≤ (T n₀).card` and `s₀ n₀ ≠ s₁ n₀`
     (`not_symBivarPrivacy_indistinguishableWithin_lt`), and `symBivarReconstructGuesser`
     recovers the secret with probability `= 1` (`not_symBivarRecovery_succWithin_lt`).
2. **Concrete consistency soundness & sharp threshold / degree-check breaks:**
   - `bivarConsistency_succWithin` proves `0`-error soundness (`Game.SuccWithin`) against forged
     degree-`≤ t` missing-party polynomials when at least `t + 1` parties are pairwise consistent.
   - `bivarSmallSetEquivocationAttacker` (`not_bivarSmallSetBinding_succWithin_lt`) breaks global
     binding with probability `= 1` whenever `H.card ≤ t` via `nodalBivar`.
   - `bivarUncheckedDegreeAttacker` (`not_bivarUncheckedDegree_succWithin_lt`) breaks sub-share
     uniqueness with probability `= 1` even on `t + 1 ≤ H.card` when the degree-`≤ t` check on the
     claimed polynomial is omitted.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section PrivacyGames

variable {F Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]

/-- Distinguisher over the univariate sub-share polynomials observed by coalition `T n`. -/
abbrev BivarViewAdversary (F Party : ℕ → Type*) [∀ n, Semiring (F n)]
    (T : ∀ n, Finset (Party n)) :=
  ∀ n, (T n → _root_.Polynomial (F n)) → ProbComp Bool

/-- Concrete view game for `ofSecret (s n) r` restricted to coalition `T n`. -/
noncomputable def symBivarViewGame (params : ∀ n, Params (F n) (Party n))
    (T : ∀ n, Finset (Party n)) (s : ∀ n, F n)
    (D : BivarViewAdversary F Party T) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold)).bind fun r =>
    ProbComp.eval (D n fun i => (ofSecret (s n) r).rowPoly ((params n).point i))

/-- Concrete view game for an unconditioned uniform symmetric bivariate polynomial restricted
to `T n`. -/
noncomputable def symBivarUncondViewGame (params : ∀ n, Params (F n) (Party n))
    (T : ∀ n, Finset (Party n)) (D : BivarViewAdversary F Party T) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (SymBivarPoly (F n) (params n).threshold)).bind fun P =>
    ProbComp.eval (D n fun i => P.rowPoly ((params n).point i))

/-- **Concrete `t`-threshold sub-share privacy:** any coalition of size at most
`(params n).threshold` has `0` distinguishing advantage between `s₀` and `s₁` over arbitrary
`{Within}`. -/
theorem symBivarPrivacy_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n))
    (hT : ∀ n, (T n).card ≤ (params n).threshold) (s₀ s₁ : ∀ n, F n)
    (Within : ℕ → Resource → BivarViewAdversary F Party T → Prop) :
    Game.IndistinguishableWithin (symBivarViewGame params T s₀)
      (symBivarViewGame params T s₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : symBivarViewGame params T s₀ D n = symBivarViewGame params T s₁ D n := by
    have hrewrite : ∀ s : ∀ n, F n,
        symBivarViewGame params T s D n =
          ((PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold)).map
            (fun r (i : T n) => (ofSecret (s n) r).rowPoly ((params n).point i))).bind
            (fun v => ProbComp.eval (D n v)) := fun s =>
      (PMF.bind_map (PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold))
        (fun r (i : T n) => (ofSecret (s n) r).rowPoly ((params n).point i))
        (fun v => ProbComp.eval (D n v))).symm
    rw [hrewrite s₀, hrewrite s₁,
      uniformOfFintype_map_rowPoly_eq (params n) (T n) (hT n) (s₀ n) (s₁ n)]
  rw [hdist, Game.advantage_self]

/-- **Concrete unconditioned marginal equivalence:** for `|T n| ≤ (params n).threshold`, the
conditioned view game has `0` distinguishing advantage against an unconditioned uniform symmetric
bivariate polynomial over arbitrary `{Within}`. -/
theorem symBivarPrivacy_unconditioned_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n))
    (hT : ∀ n, (T n).card ≤ (params n).threshold) (s : ∀ n, F n)
    (Within : ℕ → Resource → BivarViewAdversary F Party T → Prop) :
    Game.IndistinguishableWithin (symBivarViewGame params T s)
      (symBivarUncondViewGame params T) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : symBivarViewGame params T s D n = symBivarUncondViewGame params T D n := by
    have h1 :
        symBivarViewGame params T s D n =
          ((PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold)).map
            (fun r (i : T n) => (ofSecret (s n) r).rowPoly ((params n).point i))).bind
            (fun v => ProbComp.eval (D n v)) :=
      (PMF.bind_map (PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold))
        (fun r (i : T n) => (ofSecret (s n) r).rowPoly ((params n).point i))
        (fun v => ProbComp.eval (D n v))).symm
    have h2 :
        symBivarUncondViewGame params T D n =
          ((PMF.uniformOfFintype (SymBivarPoly (F n) (params n).threshold)).map
            (fun P (i : T n) => P.rowPoly ((params n).point i))).bind
            (fun v => ProbComp.eval (D n v)) :=
      (PMF.bind_map (PMF.uniformOfFintype (SymBivarPoly (F n) (params n).threshold))
        (fun P (i : T n) => P.rowPoly ((params n).point i))
        (fun v => ProbComp.eval (D n v))).symm
    rw [h1, h2, uniformOfFintype_map_rowPoly_eq_unconditioned (params n) (T n) (hT n) (s n)]
  rw [hdist, Game.advantage_self]

/-- Deterministic `(t + 1)`-party distinguisher reconstructing the secret from row constant
terms. -/
noncomputable def symBivarReconstructDistinguisher [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n))
    (s₀ : ∀ n, F n) : BivarViewAdversary F Party T :=
  fun n v =>
    pure (decide (reconstruct (params n) (T n) (fun i => (v i).eval 0) = s₀ n))

private theorem eval_zero_ofSecret_eq_reconstruct {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) {T : Finset Party} (hT : params.threshold + 1 ≤ T.card) (s : F)
    (r : SymBivarRandomness F params.threshold) :
    reconstruct params T (fun i : T => ((ofSecret s r).rowPoly (params.point i)).eval 0) = s := by
  have hsh :
      (fun i : T => ((ofSecret s r).rowPoly (params.point i)).eval 0) =
        fun i : T => share params (fun j => (ofSecret s r).coeff 0 j.succ) s i := by
    ext i
    have h := rowPoly_eval_zero_eq_share params (ofSecret s r) i
    rwa [secret_ofSecret] at h
  rw [hsh]
  exact reconstruct_share_eq_secret params _ s hT

theorem symBivarViewGame_reconstruct_eq_pure [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n))
    (s₀ s : ∀ n, F n) {n : ℕ} (hT : (params n).threshold + 1 ≤ (T n).card) :
    symBivarViewGame params T s (symBivarReconstructDistinguisher params T s₀) n =
      PMF.pure (decide (s n = s₀ n)) := by
  simp only [symBivarViewGame, symBivarReconstructDistinguisher, ProbComp.eval_pure]
  have hfun :
      (fun r : SymBivarRandomness (F n) (params n).threshold =>
        PMF.pure (decide (reconstruct (params n) (T n)
          (fun i => ((ofSecret (s n) r).rowPoly ((params n).point i)).eval 0) = s₀ n))) =
        fun _ => PMF.pure (decide (s n = s₀ n)) := by
    funext r
    rw [eval_zero_ofSecret_eq_reconstruct (params n) hT (s n) r]
  rw [hfun, PMF.bind_const]

/-- Advantage of `symBivarReconstructDistinguisher` equals `1` whenever `(T n).card ≥ t + 1` and
`s₀ n ≠ s₁ n`. -/
theorem advantage_symBivarReconstruct [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n))
    (s₀ s₁ : ∀ n, F n) {n : ℕ} (hT : (params n).threshold + 1 ≤ (T n).card)
    (hne : s₀ n ≠ s₁ n) :
    Game.advantage
      (symBivarViewGame params T s₀ (symBivarReconstructDistinguisher params T s₀) n)
      (symBivarViewGame params T s₁ (symBivarReconstructDistinguisher params T s₀) n) = 1 := by
  rw [symBivarViewGame_reconstruct_eq_pure params T s₀ s₀ hT,
    symBivarViewGame_reconstruct_eq_pure params T s₀ s₁ hT,
    decide_eq_true rfl, decide_eq_false hne.symm]
  simp [Game.advantage, Game.succProbability]

/-- **Threshold sharpness break (`= 1` advantage):** when an adversary within `Within` controls
`t + 1` parties at `n₀` and `s₀ n₀ ≠ s₁ n₀`, `Game.IndistinguishableWithin` fails below `1`. -/
theorem not_symBivarPrivacy_indistinguishableWithin_lt {Resource : Type*}
    [∀ n, DecidableEq (F n)] (params : ∀ n, Params (F n) (Party n))
    (T : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, F n)
    (Within : ℕ → Resource → BivarViewAdversary F Party T → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (symBivarReconstructDistinguisher params T s₀))
    (hT : (params n₀).threshold + 1 ≤ (T n₀).card) (hne : s₀ n₀ ≠ s₁ n₀)
    (hε : ε n₀ res < 1) :
    ¬ Game.IndistinguishableWithin (symBivarViewGame params T s₀)
      (symBivarViewGame params T s₁) Within ε := by
  intro h
  have hle := h n₀ res _ hw
  rw [advantage_symBivarReconstruct params T s₀ s₁ hT hne] at hle
  exact hε.not_ge hle

/-- Adversary attempting to recover the exact bivariate secret `s n` from `T n`'s row
polynomials. -/
abbrev BivarRecoveryAdversary (F Party : ℕ → Type*) [∀ n, Semiring (F n)]
    (T : ∀ n, Finset (Party n)) :=
  ∀ n, (T n → _root_.Polynomial (F n)) → ProbComp (F n)

/-- Concrete secret-recovery game: `A` wins iff it outputs `s n` given `T n`'s row polynomials. -/
noncomputable def symBivarRecoveryGame [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n)) (s : ∀ n, F n)
    (A : BivarRecoveryAdversary F Party T) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold)).bind fun r =>
    (ProbComp.eval (A n fun i => (ofSecret (s n) r).rowPoly ((params n).point i))).map
      fun guess => decide (guess = s n)

/-- Honest/colluding `(t + 1)`-party Lagrange secret guesser. -/
noncomputable def symBivarReconstructGuesser (params : ∀ n, Params (F n) (Party n))
    (T : ∀ n, Finset (Party n)) : BivarRecoveryAdversary F Party T :=
  fun n v => pure (reconstruct (params n) (T n) fun i => (v i).eval 0)

/-- **Probability-`1` secret recovery:** whenever `(T n₀).card ≥ t + 1`,
`symBivarReconstructGuesser` recovers `s n₀` with probability `1`, refuting any `SuccWithin` bound
below `1`. -/
theorem not_symBivarRecovery_succWithin_lt {Resource : Type*} [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n)) (s : ∀ n, F n)
    (Within : ℕ → Resource → BivarRecoveryAdversary F Party T → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (symBivarReconstructGuesser params T))
    (hT : (params n₀).threshold + 1 ≤ (T n₀).card) (hε : ε n₀ res < 1) :
    ¬ Game.SuccWithin (symBivarRecoveryGame params T s) Within ε := by
  intro h
  have hle := h n₀ res _ hw
  have hgame :
      symBivarRecoveryGame params T s (symBivarReconstructGuesser params T) n₀ =
        PMF.pure true := by
    simp only [symBivarRecoveryGame, symBivarReconstructGuesser, ProbComp.eval_pure, PMF.pure_map]
    have hfun :
        (fun r : SymBivarRandomness (F n₀) (params n₀).threshold =>
          PMF.pure (decide (reconstruct (params n₀) (T n₀)
            (fun i => ((ofSecret (s n₀) r).rowPoly ((params n₀).point i)).eval 0) = s n₀))) =
          fun _ => PMF.pure true := by
      funext r
      rw [eval_zero_ofSecret_eq_reconstruct (params n₀) hT (s n₀) r, decide_eq_true rfl]
    rw [hfun, PMF.bind_const]
  rw [hgame] at hle
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact hε.not_ge hle

end PrivacyGames

section ConsistencyGames

variable {F Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (Party n)]

/-- Cheating-dealer adversary outputting row polynomials `f`, target party `k`, and a claimed
sub-share polynomial `g_claim`. -/
abbrev BivarConsistencyAdversary (F Party : ℕ → Type*) [∀ n, Field (F n)] :=
  ∀ n, ProbComp ((Party n → _root_.Polynomial (F n)) × Party n × _root_.Polynomial (F n))

private noncomputable def evalConsistencyBool {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (H : Finset Party) (checkDeg : Bool)
    (fg : (Party → _root_.Polynomial F) × Party × _root_.Polynomial F) : Bool :=
  open scoped Classical in
  let f := fg.fst
  let k := fg.snd.fst
  let g := fg.snd.snd
  decide
    ((∀ i ∈ H, (f i).natDegree ≤ params.threshold) ∧
     (∀ i ∈ H, ∀ j ∈ H, (f i).eval (params.point j) = (f j).eval (params.point i)) ∧
     (checkDeg = false ∨ g.natDegree ≤ params.threshold) ∧
     (∀ i ∈ H, g.eval (params.point i) = (f i).eval (params.point k)) ∧
     g ≠ _root_.Lagrange.interpolate H params.point (fun i => (f i).eval (params.point k)))

/-- Concrete consistency-soundness game: the adversary wins iff `f` passes degree-`≤ t` and
pairwise checks on `H n`, and `g` has degree `≤ t` and agrees with `f` on `H n`, yet differs from
the recovered polynomial `Lagrange.interpolate (H n) point (fun i => (f i).eval (point k))`. -/
noncomputable def bivarConsistencyGame (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) (A : BivarConsistencyAdversary F Party) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).map (evalConsistencyBool (params n) (H n) true)

/-- **Concrete `0`-error consistency soundness:** whenever `(params n).threshold + 1 ≤ (H n).card`,
no adversary can forge an inconsistent degree-`≤ t` sub-share polynomial matching `H n`. -/
theorem bivarConsistency_succWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (H : ∀ n, Finset (Party n))
    (hH : ∀ n, (params n).threshold + 1 ≤ (H n).card)
    (Within : ℕ → Resource → BivarConsistencyAdversary F Party → Prop) :
    Game.SuccWithin (bivarConsistencyGame params H) Within (fun _ _ => 0) := by
  intro n _ A _
  classical
  have hfalse : ∀ fg, evalConsistencyBool (params n) (H n) true fg = false := by
    rintro ⟨f, k, g⟩
    unfold evalConsistencyBool
    rw [decide_eq_false_iff_not]
    rintro ⟨hdeg, hcons, hcheck, hagree, hne⟩
    have hgdeg : g.natDegree ≤ (params n).threshold := hcheck.resolve_left (by decide)
    obtain ⟨P, hP, _⟩ := existsUnique_of_pairwiseConsistent (params n).threshold
      ((params n).point_injective.injOn) (hH n) f hdeg hcons
    have hProw : P.rowPoly ((params n).point k) =
        _root_.Lagrange.interpolate (H n) (params n).point
          (fun i => (f i).eval ((params n).point k)) :=
      rowPoly_eq_lagrange_interpolate P ((params n).point_injective.injOn) (hH n) f hP k
    have hg_lt : g.degree < (H n).card :=
      _root_.Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hgdeg (hH n)))
    have hg_eq : g = P.rowPoly ((params n).point k) := by
      rw [_root_.Lagrange.eq_interpolate ((params n).point_injective.injOn) hg_lt, hProw]
      exact _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ hagree
    exact hne (hg_eq.trans hProw)
  have hmap : bivarConsistencyGame params H A n = PMF.pure false := by
    change PMF.map (evalConsistencyBool (params n) (H n) true) (ProbComp.eval (A n)) =
      PMF.pure false
    rw [show evalConsistencyBool (params n) (H n) true = Function.const _ false from funext hfalse,
      PMF.map_const]
  rw [hmap]
  simp [Game.succProbability]

/-- Consistency game with the degree check on `g` omitted. -/
noncomputable def bivarUncheckedDegreeGame (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) (A : BivarConsistencyAdversary F Party) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).map (evalConsistencyBool (params n) (H n) false)

/-- Explicit attack outputting `f = 0` and `g = nodal (H n) point` when `g.natDegree` is
unchecked. -/
noncomputable def bivarUncheckedDegreeAttacker (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) (k : ∀ n, Party n) : BivarConsistencyAdversary F Party :=
  fun n =>
    open scoped Classical in
    pure (0, k n, _root_.Lagrange.nodal (H n) (params n).point)

/-- **Unchecked-degree attack (`= 1` win):** omitting the degree bound on `g` lets
`bivarUncheckedDegreeAttacker` forge a non-zero polynomial matching zero shares on `H n₀`. -/
theorem not_bivarUncheckedDegree_succWithin_lt {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (H : ∀ n, Finset (Party n)) (k : ∀ n, Party n)
    (Within : ℕ → Resource → BivarConsistencyAdversary F Party → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (bivarUncheckedDegreeAttacker params H k)) (hε : ε n₀ res < 1) :
    ¬ Game.SuccWithin (bivarUncheckedDegreeGame params H) Within ε := by
  intro h
  have hle := h n₀ res _ hw
  classical
  have heval_true :
      evalConsistencyBool (params n₀) (H n₀) false
        (0, k n₀, _root_.Lagrange.nodal (H n₀) (params n₀).point) = true := by
    unfold evalConsistencyBool
    rw [decide_eq_true_iff]
    refine ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, Or.inl rfl, ?_, ?_⟩
    · intro i hi
      simp [_root_.Lagrange.eval_nodal_at_node hi]
    · have hnodal0 :
          (_root_.Lagrange.nodal (H n₀) (params n₀).point).eval 0 ≠ 0 := by
        simp only [_root_.Lagrange.eval_nodal, zero_sub, Finset.prod_ne_zero_iff]
        intro i _
        exact neg_ne_zero.mpr ((params n₀).point_nonzero i)
      intro heq
      have h0 :
          (_root_.Lagrange.nodal (H n₀) (params n₀).point).eval 0 = 0 := by
        dsimp only at heq
        rw [heq]
        simp [_root_.Lagrange.interpolate_apply]
      exact hnodal0 h0
  have hgame : bivarUncheckedDegreeGame params H (bivarUncheckedDegreeAttacker params H k) n₀ =
      PMF.pure true := by
    dsimp only [bivarUncheckedDegreeGame, bivarUncheckedDegreeAttacker]
    rw [ProbComp.eval_pure, PMF.pure_map, heval_true]
  rw [hgame] at hle
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact hε.not_ge hle

/-- Normalized symmetric bivariate polynomial vanishing on `H`'s rows whenever `H.card ≤ t` yet
having secret `1`. -/
noncomputable def nodalBivar {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (H : Finset Party) : SymBivarPoly F params.threshold :=
  open scoped Classical in
  let v₀ : _root_.Polynomial F := _root_.Lagrange.nodal H params.point
  let v : _root_.Polynomial F := (v₀.eval 0)⁻¹ • v₀
  { coeff := fun a b => v.coeff a.val * v.coeff b.val
    symm := fun _ _ => mul_comm _ _ }

private theorem nodalBivar_secret {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (H : Finset Party) :
    (nodalBivar params H).secret = 1 := by
  classical
  let v₀ : _root_.Polynomial F := _root_.Lagrange.nodal H params.point
  have hv0 : v₀.eval 0 ≠ 0 := by
    simp only [v₀, _root_.Lagrange.eval_nodal, zero_sub, Finset.prod_ne_zero_iff]
    intro i _
    exact neg_ne_zero.mpr (params.point_nonzero i)
  change ((v₀.eval 0)⁻¹ • v₀).coeff 0 * ((v₀.eval 0)⁻¹ • v₀).coeff 0 = 1
  rw [_root_.Polynomial.coeff_zero_eq_eval_zero, _root_.Polynomial.eval_smul, smul_eq_mul,
    inv_mul_cancel₀ hv0, mul_one]

private theorem nodalBivar_rowPoly_eq_zero {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) {H : Finset Party} (hH : H.card ≤ params.threshold)
    {i : Party} (hi : i ∈ H) :
    (nodalBivar params H).rowPoly (params.point i) = 0 := by
  classical
  let v₀ : _root_.Polynomial F := _root_.Lagrange.nodal H params.point
  let v : _root_.Polynomial F := (v₀.eval 0)⁻¹ • v₀
  have hv_deg : v.natDegree ≤ params.threshold :=
    ((_root_.Polynomial.natDegree_smul_le _ _).trans
      (_root_.Lagrange.natDegree_nodal (s := H) (v := params.point)).le).trans hH
  have hv_eval : v.eval (params.point i) = 0 := by
    simp only [v, v₀, _root_.Polynomial.eval_smul, smul_eq_mul,
      _root_.Lagrange.eval_nodal_at_node hi, mul_zero]
  ext k
  rw [coeff_rowPoly, _root_.Polynomial.coeff_zero]
  split_ifs with hk
  · change ∑ a : Fin (params.threshold + 1),
        v.coeff a.val * v.coeff k * (params.point i) ^ a.val = 0
    have hpull :
        ∑ a : Fin (params.threshold + 1), v.coeff a.val * v.coeff k * (params.point i) ^ a.val =
          v.coeff k *
            ∑ a : Fin (params.threshold + 1), v.coeff a.val * (params.point i) ^ a.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hpull, Fin.sum_univ_eq_sum_range (fun a => v.coeff a * (params.point i) ^ a),
      ← _root_.Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hv_deg), hv_eval, mul_zero]
  · rfl

/-- Adversary outputting two symmetric bivariate polynomials to test global binding on `H`. -/
abbrev BivarEquivocationAdversary (params : ∀ n, Params (F n) (Party n)) :=
  ∀ n, ProbComp (SymBivarPoly (F n) (params n).threshold × SymBivarPoly (F n) (params n).threshold)

/-- Global-binding equivocation game on subset `H`: wins iff `P₁` and `P₂` induce identical row
polynomials on `H n` yet encode distinct secrets. -/
noncomputable def bivarSmallSetEquivocationGame (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) (A : BivarEquivocationAdversary params) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).map fun P₁₂ =>
    @decide
      ((∀ i ∈ H n,
          P₁₂.fst.rowPoly ((params n).point i) = P₁₂.snd.rowPoly ((params n).point i)) ∧
       P₁₂.fst.secret ≠ P₁₂.snd.secret)
      (Classical.propDecidable _)

/-- Explicit small-set equivocation attacker returning `(0, nodalBivar (params n) (H n))`. -/
noncomputable def bivarSmallSetEquivocationAttacker (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) : BivarEquivocationAdversary params :=
  fun n => pure (0, nodalBivar (params n) (H n))

/-- **Small-set equivocation break (`|H n₀| ≤ t`):** whenever fewer than `t + 1` parties are
checked, `bivarSmallSetEquivocationAttacker` breaks secret binding with probability `1`. -/
theorem not_bivarSmallSetBinding_succWithin_lt {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (H : ∀ n, Finset (Party n))
    (Within : ℕ → Resource → BivarEquivocationAdversary params → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (res : Resource)
    (hw : Within n₀ res (bivarSmallSetEquivocationAttacker params H))
    (hH : (H n₀).card ≤ (params n₀).threshold) (hε : ε n₀ res < 1) :
    ¬ Game.SuccWithin (bivarSmallSetEquivocationGame params H) Within ε := by
  intro h
  have hle := h n₀ res _ hw
  classical
  have hcond :
      (∀ i ∈ H n₀,
        (0 : SymBivarPoly (F n₀) (params n₀).threshold).rowPoly ((params n₀).point i) =
          (nodalBivar (params n₀) (H n₀)).rowPoly ((params n₀).point i)) ∧
      (0 : SymBivarPoly (F n₀) (params n₀).threshold).secret ≠
        (nodalBivar (params n₀) (H n₀)).secret := by
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [rowPoly_zero, nodalBivar_rowPoly_eq_zero (params n₀) hH hi]
    · rw [secret_zero, nodalBivar_secret]
      exact zero_ne_one
  have hgame :
      bivarSmallSetEquivocationGame params H (bivarSmallSetEquivocationAttacker params H) n₀ =
        PMF.pure true := by
    dsimp only [bivarSmallSetEquivocationGame, bivarSmallSetEquivocationAttacker]
    rw [ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) hcond)
  rw [hgame] at hle
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact hε.not_ge hle

end ConsistencyGames

end Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly
