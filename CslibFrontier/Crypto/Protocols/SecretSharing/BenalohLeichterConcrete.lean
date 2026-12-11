/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichter
public import CslibFrontier.Languages.Probabilistic.QueriesWith
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Resource-Indexed Security and Separations for Benaloh–Leichter Secret Sharing

This module lifts the Benaloh–Leichter monotone-formula sharing scheme in
`CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichter` to resource-indexed concrete
security theorems (`Game.IndistinguishableWithin`, `Game.SuccWithin`), exact randomness and
share-tree cardinalities, and computable distinguisher separations:

* **Exact randomness and share-tree budgets:** `sampleRandomness` and `sampleShares` draw
  exactly `F.numAnd` uniform elements from `G` (`isQueryBounded_sampleRandomness`,
  `length_queriesWith_sampleRandomness`, `isQueryBounded_sampleShares`), inducing
  `PMF.uniformOfFintype (Randomness G F)` and `(uniformScheme F G).shareDist` /
  `(uniformScheme F G).viewDist` (`eval_sampleRandomness`, `eval_sampleShares`,
  `eval_map_restrict_sampleShares`). Coalition views have cardinality
  `|G| ^ ∑ p ∈ S, F.partyLeafCount p ≤ |G| ^ F.leafSize` (`card_coalitionView`,
  `card_coalitionView_le`, `card_coalitionView_le_of_isReadOnce`).
* **Concrete reconstruction and failure (`Game.SuccWithin`):**
  * `reconstructError_succWithin` proves `0`-error reconstruction (`reconstruct? = some secret`)
    against every randomness/secret distribution whenever `F.eval (fun i => decide (i ∈ S)) = true`,
    whereas `reconstructErrorGame` succeeds with probability `1` when `F.eval = false`
    (`succProbability_reconstructErrorGame_of_eval_false`), and `reconstructSome_succWithin` proves
    that no unauthorized view distribution ever causes `reconstruct?` to return `some`.
  * `predict_succWithin` bounds uniform-secret guessing by `|G|⁻¹` whenever `F.eval = false` and
    `P ∈ (scheme F G).sources`, while computable `reconstructGuesser` achieves probability `1` when
    `F.eval = true` (`succProbability_predictGame_reconstructGuesser`), refuting `< 1` bounds via
    `Game.SuccWithin.not_of_lt`.
* **Concrete view indistinguishability (`Game.IndistinguishableWithin`) and separations:**
  * `view_indistinguishableWithin` proves `0`-error view indistinguishability for unauthorized
    coalitions (`F.eval = false`) over arbitrary `{Resource : Type*}` and `Within`.
  * `jointSecretView_indistinguishableWithin` extends `0`-error privacy to distinguishing
    `(s, view(s))` from `(s, view(0))` for uniform `s`.
  * Computable distinguishers `reconstructTest` and `reconstructPairTest` attain exact advantage `1`
    on distinct secrets (`advantage_viewGame_reconstructTest`) and exact advantage `1 - |G|⁻¹` on
    joint uniform-secret views (`advantage_jointSecretViewGame_reconstructPairTest`) whenever
    `F.eval = true`, enabling direct `< 1` / `< 1 - |G|⁻¹` refutations via
    `Game.IndistinguishableWithin.not_of_lt`.

All security bounds are information-theoretic and hold for arbitrary resource predicates `Within`
without machine running-time certificates; `IsQueryBounded` counts `unifSpec` uniform-sampling
draws.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.randomnessNonempty`: inhabitedness of
  randomness trees over any nonempty secret group.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.sampleRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.sampleShares`: exact-coin `ProbComp`
  randomness and share samplers.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstructErrorGame`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstructSomeGame`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.predictGame`: concrete reconstruction-error,
  partial-output, and secret-prediction games.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstructGuesser`: computable `ProbComp`
  reconstructor achieving prediction probability `1` on authorized sets.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.viewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.jointSecretViewGame`: concrete view and
  joint secret-view games.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstructTest`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstructPairTest`: computable `ProbComp`
  distinguishers attaining advantages `1` and `1 - |G|⁻¹`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.isQueryBounded_sampleRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.length_queriesWith_sampleRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.isQueryBounded_sampleShares`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.card_coalitionView`: exact `F.numAnd`
  sampling budgets and coalition view cardinalities.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstructError_succWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstructSome_succWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.predict_succWithin`: `Game.SuccWithin`
  bounds for reconstruction and secret unpredictability.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.view_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.jointSecretView_indistinguishableWithin`:
  `0`-error `Game.IndistinguishableWithin` privacy bounds over arbitrary `Within`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.advantage_viewGame_reconstructTest`,
  `BenalohLeichter.advantage_jointSecretViewGame_reconstructPairTest`:
  sharp `1` and `1 - |G|⁻¹` separations for authorized coalitions.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter

open Cslib Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

section RandomnessAndShareBudgets

universe u

variable {n : ℕ}

instance randomnessNonempty {G : Type u} [Nonempty G] :
    (F : PosFormula n) → Nonempty (Randomness G F)
  | .var _ => ⟨PUnit.unit⟩
  | .and L R =>
      letI := randomnessNonempty (G := G) L
      letI := randomnessNonempty (G := G) R
      ⟨(Classical.arbitrary G, Classical.arbitrary _, Classical.arbitrary _)⟩
  | .or L R =>
      letI := randomnessNonempty (G := G) L
      letI := randomnessNonempty (G := G) R
      ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩

/-- Recursive `ProbComp` sampler drawing `F.numAnd` independent uniform elements of `G` matching
`Randomness G F`. -/
@[expose] noncomputable def sampleRandomness (G : Type) [Fintype G] [Nonempty G] :
    (F : PosFormula n) → ProbComp (Randomness G F)
  | .var _ => pure PUnit.unit
  | .and L R => do
      let g ← ProbComp.uniform G
      let rL ← sampleRandomness G L
      let rR ← sampleRandomness G R
      return (g, rL, rR)
  | .or L R => do
      let rL ← sampleRandomness G L
      let rR ← sampleRandomness G R
      return (rL, rR)

/-- `sampleRandomness G F` makes at most `F.numAnd` `unifSpec` uniform-sampling calls on every
path. -/
theorem isQueryBounded_sampleRandomness (G : Type) [Fintype G] [Nonempty G] :
    ∀ F : PosFormula n, (sampleRandomness G F).IsQueryBounded F.numAnd
  | .var _ => OracleComp.IsCostBounded.pure PUnit.unit 0
  | .and L R => by
      have hg : (ProbComp.uniform G).IsQueryBounded 1 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
      have hL := isQueryBounded_sampleRandomness G L
      have hR := isQueryBounded_sampleRandomness G R
      refine (hg.bind fun _ => hL.bind fun _ =>
        hR.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
      rw [PosFormula.numAnd_and]
      omega
  | .or L R => by
      have hL := isQueryBounded_sampleRandomness G L
      have hR := isQueryBounded_sampleRandomness G R
      refine (hL.bind fun _ => hR.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
      rw [PosFormula.numAnd_or]
      omega

/-- Every deterministic run of `sampleRandomness G F` uses exactly `F.numAnd` `unifSpec`
draws. -/
theorem length_queriesWith_sampleRandomness (G : Type) [Fintype G] [Nonempty G]
    (ans : (q : ℕ) → unifSpec q) :
    ∀ F : PosFormula n, (OracleComp.queriesWith ans (sampleRandomness G F)).length = F.numAnd
  | .var _ => rfl
  | .and L R => by
      have hg : (OracleComp.queriesWith ans (ProbComp.uniform G)).length = 1 := by
        rw [ProbComp.uniform, ← PFunctor.FreeM.bind_pure_comp, PFunctor.FreeM.bind_eq_bind,
          OracleComp.queriesWith_bind, ProbComp.unifFin, OracleComp.queriesWith_query]
        simp
      rw [sampleRandomness]
      change (OracleComp.queriesWith ans
        (ProbComp.uniform G >>= fun g => sampleRandomness G L >>= fun rL =>
          sampleRandomness G R >>= fun rR => pure (g, rL, rR))).length = (L.and R).numAnd
      rw [OracleComp.queriesWith_bind, List.length_append, hg]
      set g := OracleComp.interpret (m := Id) ans (ProbComp.uniform G)
      rw [OracleComp.queriesWith_bind, List.length_append,
        length_queriesWith_sampleRandomness G ans L]
      rw [OracleComp.queriesWith_bind, List.length_append,
        length_queriesWith_sampleRandomness G ans R, OracleComp.queriesWith_pure,
        List.length_nil, PosFormula.numAnd_and]
      omega
  | .or L R => by
      rw [sampleRandomness]
      change (OracleComp.queriesWith ans
        (sampleRandomness G L >>= fun rL => sampleRandomness G R >>= fun rR =>
          pure (rL, rR))).length = (L.or R).numAnd
      rw [OracleComp.queriesWith_bind, List.length_append,
        length_queriesWith_sampleRandomness G ans L, OracleComp.queriesWith_bind,
        List.length_append, length_queriesWith_sampleRandomness G ans R,
        OracleComp.queriesWith_pure, List.length_nil, PosFormula.numAnd_or]
      omega

/-- `sampleRandomness G F` evaluates to `PMF.uniformOfFintype (Randomness G F)`. -/
theorem eval_sampleRandomness (G : Type) [Fintype G] [Nonempty G] :
    ∀ F : PosFormula n, ProbComp.eval (sampleRandomness G F) = PMF.uniformOfFintype (Randomness G F)
  | .var i => by
      ext r
      have h1 : (ProbComp.eval (sampleRandomness G (.var i))) r = 1 := by
        cases r
        exact PMF.pure_apply_self PUnit.unit
      rw [h1, PMF.uniformOfFintype_apply, card_randomness]
      simp
  | .and L R => by
      rw [sampleRandomness]
      change ProbComp.eval
        (ProbComp.uniform G >>= fun g => sampleRandomness G L >>= fun rL =>
          sampleRandomness G R >>= fun rR => pure (g, rL, rR)) =
        PMF.uniformOfFintype (Randomness G (L.and R))
      simp only [pmf_norm, ProbComp.eval_uniform, eval_sampleRandomness G L,
        eval_sampleRandomness G R]
      have hid : ∀ g : G,
          ((PMF.uniformOfFintype (Randomness G L)).bind fun rL =>
            (PMF.uniformOfFintype (Randomness G R)).bind fun rR =>
              PMF.pure (g, rL, rR)) =
            (PMF.uniformOfFintype (Randomness G L × Randomness G R)).bind
              (fun p => PMF.pure (g, p)) := fun g =>
        Probability.PMF.uniformOfFintype_bind_bind_equiv
          (Equiv.refl (Randomness G L × Randomness G R)) (fun p => PMF.pure (g, p))
      simp_rw [hid]
      have hprod :
          ((PMF.uniformOfFintype G).bind fun g =>
            (PMF.uniformOfFintype (Randomness G L × Randomness G R)).bind
              (fun p => PMF.pure (g, p))) =
            PMF.uniformOfFintype (G × Randomness G L × Randomness G R) :=
        (Probability.PMF.uniformOfFintype_bind_bind_equiv
          (Equiv.refl (G × Randomness G L × Randomness G R)) PMF.pure).trans (PMF.bind_pure _)
      refine hprod.trans ?_
      congr 1
      exact Subsingleton.elim _ _
  | .or L R => by
      rw [sampleRandomness]
      change ProbComp.eval
        (sampleRandomness G L >>= fun rL => sampleRandomness G R >>= fun rR =>
          pure (rL, rR)) = PMF.uniformOfFintype (Randomness G (L.or R))
      simp only [pmf_norm, eval_sampleRandomness G L, eval_sampleRandomness G R]
      have hprod :
          ((PMF.uniformOfFintype (Randomness G L)).bind fun rL =>
            (PMF.uniformOfFintype (Randomness G R)).bind fun rR => PMF.pure (rL, rR)) =
            PMF.uniformOfFintype (Randomness G L × Randomness G R) :=
        (Probability.PMF.uniformOfFintype_bind_bind_equiv
          (Equiv.refl (Randomness G L × Randomness G R)) PMF.pure).trans (PMF.bind_pure _)
      refine hprod.trans ?_
      congr 1
      exact Subsingleton.elim _ _

/-- `ProbComp` sharing sampler drawing `F.numAnd` uniform elements of `G` and computing every
party's share tree. -/
@[expose] noncomputable def sampleShares (G : Type) [AddCommGroup G] [Fintype G]
    (F : PosFormula n) (secret : G) : ProbComp ((p : Fin n) → Share G p F) :=
  (share (F := F) · secret) <$> sampleRandomness G F

/-- `sampleShares G F secret` makes at most `F.numAnd` uniform-sampling calls. -/
theorem isQueryBounded_sampleShares (G : Type) [AddCommGroup G] [Fintype G]
    (F : PosFormula n) (secret : G) :
    (sampleShares G F secret).IsQueryBounded F.numAnd :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_sampleRandomness G F)

/-- `sampleShares G F secret` induces `(uniformScheme F G).shareDist` under uniform
randomness. -/
theorem eval_sampleShares (G : Type) [AddCommGroup G] [Fintype G]
    (F : PosFormula n) (secret : G) :
    ProbComp.eval (sampleShares G F secret) =
      (uniformScheme F G).shareDist (PMF.uniformOfFintype (Randomness G F)) secret := by
  rw [sampleShares, ProbComp.eval_map, eval_sampleRandomness]
  rfl

/-- Restricting `sampleShares G F secret` to coalition `S` matches
`(uniformScheme F G).viewDist`. -/
theorem eval_map_restrict_sampleShares (G : Type) [AddCommGroup G] [Fintype G]
    (F : PosFormula n) (S : Finset (Fin n)) (secret : G) :
    ProbComp.eval (S.restrict <$> sampleShares G F secret) =
      (uniformScheme F G).viewDist (PMF.uniformOfFintype (Randomness G F)) S secret := by
  rw [ProbComp.eval_map, eval_sampleShares, ← AccessScheme.viewDist_eq_map_shareDist]

/-- Exact cardinality of coalition `S`'s share view over finite `G`:
`|G| ^ ∑ p ∈ S, F.partyLeafCount p`. -/
theorem card_coalitionView (G : Type u) [Fintype G] (F : PosFormula n) (S : Finset (Fin n)) :
    Fintype.card ((p : S) → Share G p.val F) = Fintype.card G ^ ∑ p ∈ S, F.partyLeafCount p := by
  rw [Fintype.card_pi]
  simp only [card_share, Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort S F.partyLeafCount]

/-- Coalition share-view cardinality is bounded by total share profile cardinality `|G| ^
F.leafSize`. -/
theorem card_coalitionView_le (G : Type u) [Fintype G] [Nonempty G] (F : PosFormula n)
    (S : Finset (Fin n)) :
    Fintype.card ((p : S) → Share G p.val F) ≤ Fintype.card G ^ F.leafSize := by
  rw [card_coalitionView]
  exact Nat.pow_le_pow_right Fintype.card_pos
    ((Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans_eq
      (PosFormula.sum_partyLeafCount F))

/-- Under a read-once formula, every party holds at most `|G|` shares and every coalition `S` holds
at most `|G| ^ S.card` shares. -/
theorem card_coalitionView_le_of_isReadOnce (G : Type u) [Fintype G] [Nonempty G]
    {F : PosFormula n} (hro : F.IsReadOnce) (S : Finset (Fin n)) :
    Fintype.card ((p : S) → Share G p.val F) ≤ Fintype.card G ^ S.card := by
  rw [card_coalitionView]
  refine Nat.pow_le_pow_right Fintype.card_pos ?_
  calc ∑ p ∈ S, F.partyLeafCount p
      ≤ ∑ _ ∈ S, 1 := Finset.sum_le_sum fun p _ => hro.partyLeafCount_le_one p
    _ = S.card := by simp

end RandomnessAndShareBudgets

section ConcreteReconstruction

variable {Resource : Type*} {n : ℕ → ℕ}

/-- Concrete reconstruction-error experiment: adversary `A κ` outputs `(r, secret)`, and the game
accepts (`true`) iff `reconstruct?` fails to recover `some secret` from `S κ`'s honest shares. -/
@[expose] noncomputable def reconstructErrorGame
    (F : ∀ κ, PosFormula (n κ)) (G : ℕ → Type) [∀ κ, AddCommGroup (G κ)]
    [∀ κ, DecidableEq (G κ)] (S : ∀ κ, Finset (Fin (n κ)))
    (A : ∀ κ, ProbComp (Randomness (G κ) (F κ) × G κ)) (κ : ℕ) : Game :=
  (ProbComp.eval (A κ)).map fun rs =>
    decide (reconstruct? (F κ) (S κ) (fun p => share rs.1 rs.2 p.val) ≠ some rs.2)

/-- **Concrete `0`-error reconstruction (`Game.SuccWithin`).** Whenever `(F κ).eval` is `true` on
`S κ`, every adversary's `(r, secret)` distribution incurs `0` reconstruction error over arbitrary
`{Resource : Type*}` and `Within`. -/
theorem reconstructError_succWithin
    (F : ∀ κ, PosFormula (n κ)) (G : ℕ → Type) [∀ κ, AddCommGroup (G κ)]
    [∀ κ, DecidableEq (G κ)] (S : ∀ κ, Finset (Fin (n κ)))
    (hS : ∀ κ, (F κ).eval (fun i => decide (i ∈ S κ)) = true)
    (Within : ℕ → Resource →
      (∀ _κ, ProbComp (Randomness (G _κ) (F _κ) × G _κ)) → Prop) :
    Game.SuccWithin (reconstructErrorGame F G S) Within (fun _ _ => 0) := by
  intro κ _ A _
  have hfalse : (fun rs : Randomness (G κ) (F κ) × G κ =>
      decide (reconstruct? (F κ) (S κ) (fun p => share rs.1 rs.2 p.val) ≠ some rs.2)) =
      Function.const _ false := funext fun rs => by
    simp [reconstruct?_share_of_eval_true (F κ) (S κ) (hS κ) rs.1 rs.2]
  have hpure : reconstructErrorGame F G S A κ = PMF.pure false := by
    rw [reconstructErrorGame, hfalse, PMF.map_const]
  rw [hpure]
  simp [Game.succProbability]

/-- On any unauthorized coalition (`F.eval = false`), `reconstruct?` returns `none`, so
`reconstructErrorGame` errs with probability `1` for every adversary `A κ`. -/
theorem succProbability_reconstructErrorGame_of_eval_false
    (F : ∀ κ, PosFormula (n κ)) (G : ℕ → Type) [∀ κ, AddCommGroup (G κ)]
    [∀ κ, DecidableEq (G κ)] (S : ∀ κ, Finset (Fin (n κ))) (κ : ℕ)
    (hS : (F κ).eval (fun i => decide (i ∈ S κ)) = false)
    (A : ∀ _κ, ProbComp (Randomness (G _κ) (F _κ) × G _κ)) :
    Game.succProbability (reconstructErrorGame F G S A κ) = 1 := by
  have htrue : (fun rs : Randomness (G κ) (F κ) × G κ =>
      decide (reconstruct? (F κ) (S κ) (fun p => share rs.1 rs.2 p.val) ≠ some rs.2)) =
      Function.const _ true := funext fun rs => by
    simp [reconstruct?_eq_none_of_eval_false (F κ) (S κ) hS]
  have hpure : reconstructErrorGame F G S A κ = PMF.pure true := by
    rw [reconstructErrorGame, htrue, PMF.map_const]
  rw [hpure]
  simp [Game.succProbability]

/-- Experiment testing whether a forged or sampled view `v` causes `reconstruct?` to return `some`
rather than `none`. -/
@[expose] noncomputable def reconstructSomeGame
    (F : ∀ κ, PosFormula (n κ)) (G : ℕ → Type) [∀ κ, AddCommGroup (G κ)]
    (S : ∀ κ, Finset (Fin (n κ)))
    (A : ∀ κ, ProbComp ((p : S κ) → Share (G κ) p.val (F κ))) (κ : ℕ) : Game :=
  (ProbComp.eval (A κ)).map fun v => (reconstruct? (F κ) (S κ) v).isSome

/-- **Unconditional unauthorized failure (`Game.SuccWithin`).** Whenever `F.eval = false`, even
arbitrary malicious views make `reconstruct?` return `none` (and `reconstruct` return `0`) with
`0`-probability of returning `some`. -/
theorem reconstructSome_succWithin
    (F : ∀ κ, PosFormula (n κ)) (G : ℕ → Type) [∀ κ, AddCommGroup (G κ)]
    (S : ∀ κ, Finset (Fin (n κ)))
    (hS : ∀ κ, (F κ).eval (fun i => decide (i ∈ S κ)) = false)
    (Within : ℕ → Resource →
      (∀ _κ, ProbComp ((p : S _κ) → Share (G _κ) p.val (F _κ))) → Prop) :
    Game.SuccWithin (reconstructSomeGame F G S) Within (fun _ _ => 0) := by
  intro κ _ A _
  have hfalse : (fun v : (p : S κ) → Share (G κ) p.val (F κ) =>
      (reconstruct? (F κ) (S κ) v).isSome) = Function.const _ false := funext fun v => by
    simp [reconstruct?_eq_none_of_eval_false (F κ) (S κ) (hS κ) v]
  have hpure : reconstructSomeGame F G S A κ = PMF.pure false := by
    rw [reconstructSomeGame, hfalse, PMF.map_const]
  rw [hpure]
  simp [Game.succProbability]

/-- Uniform-secret guessing game for Benaloh–Leichter sharing under randomness distribution `P κ`:
draw `s ← uniformOfFintype (G κ)`, sample `r ← P κ`, and pass `S κ`'s view to `A κ`. -/
@[expose] noncomputable def predictGame
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)]
    [∀ κ, Fintype (G κ)] [∀ κ, DecidableEq (G κ)]
    (P : ∀ κ, PMF (Randomness (G κ) (F κ))) (S : ∀ κ, Finset (Fin (n κ)))
    (A : ∀ κ, ((p : S κ) → Share (G κ) p.val (F κ)) → ProbComp (G κ)) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (G κ)).bind fun s =>
    ((P κ).map fun r (p : S κ) => share r s p.val).bind fun v =>
      (ProbComp.eval (A κ v)).map fun s' => decide (s' = s)

/-- **Concrete uniform-secret unpredictability (`Game.SuccWithin`).** Whenever `P κ` is
translation-invariant and `S κ` does not satisfy `F κ`, every predictor `A` guesses a uniform
secret with probability at most `|G κ|⁻¹` over arbitrary `Within`. -/
theorem predict_succWithin
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)]
    [∀ κ, Fintype (G κ)] [∀ κ, DecidableEq (G κ)]
    (P : ∀ κ, PMF (Randomness (G κ) (F κ)))
    (hP : ∀ κ, P κ ∈ (scheme (F κ) (G κ)).sources)
    (S : ∀ κ, Finset (Fin (n κ)))
    (hS : ∀ κ, (F κ).eval (fun i => decide (i ∈ S κ)) = false)
    (Within : ℕ → Resource →
      (∀ _κ, ((p : S _κ) → Share (G _κ) p.val (F _κ)) → ProbComp (G _κ)) → Prop) :
    Game.SuccWithin (predictGame F P S) Within (fun κ _ => (Fintype.card (G κ) : ℝ≥0)⁻¹) := by
  intro κ _ A _
  have hnot : ¬ (F κ).accessStructure.authorized (S κ) := by
    rw [PosFormula.authorized_accessStructure_iff, hS κ]
    decide
  have hview : ∀ s : G κ,
      ((P κ).map fun r (p : S κ) => share r s p.val) =
        (P κ).map fun r (p : S κ) => share r 0 p.val := fun s =>
    viewDist_eq_of_not_authorized (F κ) (hP κ) hnot s 0
  have hclose : ∀ s : G κ,
      CloseTo ((P κ).map fun r (p : S κ) => share r s p.val)
        ((P κ).map fun r (p : S κ) => share r 0 p.val) ((0 : ℝ≥0) : ℝ≥0∞) := fun s => by
    rw [hview s]
    exact CloseTo.refl _
  have hbound := Game.succProbability_uniform_bind_le_of_closeTo
    (fun s => (P κ).map fun r (p : S κ) => share r s p.val)
    ((P κ).map fun r (p : S κ) => share r 0 p.val)
    hclose
    (fun v => ProbComp.eval (A κ v))
  simpa only [predictGame, add_zero] using hbound

/-- Computable `ProbComp` secret reconstructor running `BenalohLeichter.reconstruct`. -/
@[expose] def reconstructGuesser (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type}
    [∀ κ, AddCommGroup (G κ)] (S : ∀ κ, Finset (Fin (n κ)))
    (κ : ℕ) (v : (p : S κ) → Share (G κ) p.val (F κ)) : ProbComp (G κ) :=
  pure (reconstruct (F κ) (S κ) v)

/-- **Threshold sharpness for prediction:** whenever `F.eval = true`, computable
`reconstructGuesser F S` guesses a uniform secret with probability `1` for every `P κ`. -/
theorem succProbability_predictGame_reconstructGuesser
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)]
    [∀ κ, Fintype (G κ)] [∀ κ, DecidableEq (G κ)]
    (P : ∀ κ, PMF (Randomness (G κ) (F κ))) (S : ∀ κ, Finset (Fin (n κ))) (κ : ℕ)
    (hS : (F κ).eval (fun i => decide (i ∈ S κ)) = true) :
    Game.succProbability (predictGame F P S (reconstructGuesser F S) κ) = 1 := by
  have hauth : (F κ).accessStructure.authorized (S κ) :=
    (PosFormula.authorized_accessStructure_iff (F κ) (S κ)).mpr hS
  have hpure : predictGame F P S (reconstructGuesser F S) κ = PMF.pure true := by
    simp only [predictGame, reconstructGuesser, pmf_norm, reconstruct_share hauth, decide_true,
      PMF.bind_const]
  rw [hpure]
  simp [Game.succProbability]

end ConcreteReconstruction

section ConcretePrivacyAndSeparations

variable {Resource : Type*} {n : ℕ → ℕ}

/-- Concrete Boolean view game for Benaloh–Leichter sharing under randomness distribution `P κ`
and `ProbComp Bool` distinguisher `D κ`. -/
@[expose] noncomputable def viewGame
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)]
    (P : ∀ κ, PMF (Randomness (G κ) (F κ))) (S : ∀ κ, Finset (Fin (n κ))) (s : ∀ κ, G κ)
    (D : ∀ _κ, ((p : S _κ) → Share (G _κ) p.val (F _κ)) → ProbComp Bool) (κ : ℕ) : Game :=
  ((P κ).map fun r (p : S κ) => share r (s κ) p.val).bind fun v => ProbComp.eval (D κ v)

/-- **Concrete `0`-error view privacy (`Game.IndistinguishableWithin`).** Under any allowed
translation-invariant source `P κ ∈ (scheme (F κ) (G κ)).sources` and any unauthorized coalition
`(F κ).eval = false`, every distinguisher class `Within` has distinguishing advantage `0`. -/
theorem view_indistinguishableWithin
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)]
    (P : ∀ κ, PMF (Randomness (G κ) (F κ))) (hP : ∀ κ, P κ ∈ (scheme (F κ) (G κ)).sources)
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, (F κ).eval (fun i => decide (i ∈ S κ)) = false)
    (s₀ s₁ : ∀ κ, G κ)
    (Within : ℕ → Resource →
      (∀ _κ, ((p : S _κ) → Share (G _κ) p.val (F _κ)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (viewGame F P S s₀) (viewGame F P S s₁)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  have hnot : ¬ (F κ).accessStructure.authorized (S κ) := by
    rw [PosFormula.authorized_accessStructure_iff, hS κ]
    decide
  have hview :
      ((P κ).map fun r (p : S κ) => share r (s₀ κ) p.val) =
        (P κ).map fun r (p : S κ) => share r (s₁ κ) p.val :=
    viewDist_eq_of_not_authorized (F κ) (hP κ) hnot (s₀ κ) (s₁ κ)
  rw [viewGame, viewGame, hview, Game.advantage_self]

/-- Computable `ProbComp` view distinguisher testing whether `reconstruct?` outputs `some (target
κ)`. Returns `false` unconditionally on unauthorized coalitions. -/
@[expose] def reconstructTest
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)]
    [∀ κ, DecidableEq (G κ)] (S : ∀ κ, Finset (Fin (n κ))) (target : ∀ κ, G κ)
    (κ : ℕ) (v : (p : S κ) → Share (G κ) p.val (F κ)) : ProbComp Bool :=
  pure (decide (reconstruct? (F κ) (S κ) v = some (target κ)))

/-- **Sharp `= 1` view separation:** whenever `(F κ).eval = true` and `s₁ κ ≠ s₀ κ`, computable
`reconstructTest F S s₀` distinguishes `s₀` from `s₁` with advantage `1` under any `P κ`. -/
theorem advantage_viewGame_reconstructTest
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)]
    [∀ κ, DecidableEq (G κ)] (P : ∀ κ, PMF (Randomness (G κ) (F κ)))
    (S : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, G κ) (κ : ℕ)
    (hS : (F κ).eval (fun i => decide (i ∈ S κ)) = true) (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage (viewGame F P S s₀ (reconstructTest F S s₀) κ)
      (viewGame F P S s₁ (reconstructTest F S s₀) κ) = 1 := by
  have heval : ∀ s : G κ,
      ((P κ).map fun r (p : S κ) => share r s p.val).bind
        (fun v => ProbComp.eval (reconstructTest F S s₀ κ v)) =
        PMF.pure (decide (s = s₀ κ)) := fun s => by
    simp only [reconstructTest, pmf_norm, reconstruct?_share_of_eval_true (F κ) (S κ) hS,
      Option.some.injEq, PMF.bind_const]
  rw [viewGame, viewGame, heval (s₀ κ), heval (s₁ κ), decide_eq_true_eq.mpr rfl,
    decide_eq_false_iff_not.mpr hne]
  exact Game.advantage_pure_of_ne (by decide)

/-- Real-vs-decoy joint secret-view game: draws a uniform secret `s ← uniformOfFintype (G κ)` and
passes `(s, view)` of either `s` (`real = true`) or `0` (`real = false`) to `D κ`. -/
@[expose] noncomputable def jointSecretViewGame
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)] [∀ κ, Fintype (G κ)]
    (P : ∀ κ, PMF (Randomness (G κ) (F κ))) (S : ∀ κ, Finset (Fin (n κ))) (real : Bool)
    (D : ∀ _κ, G _κ × ((p : S _κ) → Share (G _κ) p.val (F _κ)) → ProbComp Bool) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (G κ)).bind fun s =>
    ((P κ).map fun r (p : S κ) => share r (if real then s else 0) p.val).bind fun v =>
      ProbComp.eval (D κ (s, v))

/-- **Concrete `0`-error joint secret-view privacy:** when `(F κ).eval = false` and `P κ ∈
(scheme (F κ) (G κ)).sources`, `(s, view(s))` is `0`-indistinguishable from `(s, view(0))`. -/
theorem jointSecretView_indistinguishableWithin
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)] [∀ κ, Fintype (G κ)]
    (P : ∀ κ, PMF (Randomness (G κ) (F κ))) (hP : ∀ κ, P κ ∈ (scheme (F κ) (G κ)).sources)
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, (F κ).eval (fun i => decide (i ∈ S κ)) = false)
    (Within : ℕ → Resource →
      (∀ _κ, G _κ × ((p : S _κ) → Share (G _κ) p.val (F _κ)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (jointSecretViewGame F P S true)
      (jointSecretViewGame F P S false) Within (fun _ _ => 0) := by
  intro κ _ D _
  have hnot : ¬ (F κ).accessStructure.authorized (S κ) := by
    rw [PosFormula.authorized_accessStructure_iff, hS κ]
    decide
  have hview : ∀ s : G κ,
      ((P κ).map fun r (p : S κ) => share r s p.val) =
        (P κ).map fun r (p : S κ) => share r 0 p.val := fun s =>
    viewDist_eq_of_not_authorized (F κ) (hP κ) hnot s 0
  have heq : jointSecretViewGame F P S true D κ = jointSecretViewGame F P S false D κ := by
    simp only [jointSecretViewGame, ↓reduceIte, Bool.false_eq_true]
    congr 1 with s
    rw [hview s]
  rw [heq, Game.advantage_self]

/-- Computable `ProbComp` pair distinguisher testing whether `reconstruct?` on the observed view
recovers the challenge secret `sv.1`. -/
@[expose] def reconstructPairTest
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)]
    [∀ κ, DecidableEq (G κ)] (S : ∀ κ, Finset (Fin (n κ))) (κ : ℕ)
    (sv : G κ × ((p : S κ) → Share (G κ) p.val (F κ))) : ProbComp Bool :=
  pure (decide (reconstruct? (F κ) (S κ) sv.2 = some sv.1))

/-- **Sharp `= 1 - |G|⁻¹` separation:** whenever `(F κ).eval = true`, computable
`reconstructPairTest F S` separates real `(s, view(s))` from decoy `(s, view(0))` with exact
advantage `1 - (Fintype.card (G κ) : ℝ≥0)⁻¹`. -/
theorem advantage_jointSecretViewGame_reconstructPairTest
    (F : ∀ κ, PosFormula (n κ)) {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)] [∀ κ, Fintype (G κ)]
    [∀ κ, DecidableEq (G κ)] (P : ∀ κ, PMF (Randomness (G κ) (F κ)))
    (S : ∀ κ, Finset (Fin (n κ))) (κ : ℕ)
    (hS : (F κ).eval (fun i => decide (i ∈ S κ)) = true) :
    Game.advantage (jointSecretViewGame F P S true (reconstructPairTest F S) κ)
      (jointSecretViewGame F P S false (reconstructPairTest F S) κ) =
      1 - (Fintype.card (G κ) : ℝ≥0)⁻¹ := by
  have hreal : jointSecretViewGame F P S true (reconstructPairTest F S) κ = PMF.pure true := by
    simp only [jointSecretViewGame, reconstructPairTest, ↓reduceIte, pmf_norm,
      reconstruct?_share_of_eval_true (F κ) (S κ) hS, decide_true, PMF.bind_const]
  have hdecoy : (jointSecretViewGame F P S false (reconstructPairTest F S) κ) true =
      (Fintype.card (G κ) : ℝ≥0∞)⁻¹ := by
    have heach : ∀ s : G κ,
        (((P κ).map fun r (p : S κ) => share r 0 p.val).bind fun v =>
          ProbComp.eval (reconstructPairTest F S κ (s, v))) =
          PMF.pure (decide ((0 : G κ) = s)) := fun s => by
      simp only [reconstructPairTest, pmf_norm, reconstruct?_share_of_eval_true (F κ) (S κ) hS,
        Option.some.injEq, PMF.bind_const]
    simp only [jointSecretViewGame, Bool.false_eq_true, ite_false]
    simp_rw [heach]
    exact Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : G κ)
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability, hdecoy,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

end ConcretePrivacyAndSeparations

end Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter
