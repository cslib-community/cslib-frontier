/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Calls

/-!
# Fair component laws for the modular leveled game

A sampler identity specifies the distribution of an original callback on one operand, with a
fresh block of the indicated width. Bounds used only to identify distributions can be obtained
from finite seed sets, independently of the scalar bounds for the native machine.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability Turing.MultiTapeTM

variable (E : Scheme) (adv : Encryption.Adversary)
  (evalK : ℕ → List Bool → List Bool × List Bool)
  (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
  (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
  (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)

/-- The original callback at the operand of an actual call has exactly the distribution of its
deterministic evaluator on a fresh fair block. The recorded seed identifies the occurrence. -/
@[expose] def GameCall.samplerLaw (qK qE qCh qGu : ℕ → ℕ) : GameCall → Prop
  | .key (n, _) => ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n)
  | .encrypt ((n, pk, b), _) =>
    ProbComp.eval (E.encrypt n pk b) = (BitString.uniformList (qE n)).map (evalE (n, pk, b))
  | .choose ((n, pk), _) =>
    ProbComp.eval (adv.choose n pk) = (BitString.uniformList (qCh n)).map (evalCh (n, pk))
  | .guess ((n, state, ct), _) =>
    ProbComp.eval (adv.guess n state ct) =
      (BitString.uniformList (qGu n)).map (evalGu (n, state, ct))

private theorem exists_bounded_word_max (width : ℕ) (f : List Bool → ℕ) :
    ∃ M, ∀ w, w.length ≤ width → f w ≤ M := by
  refine ⟨listMax f ((List.range (width + 1)).flatMap BitString.enumList), ?_⟩
  intro w hw
  apply le_listMax
  exact List.mem_flatMap.mpr
    ⟨w.length, List.mem_range.mpr (by omega), BitString.mem_enumList.mpr rfl⟩

private theorem support_map_seed_bound {α : Type} {μ : PMF α} {w : ℕ}
    {f : List Bool → α} {size : α → ℕ} (hlaw : μ = (BitString.uniformList w).map f) :
    ∀ a ∈ μ.support, size a ≤ listMax (size ∘ f) (BitString.enumList w) := by
  intro a ha
  rw [hlaw] at ha
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  exact le_listMax (f := size ∘ f)
    (BitString.mem_enumList.mpr (BitString.length_of_mem_support_uniformList ht))

/-- Fair samplers at a fixed security parameter realize the original game without hypotheses on
ciphertext or saved-state output lengths. The secret-key capacity is the padding required by
the link encryption algorithm. -/
theorem eval_game_eq_map_of_sampler_laws (i D C qK qE qCh qGu : ℕ → ℕ) (world : Bool) (n : ℕ)
    (hkey : ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n))
    (hcap : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support, key.2.length ≤ C n)
    (he : ∀ pk b, ProbComp.eval (E.encrypt n pk b) =
      (BitString.uniformList (qE n)).map (evalE (n, pk, b)))
    (hc : ∀ artifact, ProbComp.eval (adv.choose n (encPublicKey artifact)) =
      (BitString.uniformList (qCh n)).map (evalCh (n, encPublicKey artifact)))
    (hg : ∀ state ct, ProbComp.eval (adv.guess n state ct) =
      (BitString.uniformList (qGu n)).map (evalGu (n, state, ct))) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E i D C adv) world n) =
      (BitString.uniformList (modLeveledGameCoinBudget (i n) (D n) (C n) (qK n) (qE n)
        (qCh n) (qGu n))).map (modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh
          qGu world n) := by
  let K := listMax (fun t => (evalK n t).1.length) (BitString.enumList (qK n))
  let cipher := fun pk b => listMax (List.length ∘ evalE (n, pk, b)) (BitString.enumList (qE n))
  obtain ⟨L, hL⟩ := exists_bounded_word_max K fun pk => max (cipher pk false) (cipher pk true)
  obtain ⟨V, hV⟩ := exists_bounded_word_max (publicKeyLengthBound (D n) (C n) K L) fun pk =>
    listMax (fun seed => (evalCh (n, pk) seed).2.length) (BitString.enumList (qCh n))
  apply eval_game_modLeveledAdversary_eq_map_coins E adv evalK evalE evalCh evalGu i D C qK qE
    qCh qGu world n K (ctBound := L) (stateBound := V) hkey
  · intro key hk
    exact ⟨support_map_seed_bound (size := fun k => k.1.length) hkey _ hk, hcap _ hk⟩
  · intro pk hpk b
    refine ⟨he pk b, fun ct hct => ?_⟩
    have hb := support_map_seed_bound (size := List.length) (he pk b) ct hct
    change ct.length ≤ cipher pk b at hb
    cases b
    · exact hb.trans ((le_max_left _ _).trans (hL pk hpk))
    · exact hb.trans ((le_max_right _ _).trans (hL pk hpk))
  · intro artifact ha
    refine ⟨hc artifact, fun chosen hchosen => ?_⟩
    exact (support_map_seed_bound (size := fun c => c.2.length) (hc artifact) _ hchosen).trans
      (hV _ ha)
  · exact fun state ct _ _ => hg state ct

end Cslib.Crypto.Homomorphic.Leveled
