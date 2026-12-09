/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ParticipatingLaw
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind

/-!
# Adaptive fair-coin coupling of the modular leveled game

Each stage uses the original sampler at the operand reached by the preceding stages. Any
choice, encryption or guessing seed for that operand extends to a complete allocated tape.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Probability ModLeveledGameParameters

variable (E : Scheme) (adv : Encryption.Adversary)
  (evalK : ℕ → List Bool → List Bool × List Bool)
  (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
  (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
  (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
  (i D C qK qE qCh qGu : ℕ → ℕ)

/-- Couple the original game to the complete tape by using its callback sampler law only
at operands appearing on some complete tape in the specified challenge world. -/
theorem eval_game_eq_map_of_participating (world : Bool) (n : ℕ)
    (hcap : ∀ s : List Bool, s.length = qK n → (evalK n s).2.length ≤ C n)
    (law : ∀ tape : List Bool, tape.length = (sampleInput i D C qK qE qCh qGu n).2 →
      ∀ c ∈ replayCalls evalK evalE evalCh world ((sampleInput i D C qK qE qCh qGu n).1, tape),
      c.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt (modLeveledAdversary E i D C adv) world n) =
      (BitString.uniformList (sampleInput i D C qK qE qCh qGu n).2).map
        (modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world n) := by
  let p := (sampleInput i D C qK qE qCh qGu n).1
  let G := leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n)
  let msg := fun (out : (Bool × Bool) × List Bool) =>
    if world then Encryption.ChoiceOut.msg₁ out else Encryption.ChoiceOut.msg₀ out
  let chosen := fun ks => p.choose evalK evalE evalCh (evalK n ks).1
  let challenge := fun ks cs => evalE (n, (evalK n ks).1, msg (chosen ks cs))
  let finish := fun ks cs es => p.guess evalCh evalE evalGu (chosen ks cs).2 (challenge ks cs es)
  let fair := GameCall.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu
  have packed (ks cs es gs : List Bool) (hk : ks.length = qK n)
      (hc : cs.length = p.choiceBudget) (he : es.length = qE n) (hg : gs.length = G) :
      fair (.key (n, ks)) ∧
      (∀ c ∈ choiceCalls evalK evalE ⟨p, (evalK n ks).1, cs⟩, fair c) ∧
      fair (.encrypt ((n, (evalK n ks).1, msg (chosen ks cs)), es)) ∧
      ∀ c ∈ ModLeveledGuessInput.guessCalls evalE evalCh
        ⟨p, (chosen ks cs).2, challenge ks cs es, gs⟩, fair c := by
    have ht : (ks ++ (cs ++ (es ++ gs))).length = (sampleInput i D C qK qE qCh qGu n).2 := by
      simp only [List.length_append, hk, hc, he, hg]
      rfl
    have h := law _ ht
    change ∀ c ∈ replayCalls evalK evalE evalCh world (p, ks ++ (cs ++ (es ++ gs))), fair c at h
    simp only [replayCalls, withReplayArgs, show p.primitive.keyCoins = qK n from rfl,
      show p.primitive.encCoins = qE n from rfl, ← hk, ← hc, ← he, List.take_left,
      List.drop_left, List.forall_mem_cons, List.forall_mem_append] at h
    exact h
  let pad (w : ℕ) := List.replicate w false
  have hpad (w) : (pad w).length = w := List.length_replicate
  have hkey : ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n) :=
    (packed _ _ _ _ (hpad _) (hpad _) (hpad _) (hpad _)).1
  have hw (k) (hk : k ∈ (ProbComp.eval (E.keyGen n)).support) : k.2.length ≤ C n := by
    rw [hkey] at hk
    obtain ⟨seed, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    exact hcap _ (BitString.length_of_mem_support_uniformList hs)
  simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, ProbComp.eval_bind, hkey, PMF.bind_map]
  trans (BitString.uniformList (qK n)).bind fun ks =>
    (BitString.uniformList p.choiceBudget).bind fun cs =>
      (BitString.uniformList (qE n)).bind fun es => (BitString.uniformList G).map (finish ks cs es)
  · refine PMF.bind_congr_on_support _ _ _ fun ks hks => ?_
    have hk := BitString.length_of_mem_support_uniformList hks
    have hch := choice_law_of_calls E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu n
      (evalK n ks).1 hkey hcap (fun cs hc => (packed ks cs _ _ hk hc (hpad _) (hpad _)).2.1)
    dsimp only [Function.comp_def]
    rw [hch, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun cs hcs => ?_
    have hc := BitString.length_of_mem_support_uniformList hcs
    have henc : ProbComp.eval (E.encrypt n (evalK n ks).1 (msg (chosen ks cs))) =
        (BitString.uniformList (qE n)).map (challenge ks cs) :=
      (packed ks cs _ _ hk hc (hpad _) (hpad _)).2.2.1
    dsimp only [Function.comp_def]
    rw [henc, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun es hes => ?_
    have he := BitString.length_of_mem_support_uniformList hes
    apply guess_law_of_calls E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu n
      (evalK n ks).1 (chosen ks cs) (challenge ks cs es) hw
    · rw [hch]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨cs, hcs, rfl⟩
    · exact fun gs hg => (packed ks cs es gs hk hc he hg).2.2.2
  have split (ks) := BitString.uniformList_map_split3 p.choiceBudget (qE n) G (finish ks)
  simp_rw [← split]
  exact (BitString.uniformList_map_split _ _ _).symm

end Cslib.Crypto.Homomorphic.Leveled
