/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.RuntimeMachine
import CslibFrontier.Tactic.PolyTime

/-!
# Zero-entropy full-game clocks with nonempty outputs

Every component is deterministic. Encryption emits one bit, the choice saves the whole
growing public artifact, and the guess reads the actual tagged challenge. Both run on empty
seeds at all depths, including the zero-capacity fallback.
-/

namespace CslibFrontierTests.Crypto.ModLeveledGameClock

open Cslib Cslib.Crypto Cslib.Crypto.Homomorphic Cslib.Probability
open Turing.MultiTapeTM Leveled Leveled.ModLeveledGameParameters

private def key (_ : ℕ) (_ : List Bool) : List Bool × List Bool := ([false], [])
private def encrypt (a : ℕ × List Bool × Bool) (_ : List Bool) : List Bool := [a.2.2]
private def choose (a : ℕ × List Bool) (_ : List Bool) : (Bool × Bool) × List Bool :=
  ((false, true), a.2)
private def guess (a : ℕ × List Bool × List Bool) (_ : List Bool) : Bool := a.2.2.getD 1 false

private def scheme : Scheme where
  keyGen n := pure (key n [])
  encrypt n pk b := pure (encrypt (n, pk, b) [])
  decrypt _ _ ct := ct.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

private def adv : Encryption.Adversary where
  choose n word := pure (choose (n, word) [])
  guess n state ct := pure (guess (n, state, ct) [])

private def emptyBudget (_ : ℕ) : ℕ := 0
private def stateLimit (n : ℕ) := publicKeyLengthBound n 0 1 1
private def primitive (n : ℕ) : ModLeveledPrimitiveParameters := ⟨n, 0, n, 0, 0, 0⟩

example (world : Bool) : modLeveledGameCoins key encrypt choose guess emptyBudget id emptyBudget
    emptyBudget emptyBudget emptyBudget emptyBudget world 2 [] = world := by
  cases world <;> decide +kernel

-- The saved output increases with chain depth although the choice and guess seeds stay empty.
example :
    let saved := fun n => ((prepare (primitive n) 0 0).choose key encrypt choose [false] []).2
    0 < (saved 0).length ∧ (saved 0).length < (saved 2).length ∧
      (encrypt (0, [false], true) []).length = 1 := by decide +kernel

-- These are the native clocks of the actual four algorithms. The bounds are obtained from
-- certificates for the algorithms above, and all entropy allocations stay zero.
example :
    ∃ (F : ℕ → ℕ) (dk de dc dg : ℕ), PolynomiallyBounded F ∧ ∀ world,
      let run := fun a : ModLeveledAllocatedTape emptyBudget id emptyBudget emptyBudget
        emptyBudget emptyBudget emptyBudget =>
        modLeveledGameCoins key encrypt choose guess emptyBudget id emptyBudget emptyBudget
          emptyBudget emptyBudget emptyBudget world a.n a.tape
      let bound := fun time n => allocatedCost F time (primitive n) 0 0 1 1 (stateLimit n)
        ((2*n+2)^dk) ((8*(n+2))^de) ((8*(n+stateLimit n+2))^dc) ((8*(n+stateLimit n+2))^dg)
      ComputableInO run (encModLeveledAllocatedTape emptyBudget id emptyBudget emptyBudget
        emptyBudget emptyBudget emptyBudget) encBool (fun a => bound true a.n)
        (fun a => bound false a.n) ∧
      ∃ (k : ℕ) (S : Type) (_ : Finite S) (machine : Turing.MultiTapePTM k Bool S),
        ∀ n, ∃ t s : ℕ, ProbComp.eval (machine.runClosed t (encUnary n)) =
          (ProbComp.eval (Encryption.game scheme.keyGen scheme.encrypt
            (modLeveledAdversary scheme emptyBudget id emptyBudget adv) world n)).map encBool ∧
          machine.toNTM.RunsInSpace (encUnary n) s := by
  have keyP : ComputableInPolyTime (fun x => key x.1 x.2)
      (encProd encUnary encBits) (encProd encBits encBits) := .const _
  have encP : ComputableInPolyTime (fun x => encrypt x.1 x.2) encBitEncryptionSeed encBits := by
    have hid := ComputableInPolyTime.id' (encIn := encBitEncryptionSeed)
    exact ComputableInPolyTime.bitsCons hid.fst'.snd'.snd' (.const [])
  have chP : ComputableInPolyTime (fun x => choose x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) :=
    (ComputableInPolyTime.const (false, true)).prod (ComputableInPolyTime.fst _ _).snd'
  have guP : ComputableInPolyTime (fun x => guess x.1 x.2)
      (encProd Encryption.encGuessInput encBits) encBool := by
    have hid := ComputableInPolyTime.id' (encIn := encProd Encryption.encGuessInput encBits)
    exact (ComputableInPolyTime.bitsGetD false).comp (hid.fst'.snd'.snd'.prod (.const 1))
  obtain ⟨dk, _, hk⟩ := keyP.exists_degree
  obtain ⟨de, _, he⟩ := encP.exists_degree
  obtain ⟨dc, _, hc⟩ := chP.exists_degree
  obtain ⟨dg, _, hg⟩ := guP.exists_degree
  let ck := fun n => (2*n+2)^dk
  let ce := fun n => (8*(n+2))^de
  let ca := fun d n => (8*(n+stateLimit n+2))^d
  have bounds (n : ℕ) : ModLeveledGuessInput.ComponentBounds scheme adv (primitive n) 1 1 0 0
      (stateLimit n) (ca dc n) (ce n) (ca dg n) choose encrypt
      (fun a => ((encChooseCoinsInput a).length + 1)^dc)
      (fun a => ((encBitEncryptionSeed a).length + 1)^de)
      (fun a => ((encProd Encryption.encGuessInput encBits a).length + 1)^dg) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro k hk
      obtain rfl : k = ([false], []) := by simpa [scheme, key] using hk
      simp [primitive]
    · intro pk _ b
      simp [scheme, encrypt, primitive, BitString.uniformList_zero]
    · intro artifact hlen
      simpa [adv, choose, primitive, stateLimit, BitString.uniformList_zero] using hlen
    · intro artifact hlen seed hseed
      apply Nat.pow_le_pow_left
      simp only [encChooseCoinsInput, length_encPair, encUnary_apply, List.length_replicate,
        encBits_apply, primitive, hseed]
      change (encPublicKey artifact).length ≤ stateLimit n at hlen
      omega
    · intro pk hpk b seed hseed
      apply Nat.pow_le_pow_left
      simp only [encBitEncryptionSeed, encKeyedInput, length_encProd, primitive, encUnary_apply,
        List.length_replicate, encBits_apply, encBool_apply, List.length_cons, List.length_nil] at *
      omega
    · intro state ct hs hct seed hseed
      apply Nat.pow_le_pow_left
      simp only [Encryption.encGuessInput, length_encProd, primitive,
        encUnary_apply, List.length_replicate, encBits_apply, hseed]
      omega
  have keyClocks (n : ℕ) (seed : List Bool) (hseed : seed.length = emptyBudget n) :
      ((encProd encUnary encBits (n, seed)).length + 1)^dk ≤ ck n ∧
        ((encProd encUnary encBits (n, seed)).length + 1)^dk ≤ ck n := by
    have h : (encProd encUnary encBits (n, seed)).length + 1 = 2*n+2 := by
      simp [emptyBudget] at hseed ⊢
      omega
    simp only [h, ck, le_refl, and_self]
  have keyLaw (n : ℕ) : ProbComp.eval (scheme.keyGen n) =
      (BitString.uniformList (emptyBudget n)).map (key n) := by
    simp [scheme, emptyBudget, BitString.uniformList_zero]
  have prep := computableInPolyTime_sampleInput (i := emptyBudget) (D := id) (C := emptyBudget)
    (qK := emptyBudget) (qE := emptyBudget) (qCh := emptyBudget) (qGu := emptyBudget)
    (.const _) .id' (.const _) (.const _) (.const _) (.const _) (.const _)
  obtain ⟨_, _, hp⟩ := prep.exists_degree
  obtain ⟨_, _, paid⟩ := exists_modLeveledGameMachine_of_bounded_domains
  obtain ⟨_, _, _, _, preparer, _, hw⟩ := paid scheme adv key encrypt choose guess
    emptyBudget id emptyBudget emptyBudget emptyBudget emptyBudget emptyBudget
    (fun _ => 1) (fun _ => 1) stateLimit _ _ _ _ _ _ _ _
    ck ck ce ce (ca dc) (ca dc) (ca dg) (ca dg) _ _ hp.inO hk.inO he.inO hc.inO hg.inO
    keyLaw keyClocks bounds bounds (fun _ _ _ _ _ => by simp [adv, emptyBudget])
  obtain ⟨F, hF, run⟩ := exists_modLeveledGame_replay_bound_of_bounded_domains
  refine ⟨F, dk, de, dc, dg, hF, fun world => ⟨?_, ?_⟩⟩
  · exact run scheme adv key encrypt choose guess emptyBudget id emptyBudget emptyBudget
      emptyBudget emptyBudget emptyBudget (fun _ => 1) (fun _ => 1) stateLimit _ _ _ _ _ _ _ _
      ck ck ce ce (ca dc) (ca dc) (ca dg) (ca dg) hk.inO he.inO hc.inO hg.inO
      keyLaw keyClocks bounds bounds world
  · obtain ⟨_, _, _, _, replay, hrun⟩ := hw world
    exact ⟨_, _, inferInstance, Turing.MultiTapePTM.sampleAndReplay preparer replay,
      fun n => ⟨_, _, (hrun n).2.1, (hrun n).2.2⟩⟩

end CslibFrontierTests.Crypto.ModLeveledGameClock
