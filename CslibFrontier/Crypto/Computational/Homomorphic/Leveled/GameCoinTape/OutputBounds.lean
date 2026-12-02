/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Calls

/-!
# Output bounds on a single modular game transcript

The native replay only observes encryption and choice replies to its actual calls. Replacing
these evaluators elsewhere leaves its resource expression unchanged, including intermediate
artifact lengths and the arguments passed to the adaptive adversary.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM ModLeveledGameParameters

variable {evalE altE : (ℕ × List Bool × Bool) → List Bool → List Bool}
  {evalCh altCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool}
  (evalK : ℕ → List Bool → List Bool × List Bool)

private theorem encryptBits_congr {n w : ℕ} {pk bits tape : List Bool}
    (h : ∀ a ∈ bitEncryptionCalls n w pk bits tape, evalE a.1 a.2 = altE a.1 a.2) :
    Scheme.encryptBitsCoins evalE n w pk bits tape =
      Scheme.encryptBitsCoins altE n w pk bits tape := by
  simp only [Scheme.encryptBitsCoins, ← List.map_uncurry_zip_eq_zipWith]
  apply List.map_congr_left
  intro pair hp
  exact h _ (List.mem_map_of_mem hp)

/-- Replace the bit encryptor on one key chain when its replies agree on that chain's actual
plaintexts and seed slices. -/
theorem encryptKeyLinksCoins_congr_of_calls {n w cap : ℕ} {zero : Bool}
    {keys : List (List Bool × List Bool)} {tape : List Bool}
    (h : ∀ a ∈ keyLinkEncryptionCalls n w cap zero keys tape, evalE a.1 a.2 = altE a.1 a.2) :
    Scheme.encryptKeyLinksCoins evalE n w cap zero keys tape =
      Scheme.encryptKeyLinksCoins altE n w cap zero keys tape := by
  simp only [Scheme.encryptKeyLinksCoins, ← List.map_uncurry_zip_eq_zipWith]
  apply List.map_congr_left
  intro pair hp
  apply encryptBits_congr
  exact fun a ha => h a (List.mem_flatMap.mpr ⟨pair, hp, ha⟩)

/-- A splice preserves its output when the replacement evaluator agrees on each actual
encryption. The inserted challenge passes through unchanged in both executions. -/
theorem spliceEncryptedKeyLinkCoins_congr_of_calls {n w cap cut : ℕ}
    {before after : List (List Bool × List Bool)} {pred next : List Bool × List Bool}
    {challenge tape : List Bool}
    (h : ∀ a ∈ spliceEncryptionCalls n w cap before pred next after cut tape,
      evalE a.1 a.2 = altE a.1 a.2) :
    Scheme.spliceEncryptedKeyLinkCoins evalE n w cap before pred next after cut challenge tape =
      Scheme.spliceEncryptedKeyLinkCoins altE n w cap before pred next after cut
        challenge tape := by
  simp only [spliceEncryptionCalls, spliceBitEncryptionCalls, List.forall_mem_append] at h
  obtain ⟨hf, ⟨hl, hr⟩, hb⟩ := h
  simp only [Scheme.spliceEncryptedKeyLinkCoins, Scheme.spliceEncryptedBitCoins,
    encryptKeyLinksCoins_congr_of_calls hf, encryptKeyLinksCoins_congr_of_calls hb,
    encryptBits_congr hl, encryptBits_congr hr]

/-- The public key, secret key, ciphertext and saved state length bounds for the output of an
actual native component call. A Boolean guess requires no variable-length envelope. -/
@[expose] def GameCall.outputBound (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (K C L V : ℕ) : GameCall → Prop
  | .key (n, s) => let (pk, sk) := evalK n s; pk.length ≤ K ∧ sk.length ≤ C
  | .encrypt (a, s) => (evalE a s).length ≤ L
  | .choose (a, s) => (evalCh a s).2.length ≤ V
  | .guess _ => True

/-- Agreement of the encryption and choice evaluators on the response to this actual input.
The key generator and guessing routine are fixed on both sides. -/
@[expose] def GameCall.sameReply
    (evalE altE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh altCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool) : GameCall → Prop
  | .key _ | .guess _ => True
  | .encrypt (a, s) => evalE a s = altE a s
  | .choose (a, s) => evalCh a s = altCh a s

private theorem sizeMax_congr {α : Type*} {xs : List α} {f g : α → List Bool}
    (h : ∀ x ∈ xs, f x = g x) :
    listMax (fun x => (f x).length) xs = listMax (fun x => (g x).length) xs :=
  congrArg (List.foldr max 0) (List.map_congr_left fun x hx => congrArg List.length (h x hx))

private theorem zero_congr (p : ModLeveledGameParameters) (pk tape)
    (h : let j := p.zeroChoiceJob pk tape
      ∀ a ∈ j.zeroEncryptionCalls (j.zeroKeys evalK), evalE a.1 a.2 = altE a.1 a.2) :
    let j := p.zeroChoiceJob pk tape
    j.zeroSize evalK evalE = j.zeroSize evalK altE ∧
      p.zeroChoiceArg evalK evalE pk tape = p.zeroChoiceArg evalK altE pk tape := by
  let j := p.zeroChoiceJob pk tape
  have hlen := sizeMax_congr h
  have hout := encryptKeyLinksCoins_congr_of_calls h
  constructor
  · simp only [ModLeveledChoiceJob.zeroSize, ModLeveledChoiceJob.zeroLinkMax, hlen]
  · simp only [zeroChoiceArg, ModLeveledChoiceJob.zeroArtifact, hout]

private theorem choice_congr (P Q R : ℕ → ℕ) (time : Bool) (charge : GameCall → ℕ)
    (x : ChoiceInput)
    (h : ∀ c ∈ choiceCalls evalK evalE x, GameCall.sameReply evalE altE evalCh altCh c) :
    x.1.choose evalK evalE evalCh x.targetKey x.tape =
        x.1.choose evalK altE altCh x.targetKey x.tape ∧
      choiceCost P Q R time evalK evalE (charge ∘ .key) (charge ∘ .encrypt) (charge ∘ .choose) x =
        choiceCost P Q R time evalK altE (charge ∘ .key) (charge ∘ .encrypt)
          (charge ∘ .choose) x := by
  obtain ⟨p, pk, tape⟩ := x
  let x : ChoiceInput := (p, pk, tape)
  set tag := selectorTag (selectorInput x) with htag
  have h₁ := choose_eq_dispatch evalK evalE evalCh x
  have h₂ := choose_eq_dispatch evalK altE altCh x
  change x.1.choose evalK evalE evalCh x.targetKey x.tape =
    x.1.choose evalK altE altCh x.targetKey x.tape ∧ choiceCost _ _ _ _ _ _ _ _ _ x =
      choiceCost _ _ _ _ _ _ _ _ _ x
  dsimp only [ChoiceInput.targetKey, ChoiceInput.tape, Function.comp_apply] at h₁ h₂
  dsimp only [ChoiceInput.targetKey, ChoiceInput.tape, Function.comp_apply]
  rw [h₁, h₂]
  by_cases live : tag.1 = true
  · by_cases reject : tag.2 = true
    · simp [choiceCost, choiceBranchCost, ← htag, live, reject]
    · change ∀ c ∈ choiceCalls evalK evalE x, _ at h
      simp only [choiceCalls, ← htag, live, reject, Bool.false_eq_true, ite_true, ite_false,
        List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton] at h
      obtain ⟨⟨_, he⟩, hc⟩ := h
      let z := zeroInput x
      have hf := zero_congr evalK z.1 z.targetKey z.tape he
      change evalCh (z.1.zeroChoiceArg evalK evalE z.targetKey z.tape).1
        (z.1.zeroChoiceArg evalK evalE z.targetKey z.tape).2 =
        altCh (z.1.zeroChoiceArg evalK evalE z.targetKey z.tape).1
          (z.1.zeroChoiceArg evalK evalE z.targetKey z.tape).2 at hc
      have hz := (zeroLinkChooseCoins_eq z.1 evalK evalE evalCh z.targetKey z.tape).trans
        (hc.trans ((by rw [hf.2] : altCh _ _ = altCh _ _).trans
          (zeroLinkChooseCoins_eq z.1 evalK altE altCh z.targetKey z.tape).symm))
      simp only [choiceCost, choiceBranchCost, ← htag, live, reject, Bool.false_eq_true,
        ite_true, ite_false]
      refine ⟨congrArg (tagLeveledChoice true false) hz, ?_⟩
      dsimp only [z, ChoiceInput.targetKey, ChoiceInput.tape, Function.comp_apply] at hf
      rw [hf.1, hf.2]
  · simp only [choiceCost, choiceBranchCost, ← htag, live, Bool.false_eq_true,
      ite_false, and_self, eq_self]

open ModLeveledGuessInput in
private theorem test_congr (bit : Bool) (p : ModLeveledGuessTestInput) (charge : GameCall → ℕ)
    (h : ∀ c ∈ withTestArgs evalCh evalE bit p (fun a e g =>
      [GameCall.choose a, .encrypt e, .guess g]), GameCall.sameReply evalE altE evalCh altCh c) :
    testCost evalCh evalE (charge ∘ .choose) (charge ∘ .encrypt) (charge ∘ .guess) bit p =
      testCost altCh altE (charge ∘ .choose) (charge ∘ .encrypt) (charge ∘ .guess) bit p := by
  simp only [withTestArgs, List.forall_mem_cons, GameCall.sameReply] at h
  simp only [testCost, withTestArgs, ← h.1, ← h.2.1]

open ModLeveledGuessInput in
private theorem guess_congr (P D : ℕ → ℕ) (time : Bool) (charge : GameCall → ℕ)
    (x : ModLeveledGuessInput)
    (h : ∀ c ∈ guessCalls evalE evalCh x, GameCall.sameReply evalE altE evalCh altCh c) :
    componentCost P D time evalCh evalE (charge ∘ .choose) (charge ∘ .encrypt) (charge ∘ .guess) x =
      componentCost P D time altCh altE (charge ∘ .choose) (charge ∘ .encrypt)
        (charge ∘ .guess) x := by
  by_cases direct : x.2.1.headD true = true
  · simp only [componentCost, cost, direct, ite_true]
  · by_cases active : (spliceLayout (core x)).1 = true
    · simp only [guessCalls, direct, active, Bool.false_eq_true, ite_false, ite_true,
        List.forall_mem_append, List.forall_mem_map] at h
      have he : ∀ a ∈ (job x).encryptionCalls, evalE a.1 a.2 = altE a.1 a.2 := h.1
      have hs := sizeMax_congr he
      have ha := spliceEncryptedKeyLinkCoins_congr_of_calls (challenge := (job x).challenge) he
      have args : testArg evalE x = testArg altE x := by
        simp only [testArg, ModLinkGuessJob.artifact, ha]
      have ht := test_congr (x.2.1.tail.headD true) (testArg evalE x) charge h.2
      simp only [componentCost, cost, direct, active, Bool.false_eq_true, ite_false, ite_true,
        artifactCost, ModLinkGuessJob.encryptionMax, hs, ← args, ht]
    · simp only [componentCost, cost, direct, active, Bool.false_eq_true, ite_false]

/-- The whole-game native resource expression is unchanged by arbitrary changes in encryption
and choice outputs away from this tape's ordered native calls. -/
theorem ModLeveledGameParameters.replayCost_congr_of_replies
    (P Q R U W : ℕ → ℕ) (time world : Bool) (x : ModLeveledGameParameters × List Bool)
    (charge : GameCall → ℕ)
    (h : ∀ c ∈ replayCalls evalK evalE evalCh world x,
      GameCall.sameReply evalE altE evalCh altCh c) :
    let cost := fun e ch => replayCost evalK e ch (charge ∘ .key) (charge ∘ .encrypt)
      (choiceCost P Q R time evalK e (charge ∘ .key) (charge ∘ .encrypt) (charge ∘ .choose))
      (ModLeveledGuessInput.componentCost U W time ch e (charge ∘ .choose) (charge ∘ .encrypt)
        (charge ∘ .guess)) world x
    cost evalE evalCh = cost altE altCh := by
  simp only [replayCalls, withReplayArgs, List.forall_mem_cons, List.forall_mem_append] at h
  obtain ⟨_, hc, he, hg⟩ := h
  obtain ⟨hchoice, hcost⟩ := choice_congr evalK P Q R time charge _ hc
  have hguess := guess_congr U W time charge _ hg
  dsimp only [ChoiceInput.targetKey, ChoiceInput.tape, Function.comp_apply] at hchoice
  dsimp only [GameCall.sameReply] at he
  simp only [replayCost, withReplayArgs, ← hchoice, ← he, hcost, hguess]

/-- Every allocated key seed occurs as the first call on a full game tape. The key-size
bounds can therefore be recovered from the transcript bounds alone. -/
theorem ModLeveledGameParameters.key_bounds_of_outputs
    {i D C qK qE qCh qGu K L V : ℕ → ℕ} {world : Bool}
    (h : ∀ a : ModLeveledAllocatedTape i D C qK qE qCh qGu,
      ∀ c ∈ replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a),
        GameCall.outputBound evalK evalE evalCh (K a.n) (C a.n) (L a.n) (V a.n) c)
    (n : ℕ) (seed : List Bool) (hlen : seed.length = qK n) :
    (evalK n seed).1.length ≤ K n ∧ (evalK n seed).2.length ≤ C n := by
  let tail := modLeveledChooseCoinBudget (i n) (D n) (C n) (qK n) (qE n) (qCh n) +
    (qE n + leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n))
  let tape := seed ++ List.replicate tail false
  let a : ModLeveledAllocatedTape i D C qK qE qCh qGu :=
    ⟨n, tape, by simp [tape, sampleInput, modLeveledGameCoinBudget, tail, hlen]⟩
  have ht : tape.take (qK n) = seed := by simp [tape, ← hlen]
  have hk : GameCall.key (n, tape.take (qK n)) ∈
      replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a) :=
    List.mem_cons_self
  exact h a _ (ht ▸ hk)

end Cslib.Crypto.Homomorphic.Leveled
