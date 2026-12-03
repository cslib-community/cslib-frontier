/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ReplayBounds

/-!
# Component calls made by a modular leveled game

Each call records the complete input to the native component, including its actual seed. The
ordered list follows the chosen modular branch, the saved tags and the adaptive ciphertext.
Consequently clocks agreeing on this list give the same native replay bound on this tape.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM ModLeveledGameParameters

/-- A native component input occurring in the original leveled game replay. -/
inductive GameCall where
  /-- Security parameter and key-generation seed. -/
  | key (arg : ℕ × List Bool)
  /-- Security parameter, public key, actual plaintext bit and its encryption seed. -/
  | encrypt (arg : (ℕ × List Bool × Bool) × List Bool)
  /-- Security parameter, serialized public artifact and external choice seed. -/
  | choose (arg : (ℕ × List Bool) × List Bool)
  /-- Security parameter, saved state, tagged ciphertext and external guessing seed. -/
  | guess (arg : (ℕ × List Bool × List Bool) × List Bool)
  deriving DecidableEq

/-- Evaluate the corresponding supplied component resource on its complete native input. -/
@[expose] def GameCall.charge
    (K : ℕ × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (C : (ℕ × List Bool) × List Bool → ℕ) (G : (ℕ × List Bool × List Bool) × List Bool → ℕ) :
    GameCall → ℕ
  | .key a => K a
  | .encrypt a => E a
  | .choose a => C a
  | .guess a => G a

/-- Select the scalar ceiling for this component of the game. -/
@[expose] def GameCall.ceiling (key encrypt choose guess : ℕ) : GameCall → ℕ :=
  GameCall.charge (fun _ => key) (fun _ => encrypt) (fun _ => choose) (fun _ => guess)

variable (evalK : ℕ → List Bool → List Bool × List Bool)
  (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
  (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)

/-- Participating calls of a modular choice, in the order of the selected branch. -/
@[expose] def ModLeveledGameParameters.choiceCalls (x : ChoiceInput) : List GameCall :=
  let tag := selectorTag (selectorInput x)
  if tag.1 then
    if tag.2 then [] else
      let (p, pk, seed) := zeroInput x
      let j := p.zeroChoiceJob pk seed
      j.zeroKeySeeds.map (fun t => .key (j.primitive.n, t)) ++
        (j.zeroEncryptionCalls (j.zeroKeys evalK)).map .encrypt ++
        [.choose (p.zeroChoiceArg evalK evalE pk seed)]
  else
    let j := linkJob x
    j.linkSeeds.map fun t => .key (j.primitive.n, t)

/-- Participating calls after decoding the original saved tags, including the selected external
guess and any native encryptions used to assemble its spliced public artifact. -/
@[expose] def ModLeveledGuessInput.guessCalls (x : ModLeveledGuessInput) : List GameCall :=
  let (_, state, _, _) := x
  if state.headD true then
    if state.tail.headD true then [] else [.guess (directArg x)]
  else if (spliceLayout (core x)).1 then
    (job x).encryptionCalls.map .encrypt ++
      withTestArgs evalCh evalE (state.tail.headD true) (testArg evalE x)
        fun c e g => [.choose c, .encrypt e, .guess g]
  else []

/-- Every native callback argument of a single complete replay. The outer encryption uses the
selected message and the final stage receives its ciphertext and the same choice's saved state. -/
@[expose] def ModLeveledGameParameters.replayCalls (world : Bool)
    (x : ModLeveledGameParameters × List Bool) : List GameCall :=
  withReplayArgs evalK evalE evalCh world x fun k c e g =>
    .key k :: (choiceCalls evalK evalE c ++
      .encrypt e :: ModLeveledGuessInput.guessCalls evalE evalCh g)

/-- Maximum charge over both worlds and every tape of the specified width. The machine does
not enumerate these tapes. This finite maximum supplies a scalar ceiling for the proof. -/
@[expose] def ModLeveledGameParameters.peakCharge (p : ModLeveledGameParameters) (width : ℕ)
    (charge : GameCall → ℕ) : ℕ :=
  listMax (fun tape => max (listMax charge (replayCalls evalK evalE evalCh false (p, tape)))
    (listMax charge (replayCalls evalK evalE evalCh true (p, tape)))) (BitString.enumList width)

/-- The peak charge is the least ceiling for that component on the specified tape width. -/
theorem ModLeveledGameParameters.peakCharge_le_iff (p : ModLeveledGameParameters) (width : ℕ)
    (charge : GameCall → ℕ) (b : ℕ) :
    peakCharge evalK evalE evalCh p width charge ≤ b ↔
      ∀ world (tape : List Bool), tape.length = width →
        ∀ c ∈ replayCalls evalK evalE evalCh world (p, tape), charge c ≤ b := by
  constructor
  · intro h world tape ht c hc
    have hs := (le_listMax (f := fun bits => max
      (listMax charge (replayCalls evalK evalE evalCh false (p, bits)))
      (listMax charge (replayCalls evalK evalE evalCh true (p, bits))))
      (BitString.mem_enumList.mpr ht)).trans h
    cases world
    · exact (le_listMax hc).trans ((le_max_left _ _).trans hs)
    · exact (le_listMax hc).trans ((le_max_right _ _).trans hs)
  · intro h
    exact listMax_le fun tape ht => max_le
      (listMax_le (h false tape (BitString.mem_enumList.mp ht)))
      (listMax_le (h true tape (BitString.mem_enumList.mp ht)))

/-- Every supplied native resource has four finite scalar ceilings on an allocated run.
Taking the peak separately for each component removes the need to postulate scalar bounds. -/
theorem ModLeveledGameParameters.charge_le_participating_peaks
    (p : ModLeveledGameParameters) (width : ℕ)
    (K : ℕ × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (C : (ℕ × List Bool) × List Bool → ℕ) (G : (ℕ × List Bool × List Bool) × List Bool → ℕ)
    (world : Bool) (tape : List Bool) (ht : tape.length = width) :
    let peak := peakCharge evalK evalE evalCh p width
    ∀ c ∈ replayCalls evalK evalE evalCh world (p, tape), GameCall.charge K E C G c ≤
      GameCall.ceiling (peak (GameCall.charge K 0 0 0)) (peak (GameCall.charge 0 E 0 0))
        (peak (GameCall.charge 0 0 C 0)) (peak (GameCall.charge 0 0 0 G)) c := by
  intro peak c hc
  have bound (resource : GameCall → ℕ) : resource c ≤ peak resource :=
    (peakCharge_le_iff evalK evalE evalCh p width resource _).mp le_rfl world tape ht c hc
  cases c
  · exact bound (GameCall.charge K 0 0 0)
  · exact bound (GameCall.charge 0 E 0 0)
  · exact bound (GameCall.charge 0 0 C 0)
  · exact bound (GameCall.charge 0 0 0 G)

/-- Every external guess in the original game receives a false-prefixed challenge. This holds
for both signed link games, the direct fallback, and arbitrary raw input lengths. -/
theorem ModLeveledGameParameters.guess_tag_of_mem_replayCalls (world : Bool)
    (x : ModLeveledGameParameters × List Bool) {arg}
    (h : GameCall.guess arg ∈ replayCalls evalK evalE evalCh world x) :
    let ((_, _, challenge), _) := arg
    ∃ ct, challenge = false :: ct := by
  let valid : GameCall → Prop := fun
    | .guess ((_, _, ct), _) => ∃ tail, ct = false :: tail
    | _ => True
  have choice (a : ChoiceInput) : ∀ c ∈ choiceCalls evalK evalE a, valid c := by
    simp only [choiceCalls]
    split_ifs <;>
      (try simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]) <;>
      simp [valid]
  have guess (a : ModLeveledGuessInput) : ∀ c ∈ ModLeveledGuessInput.guessCalls evalE evalCh a,
      valid c := by
    simp only [ModLeveledGuessInput.guessCalls]
    split_ifs <;>
      (try simp only [ModLeveledGuessInput.withTestArgs, List.forall_mem_append,
        List.forall_mem_map, List.forall_mem_cons]) <;> simp [ModLeveledGuessInput.directArg, valid]
  have all : ∀ c ∈ replayCalls evalK evalE evalCh world x, valid c := by
    simp only [replayCalls, withReplayArgs, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨True.intro, choice _, True.intro, guess _⟩
  exact all _ h

private theorem listMax_congr_mem {α : Type*} {l : List α} {f g : α → ℕ}
    (h : ∀ a ∈ l, f a = g a) : listMax f l = listMax g l :=
  congrArg (List.foldr max 0) (List.map_congr_left h)

variable {r s : GameCall → ℕ}

private theorem choiceCost_congr (P Q R : ℕ → ℕ) (time : Bool) (x : ChoiceInput)
    (h : ∀ a ∈ choiceCalls evalK evalE x, r a = s a) :
    choiceCost P Q R time evalK evalE (r ∘ .key) (r ∘ .encrypt) (r ∘ .choose) x =
      choiceCost P Q R time evalK evalE (s ∘ .key) (s ∘ .encrypt) (s ∘ .choose) x := by
  set tag := selectorTag (selectorInput x) with htag
  by_cases h₁ : tag.1 = true
  · by_cases h₂ : tag.2 = true
    · simp [choiceCost, choiceBranchCost, ← htag, h₁, h₂]
    · let z := zeroInput x
      let j := z.1.zeroChoiceJob z.targetKey z.tape
      let arg := z.1.zeroChoiceArg evalK evalE z.targetKey z.tape
      change ∀ a ∈ choiceCalls evalK evalE x, _ at h
      simp only [choiceCalls, ← htag, h₁, h₂,
        ite_true, Bool.false_eq_true, ite_false, List.forall_mem_append, List.forall_mem_map,
        List.forall_mem_singleton] at h
      obtain ⟨⟨hk, he⟩, hc⟩ := h
      have hk' : j.zeroKeyMax (r ∘ .key) = j.zeroKeyMax (s ∘ .key) := listMax_congr_mem hk
      have he' : j.zeroLinkMax (j.zeroKeys evalK) (r ∘ .encrypt) =
          j.zeroLinkMax (j.zeroKeys evalK) (s ∘ .encrypt) := listMax_congr_mem he
      change r (.choose arg) = s (.choose arg) at hc
      simp only [choiceCost, choiceBranchCost, ← htag,
        h₁, h₂, ite_true, Bool.false_eq_true, ite_false, Function.comp_apply]
      dsimp only [j, arg, z, ChoiceInput.targetKey, ChoiceInput.tape,
        Function.comp_apply] at hk' he' hc
      rw [hk', he', hc]
  · simp only [choiceCalls, ← htag, h₁, Bool.false_eq_true, ite_false, List.forall_mem_map] at h
    have hkey := listMax_congr_mem h
    simp only [choiceCost, choiceBranchCost, ← htag,
      h₁, Bool.false_eq_true, ite_false, Function.comp_apply]
    rw [hkey]


open ModLeveledGuessInput in
private theorem guessCost_congr (P D : ℕ → ℕ) (time : Bool) (x : ModLeveledGuessInput)
    (h : ∀ a ∈ ModLeveledGuessInput.guessCalls evalE evalCh x, r a = s a) :
    ModLeveledGuessInput.componentCost P D time evalCh evalE
      (r ∘ .choose) (r ∘ .encrypt) (r ∘ .guess) x =
    ModLeveledGuessInput.componentCost P D time evalCh evalE
      (s ∘ .choose) (s ∘ .encrypt) (s ∘ .guess) x := by
  obtain ⟨p, state, ct, tape⟩ := x
  let x : ModLeveledGuessInput := (p, state, ct, tape)
  by_cases h₁ : state.headD true = true
  · by_cases h₂ : state.tail.headD true = true
    · simp only [componentCost, cost, h₁, h₂, ite_true]
    · simp only [guessCalls, h₁, h₂, ite_true, Bool.false_eq_true, ite_false,
        List.forall_mem_singleton] at h
      simpa only [componentCost, cost, h₁, h₂, ite_true, Bool.false_eq_true, ite_false,
        Function.comp_apply] using
        congrArg ((encModLeveledGuessReplay x).length + ·) h
  · by_cases enabled : (spliceLayout (core x)).1 = true
    · change ∀ a ∈ guessCalls evalE evalCh x, _ at h
      simp only [guessCalls, show x.2.1 = state from rfl, h₁, enabled,
        Bool.false_eq_true, ite_false, ite_true,
        List.forall_mem_append, List.forall_mem_map] at h
      obtain ⟨he, ht⟩ := h
      have hs : (job x).encryptionMax (r ∘ .encrypt) =
          (job x).encryptionMax (s ∘ .encrypt) := listMax_congr_mem he
      have htest : testCost evalCh evalE (r ∘ .choose) (r ∘ .encrypt) (r ∘ .guess)
          (state.tail.headD true) (testArg evalE x) =
        testCost evalCh evalE (s ∘ .choose) (s ∘ .encrypt) (s ∘ .guess)
          (state.tail.headD true) (testArg evalE x) := by
        simp only [withTestArgs, List.forall_mem_cons] at ht
        simp only [testCost, withTestArgs, Function.comp_apply, ht.1, ht.2.1, ht.2.2]
      change componentCost P D time evalCh evalE _ _ _ x =
        componentCost P D time evalCh evalE _ _ _ x
      simp only [componentCost, cost, show x.2.1 = state from rfl, h₁, enabled,
        Bool.false_eq_true, ite_false, ite_true, artifactCost, hs, htest]
    · change componentCost P D time evalCh evalE _ _ _ x =
        componentCost P D time evalCh evalE _ _ _ x
      simp only [componentCost, cost, show x.2.1 = state from rfl, h₁, enabled,
        Bool.false_eq_true, ite_false]

/-- The whole native resource expression depends on the supplied callback clocks only through
the inputs occurring in this execution. This includes arbitrary raw tapes and rejected paths. -/
theorem ModLeveledGameParameters.replayCost_congr_of_mem (P Q R U W : ℕ → ℕ)
    (time world : Bool) (x : ModLeveledGameParameters × List Bool)
    (h : ∀ a ∈ replayCalls evalK evalE evalCh world x, r a = s a) :
    let bound := fun H : GameCall → ℕ =>
      replayCost evalK evalE evalCh (H ∘ .key) (H ∘ .encrypt)
        (choiceCost P Q R time evalK evalE (H ∘ .key) (H ∘ .encrypt) (H ∘ .choose))
        (ModLeveledGuessInput.componentCost U W time evalCh evalE
          (H ∘ .choose) (H ∘ .encrypt) (H ∘ .guess)) world x
    bound r = bound s := by
  simp only [replayCalls, withReplayArgs, List.forall_mem_cons, List.forall_mem_append] at h
  obtain ⟨hk, hc, he, hg⟩ := h
  have hc' := choiceCost_congr evalK evalE P Q R time _ hc
  have hg' := guessCost_congr evalE evalCh U W time _ hg
  simp only [replayCost, withReplayArgs, Function.comp_apply, hk, hc', he, hg']

end Cslib.Crypto.Homomorphic.Leveled
