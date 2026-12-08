/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.GuessTime

/-!
# Supported resource bounds for modular guessing

The splice, the adaptive public-key game and the direct zero-link branch are charged at their
actual supported choices, ciphertexts and seed lengths.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled.ModLeveledGuessInput

open Probability Turing.MultiTapeTM

/-- A numerical primitive envelope for the decoder, splice job and encoded public artifact.
Its inputs are the primitive parameters and the public-key and ciphertext length bounds. -/
@[expose] def primitiveSize (m : ModLeveledPrimitiveParameters) (pkBound ctBound : ℕ) : ℕ :=
  8 * ((encModLeveledPrimitiveParameters m).length + m.n + m.encCoins + ctBound +
    Scheme.rejectLinkState.length + Scheme.linkStateLengthBound m.depth m.capacity pkBound +
    publicKeyLengthBound m.depth m.capacity pkBound ctBound +
    m.depth * m.capacity * m.encCoins + 1)

private theorem length_raw_le (p : ModLeveledGameParameters) (state challenge tape : List Bool) :
    (encModLeveledGuessReplay ⟨p, state, challenge, tape⟩).length ≤
      16 * ((encModLeveledPrimitiveParameters p.primitive).length + p.chooseCoins + p.guessCoins +
        p.choiceBudget + state.length + challenge.length + tape.length + 1) := by
  simp only [encModLeveledGuessReplay_apply, encModLeveledGuessReplayFields, length_encProd,
    encModLeveledGameParameters_apply, encModLeveledGameParametersFields, encBits_apply,
    encUnary_apply, List.length_replicate]
  omega

private theorem length_core_le (x : ModLeveledGuessInput) (pkBound ctBound : ℕ)
    (hstate : x.state.tail.tail.length ≤ Scheme.rejectLinkState.length +
      Scheme.linkStateLengthBound x.parameters.primitive.depth x.parameters.primitive.capacity
        pkBound) :
    (encProd encModLeveledPrimitiveParameters encBits (core x)).length ≤
      primitiveSize x.parameters.primitive pkBound ctBound := by
  obtain ⟨p, state, ct, tape⟩ := x
  dsimp only at hstate
  simp only [core, length_encProd, encBits_apply, primitiveSize]
  omega

private theorem length_job_le (x : ModLeveledGuessInput) (pkBound ctBound : ℕ)
    (hstate : x.state.tail.tail.length ≤ Scheme.linkStateLengthBound x.parameters.primitive.depth
      x.parameters.primitive.capacity pkBound)
    (hchallenge : x.challenge.length ≤ ctBound)
    (hseed : (job x).seed.length ≤ x.parameters.primitive.depth * x.parameters.primitive.capacity *
      x.parameters.primitive.encCoins) :
    (encModLinkGuessJob (job x)).length ≤ primitiveSize x.parameters.primitive pkBound ctBound := by
  obtain ⟨p, state, ct, tape⟩ := x
  dsimp only at hstate hchallenge
  simp only [encModLinkGuessJob_apply, encModLinkGuessJobFields, length_encProd,
    encBits_apply, primitiveSize]
  change _ ≤ _ at hseed
  dsimp only [job] at hseed ⊢
  omega

private theorem length_test_le (p : ModLeveledGuessTestInput) (bound : ℕ)
    (hp : (encPublicKey p.instanceArg.2).length ≤ bound) :
    (encModLeveledGuessTestInput p).length ≤
      8 * (p.instanceArg.1 + bound + p.chooseCoins + p.encCoins + p.tape.length + 1) := by
  simp only [encModLeveledGuessTestInput_apply, encModLeveledGuessTestInputFields, length_encProd,
    encUnary_apply, List.length_replicate, encBits_apply]
  omega

/-- The adaptive test's callback clocks only see inputs that obey the actual allocation and
size hypotheses. Its raw encoding and the three scalar callback bounds suffice. -/
private theorem testCost_le (E : Scheme) (adv : Encryption.Adversary)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (TC : (ℕ × List Bool) × List Bool → ℕ) (TE : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (TG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
    (p : ModLeveledGuessTestInput) (bit : Bool) (qG pkBound ctBound pubBound V C K G : ℕ)
    (hpub : (encPublicKey p.instanceArg.2).length ≤ pubBound)
    (hfirst : (p.instanceArg.2.1.getD 0 []).length ≤ pkBound)
    (htape : p.tape.length = p.chooseCoins + p.encCoins + qG)
    (hchosen : ∀ artifact, (encPublicKey artifact).length ≤ pubBound →
      ProbComp.eval (adv.choose p.instanceArg.1 (encPublicKey artifact)) =
        (BitString.uniformList p.chooseCoins).map
          (evalCh (p.instanceArg.1, encPublicKey artifact)) ∧
      ∀ c ∈ (ProbComp.eval (adv.choose p.instanceArg.1 (encPublicKey artifact))).support,
        c.2.length ≤ V)
    (henc : ∀ pk, pk.length ≤ pkBound → ∀ b, ProbComp.eval (E.encrypt p.instanceArg.1 pk b) =
      (BitString.uniformList p.encCoins).map (evalE (p.instanceArg.1, pk, b)) ∧
      ∀ ct ∈ (ProbComp.eval (E.encrypt p.instanceArg.1 pk b)).support, ct.length ≤ ctBound)
    (hC : ∀ artifact, (encPublicKey artifact).length ≤ pubBound → ∀ s : List Bool,
      s.length = p.chooseCoins → TC ((p.instanceArg.1, encPublicKey artifact), s) ≤ C)
    (hK : ∀ pk, pk.length ≤ pkBound → ∀ b, ∀ s : List Bool,
      s.length = p.encCoins → TE ((p.instanceArg.1, pk, b), s) ≤ K)
    (hG : ∀ state ct : List Bool, state.length ≤ V → ct.length ≤ ctBound + 1 →
      ∀ s : List Bool, s.length = qG → TG ((p.instanceArg.1, state, ct), s) ≤ G) :
    testCost evalCh evalE TC TE TG bit p ≤ (encModLeveledGuessTestInput p).length + C + K + G := by
  let c := ((p.instanceArg.1, encPublicKey p.instanceArg.2), p.tape.take p.chooseCoins)
  let chosen := evalCh c.1 c.2
  let rest := p.tape.drop p.chooseCoins
  let b := if bit then chosen.1.2 else chosen.1.1
  let pk := p.instanceArg.2.1.getD 0 []
  have l₁ : c.2.length = p.chooseCoins := by simp [c, List.length_take, htape]; omega
  have l₂ : (rest.take p.encCoins).length = p.encCoins := by simp [rest, htape]; omega
  have l₃ : (rest.drop p.encCoins).length = qG := by simp [rest, htape]
  have hc := hchosen p.instanceArg.2 hpub
  have he := henc pk hfirst b
  have hc' : chosen ∈ (ProbComp.eval
      (adv.choose p.instanceArg.1 (encPublicKey p.instanceArg.2))).support := by
    rw [hc.1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, BitString.mem_support_uniformList_iff.mpr l₁, rfl⟩
  have he' : evalE (p.instanceArg.1, pk, b) (rest.take p.encCoins) ∈
      (ProbComp.eval (E.encrypt p.instanceArg.1 pk b)).support := by
    rw [he.1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, BitString.mem_support_uniformList_iff.mpr l₂, rfl⟩
  have choose := hC p.instanceArg.2 hpub c.2 l₁
  have encrypt := hK pk hfirst b _ l₂
  have guess := hG chosen.2 (false :: evalE (p.instanceArg.1, pk, b) (rest.take p.encCoins))
    (hc.2 _ hc') (by simpa using Nat.succ_le_succ (he.2 _ he')) _ l₃
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left choose _) encrypt) guess

/-- Semantic component replay and output sizes, independent of native time and workspace. -/
structure ComponentLaws (E : Scheme) (adv : Encryption.Adversary)
    (m : ModLeveledPrimitiveParameters) (pkBound ctBound qCh V : ℕ)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool) : Prop where
  /-- Public and secret lengths of generated keys. -/
  keys : ∀ k ∈ (ProbComp.eval (E.keyGen m.n)).support,
    k.1.length ≤ pkBound ∧ k.2.length ≤ m.capacity
  /-- Exact bounded-key encryption replay and supported ciphertext length. -/
  encrypt : ∀ pk, pk.length ≤ pkBound → ∀ b, ProbComp.eval (E.encrypt m.n pk b) =
    (BitString.uniformList m.encCoins).map (evalE (m.n, pk, b)) ∧
    ∀ ct ∈ (ProbComp.eval (E.encrypt m.n pk b)).support, ct.length ≤ ctBound
  /-- Actual bounded-artifact choice replay and supported saved-state length. -/
  choose : ∀ artifact, (encPublicKey artifact).length ≤
    publicKeyLengthBound m.depth m.capacity pkBound ctBound →
    ProbComp.eval (adv.choose m.n (encPublicKey artifact)) =
      (BitString.uniformList qCh).map (evalCh (m.n, encPublicKey artifact)) ∧
    ∀ c ∈ (ProbComp.eval (adv.choose m.n (encPublicKey artifact))).support, c.2.length ≤ V

/-- Support and scalar costs of the three callbacks on their declared domains.
The key bound applies to actual generated keys and the choice bound to encoded bounded artifacts. -/
structure ComponentBounds (E : Scheme) (adv : Encryption.Adversary)
    (m : ModLeveledPrimitiveParameters) (pkBound ctBound qCh qGu V C K G : ℕ)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (TC : (ℕ × List Bool) × List Bool → ℕ) (TE : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (TG : (ℕ × List Bool × List Bool) × List Bool → ℕ) : Prop
    extends ComponentLaws E adv m pkBound ctBound qCh V evalCh evalE where
  /-- Choice resource at one allocated seed. -/
  choiceCost : ∀ artifact, (encPublicKey artifact).length ≤
    publicKeyLengthBound m.depth m.capacity pkBound ctBound → ∀ s : List Bool,
    s.length = qCh → TC ((m.n, encPublicKey artifact), s) ≤ C
  /-- Encryption resource at one allocated seed. -/
  encCost : ∀ pk, pk.length ≤ pkBound → ∀ b, ∀ s : List Bool, s.length = m.encCoins →
    TE ((m.n, pk, b), s) ≤ K
  /-- Guess resource at one allocated seed and bounded correlated arguments. -/
  guessCost : ∀ state ct : List Bool, state.length ≤ V → ct.length ≤ ctBound + 1 →
    ∀ s : List Bool, s.length = qGu → TG ((m.n, state, ct), s) ≤ G

private theorem encryptionMax_le {j : ModLinkGuessJob}
    {F : (ℕ × List Bool × Bool) × List Bool → ℕ} {bound : ℕ}
    (h : ∀ k ∈ ModLinkGuessJob.keys (Scheme.linkStateDecoder.decode j.saved), ∀ b,
      ∀ tape : List Bool, tape.length = j.primitive.encCoins →
      F ((j.primitive.n, k.1, b), tape) ≤ bound) : j.encryptionMax F ≤ bound := by
  apply listMax_le
  intro call hc
  obtain ⟨k, hk, b, seed, hs, rfl⟩ := spliceEncryptionCalls_input hc
  exact h k hk b seed hs

private theorem active_cost_le {E : Scheme} {adv : Encryption.Adversary}
    {m : ModLeveledPrimitiveParameters} {pkBound ctBound qCh qGu V C K G : ℕ}
    {evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {TC : (ℕ × List Bool) × List Bool → ℕ} {TE : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {TG : (ℕ × List Bool × List Bool) × List Bool → ℕ}
    (h : ComponentBounds E adv m pkBound ctBound qCh qGu V C K G evalCh evalE TC TE TG)
    (time bit : Bool) (x : ModLeveledGuessInput) (hm : x.parameters.primitive = m)
    (hCh : x.parameters.chooseCoins = qCh) (hGu : x.parameters.guessCoins = qGu)
    (htape : x.tape.length = leveledGuessCoinBudget m.depth m.capacity m.encCoins qCh qGu)
    (hcipher : x.challenge.length ≤ ctBound)
    (hctx : let ctx := Scheme.linkStateDecoder.decode (job x).saved
      ctx.2.1.length + ctx.2.2.2.2.1.length + 1 = m.depth ∧
      ctx.2.2.2.2.2 < ctx.2.2.1.2.length ∧
      (job x).saved.length ≤ Scheme.linkStateLengthBound m.depth m.capacity pkBound ∧
      (∀ k ∈ ModLinkGuessJob.keys ctx, k.1.length ≤ pkBound ∧ k.2.length ≤ m.capacity) ∧
      (job x).keyWidth ≤ m.capacity ∧
      ModLinkGuessJob.countBound ctx (job x).keyWidth ≤ 8 * (m.depth * m.capacity + 1))
    (P : ℕ → ℕ) (pmax : ℕ) (hP : ∀ k ≤ primitiveSize m pkBound ctBound, P k ≤ pmax) :
    artifactCost time P evalE TE (job x) + testCost evalCh evalE TC TE TG bit (testArg evalE x) ≤
      pmax * (ctBound + 1) + (if time then 8 * (m.depth * m.capacity + 1) else 1) * K +
      8 * (primitiveSize m pkBound ctBound + qCh + x.tape.length + 1) + C + K + G := by
  let j := job x
  let a := testArg evalE x
  obtain ⟨hdepth, hcut, hsaved, hkeys, _, hcount⟩ := hctx
  have hjm : j.primitive = m := hm
  have hjd : j.primitive.depth = m.depth := congrArg (·.depth) hjm
  have hjc : j.primitive.capacity = m.capacity := congrArg (·.capacity) hjm
  have hje : j.primitive.encCoins = m.encCoins := congrArg (·.encCoins) hjm
  have hln : (spliceLayout (core x)).2 = (m.depth * m.capacity - 1) * m.encCoins := by
    change (Scheme.linkStateDecoder.decode x.state.tail.tail).2.1.length +
      (Scheme.linkStateDecoder.decode x.state.tail.tail).2.2.2.2.1.length + 1 = m.depth at hdepth
    dsimp only [spliceLayout, core]
    rw [hdepth, hm]
  have hdc : 0 < m.depth * m.capacity := by
    have hc := hkeys (Scheme.linkStateDecoder.decode (job x).saved).2.2.1
      (by simp [ModLinkGuessJob.keys])
    exact Nat.mul_pos (by omega) (by omega)
  have hsplit : (m.depth * m.capacity - 1) * m.encCoins + m.encCoins =
      m.depth * m.capacity * m.encCoins := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have hseed : j.seed.length = (m.depth * m.capacity - 1) * m.encCoins := by
    change (x.tape.take (spliceLayout (core x)).2).length = _
    rw [List.length_take, hln, htape, Nat.min_eq_left]
    unfold leveledGuessCoinBudget
    omega
  have hrem : a.tape.length = qCh + m.encCoins + qGu := by
    change (x.tape.drop (spliceLayout (core x)).2).length = _
    rw [List.length_drop, hln, htape]
    unfold leveledGuessCoinBudget
    omega
  have hout := j.artifact_size_of_exact_seed E evalE pkBound ctBound
    (by simpa only [hjc] using hkeys) hcut (hdepth.trans hjd.symm) hcipher
    (by simpa only [hjd, hjc, hje] using hseed) (by simpa only [hjm] using h.encrypt)
  have htest := testCost_le E adv evalCh evalE TC TE TG a bit qGu pkBound ctBound
    (publicKeyLengthBound m.depth m.capacity pkBound ctBound) V C K G
    (by change (encPublicKey (j.artifact evalE)).length ≤ _; simpa only [hjd, hjc] using hout.1)
    hout.2 (by simpa only [a, testArg, hm, hCh] using hrem)
    (by simpa only [a, testArg, hm, hCh] using h.choose)
    (by simpa only [a, testArg, hm] using h.encrypt)
    (by simpa only [a, testArg, hm, hCh] using h.choiceCost)
    (by simpa only [a, testArg, hm] using h.encCost)
    (by simpa only [a, testArg, hm] using h.guessCost)
  have hmax : j.encryptionMax TE ≤ K := by
    apply encryptionMax_le
    intro k hk b t ht
    simpa only [hjm] using h.encCost k.1 (hkeys k hk).1 b t (hje ▸ ht)
  have hsize : j.encryptionMax (fun p => (evalE p.1 p.2).length) ≤ ctBound := by
    apply encryptionMax_le
    intro k hk b t ht
    obtain ⟨law, bound⟩ := h.encrypt k.1 (hkeys k hk).1 b
    apply bound
    rw [law]
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨t, BitString.mem_support_uniformList_iff.mpr (hje ▸ ht), by simp only [hjm]⟩
  have hjlen := length_job_le x pkBound ctBound (by rw [hm]; exact hsaved)
    (by simpa only [hm] using hcipher) (by rw [hm]; exact hseed.le.trans (by omega))
  have hp := Nat.mul_le_mul (hP _ (hm ▸ hjlen)) (Nat.succ_le_succ hsize)
  have hver : (if time then ModLinkGuessJob.countBound (Scheme.linkStateDecoder.decode j.saved)
      j.keyWidth else 1) ≤ (if time then 8 * (m.depth * m.capacity + 1) else 1) := by
    cases time
    · exact le_rfl
    · exact hcount
  have hn := Nat.mul_le_mul hver hmax
  have hlen := length_test_le a _ hout.1
  have hlen' : (encModLeveledGuessTestInput a).length ≤
      8 * (primitiveSize m pkBound ctBound + qCh + x.tape.length + 1) := by
    apply hlen.trans
    change 8 * (x.parameters.primitive.n +
      publicKeyLengthBound j.primitive.depth j.primitive.capacity pkBound ctBound +
      x.parameters.chooseCoins + x.parameters.primitive.encCoins +
      (x.tape.drop (spliceLayout (core x)).2).length + 1) ≤ _
    rw [hm, hCh, List.length_drop]
    dsimp only [primitiveSize]
    rw [hjd, hjc]
    omega
  have ha : artifactCost time P evalE TE j =
      P (encModLinkGuessJob j).length * (j.encryptionMax (fun p => (evalE p.1 p.2).length) + 1) +
        (if time then ModLinkGuessJob.countBound (Scheme.linkStateDecoder.decode j.saved) j.keyWidth
          else 1) * j.encryptionMax TE := by cases time <;> simp [artifactCost]
  rw [show job x = j from rfl, ha]
  change P (encModLinkGuessJob j).length * (j.encryptionMax (fun p => (evalE p.1 p.2).length) + 1) ≤
    pmax * (ctBound + 1) at hp
  apply (Nat.add_le_add (Nat.add_le_add hp hn) htest).trans
  omega

/-- A supported signed modular choice gives a scalar bound for the original branch-sensitive
clock. Both preprocessing polynomials are evaluated only on bounded primitive arguments.
Time charges the encryption traversal, while workspace charges a constant number of calls. -/
theorem cost_le_of_supported {E : Scheme} {adv : Encryption.Adversary}
    {m : ModLeveledPrimitiveParameters} {pkBound ctBound qCh qGu V C K G : ℕ}
    {evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {TC : (ℕ × List Bool) × List Bool → ℕ} {TE : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {TG : (ℕ × List Bool × List Bool) × List Bool → ℕ}
    (h : ComponentBounds E adv m pkBound ctBound qCh qGu V C K G evalCh evalE TC TE TG)
    (time : Bool) (P D : ℕ → ℕ) (pmax dmax : ℕ)
    (hP : ∀ k ≤ primitiveSize m pkBound ctBound, P k ≤ pmax)
    (hD : ∀ k ≤ primitiveSize m pkBound ctBound, D k ≤ dmax)
    (coins depth capacity : ℕ → ℕ) (hd : depth m.n = m.depth) (hc : capacity m.n = m.capacity)
    (target : List Bool × List Bool) (htarget : target ∈ (ProbComp.eval (E.keyGen m.n)).support)
    (choice : (Bool × Bool) × List Bool)
    (hchoice : choice ∈ (ProbComp.eval ((modLeveledAdversary E coins depth capacity adv).choose
      m.n target.1)).support)
    (challenge tape : List Bool) (hcipher : challenge.length ≤ ctBound)
    (htape : tape.length = leveledGuessCoinBudget m.depth m.capacity m.encCoins qCh qGu) :
    let x : ModLeveledGuessInput :=
      ⟨ModLeveledGameParameters.prepare m qCh qGu, choice.2, challenge, tape⟩
    let B := modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu
    cost D (artifactCost time P evalE TE) TG (testCost evalCh evalE TC TE TG) evalE x ≤
      256 * (pmax * (ctBound + 1) + dmax + primitiveSize m pkBound ctBound + B + V + C + G +
        (1 + if time then 8 * (m.depth * m.capacity + 1) else 1) * K + 1) := by
  let p := ModLeveledGameParameters.prepare m qCh qGu
  let x : ModLeveledGuessInput := ⟨p, choice.2, challenge, tape⟩
  let B := modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu
  let z := primitiveSize m pkBound ctBound
  let copies := if time then 8 * (m.depth * m.capacity + 1) else 1
  let rhs := 256 * (pmax * (ctBound + 1) + dmax + z + B + V + C + G + (1 + copies) * K + 1)
  change cost D (artifactCost time P evalE TE) TG (testCost evalCh evalE TC TE TG) evalE x ≤ rhs
  have htB : tape.length ≤ B := by dsimp [B, modLeveledGameCoinBudget]; omega
  have hChB : qCh ≤ B := by dsimp [B, modLeveledGameCoinBudget, leveledGuessCoinBudget]; omega
  have hGuB : qGu ≤ B := by dsimp [B, modLeveledGameCoinBudget, leveledGuessCoinBudget]; omega
  have hce : qGu ≤ tape.length := by rw [htape]; unfold leveledGuessCoinBudget; omega
  have hpb : p.choiceBudget ≤ B := by
    dsimp [B, modLeveledGameCoinBudget, p, ModLeveledGameParameters.prepare]
    omega
  have hml : (encModLeveledPrimitiveParameters m).length + ctBound ≤ z := by
    dsimp only [z, primitiveSize]; omega
  have raw (hstate : choice.2.length ≤ z + V + 2) :
      (encModLeveledGuessReplay x).length ≤ 128 * (z + B + V + 1) := by
    apply (length_raw_le p choice.2 challenge tape).trans
    change 16 * ((encModLeveledPrimitiveParameters m).length + qCh + qGu + p.choiceBudget +
      choice.2.length + challenge.length + tape.length + 1) ≤ _
    omega
  have simple (hr : (encModLeveledGuessReplay x).length ≤ 128 * (z + B + V + 1)) :
      (encModLeveledGuessReplay x).length + dmax + G ≤ rhs := by
    dsimp only [rhs]
    omega
  have link (bit : Bool) (c : (Bool × Bool) × List Bool)
      (hs : c ∈ (ProbComp.eval ((E.modLinkAdversary coins depth capacity
        (publicKeyGame E adv bit)).choose m.n target.1)).support)
      (hstate : choice.2 = false :: bit :: c.2) :
      cost D (artifactCost time P evalE TE) TG (testCost evalCh evalE TC TE TG) evalE x ≤ rhs := by
    have hj : (job x).saved = c.2 := by simp [job, x, hstate]
    have hm : (job x).primitive = m := rfl
    have hz : Scheme.rejectLinkState.length + Scheme.linkStateLengthBound m.depth m.capacity
        pkBound ≤ z := by dsimp [z, primitiveSize]; omega
    by_cases ha : (Scheme.linkStateDecoder.decode (job x).saved).1 = true
    · have facts := ModLinkGuessJob.supported_link_context E coins depth capacity
        (publicKeyGame E adv bit) (job x) pkBound target c hj hs htarget
        (by simpa only [hm, hc] using h.keys) ha
      simp only [hm, hd, hc] at facts
      have ls : c.2.length ≤ Scheme.linkStateLengthBound m.depth m.capacity pkBound :=
        hj ▸ facts.2.2.1
      have raw' := raw (by rw [hstate]; simp only [List.length_cons]; omega)
      have cd := hD _ (length_core_le x pkBound ctBound (by
        change choice.2.tail.tail.length ≤ Scheme.rejectLinkState.length +
          Scheme.linkStateLengthBound m.depth m.capacity pkBound
        simpa only [hstate, List.tail_cons] using ls.trans (Nat.le_add_left _ _)))
      have active := active_cost_le h time bit x rfl rfl rfl htape hcipher facts P pmax hP
      have first : x.state.headD true = false := by simp [x, hstate]
      have second : x.state.tail.headD true = bit := by simp [x, hstate]
      have ena : (spliceLayout (core x)).1 = true := ha
      simp only [cost, first, second, ena, Bool.false_eq_true, ite_false, ite_true]
      change _ + (_ + _) ≤ rhs
      dsimp only [rhs]
      change _ ≤ pmax * (ctBound + 1) + copies * K +
        8 * (z + qCh + tape.length + 1) + C + K + G at active
      rw [Nat.add_mul, one_mul]
      omega
    · have rejected : c = Scheme.rejectLinkChoice := by
        rcases E.modLinkAdversary_choose_support coins depth capacity _ m.n target.1 c hs
          with he | ⟨_, _, _, _, _, _, _, _, he⟩
        · exact he
        · simp [hj, he] at ha
      have l := raw (by rw [hstate, rejected]; change Scheme.rejectLinkState.length + 2 ≤ _; omega)
      have cd := hD _ (length_core_le x pkBound ctBound (by
        change choice.2.tail.tail.length ≤ _
        rw [hstate, rejected]
        exact Nat.le_add_right _ _))
      have first : x.state.headD true = false := by simp [x, hstate]
      have ena : (spliceLayout (core x)).1 ≠ true := ha
      simp only [cost, first, ena, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact (by omega : _ ≤ (encModLeveledGuessReplay x).length + dmax + G).trans (simple l)
  rcases modLeveledAdversary_choose_support E adv coins depth capacity m.n target.1 choice hchoice
    with rfl | ⟨c, hs, hc⟩ | ⟨c, hs, hc⟩ | ⟨c, hs, hc'⟩
  · have l := raw (by change 2 ≤ _; omega)
    exact (show (encModLeveledGuessReplay x).length + 0 ≤ _ by omega).trans (simple l)
  · exact link false c hs (congrArg Prod.snd hc)
  · exact link true c hs (congrArg Prod.snd hc)
  · have ls := zeroLinkAdversary_choose_state_length_le E adv depth m.n m.capacity pkBound
        ctBound V target.1 (h.keys _ htarget).1 h.keys (fun pk hp b => (h.encrypt pk hp b).2)
        (by simpa only [hd] using fun a ha => (h.choose a ha).2) hs
    have hstate : choice.2 = true :: false :: c.2 := congrArg Prod.snd hc'
    have l := raw (by rw [hstate]; simp only [List.length_cons]; omega)
    have direct := h.guessCost c.2 (false :: challenge) ls (by simpa using Nat.succ_le_succ hcipher)
      (tape.take qGu) (by simp [hce])
    have heq : directArg x = ((m.n, c.2, false :: challenge), tape.take qGu) := by
      simp [directArg, x, p, hstate, ModLeveledGameParameters.prepare]
    have first : x.state.headD true = true := by simp [x, hstate]
    have second : x.state.tail.headD true = false := by simp [x, hstate]
    simp only [cost, first, second, heq, Bool.false_eq_true, ite_false, ite_true]
    exact (show _ ≤ (encModLeveledGuessReplay x).length + dmax + G by omega).trans (simple l)

/-- Before choosing the adversary callbacks, choose a single polynomial in primitive data.
The remaining terms are linear in the complete tape allocation and saved-state bound. The
same supported result charges time by encryption multiplicity and workspace by a maximum. -/
theorem exists_supported_guess_envelope (P D : ℕ → ℕ)
    (hP : PolynomiallyBounded P) (hD : PolynomiallyBounded D) :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧ ∀ {E : Scheme} {adv : Encryption.Adversary}
    {m : ModLeveledPrimitiveParameters} {pkBound ctBound qCh qGu V C K G : ℕ}
    {evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool}
    {evalE : (ℕ × List Bool × Bool) → List Bool → List Bool}
    {TC : (ℕ × List Bool) × List Bool → ℕ} {TE : (ℕ × List Bool × Bool) × List Bool → ℕ}
    {TG : (ℕ × List Bool × List Bool) × List Bool → ℕ}
    (_ : ComponentBounds E adv m pkBound ctBound qCh qGu V C K G evalCh evalE TC TE TG)
    (time : Bool)
    (coins depth capacity : ℕ → ℕ) (_ : depth m.n = m.depth) (_ : capacity m.n = m.capacity)
    (target : List Bool × List Bool) (_ : target ∈ (ProbComp.eval (E.keyGen m.n)).support)
    (choice : (Bool × Bool) × List Bool)
    (_ : choice ∈ (ProbComp.eval ((modLeveledAdversary E coins depth capacity adv).choose
      m.n target.1)).support)
    (challenge tape : List Bool) (_ : challenge.length ≤ ctBound)
    (_ : tape.length = leveledGuessCoinBudget m.depth m.capacity m.encCoins qCh qGu),
    let x : ModLeveledGuessInput :=
      ⟨ModLeveledGameParameters.prepare m qCh qGu, choice.2, challenge, tape⟩
    let B := modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu
    cost D (artifactCost time P evalE TE) TG (testCost evalCh evalE TC TE TG) evalE x ≤
      F (primitiveSize m pkBound ctBound) + 2304 * (B + V +
        if time then (m.depth * m.capacity + 1) * K + C + G else max K (max C G)) := by
  obtain ⟨cp, ep, hp⟩ := polynomiallyBounded_iff_le.mp hP
  obtain ⟨cd, ed, hd⟩ := polynomiallyBounded_iff_le.mp hD
  let F := fun z => 256 * (cp * (z + 1) ^ ep * (z + 1) + cd * (z + 1) ^ ed + z + 1)
  refine ⟨F, by dsimp [F]; fun_prop, ?_⟩
  intro E adv m pkBound ctBound qCh qGu V C K G evalCh evalE TC TE TG h time coins depth capacity
    hd' hc target htarget choice hchoice challenge tape hcipher htape
  let z := primitiveSize m pkBound ctBound
  have hdom (c e i : ℕ) (hi : i ≤ z) : c * (i + 1) ^ e ≤ c * (z + 1) ^ e := by gcongr
  have ho := cost_le_of_supported h time P D (cp * (z + 1) ^ ep) (cd * (z + 1) ^ ed)
    (fun i hi => (hp i).trans (hdom cp ep i hi)) (fun i hi => (hd i).trans (hdom cd ed i hi))
    coins depth capacity hd' hc target htarget choice hchoice challenge tape hcipher htape
  apply ho.trans
  have he : ctBound ≤ z := by dsimp [z, primitiveSize]; omega
  have hm := Nat.mul_le_mul_left (cp * (z + 1) ^ ep) (Nat.succ_le_succ he)
  change cp * (z + 1) ^ ep * (ctBound + 1) ≤ cp * (z + 1) ^ ep * (z + 1) at hm
  change 256 * (_ + _ + z + _ + V + C + G + _ * K + 1) ≤ F z + _
  have h₁ : K ≤ max K (max C G) := le_max_left _ _
  have h₂ : C ≤ max K (max C G) := (le_max_left C G).trans (le_max_right _ _)
  have h₃ : G ≤ max K (max C G) := (le_max_right C G).trans (le_max_right _ _)
  have hk : K ≤ (m.depth * m.capacity + 1) * K := Nat.le_mul_of_pos_left _ (by omega)
  cases time <;> simp only [F, Bool.false_eq_true, ite_false, ite_true] <;>
    nlinarith only [hm, hk, h₁, h₂, h₃]

/-- A single monotone polynomial bounds the primitive arguments in terms of the sum of
primitive resource sizes, including an independent ciphertext length allowance. -/
theorem exists_primitiveSize_majorant :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧ Monotone F ∧
      ∀ (m : ModLeveledPrimitiveParameters) (K L : ℕ), primitiveSize m K L ≤
        F (m.n + m.depth + m.capacity + m.indexCoins + m.keyCoins + m.encCoins + K + L + 1) := by
  let F := fun s => 8 * ((3 * s + 5) + s + s + s + Scheme.rejectLinkState.length +
    Scheme.linkStateLengthBound (s + 1) s s + publicKeyLengthBound s s s s + s * s * s + 1)
  refine ⟨F, ?_, ?_, ?_⟩
  · dsimp only [F, Scheme.linkStateLengthBound, publicKeyLengthBound]
    simp only [Nat.add_sub_cancel]
    fun_prop
  · intro i j hij
    dsimp only [F, Scheme.linkStateLengthBound, publicKeyLengthBound]
    simp only [Nat.add_sub_cancel]
    gcongr
  · intro m K L
    let s := m.n + m.depth + m.capacity + m.indexCoins + m.keyCoins + m.encCoins + K + L + 1
    have hm : (encModLeveledPrimitiveParameters m).length ≤ 3 * s + 5 := by
      simp only [encModLeveledPrimitiveParameters_apply, encModLeveledPrimitiveParametersFields,
        length_encProd, encUnary_apply, List.length_replicate, s]
      omega
    have hn : m.n ≤ s := by dsimp [s]; omega
    have hd : m.depth ≤ s := by dsimp [s]; omega
    have hc : m.capacity ≤ s := by dsimp [s]; omega
    have he : m.encCoins ≤ s := by dsimp [s]; omega
    have hk : K ≤ s := by dsimp [s]; omega
    have hl : Scheme.linkStateLengthBound m.depth m.capacity K ≤
        Scheme.linkStateLengthBound (s + 1) s s := by
      dsimp only [Scheme.linkStateLengthBound]
      simp only [Nat.add_sub_cancel]
      gcongr
      omega
    have hct : L ≤ s := by dsimp [s]; omega
    have hp := publicKeyLengthBound_mono hd hc hk hct
    change primitiveSize m K L ≤ F s
    dsimp only [primitiveSize, F]
    gcongr

end Cslib.Crypto.Homomorphic.Leveled.ModLeveledGuessInput
