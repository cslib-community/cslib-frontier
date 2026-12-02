/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Calls
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.AllocatedMachine
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Languages.Probabilistic.Norm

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

private theorem exists_seed_of_mem_zip_rows {α : Type*} {a : α} {l : List α} (ha : a ∈ l)
    (width : ℕ) (tape : List Bool) :
    ∃ t, (a, t) ∈ l.zip (BitString.listRows l.length width tape) := by
  have h := List.map_fst_zip (l₁ := l) (l₂ := BitString.listRows l.length width tape) (by simp)
  obtain ⟨⟨b, t⟩, ht, rfl⟩ := List.mem_map.mp (h.symm ▸ ha)
  exact ⟨t, ht⟩

private theorem bit_call_of_mem (n width : ℕ) (pk bits tape : List Bool) {b : Bool}
    (hb : b ∈ bits) : ∃ seed, ((n, pk, b), seed) ∈ bitEncryptionCalls n width pk bits tape := by
  obtain ⟨seed, hs⟩ := exists_seed_of_mem_zip_rows hb width tape
  exact ⟨seed, List.mem_map.mpr ⟨(b, seed), hs, rfl⟩⟩

private theorem keyLinks_law_of_calls (n w C : ℕ) (zero : Bool)
    (keys : List (List Bool × List Bool)) (tape : List Bool)
    (hcap : ∀ k ∈ keys, k.2.length ≤ C)
    (h : ∀ a ∈ keyLinkEncryptionCalls n w C zero keys tape,
      let ((k, pk, b), _) := a
      ProbComp.eval (E.encrypt k pk b) = (BitString.uniformList w).map (evalE (k, pk, b))) :
    ProbComp.eval (if zero then E.encryptZeroKeyLinks n keys else E.encryptKeyLinks n keys) =
      (BitString.uniformList ((keys.zip keys.tail).length * (C * w))).map
        (Scheme.encryptKeyLinksCoins evalE n w C zero keys) := by
  have hp : (if zero then E.encryptZeroKeyLinks n keys else E.encryptKeyLinks n keys) =
      (keys.zip keys.tail).mapM fun edge => E.encryptBits n edge.2.1
        (if zero then List.replicate edge.1.2.length false else edge.1.2) := by
    cases zero <;> rfl
  rw [hp]
  apply ProbComp.eval_mapM_of_uniformList
  intro edge he
  obtain ⟨row, hr⟩ := exists_seed_of_mem_zip_rows he (C * w) tape
  apply E.eval_encryptBits_eq_map_coins_of_le
  · intro b hb
    obtain ⟨seed, hs⟩ := bit_call_of_mem n w edge.2.1 _ _ hb
    exact h ((n, edge.2.1, b), seed) (List.mem_flatMap.mpr ⟨(edge, row), hr, hs⟩)
  · exact Nat.mul_le_mul_right w (by cases zero <;> simpa using hcap _ (List.of_mem_zip he).1)

private theorem selected_test_law (bit : Bool) (n : ℕ) (qK qE qCh qGu : ℕ → ℕ)
    (artifact : List (List Bool) × List (List (List Bool)))
    (law : ∀ tape : List Bool, tape.length = qCh n + (qE n + qGu n) →
      ModLeveledGuessInput.withTestArgs evalCh evalE bit ((n, artifact), qCh n, qE n, tape)
        fun c e g => ∀ call ∈ [GameCall.choose c, .encrypt e, .guess g],
          call.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    ProbComp.eval (publicKeyGame E adv bit n artifact) =
      (BitString.uniformList (qCh n + (qE n + qGu n))).map
        (publicKeyGameCoins evalCh evalE evalGu bit (qCh n) (qE n) (n, artifact)) := by
  let pk := artifact.1.getD 0 []
  let choose := evalCh (n, encPublicKey artifact)
  let msg := fun s => if bit then (choose s).1.2 else (choose s).1.1
  let enc := fun s => evalE (n, pk, msg s)
  let result := fun s t => evalGu (n, (choose s).2, false :: enc s t)
  have calls (s t u : List Bool) (hs : s.length = qCh n) (ht : t.length = qE n)
      (hu : u.length = qGu n) :
      ProbComp.eval (adv.choose n (encPublicKey artifact)) =
        (BitString.uniformList (qCh n)).map choose ∧
      ProbComp.eval (E.encrypt n pk (msg s)) = (BitString.uniformList (qE n)).map (enc s) ∧
      ProbComp.eval (adv.guess n (choose s).2 (false :: enc s t)) =
        (BitString.uniformList (qGu n)).map (result s t) := by
    simpa [ModLeveledGuessInput.withTestArgs, List.take_left' hs, List.drop_left' hs,
      List.take_left' ht, List.drop_left' ht, GameCall.samplerLaw, pk, choose, msg, enc, result]
      using law (s ++ (t ++ u)) (by simp [hs, ht, hu])
  let pad (w : ℕ) := List.replicate w false
  have length_pad (w : ℕ) : (pad w).length = w := List.length_replicate
  trans (BitString.uniformList (qCh n)).bind fun s =>
    (BitString.uniformList (qE n)).bind fun t => (BitString.uniformList (qGu n)).map (result s t)
  · simp only [publicKeyGame, ProbComp.eval_bind]
    have hc := (calls (pad _) (pad _) (pad _) (length_pad _) (length_pad _) (length_pad _)).1
    rw [hc, PMF.bind_map]
    apply PMF.bind_congr_on_support
    intro s hs
    have hs' := BitString.length_of_mem_support_uniformList hs
    have he := (calls s (pad _) (pad _) hs' (length_pad _) (length_pad _)).2.1
    dsimp only [Function.comp_def]
    have he' : ProbComp.eval (E.encrypt n pk (msg s)) =
        (BitString.uniformList (qE n)).map (enc s) :=
      he
    rw [show ProbComp.eval (E.encrypt n _ _) = _ from he', PMF.bind_map]
    apply PMF.bind_congr_on_support
    intro t ht
    exact (calls s t (pad _) hs' (BitString.length_of_mem_support_uniformList ht)
      (length_pad _)).2.2
  · exact (BitString.uniformList_map_split3 _ _ _ _).symm


private theorem splice_bit_law (n w budget : ℕ) (pk : List Bool) (cut : ℕ)
    (suffix challenge tape : List Bool)
    (h : ∀ a ∈ spliceBitEncryptionCalls n w pk cut suffix tape,
      let ((k, pk, b), _) := a
      ProbComp.eval (E.encrypt k pk b) = (BitString.uniformList w).map (evalE (k, pk, b)))
    (hbudget : (cut + suffix.length) * w ≤ budget) :
    ProbComp.eval (E.spliceEncryptedBit n pk cut suffix challenge) =
      (BitString.uniformList budget).map fun t => Scheme.spliceEncryptedBitCoins evalE n w pk
        cut suffix challenge (t.take ((cut + suffix.length) * w)) := by
  have front := E.eval_encryptBits_eq_map_coins evalE n w pk (List.replicate cut false)
    (fun b hb => by
      obtain ⟨t, ht⟩ := bit_call_of_mem n w pk _ _ hb
      exact h _ (List.mem_append_left _ ht))
  have back := E.eval_encryptBits_eq_map_coins evalE n w pk suffix (fun b hb => by
    obtain ⟨t, ht⟩ := bit_call_of_mem n w pk _ _ hb
    exact h _ (List.mem_append_right _ ht))
  trans (BitString.uniformList ((cut + suffix.length) * w)).map
    (Scheme.spliceEncryptedBitCoins evalE n w pk cut suffix challenge)
  · simp only [Scheme.spliceEncryptedBit, ProbComp.eval_bind, ProbComp.eval_pure, front, back,
    List.length_replicate, PMF.bind_map, Function.comp_def, Nat.add_mul]
    simpa only [Scheme.spliceEncryptedBitCoins, PMF.map, Function.comp_def] using
      (BitString.uniformList_map_split _ _ _).symm
  · rw [← BitString.uniformList_take hbudget, PMF.map_comp]
    rfl

private theorem splice_law_of_calls
    (n encCoins capacity : ℕ) (before : List (List Bool × List Bool))
    (predecessor next : List Bool × List Bool) (after : List (List Bool × List Bool))
    (cut : ℕ) (challenge tape : List Bool)
    (hcut : cut < predecessor.2.length)
    (hwidth : ∀ key ∈ before ++ predecessor :: next :: after, key.2.length ≤ capacity)
    (h : ∀ a ∈ spliceEncryptionCalls n encCoins capacity before predecessor next after cut tape,
      let ((k, pk, b), _) := a
      ProbComp.eval (E.encrypt k pk b) = (BitString.uniformList encCoins).map (evalE (k, pk, b))) :
    ProbComp.eval (E.spliceEncryptedKeyLink n before predecessor next after cut challenge) =
      (BitString.uniformList (((before.length + after.length + 1) * capacity - 1) * encCoins)).map
        (Scheme.spliceEncryptedKeyLinkCoins evalE n encCoins capacity before predecessor next after
          cut challenge) := by
  have hpred := hwidth predecessor (by simp)
  have hmemF {key} (hkey : key ∈ before ++ [predecessor]) :
      key ∈ before ++ predecessor :: next :: after := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hkey ⊢
    exact hkey.elim Or.inl (Or.inr ∘ Or.inl)
  have hmemB {key} (hkey : key ∈ next :: after) :
      key ∈ before ++ predecessor :: next :: after :=
    List.mem_append_right _ (List.mem_cons_of_mem _ hkey)
  have hfront := keyLinks_law_of_calls E evalE n encCoins capacity false
    (before ++ [predecessor]) _ (fun key hk => hwidth key (hmemF hk))
    (fun _ ha => h _ (List.mem_append_left _ ha))
  have hback := keyLinks_law_of_calls E evalE n encCoins capacity true
    (next :: after) _ (fun key hk => hwidth key (hmemB hk))
    (fun _ ha => h _ (List.mem_append_right _ (List.mem_append_right _ ha)))
  have hfrontLength : ((before ++ [predecessor]).zip (before ++ [predecessor]).tail).length =
      before.length := by simp
  have hbackLength : ((next :: after).zip (next :: after).tail).length = after.length := by simp
  simp only [Bool.false_eq_true, ↓reduceIte, hfrontLength] at hfront
  simp only [↓reduceIte, hbackLength] at hback
  have hmiddle := splice_bit_law E evalE n encCoins
    ((capacity - 1) * encCoins) next.1 cut (predecessor.2.drop (cut + 1)) challenge _
    (fun _ ha => h _ (List.mem_append_right _ (List.mem_append_left _ ha)))
    (Nat.mul_le_mul_right encCoins (by simp only [List.length_drop]; omega))
  have hsize : ((before.length + after.length + 1) * capacity - 1) * encCoins =
      before.length * (capacity * encCoins) +
        ((capacity - 1) * encCoins + after.length * (capacity * encCoins)) := by
    have : (before.length + after.length + 1) * capacity =
        before.length * capacity + after.length * capacity + capacity := by ring
    have hsub : (before.length + after.length + 1) * capacity - 1 =
        before.length * capacity + (capacity - 1) + after.length * capacity := by omega
    rw [hsub]
    ring
  simp only [pmf_norm, Scheme.spliceEncryptedKeyLink, hfront, hmiddle, hback]
  rw [hsize]
  unfold Scheme.spliceEncryptedKeyLinkCoins
  simpa only [PMF.map, Function.comp_def] using
    (BitString.uniformList_map_split3 _ _ _ _).symm

private theorem zero_law_of_calls (p : ModLeveledGameParameters) (D : ℕ → ℕ)
    (pk : List Bool) (hdepth : p.primitive.depth = D p.primitive.n)
    (hkey : ProbComp.eval (E.keyGen p.primitive.n) =
      (BitString.uniformList p.primitive.keyCoins).map (evalK p.primitive.n))
    (hcap : ∀ s : List Bool, s.length = p.primitive.keyCoins →
      (evalK p.primitive.n s).2.length ≤ p.primitive.capacity)
    (law : ∀ t : List Bool, t.length = p.primitive.zeroLinkPrefix + p.chooseCoins →
      let j := p.zeroChoiceJob pk t
      (∀ a ∈ j.zeroEncryptionCalls (j.zeroKeys evalK),
        let ((n, key, b), _) := a
        ProbComp.eval (E.encrypt n key b) =
          (BitString.uniformList p.primitive.encCoins).map (evalE (n, key, b))) ∧
      (let ((n, artifact), _) := p.zeroChoiceArg evalK evalE pk t
       ProbComp.eval (adv.choose n artifact) =
         (BitString.uniformList p.chooseCoins).map (evalCh (n, artifact)))) :
    let m := p.primitive
    ProbComp.eval ((zeroLinkAdversary E D adv).choose m.n pk) =
      (BitString.uniformList (m.depth * m.keyCoins +
        (m.depth * m.capacity * m.encCoins + p.chooseCoins))).map
        (zeroLinkChooseCoins evalK evalE evalCh m.n m.depth m.capacity m.keyCoins
          m.encCoins pk) := by
  dsimp only
  let m := p.primitive
  let K := m.depth * m.keyCoins
  let L := m.depth * m.capacity * m.encCoins
  let keys := fun s => (BitString.listRows m.depth m.keyCoins s).map (evalK m.n)
  let all := fun s => (pk, ((keys s).headD ([], [])).2) :: keys s
  let links := fun s => Scheme.encryptKeyLinksCoins evalE m.n m.encCoins m.capacity true (all s)
  let art := fun s t => encPublicKey (pk :: (keys s).map Prod.fst, links s t)
  have laws (s t u : List Bool) (hs : s.length = K) (ht : t.length = L)
      (hu : u.length = p.chooseCoins) :
      (∀ a ∈ keyLinkEncryptionCalls m.n m.encCoins m.capacity true (all s) t,
        let ((k, key, b), _) := a
        ProbComp.eval (E.encrypt k key b) = (BitString.uniformList m.encCoins).map
          (evalE (k, key, b))) ∧
      ProbComp.eval (adv.choose m.n (art s t)) =
        (BitString.uniformList p.chooseCoins).map (evalCh (m.n, art s t)) := by
    have hst : (s ++ t).length = m.zeroLinkPrefix := by simp [hs, ht, K, L,
      ModLeveledPrimitiveParameters.zeroLinkPrefix]
    have h := law ((s ++ t) ++ u) (by rw [List.length_append, hst, hu])
    change s.length = p.primitive.depth * p.primitive.keyCoins at hs
    change t.length = p.primitive.depth * p.primitive.capacity * p.primitive.encCoins at ht
    simpa only [ModLeveledGameParameters.zeroChoiceJob, ModLeveledGameParameters.zeroChoiceArg,
      ModLeveledChoiceJob.zeroEncryptionCalls, ModLeveledChoiceJob.zeroKeys,
      ModLeveledChoiceJob.zeroKeySeeds, ModLeveledChoiceJob.zeroArtifact,
      List.take_left' hst, List.take_left' hs, List.drop_left' hs,
      List.take_of_length_le ht.le, all, keys, art, links, m] using h
  trans (BitString.uniformList K).bind fun s => (BitString.uniformList L).bind fun t =>
    (BitString.uniformList p.chooseCoins).map (evalCh (m.n, art s t))
  · simp only [zeroLinkAdversary, ProbComp.eval_bind, ← hdepth,
      ProbComp.eval_replicate_of_uniformList _ _ _ _ hkey, PMF.bind_map, Function.comp_def]
    apply PMF.bind_congr_on_support
    intro s hs
    have hs' := BitString.length_of_mem_support_uniformList hs
    have cap : ∀ k ∈ keys s, k.2.length ≤ m.capacity := by
      intro k hk
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hk
      exact hcap _ (BitString.length_of_mem_listRows hr)
    have head : ((keys s).headD ([], [])).2.length ≤ m.capacity := by
      generalize ht : keys s = ks at cap ⊢
      cases ks with | nil => simp | cons k ks => exact cap k (by simp)
    have hlaws := laws s (List.replicate L false) (List.replicate p.chooseCoins false) hs'
      List.length_replicate List.length_replicate
    have hlinks := keyLinks_law_of_calls E evalE m.n m.encCoins m.capacity true (all s) _
      (List.forall_mem_cons.mpr ⟨head, cap⟩) hlaws.1
    have hlen : ((all s).zip (all s).tail).length = m.depth := by simp [all, keys]
    simp only [ite_true, hlen, ← Nat.mul_assoc] at hlinks
    change ((ProbComp.eval (E.encryptZeroKeyLinks m.n (all s))).bind _) = _
    rw [hlinks, PMF.bind_map]
    apply PMF.bind_congr_on_support
    intro t ht
    exact (laws s t (List.replicate p.chooseCoins false) hs'
      (BitString.length_of_mem_support_uniformList ht) List.length_replicate).2
  · exact (BitString.uniformList_map_split3 _ _ _ _).symm

private abbrev metadata (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) :=
  (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1

/-- The complete original modular choice law from fresh sampler identities on the selected
branch of exactly allocated choice tapes. This includes the empty-range zero fallback. -/
theorem choice_law_of_calls (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (hkey : ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n))
    (hcap : ∀ s : List Bool, s.length = qK n → (evalK n s).2.length ≤ C n)
    (law : ∀ t : List Bool, 
        t.length = (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1.choiceBudget →
      ∀ a ∈ ModLeveledGameParameters.choiceCalls evalK evalE
        ((ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1, pk, t),
        a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    let p := (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1
    ProbComp.eval ((modLeveledAdversary E i D C adv).choose n pk) =
      (BitString.uniformList p.choiceBudget).map (p.choose evalK evalE evalCh pk) := by
  let p := metadata i D C qK qE qCh qGu n
  let pad := List.replicate (i n) false
  have hpad : pad.length = i n := List.length_replicate
  have hzPad : BitString.binaryValue pad = 0 := BitString.binaryValue_replicate_false _
  apply eval_modLeveledAdversary_choose_eq_map_coins_of_reachable_zero E adv i D C evalK
    (fun a seed => zeroLinkChooseCoins evalK evalE evalCh a.1 (D a.1) (C a.1) (qK a.1) (qE a.1)
      a.2 seed) n (qK n) (D n * qK n + (D n * C n * qE n + qCh n)) pk hkey
  · intro enabled
    obtain ⟨first, hf, htag⟩ : ∃ first : List Bool, first.length = i n ∧
        ModLeveledGameParameters.selectorTag (p.primitive, first, pad, pad) = (true, false) := by
      rcases enabled with h | ⟨first, hf, h₀, h₁⟩
      · exact ⟨pad, hpad, by simp [ModLeveledGameParameters.selectorTag, p, metadata,
          ModLeveledGameParameters.sampleInput, ModLeveledGameParameters.prepare, h]⟩
      · exact ⟨first, hf, by simp [ModLeveledGameParameters.selectorTag, p, metadata,
          ModLeveledGameParameters.sampleInput, ModLeveledGameParameters.prepare, h₀, h₁, hzPad]⟩
    apply zero_law_of_calls E adv evalK evalE evalCh p D pk rfl hkey hcap
    intro t ht
    have hw : (first ++ (pad ++ (pad ++ t))).length = p.choiceBudget := by
      change t.length = D n * qK n + D n * C n * qE n + qCh n at ht
      change _ = 3 * i n + (D n * qK n + (D n * C n * qE n + qCh n))
      simp only [List.length_append, hf, hpad, ht]
      omega
    have h := law (first ++ (pad ++ (pad ++ t))) hw
    change ∀ a ∈ ModLeveledGameParameters.choiceCalls evalK evalE
      (p, pk, first ++ (pad ++ (pad ++ t))), _ at h
    have tag : ModLeveledGameParameters.selectorTag
        (ModLeveledGameParameters.selectorInput (p, pk, first ++ (pad ++ (pad ++ t)))) =
        (true, false) := by
      change ModLeveledGameParameters.selectorTag
        (p.primitive, (first ++ (pad ++ (pad ++ t))).take (i n),
          (((first ++ (pad ++ (pad ++ t))).drop (i n)).take (i n)),
          ((((first ++ (pad ++ (pad ++ t))).drop (i n)).drop (i n)).take (i n))) = _
      simpa only [List.take_left' hf, List.drop_left' hf, List.take_left' hpad,
        List.drop_left' hpad] using htag
    have cut : ModLeveledGameParameters.zeroInput (p, pk, first ++ (pad ++ (pad ++ t))) =
        (p, pk, t) := by
      change (p, pk, (((first ++ (pad ++ (pad ++ t))).drop (i n)).drop (i n)).drop (i n)) = _
      simp only [List.drop_left' hf, List.drop_left' hpad]
    simp only [ModLeveledGameParameters.choiceCalls, tag, cut, ite_true, Bool.false_eq_true,
      ite_false, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton] at h
    exact ⟨fun a ha => by
      obtain ⟨⟨k, key, b⟩, seed⟩ := a
      have he := h.1.2 ((k, key, b), seed) ha
      obtain ⟨_, _, _, _, _, _, eq⟩ := keyLinkEncryptionCalls_input ha
      obtain rfl : k = n := congrArg (fun x => x.1.1) eq
      exact he, h.2⟩
  · omega

private theorem active_guess_law (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) (bit : Bool)
    (before : List (List Bool × List Bool)) (pred : List Bool × List Bool) (pk : List Bool)
    (after : List (List Bool × List Bool)) (cut : ℕ) (ct : List Bool)
    (hlen : before.length + after.length + 1 = D n) (hcut : cut < pred.2.length)
    (hcap : ∀ k ∈ before ++ pred :: after, k.2.length ≤ C n)
    (law : ∀ t : List Bool, t.length = leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n) →
      ∀ a ∈ ModLeveledGuessInput.guessCalls evalE evalCh (metadata i D C qK qE qCh qGu n,
        false :: bit :: Scheme.activeLinkState before pred pk after cut, ct, t),
        a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    ProbComp.eval (E.guessLink (publicKeyGame E adv bit) n
        (Scheme.activeLinkState before pred pk after cut) ct) =
      (BitString.uniformList (leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n))).map
        (Scheme.guessLinkCoins evalE (publicKeyGameCoins evalCh evalE evalGu bit (qCh n) (qE n))
          n (qE n) (C n) (Scheme.activeLinkState before pred pk after cut) ct) := by
  let target := (pk, List.replicate pred.2.length false)
  let front := ((before.length + after.length + 1) * C n - 1) * qE n
  let tail := qCh n + (qE n + qGu n)
  let keys := before ++ pred :: target :: after
  let links := Scheme.spliceEncryptedKeyLinkCoins evalE n (qE n) (C n) before pred target after
    cut ct
  let art := fun s => (keys.map Prod.fst, links s)
  have hpred := hcap pred (by simp)
  have hpos : 1 ≤ D n * C n := Nat.mul_le_mul (by omega : 1 ≤ D n) (by omega : 1 ≤ C n)
  have size : front + tail = leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n) := by
    dsimp only [front, tail]
    rw [hlen]
    calc
      _ = ((D n * C n - 1) + 1) * qE n + qCh n + qGu n := by ring
      _ = _ := by rw [Nat.sub_add_cancel hpos]; rfl
  have calls (s t : List Bool) (hs : s.length = front) (ht : t.length = tail) :
      (∀ a ∈ spliceEncryptionCalls n (qE n) (C n) before pred target after cut s,
        (GameCall.encrypt a).samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) ∧
      ModLeveledGuessInput.withTestArgs evalCh evalE bit ((n, art s), qCh n, qE n, t)
        (fun c e g => ∀ a ∈ [GameCall.choose c, .encrypt e, .guess g],
          a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) := by
    have all := law (s ++ t) (by rw [List.length_append, hs, ht, size])
    dsimp only [front] at hs
    simpa only [ModLeveledGuessInput.guessCalls, List.headD_cons, List.tail_cons,
      Bool.false_eq_true, ite_false, ModLeveledGuessInput.core, ModLeveledGuessInput.spliceLayout,
      Scheme.linkStateDecoder_decode_active, ite_true, ModLeveledGuessInput.job,
      ModLinkGuessJob.encryptionCalls, ModLinkGuessJob.replacement, ModLeveledGuessInput.testArg,
      ModLinkGuessJob.artifact, ModLinkGuessJob.keys, ModLeveledGuessInput.withTestArgs,
      List.forall_mem_append,
      List.forall_mem_map, List.take_left' hs, List.drop_left' hs,
      metadata, ModLeveledGameParameters.sampleInput, ModLeveledGameParameters.prepare,
      target, keys, art, links] using all
  have hwidth : ∀ k ∈ keys, k.2.length ≤ C n := by
    intro k hk
    simp only [keys, List.mem_append, List.mem_cons] at hk
    rcases hk with hk | rfl | rfl | hk
    · exact hcap _ (by simp [hk])
    · exact hpred
    · simpa [target] using hpred
    · exact hcap _ (by simp [hk])
  have he := (calls (List.replicate front false) (List.replicate tail false)
    List.length_replicate List.length_replicate).1
  have hsplice := splice_law_of_calls E evalE n (qE n) (C n) before pred target after cut ct _
    hcut hwidth (fun a ha => by
      obtain ⟨_, _, _, _, _, rfl⟩ := spliceEncryptionCalls_input ha
      exact he _ ha)
  rw [Scheme.guessLink_active, ProbComp.eval_bind, hsplice, PMF.bind_map, ← size]
  trans (BitString.uniformList front).bind fun s => (BitString.uniformList tail).map
    (publicKeyGameCoins evalCh evalE evalGu bit (qCh n) (qE n) (n, art s))
  · apply PMF.bind_congr_on_support
    intro s hs
    apply selected_test_law E adv evalK evalE evalCh evalGu bit n qK qE qCh qGu
    exact fun t ht => (calls s t (BitString.length_of_mem_support_uniformList hs) ht).2
  · unfold Scheme.guessLinkCoins
    simp only [Scheme.linkStateDecoder_decode_active, ite_true]
    exact (BitString.uniformList_map_split _ _ _).symm

/-- The tagged guess of a supported original choice consumes only the sampler identities on
its own allocated tapes. A rejected branch returns immediately. An active branch keeps the
same correlated saved state and challenge through its splice and adaptive test. -/
theorem guess_law_of_calls (i D C qK qE qCh qGu : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (choice : (Bool × Bool) × List Bool) (ct : List Bool)
    (hwidth : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k.2.length ≤ C n)
    (hchoice : choice ∈ (ProbComp.eval ((modLeveledAdversary E i D C adv).choose n pk)).support)
    (law : ∀ t : List Bool, t.length = leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n) →
      ∀ a ∈ ModLeveledGuessInput.guessCalls evalE evalCh
        ((ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1, choice.2, ct, t),
        a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
    let p := (ModLeveledGameParameters.sampleInput i D C qK qE qCh qGu n).1
    ProbComp.eval ((modLeveledAdversary E i D C adv).guess n choice.2 ct) =
      (BitString.uniformList (leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n))).map
        (p.guess evalCh evalE evalGu choice.2 ct) := by
  let p := metadata i D C qK qE qCh qGu n
  let budget := leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n)
  have link (bit : Bool) (c : (Bool × Bool) × List Bool)
      (hc : c ∈ (ProbComp.eval
        ((E.modLinkAdversary i D C (publicKeyGame E adv bit)).choose n pk)).support)
      (hl : ∀ t : List Bool, t.length = budget →
        ∀ a ∈ ModLeveledGuessInput.guessCalls evalE evalCh (p, false :: bit :: c.2, ct, t),
          a.samplerLaw E adv evalK evalE evalCh evalGu qK qE qCh qGu) :
      ProbComp.eval (E.guessLink (publicKeyGame E adv bit) n c.2 ct) =
        (BitString.uniformList budget).map (Scheme.guessLinkCoins evalE
          (publicKeyGameCoins evalCh evalE evalGu bit (qCh n) (qE n)) n (qE n) (C n) c.2 ct) := by
    rcases E.modLinkAdversary_choose_support i D C _ n pk c hc with rfl |
      ⟨before, pred, after, cut, hlen, hkeys, _, hcut, rfl⟩
    · simp [Scheme.rejectLinkChoice, ProbComp.eval_pure, PMF.map, Function.comp_def]
    · exact active_guess_law E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu n bit
        before pred pk after cut ct hlen hcut (fun k hk => hwidth _ (hkeys k hk)) hl
  change ProbComp.eval _ = (BitString.uniformList budget).map
    (modLeveledGuessCoins evalCh evalE evalGu n (C n) (qE n) (qCh n) (qGu n) choice.2 ct)
  unfold modLeveledGuessCoins
  rcases modLeveledAdversary_choose_support E adv i D C n pk choice hchoice with rfl |
    ⟨chosen, hchosen, rfl⟩ | ⟨chosen, hchosen, rfl⟩ | ⟨chosen, _, rfl⟩
  · simp [modLeveledAdversary, leveledAdversary, rejectLeveledChoice,
      ProbComp.eval_pure, PMF.map, Function.comp_def]
  · simpa only [modLeveledAdversary, leveledAdversary, tagLeveledChoice, List.headD_cons,
      List.tail_cons, Bool.false_eq_true, ite_false, Scheme.linkAdversary]
      using link false chosen hchosen law
  · simpa only [modLeveledAdversary, leveledAdversary, tagLeveledChoice, swapLeveledChoice,
      List.headD_cons, List.tail_cons, Bool.false_eq_true, ite_false, ite_true,
      Scheme.linkAdversary] using link true chosen hchosen law
  · have h := law (List.replicate budget false) List.length_replicate
    have hlaw : ProbComp.eval (adv.guess n chosen.2 (false :: ct)) =
        (BitString.uniformList (qGu n)).map (evalGu (n, chosen.2, false :: ct)) :=
      h (.guess (ModLeveledGuessInput.directArg
        (p, true :: false :: chosen.2, ct, List.replicate budget false)))
        (by simp [ModLeveledGuessInput.guessCalls, tagLeveledChoice, p, metadata])
    have hfits : qGu n ≤ budget := by dsimp [budget, leveledGuessCoinBudget]; omega
    rw [← BitString.uniformList_take hfits, PMF.map_comp] at hlaw
    simpa only [modLeveledAdversary, leveledAdversary, zeroLinkAdversary, tagLeveledChoice,
      List.headD_cons, List.tail_cons, Bool.false_eq_true, ite_false,
      ite_true, Function.comp_def] using hlaw

end Cslib.Crypto.Homomorphic.Leveled
