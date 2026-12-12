/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.OutputBounds
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ChoiceScalar
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.GuessBounds

/-!
# Component time and workspace for the complete modular leveled encryption game

The polynomial for key handling, selector arithmetic, and link serialization is chosen before
the primitive and adversary implementations. The full allocated tape and actual adversary
saved state enter linearly. Time counts the possible key and bit-encryption invocations.
Workspace uses the peak of the independently bounded original component workspaces.
The participating-input theorem uses only the actual callback arguments of each allocated
execution. Its bounded-domain companion accepts scalar ceilings over the full input domains.

This is an original native execution bound for the library reduction. Relating its parameters
to the input length and depth of [Gentry2009], Theorem 4, remains open.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

namespace ModLeveledGameParameters

/-- Native cost of one resource at a fixed parameter. The allocations for the external
adversary and its saved-state bound enter outside the primitive preprocessing polynomial. -/
@[expose] def allocatedCost (P : ℕ → ℕ) (time : Bool) (m : ModLeveledPrimitiveParameters)
    (qCh qGu K L V RK RE RC RG : ℕ) : ℕ :=
  P (m.resourceSize K L) +
    modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu +
    V + componentBound time m.depth m.capacity RK RE RC RG

private theorem cost_parts (time : Bool) (m : ModLeveledPrimitiveParameters) (K E C G : ℕ) :
    let all := componentBound time m.depth m.capacity K E C G
    K ≤ all ∧ E ≤ all ∧
      (if time then (m.depth + 1) * K + (m.depth * m.capacity + 1) * E + C
        else max K (max E C)) ≤ all ∧
      (if time then (m.depth * m.capacity + 1) * E + C + G else max E (max C G)) ≤ all := by
  have hK := Nat.le_mul_of_pos_left K (Nat.succ_pos m.depth)
  have hE := Nat.le_mul_of_pos_left E (Nat.succ_pos (m.depth * m.capacity))
  cases time <;> simp only [componentBound, Bool.false_eq_true, ite_false, ite_true,
    Nat.succ_eq_add_one] at * <;> omega

end ModLeveledGameParameters

open ModLeveledGameParameters
open ModLeveledAllocatedTape (toReplay)

private theorem exists_scalarCost_le (P Q R U W : ℕ → ℕ)
    (hP : PolynomiallyBounded P) (hmP : Monotone P) (hQ : PolynomiallyBounded Q) (hmQ : Monotone Q)
    (hR : PolynomiallyBounded R) (hmR : Monotone R) (hU : PolynomiallyBounded U)
    (hW : PolynomiallyBounded W) :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (E : Scheme) (adv : Encryption.Adversary)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ) (world : Bool)
      (a : ModLeveledAllocatedTape i D C qK qE qCh qGu) (time : Bool)
      (rk : ℕ × List Bool → ℕ) (re : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (rc : (ℕ × List Bool) × List Bool → ℕ) (rg : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (k e ch gu : ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    let x := (prepare (m a.n) (qCh a.n) (qGu a.n), a.tape)
    ProbComp.eval (E.keyGen a.n) = (BitString.uniformList (qK a.n)).map (evalK a.n) →
    (∀ seed : List Bool, seed.length = qK a.n → rk (a.n, seed) ≤ k) →
    ModLeveledGuessInput.ComponentBounds E adv (m a.n) (K a.n) (L a.n) (qCh a.n) (qGu a.n)
      (V a.n) ch e gu evalCh evalE rc re rg →
    replayCost evalK evalE evalCh rk re (choiceCost P Q R time evalK evalE rk re rc)
      (ModLeveledGuessInput.componentCost U W time evalCh evalE rc re rg) world x ≤
      (66 + 256 + 2304) * (allocatedCost F time (m a.n) (qCh a.n) (qGu a.n)
        (K a.n) (L a.n) (V a.n) k e ch gu + 1) := by
  obtain ⟨FC, hFC, _, HC⟩ :=
    exists_choiceCost_le_of_allocated P Q R hP hmP hQ hmQ hR hmR
  obtain ⟨FG, hFG, HG⟩ := ModLeveledGuessInput.exists_supported_guess_envelope U W hU hW
  obtain ⟨c, d, hgrowth⟩ := polynomiallyBounded_iff_le.mp hFG
  obtain ⟨size, hsize, _, hdom⟩ := ModLeveledGuessInput.exists_primitiveSize_majorant
  let F := fun s => s + FC s + c * (size s + 1)^d
  refine ⟨F, by dsimp only [F]; fun_prop, ?_⟩
  intro E adv evalK evalE evalCh i D C qK qE qCh qGu K L V world a time rk re rc rg k e ch gu
    m x keyBound hk h
  let n := a.n
  let s := (m n).resourceSize (K n) (L n)
  let B := modLeveledGameCoinBudget (i n) (D n) (C n) (qK n) (qE n) (qCh n) (qGu n)
  let all := componentBound time (D n) (C n) k e ch gu
  have parts := cost_parts time (m n) k e ch gu
  change k ≤ all ∧ e ≤ all ∧ _ ∧ _ at parts
  have encBound (pk : List Bool) (hpk : pk.length ≤ K n) (b : Bool) :=
    h.encrypt pk hpk b
  change _ ≤ (66 + 256 + 2304) * (F s + B + V n + all + 1)
  apply replayCost_le_of_supported E adv evalK evalE evalCh i D C qK qE qCh qGu world
    n (K n) (L n) (F s + B + V n + all) 256 2304 rk re _ _
    keyBound h.keys encBound (fun art ha => (h.choose art ha).1) a.tape a.length_eq
  · change s + a.tape.length ≤ _
    rw [show a.tape.length = B from a.length_eq]
    dsimp only [F]; omega
  · intro seed hseed
    exact (hk seed hseed).trans (by omega)
  · intro pk hpk b seed hseed
    exact (h.encCost pk hpk b seed hseed).trans (by omega)
  · intro target htarget seed hseed
    have z := HC (m n) (qCh n) (qGu n) (K n) (L n) E evalK evalE time rk re rc k e ch
      target seed htarget keyBound h.keys h.encrypt hk h.encCost h.choiceCost hseed
    apply z.trans
    change 256 * (FC s + B + _) ≤ _
    dsimp only [F, all, s, m, n, ModLeveledPrimitiveParameters.resourceSize] at parts ⊢
    omega
  · intro target htarget chosen hchosen ct hct' seed hseed
    have hlen := (encBound target.1 (h.keys target htarget).1 _).2 ct hct'
    have z := HG h time i D C rfl rfl target htarget chosen hchosen ct seed hlen hseed
    unfold ModLeveledGuessInput.componentCost
    apply z.trans
    have hz := (hgrowth (ModLeveledGuessInput.primitiveSize (m n) (K n) (L n))).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right
        (hdom (m n) (K n) (L n)) 1) d))
    change FG (ModLeveledGuessInput.primitiveSize (m n) (K n) (L n)) +
      2304 * (B + V n + _) ≤ _
    dsimp only [F, all, s, m, n, ModLeveledPrimitiveParameters.resourceSize] at hz parts ⊢
    omega

/-- One preprocessing polynomial simultaneously bounds the original game in either challenge
world. Each of the four component certificates states independent native time and workspace.
The two component-domain hypotheses bound those clocks on allocated seeds and carry the
original supported length and replay laws. -/
theorem exists_modLeveledGame_replay_bound_of_bounded_domains :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (E : Scheme) (adv : Encryption.Adversary)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (tK sK tE sE tCh sCh tGu sGu : ℕ → ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    ComputableInO (fun x => evalK x.1 x.2) (encProd encUnary encBits) (encProd encBits encBits)
      TK SK →
    ComputableInO (fun x => evalE x.1 x.2) encBitEncryptionSeed encBits TE SE →
    ComputableInO (fun x => evalCh x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInO (fun x => evalGu x.1 x.2) (encProd (encKeyedInput encBits) encBits)
      encBool TG SG →
    (∀ n, ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n)) →
    (∀ n (seed : List Bool), seed.length = qK n →
      TK (n, seed) ≤ tK n ∧ SK (n, seed) ≤ sK n) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (L n) (qCh n) (qGu n)
      (V n) (tCh n) (tE n) (tGu n) evalCh evalE TC TE TG) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (L n) (qCh n) (qGu n)
      (V n) (sCh n) (sE n) (sGu n) evalCh evalE SC SE SG) →
    ∀ world, ComputableInO (fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
      modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world a.n a.tape)
      (encModLeveledAllocatedTape i D C qK qE qCh qGu) encBool
      (fun a => allocatedCost F true (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (tK a.n) (tE a.n) (tCh a.n) (tGu a.n))
      (fun a => allocatedCost F false (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (sK a.n) (sE a.n) (sCh a.n) (sGu a.n)) := by
  obtain ⟨P, Q, R, U, W, hP, hmP, hQ, hmQ, hR, hmR, hU, hW, raw⟩ := exists_replayCost
  obtain ⟨F, hF, major⟩ := exists_scalarCost_le P Q R U W hP hmP hQ hmQ hR hmR hU hW
  refine ⟨F, hF, ?_⟩
  intro E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu m hK hE hC hG hkey hkc ht hs world
  have hr := (raw evalK evalE evalCh evalGu TK SK TE SE TC SC TG SG hK hE hC hG world).of_encIn_eq
    (encD := encModLeveledAllocatedTape i D C qK qE qCh qGu)
    toReplay (fun _ => rfl)
  exact hr.mono (66 + 256 + 2304)
    (fun a => major E adv evalK evalE evalCh i D C qK qE qCh qGu K L V world a true
      TK TE TC TG _ _ _ _ (hkey a.n) (fun seed hl => (hkc a.n seed hl).1) (ht a.n))
    (fun a => major E adv evalK evalE evalCh i D C qK qE qCh qGu K L V world a false
      SK SE SC SG _ _ _ _ (hkey a.n) (fun seed hl => (hkc a.n seed hl).2) (hs a.n))

-- The scalar estimate is mathematical: a bounded model may supply the intermediate support
-- facts. Its evaluators only need to agree with the native algorithm on the actual transcript.
private theorem exists_bounded_model (m : ModLeveledPrimitiveParameters) (qCh K L V : ℕ)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
    (keys : ∀ s : List Bool, s.length = m.keyCoins →
      (evalK m.n s).1.length ≤ K ∧ (evalK m.n s).2.length ≤ m.capacity) :
    ∃ (E : Scheme) (adv : Encryption.Adversary)
      (e : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (ch : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool),
      ProbComp.eval (E.keyGen m.n) = (BitString.uniformList m.keyCoins).map (evalK m.n) ∧
      ModLeveledGuessInput.ComponentLaws E adv m K L qCh V ch e ∧
      ∀ call, GameCall.outputBound evalK evalE evalCh K m.capacity L V call →
        GameCall.sameReply evalE e evalCh ch call := by
  let e := fun a s => (evalE a s).take L
  let ch : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool :=
    fun a s => ⟨(evalCh a s).toMessagePair, (evalCh a s).state.take V⟩
  let E : Scheme := {
    keyGen := fun n => evalK n <$> BitString.sampleList m.keyCoins
    encrypt := fun n pk b => e (n, pk, b) <$> BitString.sampleList m.encCoins
    decrypt := fun _ _ _ => false
    evaluate := fun _ _ _ _ => pure []
    permitted := fun _ _ => False }
  let adv : Encryption.Adversary := {
    choose := fun n pk => ch (n, pk) <$> BitString.sampleList qCh
    guess := fun _ _ _ => pure false }
  have keyLaw : ProbComp.eval (E.keyGen m.n) =
      (BitString.uniformList m.keyCoins).map (evalK m.n) := by
    simp only [E, ProbComp.eval_map, BitString.eval_sampleList]
  refine ⟨E, adv, e, ch, keyLaw, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk
    rw [keyLaw] at hk
    obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    exact keys s (BitString.mem_support_uniformList_iff.mp hs)
  · intro pk _ b
    simp only [E, ProbComp.eval_map, BitString.eval_sampleList, true_and, eq_self]
    intro ct hct
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hct
    exact List.length_take_le ..
  · intro artifact _
    simp only [adv, ProbComp.eval_map, BitString.eval_sampleList, true_and, eq_self]
    intro c hc
    obtain ⟨s, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    exact List.length_take_le ..
  · intro call h
    cases call with
    | key | guess => trivial
    | encrypt a => exact (List.take_of_length_le h).symm
    | choose a => exact Encryption.ChoiceOut.ext rfl rfl (List.take_of_length_le h).symm

/-- Native time and independent workspace of the original modular game. At each allocated tape
the output lengths and component resource ceilings need only hold on its executed calls. The
preprocessing polynomial precedes all callbacks, resource functions and adversary bounds. -/
theorem exists_modLeveledGame_replay_bound :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → Encryption.ChoiceOut Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (i D C qK qE qCh qGu K L V : ℕ → ℕ)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (tK sK tE sE tCh sCh tGu sGu : ℕ → ℕ),
    let m := fun n => (⟨n, i n, D n, C n, qK n, qE n⟩ : ModLeveledPrimitiveParameters)
    ComputableInO (fun x => evalK x.1 x.2) (encProd encUnary encBits) (encProd encBits encBits)
      TK SK →
    ComputableInO (fun x => evalE x.1 x.2) encBitEncryptionSeed encBits TE SE →
    ComputableInO (fun x => evalCh x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInO (fun x => evalGu x.1 x.2) (encProd (encKeyedInput encBits) encBits)
      encBool TG SG →
    (∀ world (a : ModLeveledAllocatedTape i D C qK qE qCh qGu),
      ∀ call ∈ replayCalls evalK evalE evalCh world (toReplay a),
      GameCall.outputBound evalK evalE evalCh (K a.n) (C a.n) (L a.n) (V a.n) call) →
    (∀ world (a : ModLeveledAllocatedTape i D C qK qE qCh qGu),
      ∀ call ∈ replayCalls evalK evalE evalCh world (ModLeveledAllocatedTape.toReplay a),
      GameCall.charge TK TE TC TG call ≤
        GameCall.ceiling (tK a.n) (tE a.n) (tCh a.n) (tGu a.n) call ∧
      GameCall.charge SK SE SC SG call ≤
        GameCall.ceiling (sK a.n) (sE a.n) (sCh a.n) (sGu a.n) call) →
    ∀ world, ComputableInO (fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
      modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world a.n a.tape)
      (encModLeveledAllocatedTape i D C qK qE qCh qGu) encBool
      (fun a => allocatedCost F true (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (tK a.n) (tE a.n) (tCh a.n) (tGu a.n))
      (fun a => allocatedCost F false (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (sK a.n) (sE a.n) (sCh a.n) (sGu a.n)) := by
  obtain ⟨P, Q, R, U, W, hP, hmP, hQ, hmQ, hR, hmR, hU, hW, raw⟩ := exists_replayCost
  obtain ⟨F, hF, major⟩ := exists_scalarCost_le P Q R U W hP hmP hQ hmQ hR hmR hU hW
  refine ⟨F, hF, ?_⟩
  intro evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu m hK hE hC hG outputs clocks world
  have hr := (raw evalK evalE evalCh evalGu TK SK TE SE TC SC TG SG hK hE hC hG world).of_encIn_eq
    (encD := encModLeveledAllocatedTape i D C qK qE qCh qGu)
    toReplay (fun _ => rfl)
  have run (a : ModLeveledAllocatedTape i D C qK qE qCh qGu) (time : Bool)
      (rk : ℕ × List Bool → ℕ) (re : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (rc : (ℕ × List Bool) × List Bool → ℕ) (rg : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (k e ch gu : ℕ) (hc : ∀ call ∈ replayCalls evalK evalE evalCh world (toReplay a),
        GameCall.charge rk re rc rg call ≤ GameCall.ceiling k e ch gu call) :
      replayCost evalK evalE evalCh rk re (choiceCost P Q R time evalK evalE rk re rc)
        (ModLeveledGuessInput.componentCost U W time evalCh evalE rc re rg) world (toReplay a) ≤
      (66 + 256 + 2304) * (allocatedCost F time (m a.n) (qCh a.n) (qGu a.n)
        (K a.n) (L a.n) (V a.n) k e ch gu + 1) := by
    let original := GameCall.charge rk re rc rg
    let capped := fun c => min (original c) (GameCall.ceiling k e ch gu c)
    have same := replayCost_congr_of_mem evalK evalE evalCh (r := original) (s := capped)
      P Q R U W time world (toReplay a) (fun c h => (Nat.min_eq_left (hc c h)).symm)
    have keySize := key_bounds_of_outputs evalK (outputs world) a.n
    obtain ⟨E, adv, enc, choose, keyLaw, laws, replies⟩ :=
      exists_bounded_model (m a.n) (qCh a.n) (K a.n) (L a.n) (V a.n) evalK evalE evalCh keySize
    have observed := replayCost_congr_of_replies evalK P Q R U W time world (toReplay a) capped
      (fun c hm => replies c (outputs world a c hm))
    apply same.le.trans (observed.le.trans ?_)
    apply major E adv evalK enc choose i D C qK qE qCh qGu K L V world a time
      (capped ∘ .key) (capped ∘ .encrypt) (capped ∘ .choose) (capped ∘ .guess)
      k e ch gu keyLaw (fun _ _ => Nat.min_le_right _ _)
    exact ⟨laws, fun _ _ _ _ => Nat.min_le_right _ _,
      fun _ _ _ _ _ => Nat.min_le_right _ _, fun _ _ _ _ _ _ => Nat.min_le_right _ _⟩
  exact hr.mono (66 + 256 + 2304)
    (fun a => run a true TK TE TC TG _ _ _ _ (fun c h => (clocks world a c h).1))
    (fun a => run a false SK SE SC SG _ _ _ _ (fun c h => (clocks world a c h).2))

end Cslib.Crypto.Homomorphic.Leveled
