/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ReplayBounds
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ChoiceScalar
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.GuessBounds

/-!
# Component time and workspace for the complete modular leveled encryption game

The polynomial for key handling, selector arithmetic, and link serialization is chosen before
the primitive and adversary implementations. The full allocated tape and actual adversary
saved state enter linearly. Time counts the possible key and bit-encryption invocations.
Workspace uses the peak of the independently bounded original component workspaces.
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

private theorem guessCost_eq (P D : ℕ → ℕ) (time : Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (C : (ℕ × List Bool) × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (G : (ℕ × List Bool × List Bool) × List Bool → ℕ) (x : ModLeveledGuessInput) :
    ModLeveledGuessInput.componentCost P D time evalCh evalE C E G x =
      ModLeveledGuessInput.cost D (ModLeveledGuessInput.artifactCost time P evalE E) G
        (ModLeveledGuessInput.testCost evalCh evalE C E G) evalE x := by
  unfold ModLeveledGuessInput.componentCost
  congr 1
  funext j
  cases time <;> simp [ModLeveledGuessInput.artifactCost]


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

/-- One preprocessing polynomial simultaneously bounds the original game in either challenge
world. Each of the four component certificates states independent native time and workspace.
The two component-domain hypotheses bound those clocks on allocated seeds and carry the
original supported length and replay laws. -/
theorem exists_modLeveledGame_replay_bound :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧
    ∀ (E : Scheme) (adv : Encryption.Adversary)
      (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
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
    ComputableInO (fun x => evalCh x.1 x.2) (encProd (encProd encUnary encBits) encBits)
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInO (fun x => evalGu x.1 x.2) (encProd (encKeyedInput encBits) encBits)
      encBool TG SG →
    (∀ n, ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n)) →
    (∀ n (seed : List Bool), seed.length = qK n →
      TK (n, seed) ≤ tK n ∧ SK (n, seed) ≤ sK n) →
    (∀ n (pk : List Bool), pk.length ≤ K n → ∀ b,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n pk b)).support, ct.length ≤ L n) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (qCh n) (qGu n)
      (min (V n) (qCh n)) (tCh n) (tE n) (tGu n) evalCh evalE TC TE TG) →
    (∀ n, ModLeveledGuessInput.ComponentBounds E adv (m n) (K n) (qCh n) (qGu n)
      (min (V n) (qCh n)) (sCh n) (sE n) (sGu n) evalCh evalE SC SE SG) →
    ∀ world, ComputableInO (fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
      modLeveledGameCoins evalK evalE evalCh evalGu i D C qK qE qCh qGu world a.n a.tape)
      (encModLeveledAllocatedTape i D C qK qE qCh qGu) encBool
      (fun a => allocatedCost F true (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (tK a.n) (tE a.n) (tCh a.n) (tGu a.n))
      (fun a => allocatedCost F false (m a.n) (qCh a.n) (qGu a.n) (K a.n) (L a.n) (V a.n)
        (sK a.n) (sE a.n) (sCh a.n) (sGu a.n)) := by
  obtain ⟨P, Q, R, U, W, hP, hmP, hQ, hmQ, hR, hmR, hU, hW, raw⟩ := exists_replayCost
  obtain ⟨FC, hFC, hmFC, HC⟩ :=
    exists_choiceCost_le_of_allocated P Q R hP hmP hQ hmQ hR hmR
  obtain ⟨FG, hFG, HG⟩ := ModLeveledGuessInput.exists_supported_guess_envelope U W hU hW
  obtain ⟨c, d, hgrowth⟩ := polynomiallyBounded_iff_le.mp hFG
  obtain ⟨size, hsize, _, hdom⟩ := ModLeveledGuessInput.exists_primitiveSize_majorant
  let F := fun s => s + FC s + c * (size s + 1)^d
  refine ⟨F, by dsimp only [F]; fun_prop, ?_⟩
  intro E adv evalK evalE evalCh evalGu i D C qK qE qCh qGu K L V
    TK SK TE SE TC SC TG SG tK sK tE sE tCh sCh tGu sGu m hK hE hC hG hkey hkc hct ht hs world
  let prep := fun a : ModLeveledAllocatedTape i D C qK qE qCh qGu =>
    (prepare (m a.n) (qCh a.n) (qGu a.n), a.tape)
  have hr := (raw evalK evalE evalCh evalGu TK SK TE SE TC SC TG SG hK hE hC hG world).of_encIn_eq
    (encD := encModLeveledAllocatedTape i D C qK qE qCh qGu) prep (fun _ => rfl)
  have run (a : ModLeveledAllocatedTape i D C qK qE qCh qGu) (time : Bool)
      (rk : ℕ × List Bool → ℕ) (re : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (rc : (ℕ × List Bool) × List Bool → ℕ) (rg : (ℕ × List Bool × List Bool) × List Bool → ℕ)
      (k e ch gu : ℕ) (hk : ∀ seed : List Bool, seed.length = qK a.n → rk (a.n, seed) ≤ k)
      (h : ModLeveledGuessInput.ComponentBounds E adv (m a.n) (K a.n) (qCh a.n) (qGu a.n)
        (min (V a.n) (qCh a.n)) ch e gu evalCh evalE rc re rg) :
      replayCost evalK evalE evalCh rk re (choiceCost P Q R time evalK evalE rk re rc)
        (ModLeveledGuessInput.componentCost U W time evalCh evalE rc re rg) world (prep a) ≤
      (66 + 256 + 2304) * (allocatedCost F time (m a.n) (qCh a.n) (qGu a.n)
        (K a.n) (L a.n) (V a.n) k e ch gu + 1) := by
    let n := a.n
    let s := (m n).resourceSize (K n) (L n)
    let B := modLeveledGameCoinBudget (i n) (D n) (C n) (qK n) (qE n) (qCh n) (qGu n)
    let all := componentBound time (D n) (C n) k e ch gu
    have parts := cost_parts time (m n) k e ch gu
    change k ≤ all ∧ e ≤ all ∧ _ ∧ _ at parts
    have keyBound := hkey n
    have encBound (pk : List Bool) (hpk : pk.length ≤ K n) (b : Bool) :=
      h.encrypt pk hpk b
    have chooseBound (art) (ha : (encPublicKey art).length ≤
        publicKeyLengthBound (D n) (C n) (K n) (qE n)) :
        ProbComp.eval (adv.choose n (encPublicKey art)) =
          (BitString.uniformList (qCh n)).map (evalCh (n, encPublicKey art)) ∧
        ∀ v ∈ (ProbComp.eval (adv.choose n (encPublicKey art))).support, v.2.length ≤ qCh n := by
      obtain ⟨heq, hlen⟩ := h.choose art ha
      exact ⟨heq, fun v hv => (hlen v hv).trans (Nat.min_le_right _ _)⟩
    change _ ≤ (66 + 256 + 2304) * (F s + B + V n + all + 1)
    apply replayCost_le_of_supported E adv evalK evalE evalCh i D C qK qE qCh qGu world
      n (K n) (L n) (F s + B + V n + all) 256 2304 rk re _ _
      keyBound h.keys encBound chooseBound a.tape a.length_eq
    · change s + a.tape.length ≤ _
      rw [show a.tape.length = B from a.length_eq]
      dsimp only [F]; omega
    · intro seed hseed
      exact (hk seed hseed).trans (by omega)
    · intro pk hpk b seed hseed
      exact (h.encCost pk hpk b seed hseed).trans (by omega)
    · intro target htarget seed hseed
      let ctSize := min (L n) (qE n)
      have z := HC (m n) (qCh n) (qGu n) (K n) ctSize E evalK evalE time rk re rc k e ch
        target seed htarget keyBound h.keys (fun pk hp b =>
          ⟨(encBound pk hp b).1, fun ct hc => Nat.le_min.mpr ⟨(hct n pk hp b) ct hc,
            (encBound pk hp b).2 ct hc⟩⟩) hk h.encCost (fun art ha =>
              h.choiceCost art (ha.trans (publicKeyLengthBound_mono le_rfl le_rfl le_rfl
                (Nat.min_le_right _ _)))) hseed
      have hsmall : (m n).resourceSize (K n) ctSize ≤ s := by
        dsimp only [ctSize, s, ModLeveledPrimitiveParameters.resourceSize]
        omega
      have hz := hmFC hsmall
      apply z.trans
      change 256 * (FC ((m n).resourceSize (K n) ctSize) + B + _) ≤ _
      dsimp only [F, all, s, m, n, ModLeveledPrimitiveParameters.resourceSize] at hz parts ⊢
      omega
    · intro target htarget chosen hchosen ct hct' seed hseed
      have hlen := (encBound target.1 (h.keys target htarget).1 _).2 ct hct'
      have z := HG h time i D C rfl rfl target htarget chosen hchosen ct seed hlen hseed
      rw [guessCost_eq]
      apply z.trans
      have hz := (hgrowth (ModLeveledGuessInput.primitiveSize (m n) (K n))).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right
          (hdom (m n) (K n) (L n)) 1) d))
      change FG (ModLeveledGuessInput.primitiveSize (m n) (K n)) +
        2304 * (B + min (V n) (qCh n) + _) ≤ _
      dsimp only [F, all, s, m, n, ModLeveledPrimitiveParameters.resourceSize] at hz parts ⊢
      omega
  exact hr.mono (66 + 256 + 2304)
    (fun a => run a true TK TE TC TG _ _ _ _ (fun seed hl => (hkc a.n seed hl).1) (ht a.n))
    (fun a => run a false SK SE SC SG _ _ _ _ (fun seed hl => (hkc a.n seed hl).2) (hs a.n))

end Cslib.Crypto.Homomorphic.Leveled
