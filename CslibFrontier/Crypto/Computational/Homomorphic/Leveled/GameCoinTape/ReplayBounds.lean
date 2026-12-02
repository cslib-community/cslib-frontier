/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ChoiceBounds
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.GuessTime
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.AllocatedMachine
import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Support

/-!
# Whole-game replay with the original component clocks

Both native resource bounds follow the single execution's target key, chosen messages, saved
state and correlated ciphertext. Each primitive slice and each adversary call is charged by
the selected branch of the original modular game.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Turing.MultiTapeTM

/-- The original guess's native splice and adaptive test costs in either resource. -/
@[expose] noncomputable def ModLeveledGuessInput.componentCost (P D : ℕ → ℕ) (time : Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (C : (ℕ × List Bool) × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (G : (ℕ × List Bool × List Bool) × List Bool → ℕ) (x : ModLeveledGuessInput) : ℕ :=
  cost D (fun j => P (encModLinkGuessJob j).length *
    (j.encryptionMax (fun p => (evalE p.1 p.2).length) + 1) +
      if time then ModLinkGuessJob.countBound (Scheme.linkStateDecoder.decode j.saved) j.keyWidth *
        j.encryptionMax E else j.encryptionMax E) G (testCost evalCh evalE C E G) evalE x

namespace ModLeveledGameParameters

/-- One resource of the outer game, following its actual sequence of component arguments. -/
@[expose] def replayCost
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (K : ℕ × List Bool → ℕ) (E : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (C : ChoiceInput → ℕ) (G : ModLeveledGuessInput → ℕ) (world : Bool)
    (x : ModLeveledGameParameters × List Bool) : ℕ :=
  let m := x.1.primitive
  let target := evalK m.n (x.2.take m.keyCoins)
  let rem := x.2.drop m.keyCoins
  let choiceArg := (x.1, target.1, rem.take x.1.choiceBudget)
  let choice := x.1.choose evalK evalE evalCh target.1 (rem.take x.1.choiceBudget)
  let rest := rem.drop x.1.choiceBudget
  let msg := if world then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
  let encArg := ((m.n, target.1, msg), rest.take m.encCoins)
  let challenge := evalE encArg.1 encArg.2
  (encModLeveledReplay x).length + K (m.n, x.2.take m.keyCoins) + C choiceArg + E encArg +
    G (x.1, choice.2, challenge, rest.drop m.encCoins)

/-- A single native raw replay implements the original modular game from the four component
implementations alone. All five polynomial overheads precede the component implementations,
their clocks, and both adversary coin allocations. -/
theorem exists_replayCost :
    ∃ P Q R U W : ℕ → ℕ, PolynomiallyBounded P ∧ Monotone P ∧ PolynomiallyBounded Q ∧
      Monotone Q ∧ PolynomiallyBounded R ∧ Monotone R ∧ PolynomiallyBounded U ∧
      PolynomiallyBounded W ∧
    ∀ (evalK : ℕ → List Bool → List Bool × List Bool)
      (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
      (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
      (evalGu : (ℕ × List Bool × List Bool) → List Bool → Bool)
      (TK SK : ℕ × List Bool → ℕ) (TE SE : (ℕ × List Bool × Bool) × List Bool → ℕ)
      (TC SC : (ℕ × List Bool) × List Bool → ℕ)
      (TG SG : (ℕ × List Bool × List Bool) × List Bool → ℕ),
    ComputableInO (fun a => evalK a.1 a.2) (encProd encUnary encBits) (encProd encBits encBits)
      TK SK →
    ComputableInO (fun a => evalE a.1 a.2) encBitEncryptionSeed encBits TE SE →
    ComputableInO (fun a => evalCh a.1 a.2) (encProd (encProd encUnary encBits) encBits)
      (Encryption.encChoiceOut encBool) TC SC →
    ComputableInO (fun a => evalGu a.1 a.2) (encProd (encKeyedInput encBits) encBits)
      encBool TG SG →
    ∀ world, ComputableInO (fun x : ModLeveledGameParameters × List Bool =>
      x.1.replay evalK evalE evalCh evalGu world x.2) encModLeveledReplay encBool
      (replayCost evalK evalE evalCh TK TE (choiceCost P Q R true evalK evalE TK TE TC)
        (ModLeveledGuessInput.componentCost U W true evalCh evalE TC TE TG) world)
      (replayCost evalK evalE evalCh SK SE (choiceCost P Q R false evalK evalE SK SE SC)
        (ModLeveledGuessInput.componentCost U W false evalCh evalE SC SE SG) world) := by
  obtain ⟨P, Q, R, hP, hmP, hQ, hmQ, hR, hmR, hc⟩ := exists_choiceCost
  obtain ⟨U, W, hU, hW, hg⟩ := ModLeveledGuessInput.exists_guess_time_bound
  refine ⟨P, Q, R, U, W, hP, hmP, hQ, hmQ, hR, hmR, hU, hW, ?_⟩
  intro evalK evalE evalCh evalGu TK SK TE SE TC SC TG SG hK hE hC hG world
  exact computableInO_replay hK hE (hc evalK evalE evalCh TK SK TE SE TC SC hK hE hC)
    (hg evalCh evalE evalGu TC SC TE SE TG SG hC hE hG) world

/-- The numerical sum of participating component clocks for time, or their peak for workspace. -/
@[expose] def componentBound (time : Bool) (depth capacity key encrypt choose guess : ℕ) : ℕ :=
  if time then (depth + 1) * key + (depth * capacity + 1) * encrypt + choose + guess
  else max key (max encrypt (max choose guess))

/-- On a fully allocated tape the native stage clocks need only be bounded on reachable choice
and guess inputs. In particular the latter sees a supported choice and a ciphertext encrypted
under the same target key and selected plaintext bit. -/
theorem replayCost_le_of_supported (E : Scheme) (adv : Encryption.Adversary)
    (evalK : ℕ → List Bool → List Bool × List Bool)
    (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
    (evalCh : (ℕ × List Bool) → List Bool → (Bool × Bool) × List Bool)
    (i D C qK qE qCh qGu : ℕ → ℕ) (world : Bool) (n K L bound kc kg : ℕ)
    (rk : ℕ × List Bool → ℕ) (re : (ℕ × List Bool × Bool) × List Bool → ℕ)
    (rc : ChoiceInput → ℕ) (rg : ModLeveledGuessInput → ℕ)
    (hkey : ProbComp.eval (E.keyGen n) = (BitString.uniformList (qK n)).map (evalK n))
    (hkeys : ∀ key ∈ (ProbComp.eval (E.keyGen n)).support,
      key.1.length ≤ K ∧ key.2.length ≤ C n)
    (hencrypt : ∀ pk, pk.length ≤ K → ∀ b, ProbComp.eval (E.encrypt n pk b) =
      (BitString.uniformList (qE n)).map (evalE (n, pk, b)) ∧
      ∀ ct ∈ (ProbComp.eval (E.encrypt n pk b)).support, ct.length ≤ qE n)
    (hchoose : ∀ art, (encPublicKey art).length ≤ publicKeyLengthBound (D n) (C n) K (qE n) →
      ProbComp.eval (adv.choose n (encPublicKey art)) =
        (BitString.uniformList (qCh n)).map (evalCh (n, encPublicKey art)) ∧
      ∀ c ∈ (ProbComp.eval (adv.choose n (encPublicKey art))).support, c.2.length ≤ qCh n)
    (tape : List Bool) (hlen : tape.length = modLeveledGameCoinBudget (i n) (D n) (C n)
      (qK n) (qE n) (qCh n) (qGu n)) :
    let m : ModLeveledPrimitiveParameters := ⟨n, i n, D n, C n, qK n, qE n⟩
    let p := prepare m (qCh n) (qGu n)
    m.resourceSize K L + tape.length ≤ bound →
    (∀ seed : List Bool, seed.length = qK n → rk (n, seed) ≤ bound) →
    (∀ pk : List Bool, pk.length ≤ K → ∀ b (seed : List Bool), seed.length = qE n →
      re ((n, pk, b), seed) ≤ bound) →
    (∀ target ∈ (ProbComp.eval (E.keyGen n)).support, ∀ seed : List Bool,
      seed.length = p.choiceBudget → rc (p, target.1, seed) ≤ kc * (bound + 1)) →
    (∀ target ∈ (ProbComp.eval (E.keyGen n)).support, ∀ chosen ∈ (ProbComp.eval
      ((modLeveledAdversary E i D C adv).choose n target.1)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n target.1
        (if world then Encryption.ChoiceOut.msg₁ chosen
          else Encryption.ChoiceOut.msg₀ chosen))).support,
      ∀ seed : List Bool, seed.length = leveledGuessCoinBudget (D n) (C n) (qE n) (qCh n) (qGu n) →
        rg (p, chosen.2, ct, seed) ≤ kg * (bound + 1)) →
    replayCost evalK evalE evalCh rk re rc rg world (p, tape) ≤ (66 + kc + kg) * (bound + 1) := by
  intro m p hsize hK hE hC hG
  have hdata := length_replay_le m (qCh n) (qGu n) K L tape hlen
  obtain ⟨lK, lC, lE, lG⟩ := modLeveledGameCoins_slice_lengths (i n) (D n) (C n)
    (qK n) (qE n) (qCh n) (qGu n) tape hlen
  obtain ⟨sK, sC, sE⟩ := modLeveledGameCoins_intermediate_support E adv evalK evalE evalCh
    i D C qK qE qCh qGu world n K hkey hkeys hencrypt hchoose tape hlen
  let target := evalK n (tape.take (qK n))
  let rem := tape.drop (qK n)
  let ctape := rem.take p.choiceBudget
  let choice := p.choose evalK evalE evalCh target.1 ctape
  let rest := rem.drop p.choiceBudget
  let b := if world then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
  let seed := rest.take (qE n)
  let ct := evalE (n,target.1,b) seed
  have e := hE target.1 (hkeys target sK).1 b seed lE
  have k := hK _ lK
  have c := hC target sK ctape lC
  have g := hG target sK choice sC ct sE _ lG
  change (encModLeveledReplay (p, tape)).length + rk (n, tape.take (qK n)) +
    rc (p, target.1, ctape) + re ((n, target.1, b), seed) +
    rg (p, choice.2, ct, rest.drop (qE n)) ≤ _
  change (encModLeveledReplay (p, tape)).length ≤ _ at hdata
  change rg (p, choice.2, ct, rest.drop (qE n)) ≤ _ at g
  have headroom := hdata.trans (Nat.mul_le_mul_left 64 hsize)
  simp only [Nat.add_mul]
  omega

end ModLeveledGameParameters

end Cslib.Crypto.Homomorphic.Leveled
