/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.BonehFranklinIBE.Concrete
public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.Concrete
public import CslibFrontier.Crypto.Protocols.HessIBS.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete quantitative security checks for Boneh–Franklin IBE, Sakai–Kasahara IBE, and Hess IBS

Finite `ZMod 7` instantiations and refutations (`0` refutable premises):

* **Hess IBS**: exact (`ε = 0`) adaptive commitment-oracle uniformity and `2`-query nonce-reuse
  fresh-message EUF-CMA universal forgery (`not_hessFixedNonceForge_succWithin`).
* **Boneh–Franklin `BasicIdent`**: exact (`ε = 0`) ephemeral header uniformity, `1 / 7`
  accidental wrong-key decryption bound, and `qid = 0` distinguishing break.
* **Sakai–Kasahara IBE**: exact (`ε = 0`) joint-marginal header/payload uniformity, `1 / 7`
  wrong-identity and forbidden-identity (`s + id = 0`) decryption bounds, and degenerate-pairing
  (`pair g₁ g₂ = 0`) distinguishing break.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteIbeIbs

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open scoped ENNReal NNReal

/-- Bilinear multiplication pairing on `ZMod 7`. -/
@[expose] def mulBilin7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 :=
  LinearMap.mul (ZMod 7) (ZMod 7)

/-- Concrete `ZMod 7` parameter fixture for Hess IBS. -/
@[expose] def hessParams7 : Protocols.HessIBS.Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  p₁ := 1
  g₂ := 1
  pair := mulBilin7

/-- Concrete `ZMod 7` parameter fixture for Boneh–Franklin IBE. -/
@[expose] def bfParams7 : BonehFranklinIBE.Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  pair := mulBilin7

/-- Concrete `ZMod 7` parameter fixture for Sakai–Kasahara IBE. -/
@[expose] def skParams7 : SakaiKasaharaIBE.Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 1
  pair := mulBilin7

private theorem fact_prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

attribute [local instance] fact_prime7

/-! ### Hess IBS concrete checks -/

/-- Exact (`ε = 0`) adaptive commitment-oracle indistinguishability for Hess IBS over `ZMod 7`. -/
theorem hess_commit_oracle_zmod7 :
    Game.IndistinguishableWithin
      (Protocols.HessIBS.hessCommitOracleRealGame 7 hessParams7)
      (Protocols.HessIBS.hessCommitOracleSimGame (ZMod 7))
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  Protocols.HessIBS.hessCommitOracle_indistinguishableWithin hessParams7
    (ZMod.card 7) (by decide) _

/-- Genuine `2`-query fresh-message nonce-reuse universal forgery on `ZMod 7` Hess IBS. -/
theorem hess_nonce_reuse_forge_zmod7 :
    ¬ Game.SuccWithin
      (Protocols.HessIBS.hessFixedNonceForgeGame hessParams7 (fun m _ => m) 3 2 4 5)
      (fun _ q adv => adv.IsQueryBounded q ∧ adv.QueriesSatisfy (· ≠ (4 : ZMod 7)))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Protocols.HessIBS.not_hessFixedNonceForge_succWithin hessParams7 (fun m _ => m) 3 2
    (m₁ := (1 : ZMod 7)) (m₂ := (2 : ZMod 7)) (by decide) (by decide) 5 6 (by decide)
    (fun _ q => q) (n := 0) (r := 2) (le_refl 2) (by norm_num)

/-! ### Boneh–Franklin IBE concrete checks -/

/-- Exact (`ε = 0`) adaptive ephemeral-header indistinguishability over `ZMod 7`. -/
example :
    Game.IndistinguishableWithin
      (BonehFranklinIBE.bfHeaderOracleRealGame 7 bfParams7 id)
      (BonehFranklinIBE.bfHeaderOracleSimGame (ZMod 7) (ZMod 7) (ZMod 7))
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  BonehFranklinIBE.bfHeaderOracle_indistinguishableWithin bfParams7 id
    (ZMod.card 7) (by decide) _

/-- Concrete `1 / 7` bound on accidental wrong-key decryption over `ZMod 7`. -/
theorem bf_wrong_key_decrypt_zmod7 :
    Game.SuccWithin
      (BonehFranklinIBE.bfWrongKeyDecryptGame bfParams7 id (2 : ZMod 7) 3 5)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (7 : ℝ≥0)⁻¹) :=
  BonehFranklinIBE.bfWrongKeyDecrypt_succWithin bfParams7 Function.injective_id 2 3 5 _

/-- Zero identity point `qid = 0` breaks Boneh–Franklin ciphertext indistinguishability with
advantage `1`. -/
example :
    ¬ Game.IndistinguishableWithin
      (fun (adv : BonehFranklinIBE.Ciphertext (ZMod 7) (ZMod 7) → ProbComp Bool) (_ : ℕ) =>
        (PMF.uniformOfFintype (ZMod 7)).bind fun r =>
          ProbComp.eval (adv (bfParams7.encrypt id (2 : ZMod 7) 0 r 1)))
      (fun (adv : BonehFranklinIBE.Ciphertext (ZMod 7) (ZMod 7) → ProbComp Bool) (_ : ℕ) =>
        (PMF.uniformOfFintype (ZMod 7)).bind fun r =>
          ProbComp.eval (adv (bfParams7.encrypt id (2 : ZMod 7) 0 r 2)))
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro hind
  let adv : BonehFranklinIBE.Ciphertext (ZMod 7) (ZMod 7) → ProbComp Bool :=
    fun ct => pure (decide (ct.v - (0 : ZMod 7) = 2))
  have hb := hind 0 () adv trivial
  have hdec (m k : ZMod 7) : (bfParams7.encrypt id (2 : ZMod 7) 0 k m).v = m := by
    simp [BonehFranklinIBE.Params.encrypt, bfParams7, mulBilin7]
  have h0 : ((PMF.uniformOfFintype (ZMod 7)).bind fun r =>
      ProbComp.eval (adv (bfParams7.encrypt id (2 : ZMod 7) 0 r 1))) = PMF.pure false := by
    simp [adv, ProbComp.eval_pure, hdec, show (1 : ZMod 7) ≠ 2 by decide]
  have h1 : ((PMF.uniformOfFintype (ZMod 7)).bind fun r =>
      ProbComp.eval (adv (bfParams7.encrypt id (2 : ZMod 7) 0 r 2))) = PMF.pure true := by
    simp [adv, ProbComp.eval_pure, hdec]
  dsimp only at hb
  rw [h0, h1, Game.advantage_pure_false_left, Game.succProbability] at hb
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hb
  exact not_le_of_gt (by norm_num) hb

/-! ### Sakai–Kasahara IBE concrete checks -/

/-- Exact (`ε = 0`) adaptive joint-marginal header/payload indistinguishability over `ZMod 7` when
header queries avoid the forbidden identity `pk + id • 1 = 0`. -/
example :
    Game.IndistinguishableWithin
      (SakaiKasaharaIBE.skMarginalOracleRealGame 7 skParams7)
      (SakaiKasaharaIBE.skMarginalOracleSimGame 7 (ZMod 7) (ZMod 7))
      (fun _ (_ : Unit) adv => adv.QueriesSatisfy
        (Sum.elim (fun ⟨pk, id, _⟩ => pk + id • skParams7.g₂ ≠ 0) (fun _ => True)))
      (fun _ _ => 0) :=
  SakaiKasaharaIBE.skMarginalOracle_indistinguishableWithin skParams7
    (ZMod.card 7) (ZMod.card 7) (by decide) (fun _ _ _ hw => hw)

/-- Concrete `1 / 7` bound on accidental wrong-identity decryption over `ZMod 7`. -/
theorem sk_wrong_id_decrypt_zmod7 :
    Game.SuccWithin
      (SakaiKasaharaIBE.skWrongIdDecryptGame skParams7 2 3 4)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (7 : ℝ≥0)⁻¹) :=
  SakaiKasaharaIBE.skWrongIdDecrypt_succWithin skParams7 (by decide) 2 3 4 _

/-- Concrete `1 / 7` accidental-decryption collapse at forbidden identity `2 + 5 = 0` in
`ZMod 7`. -/
theorem sk_forbidden_id_decrypt_zmod7 :
    Game.SuccWithin
      (fun (adv : ZMod 7 × ZMod 7 → ProbComp (ZMod 7)) _ =>
        (ProbComp.eval (adv (skParams7.mpk 2, (5 : ZMod 7)))).bind fun sk =>
          (PMF.uniformOfFintype (ZMod 7)).map fun r =>
            decide (skParams7.decrypt sk (skParams7.encrypt (skParams7.mpk 2) 5 r 4) = 4))
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (7 : ℝ≥0)⁻¹) :=
  SakaiKasaharaIBE.skForbiddenIdDecrypt_succWithin skParams7 (s := (2 : ZMod 7))
    (id := (5 : ZMod 7)) (by decide) (by decide) 4 _

/-- Degenerate zero pairing `pair g₁ g₂ = 0` breaks Sakai–Kasahara ciphertext indistinguishability
with advantage `1`. -/
example :
    let P0 : SakaiKasaharaIBE.Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
      { g₁ := 1, g₂ := 1, pair := 0 }
    ¬ Game.IndistinguishableWithin
      (fun (adv : SakaiKasaharaIBE.Ciphertext (ZMod 7) (ZMod 7) → ProbComp Bool) (_ : ℕ) =>
        (PMF.uniformOfFintype (ZMod 7)).bind fun r =>
          ProbComp.eval (adv (P0.encrypt 2 3 r 1)))
      (fun (adv : SakaiKasaharaIBE.Ciphertext (ZMod 7) (ZMod 7) → ProbComp Bool) (_ : ℕ) =>
        (PMF.uniformOfFintype (ZMod 7)).bind fun r =>
          ProbComp.eval (adv (P0.encrypt 2 3 r 4)))
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro P0 hind
  let adv : SakaiKasaharaIBE.Ciphertext (ZMod 7) (ZMod 7) → ProbComp Bool :=
    fun ct => pure (decide (ct.v = 4))
  have hb := hind 0 () adv trivial
  have hv (m k : ZMod 7) : (P0.encrypt 2 3 k m).v = m := by
    simp [SakaiKasaharaIBE.Params.encrypt, P0]
  have h0 : ((PMF.uniformOfFintype (ZMod 7)).bind fun r =>
      ProbComp.eval (adv (P0.encrypt 2 3 r 1))) = PMF.pure false := by
    simp [adv, ProbComp.eval_pure, hv, show (1 : ZMod 7) ≠ 4 by decide]
  have h1 : ((PMF.uniformOfFintype (ZMod 7)).bind fun r =>
      ProbComp.eval (adv (P0.encrypt 2 3 r 4))) = PMF.pure true := by
    simp [adv, ProbComp.eval_pure, hv]
  dsimp only at hb
  rw [h0, h1, Game.advantage_pure_false_left, Game.succProbability] at hb
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hb
  exact not_le_of_gt (by norm_num) hb

end CslibFrontierTests.Crypto.ConcreteIbeIbs
