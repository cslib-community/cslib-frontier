/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Crypto.Computational.Encryption.BonehFranklin

/-!
# Tests for Basic Boneh–Franklin IBE (`BasicIdent`) and Fixed-Group Selective ROM Bound
-/

open Cslib Cslib.Crypto Cslib.Probability
open scoped Cslib.Probability.PMF

namespace CslibFrontierTests.Crypto.Computational.Encryption.BonehFranklin

/-- End-to-end check exercising `bonehFranklinIBE_correct` together with
`bfSelectiveROMAdvantage_le_dbdh_add` on a genuinely randomized (`ProbOracleComp`) selective-ID
adversary that flips a private coin in `choose` to swap `(m₀, m₁)`, queries `H₁(target)`, extracts
the private key of `other`, and in `guess` flips a second private coin alongside a single `H₂`
query: the private coin draws, `H₁` query, and `Extract` query incur zero `H₂` cost (`Q₁ = 0`,
`Q₂ = 1`), yielding total hash-query loss `2 / q`. -/
example (P : PairingGroupFamily) (d : P.G₀.Desc) {ID : Type} [DecidableEq ID]
    (target other : ID) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → BitVec 8)
    (m₀ m₁ : BitVec 8) :
    (bonehFranklinIBE P d 8 H₁ H₂).Correct ∧
    let A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d)
        (Bool × P.G₀.Carrier d × Option (P.G₀.Carrier d)) 8 :=
      { target := target
        choose := fun _ => do
          let swap ← ProbOracleComp.sample ($ᵗ Bool)
          let qStar ← ProbOracleComp.query (spec := BFOracleResp (P.G₀.Carrier d) 8) (.h1 target)
          let skOther ←
            ProbOracleComp.query (spec := BFOracleResp (P.G₀.Carrier d) 8) (.extract other)
          return (if swap then m₁ else m₀, if swap then m₀ else m₁, (swap, qStar, skOther))
        guess := fun st ct => do
          let fallback ← ProbOracleComp.sample ($ᵗ Bool)
          let mask : BitVec 8 ← ProbOracleComp.query (spec := BFOracleResp (P.G₀.Carrier d) 8)
            (.h2 (P.pair d st.snd.fst ct.fst))
          let targetMsg := if st.fst then m₀ else m₁
          return if ct.snd ^^^ mask = targetMsg then true else fallback }
    (Game.advantage (bfSelectiveROMGame P d 8 A false) (bfSelectiveROMGame P d 8 A true) : ℝ) ≤
      (Game.advantage (bfDBDHRealGame P d (bfSelectiveToDBDH P d 8 A false))
        (bfDBDHRandGame P d (bfSelectiveToDBDH P d 8 A false)) : ℝ) +
      (Game.advantage (bfDBDHRealGame P d (bfSelectiveToDBDH P d 8 A true))
        (bfDBDHRandGame P d (bfSelectiveToDBDH P d 8 A true)) : ℝ) +
      2 / (P.G₀.order d : ℝ) := by
  refine ⟨bonehFranklinIBE_correct P d 8 H₁ H₂, ?_⟩
  intro A
  have hcoin {α : Type} (c : ProbComp α) :
      h2QueryBound (ID := ID) (G₀ := P.G₀.Carrier d) (GT := P.GT.Carrier d) (len := 8)
        (ProbOracleComp.sample c) 0 := by
    induction c with
    | pure a => exact .pure a 0
    | liftBind n _ ih => exact .liftBind (Sum.inl n) _ 0 ih
  have hQ₁ (mpk : P.G₁.Carrier d) : h2QueryBound (A.choose mpk) 0 :=
    (hcoin _).bind fun _ => .liftBind _ _ 0 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  have hQ₂ (st : Bool × P.G₀.Carrier d × Option (P.G₀.Carrier d))
      (ct : P.G₁.Carrier d × BitVec 8) : h2QueryBound (A.guess st ct) 1 :=
    (hcoin _).bind fun _ => .liftBind _ _ 0 fun _ => .pure _ 0
  simpa using bfSelectiveROMAdvantage_le_dbdh_add P d 8 0 1 A hQ₁ hQ₂

/--
info: 'Cslib.Crypto.bonehFranklinIBE_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bonehFranklinIBE_correct

/--
info: 'Cslib.Crypto.eval_dbdhReal_bfSelectiveToDBDH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eval_dbdhReal_bfSelectiveToDBDH

/--
info: 'Cslib.Crypto.bfSelectiveROMAdvantage_le_dbdh_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bfSelectiveROMAdvantage_le_dbdh_add

end CslibFrontierTests.Crypto.Computational.Encryption.BonehFranklin
