/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.EncForge
public import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt
public import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.EncForge
public import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.RandomPads
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import all CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt
import all CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.EncForge
import all CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.RandomPads

/-!
# Concrete Security and Tightness of MAC-then-Encrypt

This module lifts the positive security reductions and malleability counterexamples for
`macThenEncrypt` (`CslibFrontier/Crypto/Computational/Encryption/MACThenEncrypt.lean`,
`CslibFrontier/Crypto/Computational/Encryption/MACThenEncrypt/EncForge.lean`, and
`CslibFrontier/Crypto/Computational/Encryption/MACThenEncrypt/RandomPads.lean`) to concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` bounds:

* **Conditional IND-CPA preservation (`#5285`, `#11120`):**
  `isQueryBounded_mteToCPAAdversary` proves `Q → Q` query preservation for `mteToCPAAdversary`, and
  `cpa_macThenEncrypt_indistinguishableWithin_of_reduction_le` /
  `cpa_macThenEncrypt_indistinguishableWithin_pptQueries_of_reduction_le` lift explicit IND-CPA
  bounds from `E` at `ptLen n` to `macThenEncrypt E M ptLen`.
* **Conditional ciphertext-unforgeability reduction (`#5285`, `#11120`):**
  `isQueryBounded_mteToMACForger` proves `Q → Q` query preservation for `mteToMACForger`, and
  `encForge_macThenEncrypt_succWithin_of_reduction_le` /
  `encForge_macThenEncrypt_succWithin_queries_of_reduction_le` /
  `encForge_macThenEncrypt_succWithin_pptQueries_of_reduction_le` lift explicit EUF-CMA bounds on
  `M` to `encForgeGame` on `macThenEncrypt E M ptLen`.
* **Concrete PRF + birthday + ideal-MAC CI step (`#5285`, `#11120`):**
  `isQueryBounded_mteCIToPrfDistinguisher` proves `Q → Q + 1` query preservation for
  `mteCIToPrfDistinguisher`, and
  `ci_macThenEncrypt_prfCipher_succWithin_le_freshPads_of_reduction_le` /
  `ci_macThenEncrypt_prfCipher_succWithin_pptQueries_le_freshPads_of_reduction_le` lift explicit
  PRF and forgetful-ideal MAC bounds to `ciGame` on `macThenEncrypt (prfCipher family) M ptLen`.
* **Unconditional `1`-query CI and `2`-query OneTimeINDCCA attacks (`extendCipher`):**
  `isQueryBounded_macThenEncryptExtendCIAdversary` (`1` query) and
  `isQueryBounded_macThenEncryptExtendCCAAdversary` (`2` queries) certify query budgets for
  `macThenEncryptExtendCIAdversary` and `macThenEncryptExtendCCAAdversary`, yielding unconditional
  `(Game.WithinQueries ∧ IsOraclePPT)` refutations
  `not_macThenEncrypt_extendCipher_ciOneTime_succWithin_pptQueries` and
  `not_macThenEncrypt_extendCipher_ccaOneTime_indistinguishableWithin_pptQueries`.

Private `import all` on `MACThenEncrypt`, `MACThenEncrypt.EncForge`, and
`MACThenEncrypt.RandomPads` is used solely to inspect `mteToCPAAdversary`,
`macThenEncryptExtendCIAdversary`, `macThenEncryptExtendCCAAdversary`, and the private oracle
handlers `mteToMACHandler` and `mteCIToPrfHandler` when proving query-budget preservation; the
public surface stays unchanged.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 9.1–9.4 (MAC-then-Encrypt CPA/CI security and extension-cipher CCA malleability).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section QueryHelpers

private theorem isQueryBounded_map {ι α β : Type} {spec : OracleSpec ι}
    {cost : ι → ℕ} {f : α → β} {prog : OracleComp spec α} {bound : ℕ}
    (hprog : OracleComp.IsCostBounded cost prog bound) :
    OracleComp.IsCostBounded cost (f <$> prog) bound := by
  rw [← bind_pure_comp]
  simpa only [Nat.add_zero] using hprog.bind fun a => OracleComp.IsCostBounded.pure (f a) 0

private theorem isQueryBounded_map_wordQuery {Query α : Type}
    (f : List Bool → α) (q : Query × List Bool) :
    ProbOracleComp.IsQueryBounded (spec := fun _ : Query × List Bool => List Bool)
      (f <$> ProbOracleComp.query q) 1 :=
  isQueryBounded_map (ProbOracleComp.IsQueryBounded.query q)

private theorem isQueryBounded_interpret_stateless {α : Type}
    (handler : Unit × List Bool → WordOracleComp Unit (List Bool))
    (hhandler : ∀ req, ProbOracleComp.IsQueryBounded (handler req) 1)
    {prog : WordOracleComp Unit α} {bound : ℕ}
    (hprog : ProbOracleComp.IsQueryBounded prog bound) :
    ProbOracleComp.IsQueryBounded
      (OracleComp.interpret
        (OracleComp.sumHandler (fun u => ProbOracleComp.sample (ProbComp.unifFin u)) handler)
        prog) bound := by
  refine OracleComp.IsCostBounded.interpret ?_ hprog
  rintro (u | req)
  · simpa only [OracleComp.sumHandler_inl, Sum.elim_inl] using
      ProbOracleComp.IsQueryBounded.sample (spec := fun _ : Unit × List Bool => List Bool)
        (ProbComp.unifFin u)
  · simpa only [OracleComp.sumHandler_inr, Sum.elim_inr] using hhandler req

private theorem isQueryBounded_run_interpret_stateful {σ α : Type}
    (handler : Unit × List Bool → StateT σ (WordOracleComp Unit) (List Bool))
    (hhandler : ∀ req s, ProbOracleComp.IsQueryBounded ((handler req).run s) 1)
    {prog : WordOracleComp Unit α} {bound : ℕ}
    (hprog : ProbOracleComp.IsQueryBounded prog bound) (s : σ) :
    ProbOracleComp.IsQueryBounded
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun u => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin u)))
          handler)
        prog).run s) bound :=
  ProbOracleComp.IsCostBounded.run_interpret hhandler hprog s

private theorem isQueryBounded_reindexed_keyGen_ite (M : MACScheme) (ptLen : ℕ → ℕ)
    (m bound : ℕ) (body : ℕ → List Bool → WordOracleComp Unit Bool)
    (hq : ptLen (GeneratorReindex.parameter ptLen m) = m →
      ∀ km, ProbOracleComp.IsQueryBounded (body (GeneratorReindex.parameter ptLen m) km) bound) :
    ProbOracleComp.IsQueryBounded
      (let n := GeneratorReindex.parameter ptLen m
       if ptLen n == m then do
         let km ← ProbOracleComp.sample (M.keyGen n)
         body n km
       else pure false) bound := by
  dsimp only
  split_ifs with hmatch
  · have hkm : ProbOracleComp.IsQueryBounded (spec := fun _ : Unit × List Bool => List Bool)
        (ProbOracleComp.sample (M.keyGen (GeneratorReindex.parameter ptLen m))) 0 :=
      ProbOracleComp.IsQueryBounded.sample _
    simpa [Nat.zero_add] using hkm.bind (hq (beq_iff_eq.mp hmatch))
  · exact OracleComp.IsCostBounded.mono (OracleComp.IsCostBounded.pure _ _) (Nat.zero_le bound)

end QueryHelpers

section CPAConcrete

/-- **`mteToCPAAdversary` preserves query budgets (`Q → Q`):** simulating an `n`-bit-message CPA
adversary against `macThenEncrypt E M ptLen` at `m` makes at most `Q` oracle queries whenever
`ptLen (GeneratorReindex.parameter ptLen m) = m` implies
`adv (GeneratorReindex.parameter ptLen m) []` makes at most `Q` queries. -/
theorem isQueryBounded_mteToCPAAdversary (M : MACScheme) (ptLen ctBound : ℕ → ℕ)
    (adv : OracleDistinguisher) (q m : ℕ) (x : List Bool)
    (hq : ptLen (GeneratorReindex.parameter ptLen m) = m →
      ProbOracleComp.IsQueryBounded (adv (GeneratorReindex.parameter ptLen m) []) q) :
    ProbOracleComp.IsQueryBounded (mteToCPAAdversary M ptLen ctBound adv m x) q := by
  unfold mteToCPAAdversary
  refine isQueryBounded_reindexed_keyGen_ite M ptLen m q
    (fun n km => OracleComp.interpret
      (OracleComp.sumHandler (fun u => ProbOracleComp.sample (ProbComp.unifFin u))
        (mteToCPAHandler M n (ctBound m) km))
      (adv n [])) fun hmatch km => ?_
  refine isQueryBounded_interpret_stateless
    (mteToCPAHandler M (GeneratorReindex.parameter ptLen m) (ctBound m) km) (fun req => ?_)
    (hq hmatch)
  unfold mteToCPAHandler
  dsimp only
  split_ifs
  · have hs0 : ProbOracleComp.IsQueryBounded (spec := fun _ : Unit × List Bool => List Bool)
        (ProbOracleComp.sample (M.sign km (undelimit req.2))) 0 :=
      ProbOracleComp.IsQueryBounded.sample _
    have hs1 : ProbOracleComp.IsQueryBounded (spec := fun _ : Unit × List Bool => List Bool)
        (ProbOracleComp.sample (M.sign km (dropDelimited req.2))) 0 :=
      ProbOracleComp.IsQueryBounded.sample _
    simpa [Nat.zero_add] using hs0.bind fun _ => hs1.bind fun _ =>
      isQueryBounded_map_wordQuery (List.take (ctBound m)) _
  · exact OracleComp.IsCostBounded.mono (OracleComp.IsCostBounded.pure _ _) (Nat.zero_le 1)

/-- **Conditional IND-CPA step helper (`#5285`, `#11120`):** given a concrete IND-CPA bound
`(WithinCPA, ε)` for `E`, ciphertext length bounds `ctBound (ptLen n)` at `ptLen n`, and a
resource embedding `mapRes` for `mteToCPAAdversary M ptLen ctBound adv`,
`macThenEncrypt E M ptLen` satisfies concrete `Within`-IND-CPA with bound
`fun n r => ε (ptLen n) (mapRes n r)`. -/
theorem cpa_macThenEncrypt_indistinguishableWithin_of_reduction_le
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (ctBound : ℕ → ℕ) {Resource ResourceCPA : Type*}
    (Within : ℕ → Resource → OracleDistinguisher → Prop)
    {WithinCPA : ℕ → ResourceCPA → OracleDistinguisher → Prop}
    (mapRes : ℕ → Resource → ResourceCPA)
    {ε : ℕ → ResourceCPA → ℝ≥0}
    (hctBound : ∀ n, E.CiphertextLengthLE (ptLen n) (ctBound (ptLen n)))
    (hred : ∀ n r adv, Within n r adv →
      WithinCPA (ptLen n) (mapRes n r) (mteToCPAAdversary M ptLen ctBound adv))
    (hcpa : Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (E.cpaGame adv false m))
      (fun adv m => ProbComp.eval (E.cpaGame adv true m)) WithinCPA ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).cpaGame adv false n))
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).cpaGame adv true n))
      Within (fun n r => ε (ptLen n) (mapRes n r)) := by
  intro n r adv hw
  dsimp only
  rw [← eval_cpaGame_mteToCPAAdversary E M ptLen hptLenPoly hmono hmsgLen hpairLen ctBound adv
      false n (hctBound n),
    ← eval_cpaGame_mteToCPAAdversary E M ptLen hptLenPoly hmono hmsgLen hpairLen ctBound adv
      true n (hctBound n)]
  exact hcpa (ptLen n) (mapRes n r) (mteToCPAAdversary M ptLen ctBound adv) (hred n r adv hw)

/-- **Certified `(Game.WithinQueries ∧ IsOraclePPT encBool)` IND-CPA step (`#5285`, `#11120`):**
specialized version of `cpa_macThenEncrypt_indistinguishableWithin_of_reduction_le` discharging
both query preservation (`Q → Q`) and `IsOraclePPT` preservation automatically. -/
theorem cpa_macThenEncrypt_indistinguishableWithin_pptQueries_of_reduction_le
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (ctBound : ℕ → ℕ) (hctBoundPoly : ComputableInPolyTime ctBound encUnary encUnary)
    (hctBound : ∀ n, E.CiphertextLengthLE (ptLen n) (ctBound (ptLen n)))
    {ε : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (E.cpaGame adv false m))
      (fun adv m => ProbComp.eval (E.cpaGame adv true m))
      (fun m Q adv => Game.WithinQueries m Q adv ∧ IsOraclePPT encBool adv) ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).cpaGame adv false n))
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).cpaGame adv true n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBool adv)
      (fun n Q => ε (ptLen n) Q) :=
  cpa_macThenEncrypt_indistinguishableWithin_of_reduction_le E M ptLen hptLenPoly hmono hmsgLen
    hpairLen ctBound _ (fun _ Q => Q) hctBound
    (fun n Q adv hw =>
      ⟨isQueryBounded_mteToCPAAdversary M ptLen ctBound adv Q (ptLen n) [] fun _ => by
        rw [GeneratorReindex.parameter_apply_of_strictMono hmono n]
        exact hw.1,
       isOraclePPT_mteToCPAAdversary M ptLen ctBound hptLenPoly hctBoundPoly hw.2⟩)
    hcpa

end CPAConcrete

section EncForgeConcrete

/-- **`mteToMACForger` preserves query budgets (`Q → Q`):** each ciphertext-integrity encryption
query triggers at most one MAC signing query inside `mteToMACHandler`. -/
theorem isQueryBounded_mteToMACForger (E : SymmetricCipher) (M : MACScheme)
    (ptLen tagBound : ℕ → ℕ) (adv : CIAdversary) (q n : ℕ) (x : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (adv n []) q) :
    ProbOracleComp.IsQueryBounded (mteToMACForger E M ptLen tagBound adv n x) q := by
  unfold mteToMACForger
  have hke : ProbOracleComp.IsQueryBounded (spec := fun _ : Unit × List Bool => List Bool)
      (ProbOracleComp.sample (E.keyGen (ptLen n))) 0 :=
    ProbOracleComp.IsQueryBounded.sample _
  have hhandler : ∀ ke req (s : Unit), ProbOracleComp.IsQueryBounded
      ((mteToMACHandler E n (ptLen n) (tagBound n) ke req).run s) 1 := fun ke req s => by
    unfold mteToMACHandler
    dsimp only [StateT.run]
    split_ifs
    · have htag : ProbOracleComp.IsQueryBounded (spec := fun _ : Unit × List Bool => List Bool)
          (List.take (tagBound n) <$> ProbOracleComp.query ((), req.2)) 1 :=
        isQueryBounded_map_wordQuery (List.take (tagBound n)) ((), req.2)
      have hct : ∀ tag, ProbOracleComp.IsQueryBounded
          (spec := fun _ : Unit × List Bool => List Bool)
          (ProbOracleComp.sample (E.encrypt (ptLen n) ke (encProd encBits encBits (req.2, tag)))
            >>= fun ct => pure (ct, ())) 0 := fun tag => by
        have hs : ProbOracleComp.IsQueryBounded (spec := fun _ : Unit × List Bool => List Bool)
            (ProbOracleComp.sample
              (E.encrypt (ptLen n) ke (encProd encBits encBits (req.2, tag)))) 0 :=
          ProbOracleComp.IsQueryBounded.sample _
        simpa [Nat.zero_add] using hs.bind fun ct => OracleComp.IsCostBounded.pure (ct, ()) 0
      simpa [Nat.add_zero] using htag.bind hct
    · exact OracleComp.IsCostBounded.mono (OracleComp.IsCostBounded.pure _ _) (Nat.zero_le 1)
  simpa [Nat.zero_add] using hke.bind fun ke =>
    isQueryBounded_map (isQueryBounded_run_interpret_stateful
      (mteToMACHandler E n (ptLen n) (tagBound n) ke) (hhandler ke) hq ())

/-- **Conditional ciphertext-unforgeability step helper (`#5285`, `#11120`):** given an upper bound
`tagBound n` on tag lengths produced by `M`, a concrete EUF-CMA bound `(WithinMAC, ε)` for `M`, and
a resource embedding `mapRes` for `mteToMACForger`, `macThenEncrypt E M ptLen` satisfies concrete
`Within`-unforgeability (`encForgeGame`) with bound `fun n r => ε n (mapRes n r)`. -/
theorem encForge_macThenEncrypt_succWithin_of_reduction_le
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (tagBound : ℕ → ℕ)
    (htagBound : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {Resource ResourceMAC : Type*}
    (Within : ℕ → Resource → CIAdversary → Prop)
    {WithinMAC : ℕ → ResourceMAC → Forger → Prop}
    (mapRes : ℕ → Resource → ResourceMAC)
    {ε : ℕ → ResourceMAC → ℝ≥0}
    (hred : ∀ n r adv, Within n r adv →
      WithinMAC n (mapRes n r) (mteToMACForger E M ptLen tagBound adv))
    (hmac : Game.SuccWithin (fun f n => ProbComp.eval (M.eufCmaGame f n)) WithinMAC ε) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).encForgeGame adv n))
      Within (fun n r => ε n (mapRes n r)) := by
  intro n r adv hw
  exact (succProbability_encForgeGame_macThenEncrypt_le E M ptLen hptLenPoly hmsgLen hpairLen
    tagBound adv n (htagBound n)).trans
    (hmac n (mapRes n r) (mteToMACForger E M ptLen tagBound adv) (hred n r adv hw))

/-- Query-bounded step helper specializing
`encForge_macThenEncrypt_succWithin_of_reduction_le` (`Q → Q`). -/
theorem encForge_macThenEncrypt_succWithin_queries_of_reduction_le
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (tagBound : ℕ → ℕ)
    (htagBound : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hmac : Game.SuccWithin (fun f n => ProbComp.eval (M.eufCmaGame f n)) Game.WithinQueries ε) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).encForgeGame adv n))
      Game.WithinQueries ε :=
  encForge_macThenEncrypt_succWithin_of_reduction_le E M ptLen hptLenPoly hmsgLen hpairLen
    tagBound htagBound _ (fun _ Q => Q)
    (fun n Q adv hw => isQueryBounded_mteToMACForger E M ptLen tagBound adv Q n [] hw)
    hmac

/-- **Certified `(Game.WithinQueries ∧ IsOraclePPT)` `encForgeGame` step helper (`#5285`,
`#11120`):** transfers EUF-CMA bounds on `M` (against query-bounded `IsOraclePPT` forgers) to
`encForgeGame` on `macThenEncrypt E M ptLen` with zero loss in queries `Q`. -/
theorem encForge_macThenEncrypt_succWithin_pptQueries_of_reduction_le
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (tagBound : ℕ → ℕ) (htagBoundPoly : ComputableInPolyTime tagBound encUnary encUnary)
    (htagBound : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hmac : Game.SuccWithin (fun f n => ProbComp.eval (M.eufCmaGame f n))
      (fun n Q f => Game.WithinQueries n Q f ∧ IsOraclePPT (encProd encBits encBits) f) ε) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).encForgeGame adv n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBits adv) ε :=
  encForge_macThenEncrypt_succWithin_of_reduction_le E M ptLen hptLenPoly hmsgLen hpairLen
    tagBound htagBound _ (fun _ Q => Q)
    (fun n Q adv hw =>
      ⟨isQueryBounded_mteToMACForger E M ptLen tagBound adv Q n [] hw.1,
       isOraclePPT_mteToMACForger E M hptLenPoly htagBoundPoly hw.2⟩)
    hmac

end EncForgeConcrete

section CIConcrete

/-- **`mteCIToPrfDistinguisher` shifts query budgets by at most `1` (`Q → Q + 1`):** each oracle
query inside `adversary` triggers at most one PRF query via `mteCIToPrfHandler`, plus at most one
additional PRF query at the end to verify the candidate forgery ciphertext. -/
theorem isQueryBounded_mteCIToPrfDistinguisher (M : MACScheme) (ptLen : ℕ → ℕ)
    (adv : CIAdversary) (q m : ℕ) (x : List Bool)
    (hq : ptLen (GeneratorReindex.parameter ptLen m) = m →
      ProbOracleComp.IsQueryBounded (adv (GeneratorReindex.parameter ptLen m) []) q) :
    ProbOracleComp.IsQueryBounded (mteCIToPrfDistinguisher M ptLen adv m x) (q + 1) := by
  unfold mteCIToPrfDistinguisher
  refine isQueryBounded_reindexed_keyGen_ite M ptLen m (q + 1)
    (fun n km => do
      let out ←
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun u => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin u)))
            (mteCIToPrfHandler M n m km))
          (adv n [])).run []
      if (!out.2.contains out.1 && out.1.length == 2 * m) = true then do
        let pad ← List.take m <$> ProbOracleComp.query ((), List.take m out.1)
        pure (mtePlaintextValid M n km (List.zipWith xor pad (List.drop m out.1)))
      else pure false)
    fun hmatch km => ?_
  have hq' : ProbOracleComp.IsQueryBounded (adv (GeneratorReindex.parameter ptLen m) []) q :=
    hq hmatch
  have hhandler : ∀ (req : Unit × List Bool) (log : List (List Bool)),
      ProbOracleComp.IsQueryBounded
        ((mteCIToPrfHandler M (GeneratorReindex.parameter ptLen m) m km req).run log) 1 :=
    fun req log => by
      unfold mteCIToPrfHandler
      dsimp only [StateT.run]
      split_ifs
      · have hs0 : ProbOracleComp.IsQueryBounded
            (spec := fun _ : Unit × List Bool => List Bool)
            (ProbOracleComp.sample (M.sign km req.2)) 0 :=
          ProbOracleComp.IsQueryBounded.sample _
        have hs1 : ProbOracleComp.IsQueryBounded
            (spec := fun _ : Unit × List Bool => List Bool)
            (ProbOracleComp.sample (BitString.sampleList m)) 0 :=
          ProbOracleComp.IsQueryBounded.sample _
        simpa [Nat.zero_add, Nat.add_zero] using hs0.bind fun tag => hs1.bind fun r =>
          (isQueryBounded_map_wordQuery (List.take m) ((), r)).bind fun pad =>
            OracleComp.IsCostBounded.pure
              (let ct := r ++ List.zipWith xor pad (encProd encBits encBits (req.2, tag))
               (ct, ct :: log)) 0
      · exact OracleComp.IsCostBounded.mono (OracleComp.IsCostBounded.pure _ _) (Nat.zero_le 1)
  have hfinal : ∀ (out : List Bool × List (List Bool)),
      ProbOracleComp.IsQueryBounded (spec := fun _ : Unit × List Bool => List Bool)
        (if (!out.2.contains out.1 && out.1.length == 2 * m) = true then do
          let pad ← List.take m <$> ProbOracleComp.query ((), List.take m out.1)
          pure (mtePlaintextValid M (GeneratorReindex.parameter ptLen m) km
            (List.zipWith xor pad (List.drop m out.1)))
        else pure false) 1 := fun out => by
    split_ifs
    · simpa [Nat.add_zero] using
        (isQueryBounded_map_wordQuery (List.take m) ((), List.take m out.1)).bind fun pad =>
          OracleComp.IsCostBounded.pure
            (mtePlaintextValid M (GeneratorReindex.parameter ptLen m) km
              (List.zipWith xor pad (List.drop m out.1))) 0
    · exact OracleComp.IsCostBounded.mono (OracleComp.IsCostBounded.pure _ _) (Nat.zero_le 1)
  exact (isQueryBounded_run_interpret_stateful
    (mteCIToPrfHandler M (GeneratorReindex.parameter ptLen m) m km) hhandler hq' []).bind hfinal

/-- **Conditional PRF + Birthday + Ideal-MAC CI step (`#5285`, `#11120`):** given a concrete PRF
bound `(WithinPRF, εPRF)` at `ptLen n` and a concrete ideal forgetful-MAC bound
`(WithinIdeal, εIdeal)`, `macThenEncrypt (prfCipher family) M ptLen` satisfies concrete `ciGame`
unforgeability with loss `εPRF (ptLen n) (mapResPRF n r) + q.choose 2 * 2^(-(ptLen n)) + εIdeal n
(mapResIdeal n r)`. -/
theorem ci_macThenEncrypt_prfCipher_succWithin_le_freshPads_of_reduction_le
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    {Resource ResourcePRF ResourceIdeal : Type*}
    (Within : ℕ → Resource → CIAdversary → Prop)
    (qBound : ℕ → Resource → ℕ)
    {WithinPRF : ℕ → ResourcePRF → OracleDistinguisher → Prop}
    (mapResPRF : ℕ → Resource → ResourcePRF)
    {εPRF : ℕ → ResourcePRF → ℝ≥0}
    {WithinIdeal : ℕ → ResourceIdeal → CIAdversary → Prop}
    (mapResIdeal : ℕ → Resource → ResourceIdeal)
    {εIdeal : ℕ → ResourceIdeal → ℝ≥0}
    (hq : ∀ n r adv, Within n r adv → Game.WithinQueries n (qBound n r) adv)
    (hredPRF : ∀ n r adv, Within n r adv →
      WithinPRF (ptLen n) (mapResPRF n r) (mteCIToPrfDistinguisher M ptLen adv))
    (hprf : Game.IndistinguishableWithin
      (fun d m => ProbComp.eval (prfRealGame id family d m))
      (fun d m => ProbComp.eval (prfIdealGame id id d m)) WithinPRF εPRF)
    (hredIdeal : ∀ n r adv, Within n r adv → WithinIdeal n (mapResIdeal n r) adv)
    (hideal : Game.SuccWithin
      (fun adv n => (ProbComp.eval (M.keyGen n)).bind fun km =>
        (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
          (mteIdealFinal M n (ptLen n) km))
      WithinIdeal εIdeal) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen hpairLen).ciGame
          adv n))
      Within
      (fun n r =>
        εPRF (ptLen n) (mapResPRF n r) +
          ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ ptLen n)⁻¹ +
          εIdeal n (mapResIdeal n r)) := by
  intro n r adv hw
  have hfresh := eval_ciGame_macThenEncrypt_prfCipher_le_freshPads family hpoly hlen M ptLen
    hptLenPoly hmono hmsgLen hpairLen adv (fun _ => qBound n r) n (hq n r adv hw)
  have hprfBound := hprf (ptLen n) (mapResPRF n r)
    (mteCIToPrfDistinguisher M ptLen adv) (hredPRF n r adv hw)
  have hidealBound := hideal n (mapResIdeal n r) adv (hredIdeal n r adv hw)
  dsimp only at hprfBound hidealBound
  have hbirth : (((((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ ptLen n)⁻¹ : ℝ≥0) : ℝ≥0∞)) =
      ↑((qBound n r).choose 2) * (1 / 2 ^ ptLen n) := by
    rw [one_div, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv (by positivity),
      ENNReal.coe_pow]
    rfl
  have hidealTrue : ((ProbComp.eval (M.keyGen n)).bind fun km =>
      (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
        (mteIdealFinal M n (ptLen n) km)) true ≤ ↑(εIdeal n (mapResIdeal n r)) := by
    have hcoe : ((ProbComp.eval (M.keyGen n)).bind fun km =>
        (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
          (mteIdealFinal M n (ptLen n) km)) true =
        (Game.succProbability ((ProbComp.eval (M.keyGen n)).bind fun km =>
          (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
            (mteIdealFinal M n (ptLen n) km)) : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).symm
    rw [hcoe]
    exact ENNReal.coe_le_coe.mpr hidealBound
  have hbound : ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen
      hpairLen).ciGame adv n).eval true ≤
      ((εPRF (ptLen n) (mapResPRF n r) +
        ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ ptLen n)⁻¹ +
        εIdeal n (mapResIdeal n r) : ℝ≥0) : ℝ≥0∞) := by
    refine hfresh.trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_add, hbirth]
    exact add_le_add (add_le_add (ENNReal.coe_le_coe.mpr hprfBound) le_rfl) hidealTrue
  simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
    ENNReal.toNNReal_mono ENNReal.coe_ne_top hbound

/-- **Certified `(Game.WithinQueries ∧ IsOraclePPT)` PRF + Birthday + Ideal-MAC CI step
(`#5285`, `#11120`):** transfers PRF security (`Q + 1` queries at `ptLen n`) and ideal
forgetful-MAC unforgeability (`Q` queries at `n`) to `ciGame` on
`macThenEncrypt (prfCipher family) M ptLen`. -/
theorem ci_macThenEncrypt_prfCipher_succWithin_pptQueries_le_freshPads_of_reduction_le
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    {εPRF εIdeal : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun d m => ProbComp.eval (prfRealGame id family d m))
      (fun d m => ProbComp.eval (prfIdealGame id id d m))
      (fun m Q d => Game.WithinQueries m Q d ∧ IsOraclePPT encBool d) εPRF)
    (hideal : Game.SuccWithin
      (fun adv n => (ProbComp.eval (M.keyGen n)).bind fun km =>
        (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
          (mteIdealFinal M n (ptLen n) km))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBits adv) εIdeal) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen hpairLen).ciGame
          adv n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBits adv)
      (fun n Q =>
        εPRF (ptLen n) (Q + 1) +
          (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ ptLen n)⁻¹ +
          εIdeal n Q) :=
  ci_macThenEncrypt_prfCipher_succWithin_le_freshPads_of_reduction_le family hpoly hlen M ptLen
    hptLenPoly hmono hmsgLen hpairLen _ (fun _ Q => Q) (fun _ Q => Q + 1) (fun _ Q => Q)
    (fun _ _ _ hw => hw.1)
    (fun n Q adv hw =>
      ⟨isQueryBounded_mteCIToPrfDistinguisher M ptLen adv Q (ptLen n) [] fun _ => by
        rw [GeneratorReindex.parameter_apply_of_strictMono hmono n]
        exact hw.1,
       isOraclePPT_mteCIToPrfDistinguisher M ptLen hptLenPoly hw.2⟩)
    hprf (fun _ _ _ hw => hw) hideal

end CIConcrete

section ExtendCipherAttacks

private theorem isQueryBounded_maulCIAdversary
    (maul : ℕ → List Bool → List Bool) (bit : Bool) (ctBound : ℕ → ℕ) (n : ℕ) (x : List Bool) :
    ProbOracleComp.IsQueryBounded (SymmetricCipher.maulCIAdversary maul bit ctBound n x) 1 := by
  unfold SymmetricCipher.maulCIAdversary
  simpa [Nat.add_zero] using
    (isQueryBounded_map_wordQuery (List.take (ctBound n))
      ((), List.replicate n bit)).bind fun ct =>
        OracleComp.IsCostBounded.pure (maul n ct) 0

private theorem isQueryBounded_maulCCAAdversary
    (maul : ℕ → List Bool → List Bool) (target : Bool) (ctBound : ℕ → ℕ) (n : ℕ) (x : List Bool) :
    ProbOracleComp.IsQueryBounded
      (SymmetricCipher.maulCCAAdversary maul target ctBound n x) 2 := by
  unfold SymmetricCipher.maulCCAAdversary
  dsimp only
  have hq0 : ProbOracleComp.IsQueryBounded (spec := fun _ : Bool × List Bool => List Bool)
      (List.take (ctBound n) <$> ProbOracleComp.query (false, encProd encBits encBits
        (List.replicate n false, List.replicate n true))) 1 :=
    isQueryBounded_map_wordQuery (List.take (ctBound n))
      (false, encProd encBits encBits (List.replicate n false, List.replicate n true))
  have hq1 : ∀ ct, ProbOracleComp.IsQueryBounded (spec := fun _ : Bool × List Bool => List Bool)
      ((List.take (n + 1) <$> ProbOracleComp.query (true, maul n ct)) >>= fun reply =>
        pure (reply == encSilentOption encBits (some (List.replicate n target)))) 1 := fun ct => by
    simpa [Nat.add_zero] using
      (isQueryBounded_map_wordQuery (List.take (n + 1)) (true, maul n ct)).bind fun reply =>
        OracleComp.IsCostBounded.pure
          (reply == encSilentOption encBits (some (List.replicate n target))) 0
  exact hq0.bind hq1

/-- `macThenEncryptExtendCIAdversary` makes at most `1` encryption-oracle query. -/
theorem isQueryBounded_macThenEncryptExtendCIAdversary
    (ctBound : ℕ → ℕ) (n : ℕ) (x : List Bool) :
    ProbOracleComp.IsQueryBounded (macThenEncryptExtendCIAdversary ctBound n x) 1 :=
  isQueryBounded_maulCIAdversary _ false ctBound n x

/-- `macThenEncryptExtendCIAdversary` satisfies `Game.WithinQueries n 1`. -/
theorem withinQueries_macThenEncryptExtendCIAdversary (ctBound : ℕ → ℕ) (n : ℕ) :
    Game.WithinQueries n 1 (macThenEncryptExtendCIAdversary ctBound) :=
  isQueryBounded_macThenEncryptExtendCIAdversary ctBound n []

/-- `macThenEncryptExtendCCAAdversary` makes at most `2` oracle queries (`1` challenge encryption +
`1` decryption). -/
theorem isQueryBounded_macThenEncryptExtendCCAAdversary
    (ctBound : ℕ → ℕ) (n : ℕ) (x : List Bool) :
    ProbOracleComp.IsQueryBounded (macThenEncryptExtendCCAAdversary ctBound n x) 2 :=
  isQueryBounded_maulCCAAdversary _ true ctBound n x

/-- `macThenEncryptExtendCCAAdversary` satisfies `Game.WithinQueries n 2`. -/
theorem withinQueries_macThenEncryptExtendCCAAdversary (ctBound : ℕ → ℕ) (n : ℕ) :
    Game.WithinQueries n 2 (macThenEncryptExtendCCAAdversary ctBound) :=
  isQueryBounded_macThenEncryptExtendCCAAdversary ctBound n []

/-- **Unconditional `1`-query `ciOneTimeGame` refutation for `macThenEncrypt E.extendCipher M`:**
no concrete `Within`-security bound `ε n r < 1` holds when `macThenEncryptExtendCIAdversary` is
admissible. -/
theorem not_macThenEncrypt_extendCipher_ciOneTime_succWithin
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (ctBound : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource → CIAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource)
    (hw : Within n r (macThenEncryptExtendCIAdversary ctBound))
    (hctBound : (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).CiphertextLengthLE n (ctBound n))
    (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ciOneTimeGame adv m))
      Within ε := by
  intro hci
  have hle := hci n r (macThenEncryptExtendCIAdversary ctBound) hw
  dsimp only at hle
  rw [eval_ciOneTimeGame_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen hpairLen ctBound n
    hctBound] at hle
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hlt

/-- **Unconditional `1`-query oracle-PPT `ciOneTimeGame` refutation for
`macThenEncrypt E.extendCipher M`:** for every polynomial-time ciphertext bound `ctBound` bounding
ciphertexts at parameter `n`, `macThenEncrypt E.extendCipher M` breaks every
`(Game.WithinQueries ∧ IsOraclePPT encBits)` bound `ε n 1 < 1`. -/
theorem not_macThenEncrypt_extendCipher_ciOneTime_succWithin_pptQueries
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    {ctBound : ℕ → ℕ} (hctBoundPoly : ComputableInPolyTime ctBound encUnary encUnary)
    (ε : ℕ → ℕ → ℝ≥0) (n : ℕ)
    (hctBound : (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).CiphertextLengthLE n (ctBound n))
    (hlt : ε n 1 < 1) :
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ciOneTimeGame adv m))
      (fun m Q adv => Game.WithinQueries m Q adv ∧ IsOraclePPT encBits adv) ε :=
  not_macThenEncrypt_extendCipher_ciOneTime_succWithin E M ptLen hptLenPoly hmsgLen hpairLen
    ctBound _ ε n 1
    ⟨withinQueries_macThenEncryptExtendCIAdversary ctBound n,
     isOraclePPT_macThenEncryptExtendCIAdversary hctBoundPoly⟩
    hctBound hlt

/-- **Unconditional `2`-query `ccaOneTimeGame` refutation for `macThenEncrypt E.extendCipher M`:**
for every `1 ≤ n`, no concrete `Within`-indistinguishability bound `ε n r < 1` holds when
`macThenEncryptExtendCCAAdversary` is admissible. -/
theorem not_macThenEncrypt_extendCipher_ccaOneTime_indistinguishableWithin
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (ctBound : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource → CCAAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hn : 1 ≤ n)
    (hw : Within n r (macThenEncryptExtendCCAAdversary ctBound))
    (hctBound : (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).CiphertextLengthLE n (ctBound n))
    (hlt : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ccaOneTimeGame adv
          false m))
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ccaOneTimeGame adv
          true m))
      Within ε := by
  intro hcca
  have hle := hcca n r (macThenEncryptExtendCCAAdversary ctBound) hw
  dsimp only at hle
  rw [advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one E M ptLen hptLenPoly hmsgLen
    hpairLen ctBound hn hctBound] at hle
  exact not_lt_of_ge hle hlt

/-- **Unconditional `2`-query oracle-PPT `ccaOneTimeGame` refutation for
`macThenEncrypt E.extendCipher M`:** for every `1 ≤ n` and polynomial-time ciphertext bound
`ctBound` bounding ciphertexts at `n`, `macThenEncrypt E.extendCipher M` breaks every
`(Game.WithinQueries ∧ IsOraclePPT encBool)` bound `ε n 2 < 1`. -/
theorem not_macThenEncrypt_extendCipher_ccaOneTime_indistinguishableWithin_pptQueries
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    {ctBound : ℕ → ℕ} (hctBoundPoly : ComputableInPolyTime ctBound encUnary encUnary)
    (ε : ℕ → ℕ → ℝ≥0) (n : ℕ) (hn : 1 ≤ n)
    (hctBound : (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).CiphertextLengthLE n (ctBound n))
    (hlt : ε n 2 < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ccaOneTimeGame adv
          false m))
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ccaOneTimeGame adv
          true m))
      (fun m Q adv => Game.WithinQueries m Q adv ∧ IsOraclePPT encBool adv) ε :=
  not_macThenEncrypt_extendCipher_ccaOneTime_indistinguishableWithin E M ptLen hptLenPoly hmsgLen
    hpairLen ctBound _ ε n 2 hn
    ⟨withinQueries_macThenEncryptExtendCCAAdversary ctBound n,
     isOraclePPT_macThenEncryptExtendCCAAdversary hctBoundPoly⟩
    hctBound hlt

end ExtendCipherAttacks

end Cslib.Crypto
