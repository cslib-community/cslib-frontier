/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.EncForge
import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.RandomPads
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# MAC-then-Encrypt, EncForge, and Random-Pads Tests

Consolidated ordinary-import concrete, counterexample, plaintext-integrity (`EncForge`), and
random-pad step checks for MAC-then-Encrypt. Private `enc_structure` layout checks live in
`CslibFrontierTests.Crypto.DHKeyExchangeSimStepEnc`.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.MACThenEncrypt

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-- Deterministic echo MAC signing `n`-bit messages by `tag = msg` and checking equality. -/
def echoMAC : MACScheme where
  msgLen n := n
  keyGen _ := pure []
  sign _ msg := pure msg
  verify _ msg tag := msg == tag
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ msg _ tag htag
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    subst htag
    exact beq_self_eq_true _

/-- Every framed `(msg, tag)` pair produced by `echoMAC` on an `n`-bit message has exact length
`3 * n + 1`. -/
theorem echo_pairLen :
    ∀ n km, km ∈ (ProbComp.eval (echoMAC.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (echoMAC.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = 3 * n + 1 := by
  intro n km _ msg hmsg tag htag
  change tag ∈ (ProbComp.eval (pure msg)).support at htag
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
  subst htag
  rw [encProd_apply]
  dsimp only
  rw [length_delimit_append, encBits_apply, hmsg]
  omega

end CslibFrontierTests.Crypto.MACThenEncrypt

end

section

namespace CslibFrontierTests.Crypto.MACThenEncrypt
open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/- ### Concrete cipher and MAC primitives -/

/-- Deterministic identity symmetric cipher (PPT on all inputs, decrypting every ciphertext as a
raw encoded string) used to instantiate `macThenEncrypt` and witness the `extendCipher`
counterexample. -/
def echoCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro _ _ _ _ _ ct hct
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

/-- Plain MAC-then-Encrypt instantiated on `echoCipher` and `echoMAC` with `ptLen n = 3 * n + 1`. -/
noncomputable def echoMtE : SymmetricCipher :=
  macThenEncrypt echoCipher echoMAC (fun n => 3 * n + 1) (by polytime) (fun _ => rfl)
    echo_pairLen

/-- MAC-then-Encrypt over `echoCipher.extendCipher` and `echoMAC` with `ptLen n = 3 * n + 1`. -/
noncomputable def echoMtEExt : SymmetricCipher :=
  macThenEncrypt echoCipher.extendCipher echoMAC (fun n => 3 * n + 1) (by polytime)
    (fun _ => rfl) echo_pairLen

/- ### Round-trip, tag-rejection, and trailing-bit malleability checks -/

/-- Valid `(msg, msg)` pairs decrypt to `some msg`, whereas mismatched tags are rejected. -/
example :
    echoMtE.decrypt 2 (encProd encBits encBits ([], []))
        (encProd encBits encBits ([false, true], [false, true])) = some [false, true] ∧
    echoMtE.decrypt 2 (encProd encBits encBits ([], []))
        (encProd encBits encBits ([false, true], [false, false])) = none := by
  simp only [echoMtE, macThenEncrypt, echoCipher, echoMAC]
  decide

/-- Under `echoMtEExt`, flipping the appended trailing `false` bit to `true` yields a distinct
ciphertext with the exact same plaintext decryption. -/
example :
    let k := encProd encBits encBits ([], [])
    let c := encProd encBits encBits ([false, true], [false, true])
    c ++ [false] ≠ c ++ [true] ∧
    echoMtEExt.decrypt 2 k (c ++ [false]) = some [false, true] ∧
    echoMtEExt.decrypt 2 k (c ++ [true]) = some [false, true] := by
  simp only [echoMtEExt, macThenEncrypt, SymmetricCipher.extendCipher, echoCipher, echoMAC]
  decide

/- ### Parametric preservation and concrete adversarial bounds -/

example {E : SymmetricCipher} (h : E.INDCPA) : E.extendCipher.INDCPA :=
  h.extendCipher

example {E : SymmetricCipher} (h : E.OneTimeINDCPA) : E.extendCipher.OneTimeINDCPA :=
  h.extendCipher

example :
    IsOraclePPT encBool (macThenEncryptExtendCCAAdversary (fun n => 3 * n + 2)) ∧
    IsOraclePPT encBits (macThenEncryptExtendCIAdversary (fun n => 3 * n + 2)) :=
  ⟨isOraclePPT_macThenEncryptExtendCCAAdversary (by polytime),
   isOraclePPT_macThenEncryptExtendCIAdversary (by polytime)⟩

/-- Exact ciphertext length bound `3 * n + 2` for `echoMtEExt` on `n`-bit plaintexts. -/
theorem echoMtEExt_ctBound (n : ℕ) :
    ∀ k ∈ (ProbComp.eval (echoMtEExt.keyGen n)).support,
      ∀ msg, msg.length = n →
      ∀ ct ∈ (ProbComp.eval (echoMtEExt.encrypt n k msg)).support,
        ct.length ≤ 3 * n + 2 := by
  intro k _ msg hmsg ct hct
  simp only [echoMtEExt, macThenEncrypt, SymmetricCipher.extendCipher, echoCipher, echoMAC,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hct
  obtain ⟨tag, rfl, c, rfl, rfl⟩ := hct
  rw [List.length_append, List.length_singleton, encProd_apply]
  dsimp only
  rw [length_delimit_append, encBits_apply, hmsg]
  omega

/-- Concrete `ciOneTimeGame` win (`1`) and `ccaOneTimeGame` advantage `1` at `n = 2`. -/
example :
    ProbComp.eval
        (echoMtEExt.ciOneTimeGame (macThenEncryptExtendCIAdversary (fun n => 3 * n + 2)) 2) =
      PMF.pure true ∧
    Game.advantage
        (ProbComp.eval
          (echoMtEExt.ccaOneTimeGame
            (macThenEncryptExtendCCAAdversary (fun n => 3 * n + 2)) false 2))
        (ProbComp.eval
          (echoMtEExt.ccaOneTimeGame
            (macThenEncryptExtendCCAAdversary (fun n => 3 * n + 2)) true 2)) = 1 :=
  ⟨eval_ciOneTimeGame_macThenEncrypt_extendCipher echoCipher echoMAC (fun n => 3 * n + 1)
     (by polytime) (fun _ => rfl) echo_pairLen (fun n => 3 * n + 2) 2 (echoMtEExt_ctBound 2),
   advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one echoCipher echoMAC
     (fun n => 3 * n + 1) (by polytime) (fun _ => rfl) echo_pairLen (fun n => 3 * n + 2)
     (by decide) (echoMtEExt_ctBound 2)⟩

/-- Concrete failure of ciphertext integrity and CCA security on `echoMtEExt`. -/
example :
    ¬ echoMtEExt.OneTimeCiphertextIntegrity ∧
    ¬ echoMtEExt.CiphertextIntegrity ∧
    ¬ echoMtEExt.OneTimeINDCCA ∧
    ¬ echoMtEExt.INDCCA :=
  ⟨not_oneTimeCiphertextIntegrity_macThenEncrypt_extendCipher echoCipher echoMAC
     (fun n => 3 * n + 1) (by polytime) (fun _ => rfl) echo_pairLen,
   not_ciphertextIntegrity_macThenEncrypt_extendCipher echoCipher echoMAC
     (fun n => 3 * n + 1) (by polytime) (fun _ => rfl) echo_pairLen,
   not_oneTimeINDCCA_macThenEncrypt_extendCipher echoCipher echoMAC
     (fun n => 3 * n + 1) (by polytime) (fun _ => rfl) echo_pairLen,
   not_indcca_macThenEncrypt_extendCipher echoCipher echoMAC
     (fun n => 3 * n + 1) (by polytime) (fun _ => rfl) echo_pairLen⟩

/-- Ordinary external `module` clients can unfold all eight newly exposed reductions, oracle
handlers, and CI/CCA adversaries in `MACThenEncrypt` by `rfl`. -/
example (M : MACScheme) (n ctCap m : ℕ) (km x : List Bool) (request : Unit × List Bool)
    (ptLen ctBound : ℕ → ℕ) (adv : OracleDistinguisher) (alreadyQueried : Bool) :
    mteToCPAHandler M n ctCap km request =
      (let m0 := undelimit request.2
       let m1 := dropDelimited request.2
       if (m0.length == n) && (m1.length == n) then do
         let tag0 ← ProbOracleComp.sample (M.sign km m0)
         let tag1 ← ProbOracleComp.sample (M.sign km m1)
         let p0 := encProd encBits encBits (m0, tag0)
         let p1 := encProd encBits encBits (m1, tag1)
         List.take ctCap <$> ProbOracleComp.query ((), encProd encBits encBits (p0, p1))
       else
         pure []) ∧
    mteToCPAAdversary M ptLen ctBound adv m x =
      (let n' := GeneratorReindex.parameter ptLen m
       if ptLen n' == m then do
         let km' ← ProbOracleComp.sample (M.keyGen n')
         OracleComp.interpret
           (OracleComp.sumHandler (fun u => ProbOracleComp.sample (ProbComp.unifFin u))
             (mteToCPAHandler M n' (ctBound m) km'))
           (adv n' [])
       else
         pure false) ∧
    SymmetricCipher.extendCPAHandler n ctCap request =
      (let m0 := undelimit request.2
       let m1 := dropDelimited request.2
       if (m0.length == n) && (m1.length == n) then
         (· ++ [false]) <$> (List.take ctCap <$> ProbOracleComp.query ((), request.2))
       else
         pure []) ∧
    SymmetricCipher.extendCPAAdversary ctBound adv n x =
      OracleComp.interpret
        (OracleComp.sumHandler (fun u => ProbOracleComp.sample (ProbComp.unifFin u))
          (SymmetricCipher.extendCPAHandler n (ctBound n)))
        (adv n []) ∧
    SymmetricCipher.extendOneTimeCPAHandler n ctCap request alreadyQueried =
      (let m0 := undelimit request.2
       let m1 := dropDelimited request.2
       if !alreadyQueried && (m0.length == n) && (m1.length == n) then
         (fun ct => (ct ++ [false], true)) <$>
           (List.take ctCap <$> ProbOracleComp.query ((), request.2))
       else
         pure ([], alreadyQueried)) ∧
    SymmetricCipher.extendOneTimeCPAAdversary ctBound adv n x =
      (do
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun u => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin u)))
            (SymmetricCipher.extendOneTimeCPAHandler n (ctBound n)))
          (adv n [])).run false
        return out.1) ∧
    macThenEncryptExtendCIAdversary ctBound =
      SymmetricCipher.maulCIAdversary (fun _ ct => ct.take (ct.length - 1) ++ [true]) false
        ctBound ∧
    macThenEncryptExtendCCAAdversary ctBound =
      SymmetricCipher.maulCCAAdversary (fun _ ct => ct.take (ct.length - 1) ++ [true]) true
        ctBound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.MACThenEncrypt

end

section

namespace CslibFrontierTests.Crypto.MACThenEncryptEncForge

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open CslibFrontierTests.Crypto.MACThenEncrypt (echoMAC echo_pairLen)

-- The same from a pseudorandom function: its cipher and its MAC, with pairs of `3 n + 1` bits.
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    let MTE := macThenEncrypt (prfCipher family hprf.polyTime hprf.length_eq)
      (prfMAC family hprf.polyTime) (fun n => 3 * n + 1) (by fun_prop) (fun _ => rfl)
      (prfMAC_pair_length family hprf.polyTime hprf.length_eq)
    MTE.INDCPA ∧ MTE.EncForge :=
  ⟨indcpa_macThenEncrypt _ _ _ _ (fun a b h => show 3 * a + 1 < 3 * b + 1 by omega) _ _
      hprf.indcpa_prfCipher,
    encForge_macThenEncrypt _ _ _ _ _ _ hprf.eufCma_prfMAC⟩

-- The Note under (a): over `extendCipher`, MAC-then-Encrypt keeps CPA security and plaintext
-- integrity, but it is not CCA-secure and has no ciphertext integrity.
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    let MTE := prfMacThenEncryptExtend family hprf.polyTime hprf.length_eq
    MTE.INDCPA ∧ MTE.EncForge ∧ ¬ MTE.INDCCA ∧ ¬ MTE.CiphertextIntegrity := by
  obtain ⟨-, -, hcpa, -, hci, -, hcca⟩ := hprf.prfMacThenEncryptExtend_counterexample
  exact ⟨hcpa, encForge_macThenEncrypt _ _ _ _ _ _ hprf.eufCma_prfMAC, hcca, hci⟩

/-- The cipher that sends every message to itself. -/
def echoCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro _ _ _ _ _ ct hct
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl

theorem ptLen_polyTime : ComputableInPolyTime (fun n => 3 * n + 1) encUnary encUnary := by
  polytime

/-- MAC-then-Encrypt over the echo cipher and the echo MAC. -/
noncomputable def echoMtE : SymmetricCipher :=
  macThenEncrypt echoCipher echoMAC (fun n => 3 * n + 1) ptLen_polyTime (fun _ => rfl) echo_pairLen

/-- Asks nothing and outputs the pair `(0ⁿ, 0ⁿ)`, which the echo MAC accepts. -/
def forgeAdv : CIAdversary :=
  fun n _ => pure (encProd encBits encBits (List.replicate n false, List.replicate n false))

theorem isOraclePPT_forgeAdv : IsOraclePPT encBits forgeAdv := by
  unfold forgeAdv
  ppt

theorem eval_encForgeGame_forgeAdv (n : ℕ) :
    ProbComp.eval (echoMtE.encForgeGame forgeAdv n) = PMF.pure true := by
  simp [echoMtE, macThenEncrypt, echoCipher, echoMAC, SymmetricCipher.encForgeGame, forgeAdv,
    ProbComp.eval_pure]

/-- `M.EUFCMA` cannot be dropped: every other argument of `encForge_macThenEncrypt` is supplied
here, and the conclusion fails. -/
theorem not_encForge_echoMtE : ¬ echoMtE.EncForge := fun h =>
  not_negligible_const (c := 1) one_ne_zero (by
    simpa [eval_encForgeGame_forgeAdv, Game.succProbability] using
      h.negligible forgeAdv isOraclePPT_forgeAdv)

-- The theorem used in the contrapositive: the echo MAC is not existentially unforgeable.
example : ¬ echoMAC.EUFCMA := fun h =>
  not_encForge_echoMtE (encForge_macThenEncrypt echoCipher echoMAC _ ptLen_polyTime (fun _ => rfl)
    echo_pairLen h)

-- The bound, with its tag-length hypothesis discharged, is tight here: the forger wins the MAC
-- game with probability one.
example (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (echoMAC.eufCmaGame
        (mteToMACForger echoCipher echoMAC (fun n => 3 * n + 1) (fun n => n) forgeAdv) n)) = 1 := by
  refine le_antisymm ?_ ?_
  · exact Game.succProbability_le_one _
  · have h := succProbability_encForgeGame_macThenEncrypt_le echoCipher echoMAC
      (fun n => 3 * n + 1) ptLen_polyTime (fun _ => rfl) echo_pairLen (fun n => n) forgeAdv n
      (by
        intro km _ c hc tag htag
        change tag ∈ (ProbComp.eval (pure c)).support at htag
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
        subst htag
        exact hc.le)
    have h1 : Game.succProbability (ProbComp.eval (echoMtE.encForgeGame forgeAdv n)) = 1 := by
      simp [eval_encForgeGame_forgeAdv, Game.succProbability]
    exact h1 ▸ h

end CslibFrontierTests.Crypto.MACThenEncryptEncForge

end

section

namespace CslibFrontierTests.Crypto.MACThenEncryptRandomPads

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open CslibFrontierTests.Crypto.MACThenEncrypt (echoMAC echo_pairLen)
open scoped NNReal ENNReal

/- ### The plaintext check -/

-- A canonical tagged pair is accepted; a wrong tag, a wrong message length and a word that is no
-- pair encoding are rejected.
example :
    let p := encProd encBits encBits ([false, true], [false, true])
    mtePlaintextValid echoMAC 2 [] p = true ∧
    mtePlaintextValid echoMAC 2 [] (encProd encBits encBits ([false, true], [true, true])) = false ∧
    mtePlaintextValid echoMAC 3 [] p = false ∧
    mtePlaintextValid echoMAC 0 [] [] = false := by
  simp only [mtePlaintextValid, echoMAC]
  decide

-- The canonical-encoding check alone: the halves of `[true]` are the empty message and the empty
-- tag, which the echo MAC accepts at `n = 0`, yet `[true]` is rejected; the canonical word of that
-- pair, `[false]`, is accepted.
example :
    undelimit [true] = ([] : List Bool) ∧ dropDelimited [true] = ([] : List Bool) ∧
      echoMAC.verify [] [] [] = true ∧
      mtePlaintextValid echoMAC 0 [] [true] = false ∧
      mtePlaintextValid echoMAC 0 [] [false] = true := by
  simp only [mtePlaintextValid, echoMAC]
  decide

/- ### `StrictMono ptLen` -/

-- `hpairLen` allows a schedule that is not injective: two-bit tags on the empty message and empty
-- tags on one-bit messages both frame to three bits.
example :
    (encProd encBits encBits (([] : List Bool), [true, true])).length = 3 ∧
      (encProd encBits encBits ([true], ([] : List Bool))).length = 3 := by
  decide

-- For such a schedule the reduction recovers the wrong parameter: at PRF parameter `ptLen 0 = 3`
-- it would run the adversary at `n = 1`.
example : GeneratorReindex.parameter (fun n => if n ≤ 1 then 3 else 2 * n + 3) 3 = 1 := by
  decide

/- ### The step on the echo family -/

theorem echoLen_polyTime : ComputableInPolyTime (fun n : ℕ => 3 * n + 1) encUnary encUnary := by
  polytime

theorem echoLen_strictMono : StrictMono (fun n : ℕ => 3 * n + 1) :=
  fun a b hab => show 3 * a + 1 < 3 * b + 1 by omega

/-- The echo family `F(k, x) = x`. Nothing here needs it to be pseudorandom. -/
def echoFamily : List Bool → List Bool → List Bool := fun _ query => query

theorem echoFamily_polyTime :
    ComputableInPolyTime (fun pair : List Bool × List Bool => echoFamily pair.1 pair.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.snd _ _

/-- MAC-then-encrypt of the echo MAC over the one-block cipher of the echo family. -/
noncomputable def echoMtE : SymmetricCipher :=
  macThenEncrypt (prfCipher echoFamily echoFamily_polyTime (fun _ _ h => h)) echoMAC
    (fun n => 3 * n + 1) echoLen_polyTime (fun _ => rfl) echo_pairLen

-- Named record and state fields of `MteRec` and `MteState` under ordinary `module` import.
example :
    let rec1 : MteRec := {
      iv := [true, false, false, false]
      pad := [false, false, false, false]
      msg := [true]
      tag := [true]
    }
    let st : MteState := { cache := [(rec1.iv, rec1.pad)], history := [rec1] }
    st.history.map (MteRec.ct 4) =
      [[true, false, false, false] ++
        List.zipWith xor [false, false, false, false] (encProd encBits encBits ([true], [true]))] :=
  rfl

/-- Asks for encryptions of `0ⁿ` and `1ⁿ` and outputs the second ciphertext. -/
def twoQueries : CIAdversary :=
  fun n _ => do
    let _ ← ProbOracleComp.query ((), List.replicate n false)
    ProbOracleComp.query ((), List.replicate n true)

theorem twoQueries_isQueryBounded (n : ℕ) : (twoQueries n []).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ => ProbOracleComp.IsQueryBounded.query _

/- ### The certificate -/

end CslibFrontierTests.Crypto.MACThenEncryptRandomPads

end
