/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC.Concrete
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete Resource-Transfer and Non-Vacuity Tests for Encrypt-then-MAC

Exercises the finite advantage inequalities and non-vacuity refutations for
`CslibFrontier/Crypto/Computational/Encryption/EncryptThenMAC/Concrete.lean`:

* Non-vacuous concrete counterexamples against insecure schemes (`zeroEncryptCipher` and
  `alwaysAcceptMAC`) showing failure of `Game.IndistinguishableWithin` (for IND-CPA) and
  `Game.SuccWithin` (for SUF-CMA and INT-CTXT) under any resource predicate admitting a `1`-query
  or `0`-query attacker.
* Explicit `q = 0` boundary check eliminating decryption-query and collision terms (the zero-query
  case is unconditional without description-size or time assumptions).
* Concrete `(n = 128, t = 1024, q = 16)` transition-only inequality
  (`etm_cca_withinTimeAndQueries_128`) and `n = 128, q = 16` PRF-reduction inequality
  (`prfEtM_cca_concrete_128`) on `prfEncryptThenMAC echoFamily`, explicitly separating instantiated
  numerical parameters from assumed adversarial premises without assuming small-error `PRFQueries`
  or transition-only computational hardness (`#5285`, `#11120`, `#11131`).
-/

namespace CslibFrontierTests.Crypto.ConcreteEncryptThenMAC

open Cslib Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Non-Vacuity Concrete Counterexamples -/

/-- Identity cipher (`encrypt _ _ msg = pure msg`, `decrypt _ _ ct = some ct`) violating IND-CPA
with a single encryption query at every parameter `n ≥ 1`. -/
private noncomputable def zeroEncryptCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  encrypt_ppt :=
    (by fun_prop : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits).isPPTOn
  decrypt_polyTime := by fun_prop
  decrypt_encrypt := fun _ _ _ _ _ _ h => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    subst h
    rfl

/-- Trivial MAC scheme (`sign _ _ = pure []`, `verify _ _ _ = true`) admitting a 0-query forgery
at every security parameter `n`. -/
private noncomputable def alwaysAcceptMAC : MACScheme where
  msgLen n := n
  msgLen_polyTime := by fun_prop
  keyGen _ := pure []
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  sign_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  verify_polyTime := by fun_prop
  verify_sign := fun _ _ _ _ _ _ _ => rfl

/-- Single-query uniform CPA distinguisher querying `(0^{n}, 1^{n})` and checking the first
ciphertext bit. -/
private noncomputable def firstBitOneCPADistinguisher : OracleDistinguisher := fun n _ =>
  (fun y => y.headD false) <$>
    (List.take n <$> ProbOracleComp.query
      ((), encProd encBits encBits (List.replicate n false, List.replicate n true)))

private theorem isQueryBounded_firstBitOneCPADistinguisher (n : ℕ) :
    (firstBitOneCPADistinguisher n []).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))

private theorem isOraclePPT_firstBitOneCPADistinguisher :
    IsOraclePPT encBool firstBitOneCPADistinguisher := by
  unfold firstBitOneCPADistinguisher
  have hreq : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        encProd encBits encBits (List.replicate p.1 false, List.replicate p.1 true))
      (encProd encUnary encBits) encBits := by polytime
  exact (IsOraclePPTOn.query_take () hreq (by fun_prop)).map (by fun_prop)

private theorem advantage_zeroEncryptCipher_eq_one (m : ℕ) :
    Game.advantage
      (ProbComp.eval (zeroEncryptCipher.cpaGame firstBitOneCPADistinguisher false (m + 1)))
      (ProbComp.eval (zeroEncryptCipher.cpaGame firstBitOneCPADistinguisher true (m + 1))) = 1 := by
  have heval (b : Bool) :
      ProbComp.eval (zeroEncryptCipher.cpaGame firstBitOneCPADistinguisher b (m + 1)) =
        PMF.pure b := by
    simp [SymmetricCipher.cpaGame, symmetricCPAGameOn, symmetricCPAReplyOn,
      zeroEncryptCipher, firstBitOneCPADistinguisher, List.replicate_succ]
    cases b <;> rfl
  rw [heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Non-vacuity witness for concrete IND-CPA (`Game.IndistinguishableWithin`):
`zeroEncryptCipher` fails against any resource schedule admitting `firstBitOneCPADistinguisher`
with `ε < 1` (instantiated at `ε := 2⁻ⁿ`). -/
theorem not_indcpaWithin_zeroEncryptCipher {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} (r : ℕ → Resource)
    (hadmit : ∀ n, Within n (r n) firstBitOneCPADistinguisher) :
    ¬ Game.IndistinguishableWithin
        (fun adv n => ProbComp.eval (zeroEncryptCipher.cpaGame adv false n))
        (fun adv n => ProbComp.eval (zeroEncryptCipher.cpaGame adv true n))
        Within (fun n _ => (2 ^ n : ℝ≥0)⁻¹) := by
  intro hcpa
  have hadv := hcpa 1 (r 1) firstBitOneCPADistinguisher (hadmit 1)
  rw [advantage_zeroEncryptCipher_eq_one 0] at hadv
  exact absurd hadv (by norm_num)

/-- Query-bounded (`Game.WithinQueries`) and asymptotic IND-CPA refutations for `zeroEncryptCipher`
via `firstBitOneCPADistinguisher` (`q = 1`, `IsOraclePPT`). -/
theorem not_indcpaQueries_and_not_indcpa_zeroEncryptCipher :
    ¬ Game.IndistinguishableWithin
        (fun adv n => ProbComp.eval (zeroEncryptCipher.cpaGame adv false n))
        (fun adv n => ProbComp.eval (zeroEncryptCipher.cpaGame adv true n))
        Game.WithinQueries (fun n _ => (2 ^ n : ℝ≥0)⁻¹) ∧
    ¬ zeroEncryptCipher.INDCPA := by
  refine ⟨not_indcpaWithin_zeroEncryptCipher (fun _ => 1)
      (fun n => isQueryBounded_firstBitOneCPADistinguisher n), fun hcpa => ?_⟩
  have hneg := hcpa firstBitOneCPADistinguisher isOraclePPT_firstBitOneCPADistinguisher
  refine not_negligible_const (c := 1) one_ne_zero
    (negligible_of_le (hneg.shift_left 1) fun m => ?_)
  rw [Nat.add_comm, advantage_zeroEncryptCipher_eq_one m]

/-- Zero-query forger emitting `(0^n, [])` against `alwaysAcceptMAC`. -/
private def trivialForger : Forger := fun n _ => pure (List.replicate n false, [])

private theorem isQueryBounded_trivialForger (n : ℕ) :
    (trivialForger n []).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ _

/-- Zero-query CI forger emitting `encProd encBits encBits (0^n, [])`. -/
private def trivialEtMForer : CIAdversary :=
  fun n _ => pure (encProd encBits encBits (List.replicate n false, []))

private theorem zeroEncryptCipher_ciphertextLength (n : ℕ) :
    zeroEncryptCipher.CiphertextLength n n := fun _ _ msg hmsg ct hct => by
  dsimp only [zeroEncryptCipher] at hct
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  exact hmsg

/-- Non-vacuity witness for concrete SUF-CMA and INT-CTXT (`Game.SuccWithin`): both
`alwaysAcceptMAC` and `encryptThenMAC zeroEncryptCipher alwaysAcceptMAC _` fail with a `0`-query
forger whenever the resource predicate admits them with `ε < 1` (instantiated at `2⁻ⁿ`). -/
theorem not_sufcma_and_not_intctxt_alwaysAccept {ResMAC ResCI : Type*}
    {WithinMAC : ℕ → ResMAC → Forger → Prop}
    {WithinCI : ℕ → ResCI → CIAdversary → Prop}
    (rM : ℕ → ResMAC) (rC : ℕ → ResCI)
    (hadmM : ∀ n, WithinMAC n (rM n) trivialForger)
    (hadmC : ∀ n, WithinCI n (rC n) trivialEtMForer) :
    ¬ Game.SuccWithin (fun adv n => ProbComp.eval (alwaysAcceptMAC.sufCmaGame adv n))
        WithinMAC (fun n _ => (2 ^ n : ℝ≥0)⁻¹) ∧
    ¬ Game.SuccWithin
        (fun adv n => ProbComp.eval
          ((encryptThenMAC zeroEncryptCipher alwaysAcceptMAC
            zeroEncryptCipher_ciphertextLength).ciGame adv n))
        WithinCI (fun n _ => (2 ^ n : ℝ≥0)⁻¹) := by
  refine ⟨fun hm => ?_, fun hc => ?_⟩
  · have hs := hm 1 (rM 1) trivialForger (hadmM 1)
    have h1 : ProbComp.eval (alwaysAcceptMAC.sufCmaGame trivialForger 1) = PMF.pure true := by
      simp [MACScheme.sufCmaGame, alwaysAcceptMAC, trivialForger]
    dsimp only at hs
    rw [h1] at hs
    exact absurd hs (by norm_num [Game.succProbability])
  · have hs := hc 1 (rC 1) trivialEtMForer (hadmC 1)
    have h1 : ProbComp.eval ((encryptThenMAC zeroEncryptCipher alwaysAcceptMAC
        zeroEncryptCipher_ciphertextLength).ciGame trivialEtMForer 1) = PMF.pure true := by
      simp [SymmetricCipher.ciGame, encryptThenMAC, zeroEncryptCipher, alwaysAcceptMAC,
        trivialEtMForer]
    dsimp only at hs
    rw [h1] at hs
    exact absurd hs (by norm_num [Game.succProbability])

/-- Concrete 0-query SUF-CMA refutation for `alwaysAcceptMAC` under `Game.WithinQueries`. -/
theorem not_sufcmaQueries_alwaysAcceptMAC :
    ¬ Game.SuccWithin (fun adv n => ProbComp.eval (alwaysAcceptMAC.sufCmaGame adv n))
        Game.WithinQueries (fun n _ => (2 ^ n : ℝ≥0)⁻¹) :=
  (not_sufcma_and_not_intctxt_alwaysAccept (WithinCI := Game.WithinQueries)
    (fun _ => 0) (fun _ => 0) (fun n => isQueryBounded_trivialForger n)
    (fun _ => OracleComp.IsCostBounded.pure _ _)).1

/-! ### Section 2: Concrete Boundary & `n = 128` Numerical Bounds -/

/-- Zero decryption-query boundary (`q = 0`) eliminates the `4 * q * ...` SUF-CMA term in
`advantage_ccaGame_encryptThenMAC_le`. -/
theorem etm_cca_zero_queries (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (ctBound tagBound : ℕ → ℕ)
    (adv : CCAAdversary) (n : ℕ)
    (hctBound : (encryptThenMAC E M hctLen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hq0 : (adv n []).IsQueryBounded 0) :
    Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n)) ≤
      Game.advantage
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            false n))
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            true n)) := by
  simpa using advantage_ccaGame_encryptThenMAC_le E M hctLen ctBound tagBound adv n 0
    hctBound htagBound hq0

/-- Concrete `(n = 128, t = 1024, q = 16)` transition-only instantiation of
`advantage_ccaGame_encryptThenMAC_le_of_withinTimeAndQueries` (without assuming small-error
transition-only CPA/MAC security for computational schemes, `#5285`). Instantiated premises are
`n = 128`, `t = 1024`, `q = 16`, and the `4 * 16` SUF-CMA factor; assumed premises are `E`, `M`,
`hctLen`, `ctBound`/`tagBound`, and `hwithin` on `adv`. -/
theorem etm_cca_withinTimeAndQueries_128 (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (ctBound tagBound : ℕ → ℕ)
    (adv : CCAAdversary)
    (hctBound : (encryptThenMAC E M hctLen).CiphertextLengthLE 128 (ctBound 128))
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen 128)).support, ∀ c, c.length = M.msgLen 128 →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound 128)
    (hwithin : Game.WithinTimeAndQueries encBool 128 (1024, 16) adv) :
    (adv 128 []).QueriesSatisfy (fun request => request.2.length ≤ 1024) ∧
    Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false 128))
      (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true 128)) ≤
      Game.advantage
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            false 128))
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            true 128)) +
      (64 : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (M.sufCmaGame
              (etmToMACForger E M tagBound
                (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => 16) adv)) 128)) := by
  have h := advantage_ccaGame_encryptThenMAC_le_of_withinTimeAndQueries E M hctLen ctBound
    tagBound adv 128 1024 16 hctBound htagBound hwithin
  rw [show ((16 : ℕ) : ℝ≥0) = 16 by norm_num,
    show (4 * (16 : ℝ≥0) : ℝ≥0) = 64 by norm_num] at h
  exact h

private def echoFamily (_ x : List Bool) : List Bool := x

private theorem echoFamily_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => echoFamily p.1 p.2)
      (encProd encBits encBits) encBits := by
  dsimp [echoFamily]
  polytime

private theorem echoFamily_length (key query : List Bool) (h : query.length = key.length) :
    (echoFamily key query).length = key.length :=
  h

private theorem echoPrfMAC_tagBound (n : ℕ) :
    let mac := (prfMAC echoFamily echoFamily_polyTime).reindex (fun m => 2 * m) (by fun_prop)
    ∀ km ∈ (ProbComp.eval (mac.keyGen n)).support, ∀ c, c.length = 2 * n →
      ∀ tag ∈ (ProbComp.eval (mac.sign km c)).support, tag.length ≤ 2 * n := by
  intro mac km hkm c hc tag htag'
  change km ∈ (ProbComp.eval (BitString.sampleList (2 * n))).support at hkm
  rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hkm
  change tag ∈ (ProbComp.eval (pure (prfOracle echoFamily km.length km c))).support at htag'
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag'
  subst htag'
  simp [prfOracle, echoFamily, hc, hkm]

private theorem echoPrfEtM_ctBound (n : ℕ) :
    (prfEncryptThenMAC echoFamily echoFamily_polyTime echoFamily_length).CiphertextLengthLE
      n (2 * (2 * n + 1) + 2 * n) := by
  let mac := (prfMAC echoFamily echoFamily_polyTime).reindex (fun m => 2 * m) (by fun_prop)
  intro k hk msg hmsg ct hct'
  change k ∈ (ProbComp.eval (do
    let ke ← (prfCipher echoFamily echoFamily_polyTime echoFamily_length).keyGen n
    let km ← mac.keyGen n
    pure (encProd encBits encBits (ke, km)))).support at hk
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hk
  rcases hk with ⟨ke, hke, hk'⟩
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hk'
  rcases hk' with ⟨km, hkm, rfl_k⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at rfl_k
  subst rfl_k
  simp only [prfEncryptThenMAC, encryptThenMAC, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff,
    undelimit_encProd_encBits, dropDelimited_encProd_encBits] at hct'
  rcases hct' with ⟨c, hc, tag, htag', rfl⟩
  have hcLen : c.length = 2 * n :=
    prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length
      n ke hke msg hmsg c hc
  have htagLen : tag.length ≤ 2 * n := echoPrfMAC_tagBound n km hkm c hcLen tag htag'
  rw [length_encProd, encBits_apply, encBits_apply, hcLen]
  dsimp only
  omega

/-- Unconditional concrete `n = 128, q = 16` inequality for `prfEncryptThenMAC echoFamily`
instantiated with exact `tagBound n = 2 * n` and `ctBound n = 2 * (2 * n + 1) + 2 * n`.
Instantiated premises are the concrete construction (`echoFamily`), length certificates (`rfl`/exact
bounds), and `n = 128, q = 16`; assumed premises are the arbitrary `16`-query adversary `adv` and
`hq` (with no refutable small-error `PRFQueries` premise). -/
theorem prfEtM_cca_concrete_128 (adv : CCAAdversary)
    (hq : (adv 128 []).IsQueryBounded 16) :
    let etm := prfEncryptThenMAC echoFamily echoFamily_polyTime echoFamily_length
    let mac := (prfMAC echoFamily echoFamily_polyTime).reindex (fun m => 2 * m) (by fun_prop)
    let ctBound : ℕ → ℕ := fun m => 2 * (2 * m + 1) + 2 * m
    let tagBound : ℕ → ℕ := fun m => 2 * m
    let cpaRed := etmToCPAAdversary mac (SymmetricCipher.ccaToCPAAdversary ctBound adv)
    let ciRed := SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => 16) adv
    let forger := MACScheme.reindexForger (fun m => 2 * m)
      (etmToMACForger (prfCipher echoFamily echoFamily_polyTime echoFamily_length)
        mac tagBound ciRed)
    Game.advantage (ProbComp.eval (etm.ccaGame adv false 128))
      (ProbComp.eval (etm.ccaGame adv true 128)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id echoFamily (cpaToPrfDistinguisher cpaRed false) 128))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher cpaRed false) 128)) +
      Game.advantage
        (ProbComp.eval (prfRealGame id echoFamily (cpaToPrfDistinguisher cpaRed true) 128))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher cpaRed true) 128)) +
      2 * (16 : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ 128 +
      (64 : ℝ≥0) *
        (Game.advantage
          (ProbComp.eval (prfRealGame id echoFamily (macToPrfDistinguisher forger) 256))
          (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher forger) 256)) +
          1 / (2 : ℝ≥0) ^ 256) := by
  dsimp only
  let ctBound : ℕ → ℕ := fun m => 2 * (2 * m + 1) + 2 * m
  let tagBound : ℕ → ℕ := fun m => 2 * m
  have hbound := advantage_ccaGame_prfEncryptThenMAC_le echoFamily_polyTime echoFamily_length
    ctBound tagBound adv 128 16 (echoPrfEtM_ctBound 128) (echoPrfMAC_tagBound 128) hq
  dsimp only at hbound
  rw [show ((16 : ℕ) : ℝ≥0) = 16 by norm_num,
    show (4 * (16 : ℝ≥0) : ℝ≥0) = 64 by norm_num,
    show (2 * 128 : ℕ) = 256 by rfl] at hbound
  convert hbound

end CslibFrontierTests.Crypto.ConcreteEncryptThenMAC
