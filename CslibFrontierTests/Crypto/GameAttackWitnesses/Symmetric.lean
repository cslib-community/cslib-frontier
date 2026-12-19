/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete negative attack witnesses: IND-CPA, INT-CTXT, MRAE, and CMT-4

Concrete, non-vacuous negative attack witnesses certifying that the canonical symmetric encryption
and nonce-based AEAD games catch real breaks with explicit strict-PPT adversaries and exact
non-negligible advantages:

1. **IND-CPA (key-leaking nonce cipher & deterministic symmetric cipher):**
   - `keyLeakNonceCipher` is `Correct` and `Tidy` and masks messages via `xorPad k m`, yet prefixes
     `delimit k` to the ciphertext; `keyLeakCPADistinguisher` (`IsOraclePPT encBool`) recovers `k`,
     decrypts, and achieves exact advantage `1` at every `n`, proving `¬ NonceCipher.INDCPA`.
   - `detXorCipher : SymmetricCipher` encrypts `n`-bit messages deterministically via `xorPad k m`;
     `SymmetricCipher.detCPAAdversary id` (`IsOraclePPT encBool`) achieves exact advantage `1` at
     every `n ≥ 1`, proving `¬ detXorCipher.INDCPA`.
2. **INT-CTXT (trivial-tag cipher):**
   - `trivialTagCipher` is `Correct` and `Tidy` and rejects ciphertexts missing a leading `true`
     tag bit, yet verifies no key-dependent MAC; `trivialTagIntCtxtForger` (`IsOraclePPT encBool`)
     submits one direct verification query on the `INT-CTXT` verification channel and achieves exact
     forgery probability `1` at every `n`, proving `¬ NonceCipher.INTCTXT`.
3. **MRAE (nonce-reuse-breaking pad cipher):**
   - `noncePadCipher` is `Correct` and `Tidy` and XORs plaintexts with a `(k, nonce)`-derived pad
     (hiding any single 1-bit message uniformly at `n ≥ 1`), yet breaks under nonce reuse;
     `nonceReuseMRAEDistinguisher` (`IsOraclePPT encBool`) queries two distinct messages on the same
     nonce and achieves exact advantage `1 / 2` at every `n`, proving `¬ NonceCipher.MRAE` (while
     scoring `0` in nonce-respecting `aeRealGame`).
4. **CMT-4 (non-committing cipher with `ad`/`nonce` binding):**
   - `adNonceCommitOnlyCipher` is `Correct` and `Tidy` and checks both `ad` and `nonce` on
     decryption, yet permits key/message encryption collisions `E(0^n, 0^n, [], []) =
     E(1^n, 1^n, [], [])`; `adNonceCommitOnlyCMT4Adversary` (`IsPPT encCMTCollision`) achieves exact
     collision probability `1` at every `n ≥ 1`, proving `¬ NonceCipher.CMT4`.
-/

public section

namespace CslibFrontierTests.Crypto.GameAttackWitnesses

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared length-preserving padded XOR helper -/

/-- Length-preserving bitwise XOR of `msg` with `pad` (right-padded with `false` bits so the output
always has length `msg.length`). -/
@[expose] def xorPad (pad msg : List Bool) : List Bool :=
  msg.zipWith Bool.xor (pad ++ List.replicate msg.length false)

/-- `xorPad pad msg` always has the same length as `msg`. -/
@[simp] theorem length_xorPad (pad msg : List Bool) : (xorPad pad msg).length = msg.length := by
  simp [xorPad]

/-- `xorPad pad` is an involution on arbitrary bit strings. -/
@[simp] theorem xorPad_xorPad (pad msg : List Bool) : xorPad pad (xorPad pad msg) = msg := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [xorPad, List.getElem_zipWith, List.length_zipWith, List.length_append,
    List.length_replicate, Nat.min_eq_left (Nat.le_add_left _ _)]
  by_cases hp : i < pad.length
  · simp [List.getElem_append_left hp]
  · simp [List.getElem_append_right (Nat.le_of_not_lt hp)]

/-- On a 1-bit message `[b]`, `xorPad pad [b]` XORs `b` with `pad.headD false`. -/
@[local simp] private theorem xorPad_singleton (pad : List Bool) (b : Bool) :
    xorPad pad [b] = [xor b (pad.headD false)] := by
  cases pad <;> rfl

/-- `xorPad` is computable in plain polynomial time on `(pad, msg)`. -/
@[fun_prop] theorem computableInPolyTime_xorPad :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorPad p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold xorPad
  fun_prop

/-! ### 1a. `IND-CPA` (`NonceCipher.INDCPA`): key-leaking nonce cipher -/

/-- A `Correct` and `Tidy` nonce-based cipher that masks messages with `xorPad k m` while leaking
the key `k` as a framed prefix `delimit k`. -/
@[expose] def keyLeakNonceCipher :
    NonceCipher (List Bool) (List Bool) Unit (List Bool) (List Bool) where
  encrypt k m _ _ := delimit k ++ xorPad k m
  decrypt k c _ _ :=
    match decodeFramed c with
    | some (k', body) => if k' == k then some (xorPad k body) else none
    | none => none

/-- `keyLeakNonceCipher` is decryption-correct. -/
theorem correct_keyLeakNonceCipher : keyLeakNonceCipher.Correct := by
  intro k m d nonce
  simp [keyLeakNonceCipher]

/-- `keyLeakNonceCipher` is tidy. -/
theorem tidy_keyLeakNonceCipher : keyLeakNonceCipher.Tidy := by
  intro k c d nonce m hdec
  simp only [keyLeakNonceCipher] at hdec ⊢
  cases hfr : decodeFramed c with
  | none => simp [hfr] at hdec
  | some p =>
    rcases p with ⟨k', body⟩
    simp only [hfr, Option.ite_none_right_eq_some, beq_iff_eq, Option.some.injEq] at hdec
    rcases hdec with ⟨rfl, rfl⟩
    rw [xorPad_xorPad]
    exact (decodeFramed_eq_some_iff c k' body).mp hfr

/-- Uniform 1-query oracle-PPT CPA distinguisher against `keyLeakNonceCipher`: queries
`(⟨[false], [true]⟩, (), [])`, extracts the leaked key `undelimit ct`, decrypts `dropDelimited ct`
with `xorPad`, and outputs `true` iff the recovered plaintext is `[true]`. -/
@[expose] noncomputable def keyLeakCPADistinguisher :
    ℕ → List Bool → FunctionOracleComp Unit Bool :=
  fun n _ => do
    let reply ← List.take (2 * n + 3) <$> ProbOracleComp.query
      (unitCPACodec.encodeQuery (⟨[false], [true]⟩, (), []))
    let ct := reply.tail
    let k := undelimit ct
    let body := dropDelimited ct
    return xorPad k body == [true]

/-- `keyLeakCPADistinguisher` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_keyLeakCPADistinguisher : IsOraclePPT encBool keyLeakCPADistinguisher := by
  realize_ppt [keyLeakCPADistinguisher, unitCPACodec]

/-- `keyLeakCPADistinguisher` achieves exact CPA distinguishing advantage `1` against
`keyLeakNonceCipher` at every security parameter `n`. -/
theorem advantage_cpaExperiment_keyLeakNonceCipher (n : ℕ) :
    Game.advantage
      (ProbComp.eval (keyLeakNonceCipher.cpaExperiment (BitString.sampleList n)
        (fun m₀ m₁ => m₀.length == m₁.length) (fun _ => true)
        (unitCPACodec.adapt (keyLeakCPADistinguisher n [])) false))
      (ProbComp.eval (keyLeakNonceCipher.cpaExperiment (BitString.sampleList n)
        (fun m₀ m₁ => m₀.length == m₁.length) (fun _ => true)
        (unitCPACodec.adapt (keyLeakCPADistinguisher n [])) true)) = 1 := by
  have hq : unitCPACodec.decodeQuery
      (unitCPACodec.encodeQuery (⟨[false], [true]⟩, (), [])) =
      some (⟨[false], [true]⟩, (), []) :=
    (unitCPACodec.decodeQuery_eq_some_iff _ _).mpr rfl
  have heval (b : Bool) :
      ProbComp.eval (keyLeakNonceCipher.cpaExperiment (BitString.sampleList n)
        (fun m₀ m₁ => m₀.length == m₁.length) (fun _ => true)
        (unitCPACodec.adapt (keyLeakCPADistinguisher n [])) b) = PMF.pure b := by
    simp only [eval_cpaExperiment, unitCPACodec.runWith_adapt, keyLeakCPADistinguisher,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure]
    simp_rw [functionOracle_stateT_of_some _ _ hq]
    simp only [cpaOracle, unitCPACodec, keyLeakNonceCipher, BitString.eval_sampleList,
      MessagePair.select, List.length_singleton, beq_self_eq_true, Bool.true_and,
      List.not_mem_nil, not_false_eq_true, decide_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq]
    refine (PMF.bind_congr_on_support _ _ _ fun k hk => ?_).trans (PMF.bind_const _ _)
    have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
    cases b
    · have htake : List.take (2 * n + 3)
          (encOption encBits (some (delimit k ++ xorPad k [false]))) =
          true :: (delimit k ++ xorPad k [false]) := by
        have hlen : (encOption encBits
            (some (delimit k ++ xorPad k [false]))).length ≤ 2 * n + 3 := by
          simp [encOption_some, hkLen]
        rw [List.take_of_length_le hlen, encOption_some]
        rfl
      simp only [Bool.cond_false, htake, List.tail_cons, undelimit_delimit_append,
        dropDelimited_delimit_append, xorPad_xorPad]
      rfl
    · have htake : List.take (2 * n + 3)
          (encOption encBits (some (delimit k ++ xorPad k [true]))) =
          true :: (delimit k ++ xorPad k [true]) := by
        have hlen : (encOption encBits
            (some (delimit k ++ xorPad k [true]))).length ≤ 2 * n + 3 := by
          simp [encOption_some, hkLen]
        rw [List.take_of_length_le hlen, encOption_some]
        rfl
      simp only [Bool.cond_true, htake, List.tail_cons, undelimit_delimit_append,
        dropDelimited_delimit_append, xorPad_xorPad, beq_self_eq_true]
  rw [heval false, heval true, Game.advantage]
  simp [Game.succProbability]

/-- Witness 1a: `keyLeakNonceCipher` fails canonical `NonceCipher.INDCPA` (exact advantage `1`). -/
theorem not_indcpa_keyLeakNonceCipher :
    ¬ NonceCipher.INDCPA (fun _ => keyLeakNonceCipher) (fun n => BitString.sampleList n)
        (fun _ m₀ m₁ => m₀.length == m₁.length) (fun _ _ => true) := by
  intro h
  have hneg := h keyLeakCPADistinguisher isOraclePPT_keyLeakCPADistinguisher
  exact not_negligible_const one_ne_zero
    (hneg.congr advantage_cpaExperiment_keyLeakNonceCipher)

/-! ### 1b. `IND-CPA` (`SymmetricCipher.INDCPA`): deterministic XOR symmetric cipher -/

/-- A deterministic one-time-pad `SymmetricCipher` on `n`-bit messages (`encrypt n k m =
pure (xorPad k m)`). Although one-time indistinguishable, determinism breaks multi-query
`SymmetricCipher.INDCPA` with advantage `1`. -/
@[expose] noncomputable def detXorCipher : SymmetricCipher where
  keyGen n := BitString.sampleList n
  encrypt _ k m := pure (xorPad k m)
  decrypt _ k c := some (xorPad k c)
  keyGen_ppt := by realize_ppt
  encrypt_ppt := by realize_ppt
  decrypt_polyTime := by realize_ppt
  decrypt_encrypt := by
    intro n k _ msg _ ct hct
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp

/-- `SymmetricCipher.detCPAAdversary id` achieves exact CPA advantage `1` against `detXorCipher`
for every `n ≥ 1`. -/
theorem advantage_cpaGame_detXorCipher {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (detXorCipher.cpaGame (SymmetricCipher.detCPAAdversary id) false n))
      (ProbComp.eval (detXorCipher.cpaGame (SymmetricCipher.detCPAAdversary id) true n)) = 1 :=
  detXorCipher.advantage_cpaGame_detCPAAdversary id hn
    (fun k _ msg hmsg ct hct => by
      simp only [detXorCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      simp [hct, hmsg])
    (fun k _ => ⟨xorPad k (List.replicate n false), by simp [detXorCipher]⟩)

/-- Witness 1b: `detXorCipher` fails canonical `SymmetricCipher.INDCPA` (exact advantage `1` for
all `n ≥ 1`). -/
theorem not_indcpa_detXorCipher : ¬ detXorCipher.INDCPA := by
  intro h
  have hneg := h (SymmetricCipher.detCPAAdversary id)
    (SymmetricCipher.isOraclePPT_detCPAAdversary ComputableInPolyTime.id')
  exact not_negligible_of_eventually_eq_one
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn => advantage_cpaGame_detXorCipher hn⟩) hneg

/-! ### 2. `INT-CTXT` (`NonceCipher.INTCTXT`): trivial-tag cipher -/

/-- A `Correct` and `Tidy` nonce-based cipher that encrypts with a `(k, nonce)`-derived XOR pad and
prepends a constant unkeyed tag bit `true`, rejecting ciphertexts without leading `true` yet
providing zero authenticity. -/
@[expose] def trivialTagCipher :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m _ nonce := true :: xorPad (k ++ nonce) m
  decrypt k c _ nonce :=
    match c with
    | true :: body => some (xorPad (k ++ nonce) body)
    | _ => none

/-- `trivialTagCipher` is decryption-correct. -/
theorem correct_trivialTagCipher : trivialTagCipher.Correct := by
  intro k m d nonce
  simp [trivialTagCipher]

/-- `trivialTagCipher` is tidy. -/
theorem tidy_trivialTagCipher : trivialTagCipher.Tidy := by
  intro k c d nonce m hdec
  cases c with
  | nil => simp [trivialTagCipher] at hdec
  | cons b body =>
    cases b with
    | false => simp [trivialTagCipher] at hdec
    | true =>
      simp only [trivialTagCipher, Option.some.injEq] at hdec
      subst hdec
      simp [trivialTagCipher]

/-- Uniform 1-query two-channel oracle-PPT forger attacking `NonceCipher.intCtxtGame` directly via
the verification channel (`true`) with the unqueried valid-tag triple `⟨[true], [], []⟩`. -/
@[expose] noncomputable def trivialTagIntCtxtForger :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun _ _ => do
    let reply ← List.take 1 <$> ProbOracleComp.query
      (intCtxtTwoChannelCodec.encodeQuery (Sum.inr ⟨[true], [], []⟩))
    return reply == [true]

/-- `trivialTagIntCtxtForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_trivialTagIntCtxtForger : IsOraclePPT encBool trivialTagIntCtxtForger := by
  realize_ppt [trivialTagIntCtxtForger, intCtxtTwoChannelCodec]

/-- `trivialTagIntCtxtForger` achieves exact forgery probability `1` directly in `intCtxtGame`
against `trivialTagCipher` at every `n`. -/
theorem succProbability_intCtxtGame_trivialTagCipher (n : ℕ) :
    Game.succProbability (ProbComp.eval (trivialTagCipher.intCtxtGame (BitString.sampleList n)
      (fun _ => true) (fun _ => true) (trivialTagIntCtxtForger n []))) = 1 := by
  have hq : intCtxtTwoChannelCodec.decodeQuery
      (intCtxtTwoChannelCodec.encodeQuery (Sum.inr ⟨[true], [], []⟩)) =
      some (Sum.inr ⟨[true], [], []⟩) :=
    (intCtxtTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  simp only [intCtxtGame, eval_intCtxtExperiment, intCtxtTwoChannelCodec.runWith_adapt,
    trivialTagIntCtxtForger, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  simp_rw [functionOracle_stateT_of_some _ _ hq]
  simp [intCtxtOracle, trivialTagCipher, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    PMF.bind_const, Game.succProbability]

/-- Witness 2: `trivialTagCipher` fails canonical `NonceCipher.INTCTXT` (exact forgery probability
`1`). -/
theorem not_intCtxt_trivialTagCipher :
    ¬ NonceCipher.INTCTXT (fun _ => trivialTagCipher) (fun n => BitString.sampleList n)
        (fun _ _ => true) (fun _ _ => true) := by
  intro h
  have hneg := h.negligible trivialTagIntCtxtForger isOraclePPT_trivialTagIntCtxtForger
  exact not_negligible_const one_ne_zero
    (hneg.congr succProbability_intCtxtGame_trivialTagCipher)

/-! ### 3. `MRAE` (`NonceCipher.MRAE`): nonce-reuse-breaking pad cipher -/

/-- A `Correct` and `Tidy` nonce-based cipher encrypting with a `(k, nonce)`-derived XOR pad. On a
single fresh-nonce 1-bit query at `n ≥ 1`, the ciphertext is uniformly random (`uniformList 1`),
yet repeating the same nonce across two distinct messages deterministically leaks their XOR. -/
@[expose] def noncePadCipher :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m _ nonce := xorPad (k ++ nonce) m
  decrypt k c _ nonce := some (xorPad (k ++ nonce) c)

/-- `noncePadCipher` is decryption-correct. -/
theorem correct_noncePadCipher : noncePadCipher.Correct := by
  intro k m d nonce
  simp [noncePadCipher]

/-- `noncePadCipher` is tidy. -/
theorem tidy_noncePadCipher : noncePadCipher.Tidy := by
  intro k c d nonce m hdec
  simp only [noncePadCipher, Option.some.injEq] at hdec
  subst hdec
  simp [noncePadCipher]

/-- Single-query fresh-nonce hiding sanity check: for any `n ≥ 1`, encrypting any 1-bit message
`[b]` under a uniform `n`-bit key yields the exact uniform 1-bit distribution `uniformList 1`. -/
theorem eval_single_encrypt_noncePadCipher {n : ℕ} (hn : 1 ≤ n) (b : Bool) (d nonce : List Bool) :
    (BitString.uniformList n).map (fun k => noncePadCipher.encrypt k [b] d nonce) =
      BitString.uniformList 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [BitString.uniformList_succ m, BitString.uniformList_succ 0, BitString.uniformList_zero]
  simp only [noncePadCipher, PMF.map_bind, PMF.map_comp, Function.comp_def, List.cons_append,
    xorPad_singleton, List.headD_cons, PMF.pure_map]
  simp only [PMF.map, Function.comp_def, PMF.bind_const]
  have hbij : (PMF.uniformOfFintype Bool).map (fun bit : Bool => xor b bit) =
      PMF.uniformOfFintype Bool :=
    PMF.uniformOfFintype_map_equiv (Equiv.ofBijective (fun bit : Bool => xor b bit)
      ⟨fun x y h => by cases b <;> cases x <;> cases y <;> simp_all,
       fun y => ⟨xor b y, by cases b <;> cases y <;> rfl⟩⟩)
  calc
    (PMF.uniformOfFintype Bool).bind (fun bit => PMF.pure [xor b bit])
        = ((PMF.uniformOfFintype Bool).map (fun bit => xor b bit)).map (fun bit => [bit]) := by
          simp [PMF.map, Function.comp_def]
    _ = (PMF.uniformOfFintype Bool).bind (fun bit => PMF.pure [bit]) := by
          rw [hbij]; rfl

/-- Uniform two-query repeated-nonce oracle-PPT distinguisher against `MRAE`: encrypts distinct
messages `[false]` and `[true]` under the SAME nonce `[]` and checks that both replies are valid
1-bit ciphertexts (`length == 2`) and distinct (`r₁ != r₂`). -/
@[expose] noncomputable def nonceReuseMRAEDistinguisher :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun _ _ => do
    let r₁ ← List.take 2 <$> ProbOracleComp.query
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[false], [], []⟩))
    let r₂ ← List.take 2 <$> ProbOracleComp.query
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[true], [], []⟩))
    return (r₁.length == 2) && (r₂.length == 2) && (r₁ != r₂)

/-- `nonceReuseMRAEDistinguisher` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_nonceReuseMRAEDistinguisher :
    IsOraclePPT encBool nonceReuseMRAEDistinguisher := by
  realize_ppt [nonceReuseMRAEDistinguisher, aeadTwoChannelCodec]

/-- Boundary check: under nonce-respecting `aeRealGame`, `nonceReuseMRAEDistinguisher` triggers
`ok := false` on its second query and outputs `false` with probability `1`. -/
theorem eval_aeRealGame_nonceReuseMRAEDistinguisher (n : ℕ) :
    ProbComp.eval (noncePadCipher.aeRealGame (BitString.sampleList n)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n [])) = PMF.pure false := by
  have hq₁ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[false], [], []⟩)) =
      some (Sum.inl ⟨[false], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  have hq₂ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[true], [], []⟩)) =
      some (Sum.inl ⟨[true], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  simp only [aeRealGame, eval_aeRealExperiment, aeadTwoChannelCodec.runWith_adapt,
    nonceReuseMRAEDistinguisher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  simp_rw [functionOracle_stateT_of_some _ _ hq₁, functionOracle_stateT_of_some _ _ hq₂]
  simp [aeRealOracle, noncePadCipher, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    PMF.bind_const]

/-- In `mraeRealGame`, `nonceReuseMRAEDistinguisher` outputs `true` with probability `1` against
`noncePadCipher` because reusing nonce `[]` on `[false]` and `[true]` yields complementary 1-bit
ciphertexts `[p]` and `[!p]`. -/
private theorem eval_mraeRealGame_noncePadCipher (n : ℕ) :
    ProbComp.eval (noncePadCipher.mraeRealGame (BitString.sampleList n)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n [])) = PMF.pure true := by
  have hq₁ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[false], [], []⟩)) =
      some (Sum.inl ⟨[false], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  have hq₂ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[true], [], []⟩)) =
      some (Sum.inl ⟨[true], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  simp only [mraeRealGame, eval_mraeRealExperiment, aeadTwoChannelCodec.runWith_adapt,
    nonceReuseMRAEDistinguisher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  simp_rw [functionOracle_stateT_of_some _ _ hq₁, functionOracle_stateT_of_some _ _ hq₂]
  simp only [mraeRealOracle, aeadTwoChannelCodec, noncePadCipher, Bool.true_and,
    List.not_mem_nil]
  refine (PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
  have hne : (EncQuery.mk [true] ([] : List Bool) ([] : List Bool)) ≠ ⟨[false], [], []⟩ := by
    intro h; cases h
  simp only [decide_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    Prod.map_apply, id_eq, List.mem_singleton, hne, not_false_eq_true, List.append_nil,
    xorPad_singleton, Bool.false_xor, Bool.true_xor, Bool.true_and]
  cases k.headD false <;> rfl

/-- In `mraeIdealGame (fun mLen => mLen)`, two independent uniform 1-bit ciphertexts differ with
exact probability `1 / 2`. -/
private theorem succProbability_mraeIdealGame_nonceReuse :
    Game.succProbability (ProbComp.eval (mraeIdealGame (fun mLen => mLen)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher 0 []))) = 1 / 2 := by
  have hq₁ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[false], [], []⟩)) =
      some (Sum.inl ⟨[false], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  have hq₂ : aeadTwoChannelCodec.decodeQuery
      (aeadTwoChannelCodec.encodeQuery (Sum.inl ⟨[true], [], []⟩)) =
      some (Sum.inl ⟨[true], [], []⟩) :=
    (aeadTwoChannelCodec.decodeQuery_eq_some_iff _ _).mpr rfl
  have hne : (EncQuery.mk [true] ([] : List Bool) ([] : List Bool)) ≠ ⟨[false], [], []⟩ := by
    intro h; cases h
  have heval : ProbComp.eval (mraeIdealGame (fun mLen => mLen)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher 0 [])) =
      (PMF.uniformOfFintype Bool).bind fun b₁ =>
        (PMF.uniformOfFintype Bool).map fun b₂ => b₁ != b₂ := by
    simp only [mraeIdealGame, eval_mraeIdealExperiment, aeadTwoChannelCodec.runWith_adapt,
      nonceReuseMRAEDistinguisher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    simp_rw [functionOracle_stateT_of_some _ _ hq₁, functionOracle_stateT_of_some _ _ hq₂]
    simp only [mraeIdealOracle, aeadTwoChannelCodec, List.length_singleton, Bool.true_and,
      List.not_mem_nil, decide_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, BitString.uniformList_succ 0, BitString.uniformList_zero,
      PMF.pure_map, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply,
      id_eq, Function.comp_def, List.mem_singleton, hne, not_false_eq_true]
    refine PMF.bind_congr_on_support _ _ _ fun b₁ _ => ?_
    simp only [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun b₂ _ => ?_
    cases b₁ <;> cases b₂ <;> rfl
  ext
  rw [Game.coe_succProbability, heval]
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool, bne_self_eq_false,
    Bool.true_bne, Bool.false_bne, Bool.true_eq_false, ↓reduceIte, zero_add, add_zero,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- `nonceReuseMRAEDistinguisher` achieves exact MRAE distinguishing advantage `1 / 2` against
`noncePadCipher` at every `n`. -/
theorem advantage_mrae_noncePadCipher (n : ℕ) :
    Game.advantage
      (ProbComp.eval (noncePadCipher.mraeRealGame (BitString.sampleList n)
        (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n [])))
      (ProbComp.eval (mraeIdealGame (fun mLen => mLen)
        (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n []))) = 1 / 2 := by
  have hideal : Game.succProbability (ProbComp.eval (mraeIdealGame (fun mLen => mLen)
      (fun _ => true) (fun _ => true) (nonceReuseMRAEDistinguisher n []))) = 1 / 2 :=
    succProbability_mraeIdealGame_nonceReuse
  rw [eval_mraeRealGame_noncePadCipher n, ← NNReal.coe_inj, Game.coe_advantage, hideal]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  norm_num

/-- Witness 3: `noncePadCipher` fails canonical `NonceCipher.MRAE` (exact advantage `1 / 2` via
nonce reuse). -/
theorem not_mrae_noncePadCipher :
    ¬ NonceCipher.MRAE (fun _ => noncePadCipher) (fun n => BitString.sampleList n)
        (fun _ _ => true) (fun _ _ => true) (fun _ mLen => mLen) := by
  intro h
  have hneg := h nonceReuseMRAEDistinguisher isOraclePPT_nonceReuseMRAEDistinguisher
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (hneg.congr advantage_mrae_noncePadCipher)

/-! ### 4. `CMT-4` (`NonceCipher.CMT4`): `ad`/`nonce`-binding cipher with key/message collisions -/

/-- A `Correct` and `Tidy` nonce-based cipher that explicitly frames and verifies both associated
data `d` and `nonce` (`delimit d ++ delimit nonce ++ xorPad k m`), yet fails `CMT-4` because
changing `(k, m)` together (`(0^n, 0^n)` vs `(1^n, 1^n)`) produces an identical ciphertext. -/
@[expose] def adNonceCommitOnlyCipher :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m d nonce := delimit d ++ delimit nonce ++ xorPad k m
  decrypt k c d nonce :=
    match decodeFramedTriple c with
    | some (d', nonce', body) =>
      if d' == d && nonce' == nonce then some (xorPad k body) else none
    | none => none

/-- `adNonceCommitOnlyCipher` is decryption-correct. -/
theorem correct_adNonceCommitOnlyCipher : adNonceCommitOnlyCipher.Correct := by
  intro k m d nonce
  have htr : decodeFramedTriple (delimit d ++ delimit nonce ++ xorPad k m) =
      some (d, nonce, xorPad k m) := by
    simp [decodeFramedTriple, List.append_assoc]
  simp only [adNonceCommitOnlyCipher, htr, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    xorPad_xorPad]

/-- `adNonceCommitOnlyCipher` is tidy. -/
theorem tidy_adNonceCommitOnlyCipher : adNonceCommitOnlyCipher.Tidy := by
  intro k c d nonce m hdec
  simp only [adNonceCommitOnlyCipher] at hdec ⊢
  cases htr : decodeFramedTriple c with
  | none => simp [htr] at hdec
  | some p =>
    rcases p with ⟨d', nonce', body⟩
    simp only [htr, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq] at hdec
    rcases hdec with ⟨⟨rfl, rfl⟩, rfl⟩
    rw [xorPad_xorPad]
    unfold decodeFramedTriple at htr
    cases h₁ : decodeFramed c with
    | none => simp [h₁] at htr
    | some q₁ =>
      rcases q₁ with ⟨a, rest⟩
      cases h₂ : decodeFramed rest with
      | none => simp [h₁, h₂] at htr
      | some q₂ =>
        rcases q₂ with ⟨b, rem⟩
        simp only [h₁, h₂, Option.some.injEq, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl, rfl⟩
        rw [decodeFramed_eq_some_iff] at h₁ h₂
        simp [← h₁, ← h₂, List.append_assoc]

/-- Concrete encryption collision on `adNonceCommitOnlyCipher`: `(0^n, 0^n)` and `(1^n, 1^n)`
encrypt to the exact same ciphertext `delimit [] ++ delimit [] ++ 0^n`. -/
private theorem encrypt_collision_adNonceCommitOnlyCipher (n : ℕ) :
    adNonceCommitOnlyCipher.encrypt (List.replicate n false) (List.replicate n false) [] [] =
      adNonceCommitOnlyCipher.encrypt (List.replicate n true) (List.replicate n true) [] [] := by
  simp only [adNonceCommitOnlyCipher, xorPad]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_zipWith, List.length_replicate, List.length_append,
    Nat.min_eq_left (Nat.le_add_left _ _)] at hi
  simp only [List.getElem_zipWith, List.getElem_replicate]
  rw [List.getElem_append_left (by simp [hi]), List.getElem_append_left (by simp [hi])]
  simp

/-- Uniform strict-PPT `CMT-4` adversary outputting the collision ciphertext
`delimit [] ++ delimit [] ++ 0^n` with distinct `n`-bit keys `0^n` and `1^n`. -/
@[expose] def adNonceCommitOnlyCMT4Adversary : CMTAdversary :=
  fun n _ =>
    pure ⟨delimit [] ++ delimit [] ++ List.replicate n false,
      ⟨List.replicate n false, [], []⟩,
      ⟨List.replicate n true, [], []⟩⟩

/-- `adNonceCommitOnlyCMT4Adversary` is uniformly strict PPT. -/
theorem isPPT_adNonceCommitOnlyCMT4Adversary :
    IsPPT encCMTCollision adNonceCommitOnlyCMT4Adversary := by
  realize_ppt [adNonceCommitOnlyCMT4Adversary]

/-- `adNonceCommitOnlyCMT4Adversary` achieves exact `CMT-4` collision probability `1` for every
`n ≥ 1`. -/
theorem succProbability_cmt4Experiment_adNonceCommitOnlyCipher {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability (ProbComp.eval (adNonceCommitOnlyCipher.cmt4Experiment
      (fun k => k.length == n) (fun _ => true) (adNonceCommitOnlyCMT4Adversary n []))) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcol : adNonceCommitOnlyCipher.IsCMT4Collision
      (fun k => k.length == m + 1) (fun _ => true)
      ⟨adNonceCommitOnlyCipher.encrypt (List.replicate (m + 1) false)
          (List.replicate (m + 1) false) [] [],
        ⟨List.replicate (m + 1) false, [], []⟩,
        ⟨List.replicate (m + 1) true, [], []⟩⟩ :=
    IsCMT4Collision.of_encrypt_eq correct_adNonceCommitOnlyCipher
      (by simp) (by simp) rfl rfl
      (by intro h; simp [List.replicate_succ] at h)
      (encrypt_collision_adNonceCommitOnlyCipher (m + 1))
  have hct : adNonceCommitOnlyCipher.encrypt (List.replicate (m + 1) false)
      (List.replicate (m + 1) false) [] [] =
      delimit [] ++ delimit [] ++ List.replicate (m + 1) false := by
    simp only [adNonceCommitOnlyCipher, xorPad]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_zipWith, List.length_replicate, List.length_append,
      Nat.min_eq_left (Nat.le_add_left _ _)] at hi
    simp only [List.getElem_zipWith, List.getElem_replicate]
    rw [List.getElem_append_left (by simp [hi])]
    simp
  rw [hct] at hcol
  have hbool := (isCMT4CollisionBool_eq_true_iff _ _ _ _).mpr hcol
  simp only [cmt4Experiment, adNonceCommitOnlyCMT4Adversary, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.pure_map, hbool, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Witness 4: `adNonceCommitOnlyCipher` fails canonical `NonceCipher.CMT4` (exact collision
probability `1` for all `n ≥ 1`). -/
theorem not_cmt4_adNonceCommitOnlyCipher :
    ¬ NonceCipher.CMT4 (fun _ => adNonceCommitOnlyCipher)
        (fun n k => k.length == n) (fun _ _ => true) := by
  intro h
  have hneg := h.negligible adNonceCommitOnlyCMT4Adversary isPPT_adNonceCommitOnlyCMT4Adversary
  exact not_negligible_of_eventually_eq_one
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn =>
      succProbability_cmt4Experiment_adNonceCommitOnlyCipher hn⟩) hneg

end CslibFrontierTests.Crypto.GameAttackWitnesses
