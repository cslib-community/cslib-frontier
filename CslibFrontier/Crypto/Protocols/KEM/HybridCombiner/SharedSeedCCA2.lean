/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.INDCCA2
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.SharedSeed
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared-Seed Key-Format IND-CCA2 Transfer for Traditional-KEM Combiners

This module proves the shared-seed vs. expanded-key `WordKEM.INDCCA2` security transfer of
[ConnollyBarnesGrubbs2026], Section 5.2 and PR `#130` Section 6.4.1 (commit `f66e61012992`),
for traditional-KEM hybrid combiners (`UK`, `CK`, and `X-Wing`).

Using three uniform strict-PPT distinguishers bridging `expandedKeyDistK` to
`generateExpandedKeyPairK` (`SharedSeed.lean`), this module transfers pre- and post-challenge
IND-CCA2 security from independently generated expanded keys (`hybridWordKEM`) to compact
shared-seed keys (`sharedSeedWordKEM`, storing `dk_H = seed` and expanding on decapsulation):
1. `sharedSeedKToPRG`: reduces the PRG-output vs. uniform-seed hop to `PseudorandomGenerator`.
2. `sharedSeedKToPQDerive`: reduces PQ `DeriveKeyPair` vs. `GenerateKeyPair`.
3. `sharedSeedKToTradDerive`: reduces traditional `DeriveKeyPair` vs. `GenerateKeyPair`.
4. `not_sharedSeedWordKEM_indCCA2_constPRG`: checked negative witness refuting
   `sharedSeedWordKEM.INDCCA2` when the PRG hypothesis is dropped (constant seed expansion yields
   advantage `≥ 1 / 2`).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.splitSeedBits`: fixed-width bit-string seed
  splitter for shared-seed PRG expansion.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedWordKEM`: word-level shared-seed hybrid
  KEM storing the compact seed as decapsulation key and expanding on decapsulation.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedKToPRG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedKToPQDerive`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedKToTradDerive`: uniform strict-PPT
  distinguishers for the K-type shared-seed hybrid transfer.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPT_sharedSeedKToPRG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPT_sharedSeedKToPQDerive`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPT_sharedSeedKToTradDerive`: uniform strict-PPT
  certificates for the K-type shared-seed distinguishers.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedWordKEM_indCCA2_of_expanded`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedWordKEM_indCCA2_of_expanded_exact`:
  asymptotic shared-seed `WordKEM.INDCCA2` transfer for traditional-KEM combiners.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.not_sharedSeedWordKEM_indCCA2_constPRG`: checked
  negative witness refuting shared-seed `WordKEM.INDCCA2` under constant PRG expansion.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 4.1, 4.3, 5.1.1, 5.1.2, 5.2, and PR `#130`
  Sections 4.1, 5.7, and 6.4.1 (commits `7f5e2c605c22` and `f66e61012992`).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section 1: Bit-Level Seed Splitting & Uniform Guess Bound -/

/-- Named encoding for optional `(pk, sk)` word pairs used across shared-seed derivation APIs. -/
abbrev encOptKeyPair : Option (List Bool × List Bool) ↪ List Bool :=
  encSilentOption (encProd encBits encBits)

/-- Split a bit string `w` of exact length `n₁ + n₂` into `(w.take n₁, w.drop n₁)`, returning
`none` if `w.length ≠ n₁ + n₂`. -/
def splitSeedBits (n₁ n₂ : ℕ) (w : List Bool) : Option (List Bool × List Bool) :=
  if w.length == n₁ + n₂ then some (w.take n₁, w.drop n₁) else none

/-- Polynomial-time certificate for `splitSeedBits`. -/
@[fun_prop]
theorem computableInPolyTime_splitSeedBits {α : Type} {enc : α ↪ List Bool}
    {n₁ n₂ : α → ℕ} {w : α → List Bool}
    (h₁ : ComputableInPolyTime n₁ enc encUnary)
    (h₂ : ComputableInPolyTime n₂ enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => splitSeedBits (n₁ a) (n₂ a) (w a)) enc encOptKeyPair := by
  unfold splitSeedBits
  realize_ppt

/-- Mapping a uniform `(n₁ + n₂)`-bit word through `splitSeedBits n₁ n₂` yields independent
uniform `n₁`- and `n₂`-bit seeds wrapped in `some`. -/
theorem map_splitSeedBits_uniformList (n₁ n₂ : ℕ) :
    (BitString.uniformList (n₁ + n₂)).map (splitSeedBits n₁ n₂) =
      ProbComp.eval (do
        let s₁ ← BitString.sampleList n₁
        let s₂ ← BitString.sampleList n₂
        return some (s₁, s₂)) := by
  have h1 : (BitString.uniformList (n₁ + n₂)).map (splitSeedBits n₁ n₂) =
      (BitString.uniformList (n₁ + n₂)).bind fun tape =>
        PMF.pure (some (tape.take n₁, tape.drop n₁)) := by
    rw [PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
    have hlen := BitString.length_of_mem_support_uniformList htape
    simp only [Function.comp_def, splitSeedBits, hlen, beq_self_eq_true, ↓reduceIte]
  rw [h1, BitString.uniformList_bind_split n₁ n₂ (fun s₁ s₂ => PMF.pure (some (s₁, s₂)))]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]

/-- A uniform `m`-bit string equals any fixed target word with probability at most `1 / 2` whenever
`1 ≤ m`. -/
theorem uniformList_beq_true_le_half {m : ℕ} (hm : 1 ≤ m) (target : List Bool) :
    Game.succProbability ((BitString.uniformList m).bind fun k => PMF.pure (target == k)) ≤
      1 / 2 := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
  have hEq : ((BitString.uniformList m).bind fun k => PMF.pure (target == k)) true =
      BitString.uniformList m target := by
    rw [PMF.bind_apply, tsum_eq_single target]
    · simp
    · intro k hk; simp [beq_false_of_ne (Ne.symm hk)]
  rw [hEq]
  refine (BitString.uniformList_apply_le m target).trans ?_
  have h2le : (2 : ℝ≥0∞) ≤ 2 ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hm
  simpa only [one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ENNReal.coe_ofNat] using ENNReal.inv_le_inv.mpr h2le

/-- Exact `DeriveKeyPairDistEq` implies `ComputationallyIndistinguishable` on the encoded optional
key-pair ensembles. -/
theorem deriveKeyPair_indistinguishable_of_exact (E : WordKEM) (sLen : ℕ → ℕ)
    (der : ℕ → List Bool → Option (List Bool × List Bool))
    (hEx : ∀ n, DeriveKeyPairDistEq ((E.toKEM n).toComponentKEM (der n))
      (BitString.sampleList (sLen n))) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (sLen n)).map fun s => encOptKeyPair (der n s))
      (fun n => (ProbComp.eval (E.keyGen n)).map fun k => encOptKeyPair (some k)) := by
  have heq : (fun n => (BitString.uniformList (sLen n)).map fun s => encOptKeyPair (der n s)) =
      (fun n => (ProbComp.eval (E.keyGen n)).map fun k => encOptKeyPair (some k)) := by
    funext n
    have h := congrArg (PMF.map encOptKeyPair) (hEx n)
    simpa only [KEM.toComponentKEM, WordKEM.toKEM, ProbComp.eval_map, BitString.eval_sampleList,
      PMF.map_comp, Function.comp_def] using h
  rw [heq]
  exact ComputationallyIndistinguishable.refl _

/-! ### Section 2: Shared-Seed Word-Level Hybrid KEM (`UK` / `CK`) Transfer -/

/-- Shared-seed word-level hybrid KEM ([ConnollyBarnesGrubbs2026], Section 5.2): `keyGen n` draws
an `n`-bit seed `dk_H = seed`, expands it via `prg` and `derivePQ` / `deriveTrad` to derive the
encapsulation key `ek_H` (using `[]` on derivation failure), and `decaps n seed ct` expands `seed`
on demand and delegates to `hybridWordKEM.decaps`. -/
noncomputable def sharedSeedWordKEM (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (prg : List Bool → List Bool)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool)) : WordKEM :=
  let H := hybridWordKEM kemPQ kemTrad kdf ctx
  let expand (n : ℕ) (seed : List Bool) :=
    expandDecapsKeyK ((kemPQ.toKEM n).toComponentKEM (derivePQ n))
      ((kemTrad.toKEM n).toComponentKEM (deriveTrad n))
      (fun s => splitSeedBits (seedPQLen n) (seedTradLen n) (prg s)) seed
  { pkLen := H.pkLen
    ctLen := H.ctLen
    ctSpace := H.ctSpace
    keyGen n := do
      let seed ← BitString.sampleList n
      let pk := (expand n seed).elim [] fun sk => encHybridPublicKey sk.publicKey
      return (pk, seed)
    encaps := H.encaps
    decaps n seed ct :=
      (expand n seed).bind fun sk => H.decaps n (encHybridSecretKey sk) ct }

/-- Encoded optional expanded `HybridSecretKey` for `sharedSeedKGameBody`. -/
private abbrev encOptHybridSK :
    Option (HybridSecretKey (List Bool) (List Bool) (List Bool) (List Bool)) ↪ List Bool :=
  encSilentOption encHybridSecretKey

/-- Decapsulation helper for `sharedSeedKGameBody`: delegates valid ciphertexts to
`hybridWordKEM.decaps` when an expanded secret key is present. -/
def sharedSeedKDecaps (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (n : ℕ)
    (sk? : Option (HybridSecretKey (List Bool) (List Bool) (List Bool) (List Bool)))
    (q : List Bool) : Option (List Bool) :=
  let H := hybridWordKEM kemPQ kemTrad kdf ctx
  sk?.bind fun sk => if H.ctSpace n q then H.decaps n (encHybridSecretKey sk) q else none

/-- Common pre+post-challenge IND-CCA2 experiment body for `sharedSeedWordKEM` and
`hybridWordKEM`, parameterized by the optional expanded `HybridSecretKey`. -/
noncomputable def sharedSeedKGameBody (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (isReal : Bool)
    (A : KEMCCA2Adversary) (n : ℕ)
    (sk? : Option (HybridSecretKey (List Bool) (List Bool) (List Bool) (List Bool))) :
    ProbComp Bool := do
  let H := hybridWordKEM kemPQ kemTrad kdf ctx
  let pk := sk?.elim [] fun sk => encHybridPublicKey sk.publicKey
  let stOut ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase1Oracle encBits
        (fun _ _ q => sharedSeedKDecaps kemPQ kemTrad kdf ctx n sk? q) n []))
    (A.phase1 n pk)).run ()
  let enc ← H.encaps n pk
  let kChal ← if isReal then pure enc.1 else BitString.sampleList (outLen n)
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase2Oracle encBits
        (fun _ _ q => sharedSeedKDecaps kemPQ kemTrad kdf ctx n sk? q) n [] enc.2))
    (A.phase2 n stOut.1 (encKEMChallenge (pk, (kChal, enc.2))))).run ()
  return res.1

private theorem isPPTOn_sharedSeedKGameBody {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEffPQ : kemPQ.Efficient) (hEffTrad : kemTrad.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (isReal : Bool) {A : KEMCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary encOptHybridSK) encBool
      (fun p => sharedSeedKGameBody kemPQ kemTrad kdf ctx outLen isReal A p.1 p.2) := by
  rcases hEffPQ with ⟨_, _, _, _⟩
  rcases hEffTrad with ⟨_, _, _, _⟩
  have _ : ComputableInPolyTime (fun x : HybridPublicKey (List Bool) (List Bool) =>
      encHybridPublicKey x) encHybridPublicKey encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := encHybridPublicKey))
  have _ : ComputableInPolyTime (fun x : HybridSecretKey (List Bool) (List Bool) (List Bool)
      (List Bool) => encHybridSecretKey x) encHybridSecretKey encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := encHybridSecretKey))
  have _ : ComputableInPolyTime (fun sk : HybridSecretKey (List Bool) (List Bool) (List Bool)
      (List Bool) => encHybridPublicKey sk.publicKey) encHybridSecretKey encBits := by
    realize_ppt [HybridSecretKey.publicKey]
  have _ : ComputableInPolyTime (fun p : (ℕ × Option (HybridSecretKey (List Bool) (List Bool)
      (List Bool) (List Bool))) × List Bool =>
      sharedSeedKDecaps kemPQ kemTrad kdf ctx p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encOptHybridSK) encBits) (encSilentOption encBits) := by
    dsimp only [sharedSeedKDecaps, hybridWordKEM]
    realize_ppt
  have _ : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (hybridWordKEM kemPQ kemTrad kdf ctx).encaps p.1 p.2) := by
    dsimp only [hybridWordKEM]
    realize_ppt
  have _ : IsPPTOn (encProd encUnary encOptHybridSK) (encProd encBits encUnit)
      (fun p => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (cca2Phase1Oracle encBits
            (fun _ _ q => sharedSeedKDecaps kemPQ kemTrad kdf ctx p.1 p.2 q) p.1 []))
        (A.phase1 p.1 (p.2.elim [] fun sk => encHybridPublicKey sk.publicKey))).run ()) :=
    hA.phase1.run_interpret_preprocess_of_bounded_growth
      (input := encProd encUnary encOptHybridSK) (operationEncoding := encFinEnum Unit)
      (stateEncoding := encUnit)
      (prepare := fun p => (p.1, p.2.elim [] fun sk => encHybridPublicKey sk.publicKey))
      (handler := fun p req _ => cca2Phase1Oracle encBits
        (fun _ _ q => sharedSeedKDecaps kemPQ kemTrad kdf ctx p.1 p.2 q) p.1 [] req ())
      (initial := fun _ => ()) (by realize_ppt)
      (by realize_ppt [cca2Phase1Oracle, encHandlerCall]) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (growth := fun _ _ => 0) (by growth_poly)
      (fun _ _ _ _ _ _ => ⟨trivial, by simp⟩)
  let encP2In :=
    encProd (encProd encUnary encOptHybridSK) (encProd encBits (encProd encBits encBits))
  have _ : IsPPTOn encP2In (encProd encBool encUnit)
      (fun c => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (cca2Phase2Oracle encBits
            (fun _ _ q => sharedSeedKDecaps kemPQ kemTrad kdf ctx c.1.1 c.1.2 q)
            c.1.1 [] c.2.2.2))
        (A.phase2 c.1.1 c.2.1 (encKEMChallenge
          (c.1.2.elim [] fun sk => encHybridPublicKey sk.publicKey,
            (c.2.2.1, c.2.2.2))))).run ()) :=
    hA.phase2.run_interpret_preprocess_of_bounded_growth
      (input := encP2In) (operationEncoding := encFinEnum Unit) (stateEncoding := encUnit)
      (prepare := fun c => (c.1.1, c.2.1, encKEMChallenge
        (c.1.2.elim [] fun sk => encHybridPublicKey sk.publicKey, (c.2.2.1, c.2.2.2))))
      (handler := fun c req _ => cca2Phase2Oracle encBits
        (fun _ _ q => sharedSeedKDecaps kemPQ kemTrad kdf ctx c.1.1 c.1.2 q)
        c.1.1 [] c.2.2.2 req ())
      (initial := fun _ => ()) (by realize_ppt)
      (by realize_ppt [cca2Phase2Oracle, encHandlerCall]) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (growth := fun _ _ => 0) (by growth_poly)
      (fun _ _ _ _ _ _ => ⟨trivial, by simp⟩)
  realize_ppt [sharedSeedKGameBody]

/-- Uniform strict-PPT PRG distinguisher for the K-type shared-seed hybrid transfer
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Hop 1). -/
noncomputable def sharedSeedKToPRG (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool))
    (isReal : Bool) (A : KEMCCA2Adversary) : Distinguisher :=
  fun n w =>
    let sk? := (splitSeedBits (seedPQLen n) (seedTradLen n) w).bind fun seeds =>
      (derivePQ n seeds.1).bind fun pq =>
        (deriveTrad n seeds.2).map fun trad => ⟨pq.2, trad.2, pq.1, trad.1⟩
    sharedSeedKGameBody kemPQ kemTrad kdf ctx outLen isReal A n sk?

/-- Uniform strict-PPT PQ `DeriveKeyPair` vs. `GenerateKeyPair` distinguisher for the K-type
shared-seed transfer ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Hop 2a). -/
noncomputable def sharedSeedKToPQDerive (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (seedTradLen : ℕ → ℕ) (deriveTrad : ℕ → List Bool → Option (List Bool × List Bool))
    (isReal : Bool) (A : KEMCCA2Adversary) : Distinguisher :=
  fun n w => do
    let s₂ ← BitString.sampleList (seedTradLen n)
    let sk? := ((Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode w).bind fun pq =>
      (deriveTrad n s₂).map fun trad => ⟨pq.2, trad.2, pq.1, trad.1⟩
    sharedSeedKGameBody kemPQ kemTrad kdf ctx outLen isReal A n sk?

/-- Uniform strict-PPT traditional `DeriveKeyPair` vs. `GenerateKeyPair` distinguisher for the
K-type shared-seed transfer ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Hop 2b). -/
noncomputable def sharedSeedKToTradDerive (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (isReal : Bool) (A : KEMCCA2Adversary) : Distinguisher :=
  fun n w => do
    let pq ← kemPQ.keyGen n
    let sk? := ((Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode w).map fun trad =>
      ⟨pq.2, trad.2, pq.1, trad.1⟩
    sharedSeedKGameBody kemPQ kemTrad kdf ctx outLen isReal A n sk?

/-- **Uniform strict-PPT certificate** for `sharedSeedKToPRG`. -/
theorem isPPT_sharedSeedKToPRG {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {seedPQLen seedTradLen : ℕ → ℕ}
    {derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool)}
    (hEffPQ : kemPQ.Efficient) (hEffTrad : kemTrad.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (hderiveTrad : ComputableInPolyTime (fun p : ℕ × List Bool => deriveTrad p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (isReal : Bool) {A : KEMCCA2Adversary} (hA : A.IsPPT) :
    IsPPT encBool (sharedSeedKToPRG kemPQ kemTrad kdf ctx outLen seedPQLen seedTradLen
      derivePQ deriveTrad isReal A) := by
  have _ := isPPTOn_sharedSeedKGameBody hEffPQ hEffTrad hkdf hctx houtLen isReal hA
  unfold sharedSeedKToPRG
  realize_ppt

/-- **Uniform strict-PPT certificate** for `sharedSeedKToPQDerive`. -/
theorem isPPT_sharedSeedKToPQDerive {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {seedTradLen : ℕ → ℕ} {deriveTrad : ℕ → List Bool → Option (List Bool × List Bool)}
    (hEffPQ : kemPQ.Efficient) (hEffTrad : kemTrad.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    (hderiveTrad : ComputableInPolyTime (fun p : ℕ × List Bool => deriveTrad p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (isReal : Bool) {A : KEMCCA2Adversary} (hA : A.IsPPT) :
    IsPPT encBool (sharedSeedKToPQDerive kemPQ kemTrad kdf ctx outLen seedTradLen
      deriveTrad isReal A) := by
  have _ := (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime
  have _ := isPPTOn_sharedSeedKGameBody hEffPQ hEffTrad hkdf hctx houtLen isReal hA
  unfold sharedSeedKToPQDerive
  realize_ppt

/-- **Uniform strict-PPT certificate** for `sharedSeedKToTradDerive`. -/
theorem isPPT_sharedSeedKToTradDerive {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEffPQ : kemPQ.Efficient) (hEffTrad : kemTrad.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (isReal : Bool) {A : KEMCCA2Adversary} (hA : A.IsPPT) :
    IsPPT encBool (sharedSeedKToTradDerive kemPQ kemTrad kdf ctx outLen isReal A) := by
  have _ := (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime
  have _ := hEffPQ.keyGen_ppt
  have _ := isPPTOn_sharedSeedKGameBody hEffPQ hEffTrad hkdf hctx houtLen isReal hA
  unfold sharedSeedKToTradDerive
  realize_ppt

private theorem cca2Phase1Oracle_congr {Out : Type} (encOut : Out ↪ List Bool)
    {d₁ d₂ : ℕ → List Bool → List Bool → Option Out} {n : ℕ} {sk₁ sk₂ : List Bool}
    (h : ∀ q, d₁ n sk₁ q = d₂ n sk₂ q) :
    cca2Phase1Oracle encOut d₁ n sk₁ = cca2Phase1Oracle encOut d₂ n sk₂ := by
  funext req s; simp [cca2Phase1Oracle, h]

private theorem cca2Phase2Oracle_congr {Out : Type} (encOut : Out ↪ List Bool)
    {d₁ d₂ : ℕ → List Bool → List Bool → Option Out} {n : ℕ} {sk₁ sk₂ ct : List Bool}
    (h : ∀ q, d₁ n sk₁ q = d₂ n sk₂ q) :
    cca2Phase2Oracle encOut d₁ n sk₁ ct = cca2Phase2Oracle encOut d₂ n sk₂ ct := by
  funext req s; simp [cca2Phase2Oracle, h]

private theorem eval_sharedSeedK_eq_expandedKeyDistK (kemPQ kemTrad : WordKEM)
    (kdf : KDFInput → List Bool) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (prg : List Bool → List Bool) (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool))
    (isReal : Bool) (A : KEMCCA2Adversary) (n : ℕ) :
    ProbComp.eval (if isReal then
        kemCCA2RealGame (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen seedTradLen
          derivePQ deriveTrad) A n
      else
        kemCCA2IdealGame (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen seedTradLen
          derivePQ deriveTrad) outLen A n) =
      ProbComp.eval (expandedKeyDistK ((kemPQ.toKEM n).toComponentKEM (derivePQ n))
        ((kemTrad.toKEM n).toComponentKEM (deriveTrad n))
        (fun s => splitSeedBits (seedPQLen n) (seedTradLen n) (prg s)) (BitString.sampleList n) >>=
        sharedSeedKGameBody kemPQ kemTrad kdf ctx outLen isReal A n) := by
  set S := sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen seedTradLen derivePQ deriveTrad
  set expand := expandDecapsKeyK ((kemPQ.toKEM n).toComponentKEM (derivePQ n))
    ((kemTrad.toKEM n).toComponentKEM (deriveTrad n))
    (fun s => splitSeedBits (seedPQLen n) (seedTradLen n) (prg s))
  have hKeyGen : S.keyGen n = (do
      let seed ← BitString.sampleList n
      return ((expand seed).elim [] fun sk => encHybridPublicKey sk.publicKey, seed)) := rfl
  have hEncaps : S.encaps = (hybridWordKEM kemPQ kemTrad kdf ctx).encaps := rfl
  cases isReal <;>
    simp only [Bool.false_eq_true, ↓reduceIte, kemCCA2RealGame, kemCCA2IdealGame,
      hKeyGen, hEncaps, expandedKeyDistK, sharedSeedKGameBody, sharedSeedKDecaps,
      bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, PMF.bind_bind,
      PMF.pure_bind] <;>
    refine Probability.PMF.bind_congr_on_support _ _ _ fun seed _ => ?_ <;>
    · have hdec (q : List Bool) :
          (if S.ctSpace n q then S.decaps n seed q else none) =
            (expand seed).bind fun sk =>
              if (hybridWordKEM kemPQ kemTrad kdf ctx).ctSpace n q then
                (hybridWordKEM kemPQ kemTrad kdf ctx).decaps n (encHybridSecretKey sk) q
              else none := by
        cases hExp : expand seed <;> simp [S, sharedSeedWordKEM, expand, hExp]
      have hP1 := cca2Phase1Oracle_congr encBits
        (d₁ := fun n sk q => if S.ctSpace n q then S.decaps n sk q else none)
        (d₂ := fun _ _ q => (expand seed).bind fun sk =>
          if (hybridWordKEM kemPQ kemTrad kdf ctx).ctSpace n q then
            (hybridWordKEM kemPQ kemTrad kdf ctx).decaps n (encHybridSecretKey sk) q
          else none)
        (n := n) (sk₁ := seed) (sk₂ := []) hdec
      have hP2 (ct : List Bool) := cca2Phase2Oracle_congr encBits
        (d₁ := fun n sk q => if S.ctSpace n q then S.decaps n sk q else none)
        (d₂ := fun _ _ q => (expand seed).bind fun sk =>
          if (hybridWordKEM kemPQ kemTrad kdf ctx).ctSpace n q then
            (hybridWordKEM kemPQ kemTrad kdf ctx).decaps n (encHybridSecretKey sk) q
          else none)
        (n := n) (sk₁ := seed) (sk₂ := []) (ct := ct) hdec
      simp only [hP1, hP2]; rfl

private theorem eval_expandedK_eq_generateExpandedKeyPairK (kemPQ kemTrad : WordKEM)
    (kdf : KDFInput → List Bool) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool))
    (isReal : Bool) (A : KEMCCA2Adversary) (n : ℕ) :
    ProbComp.eval (if isReal then
        kemCCA2RealGame (hybridWordKEM kemPQ kemTrad kdf ctx) A n
      else
        kemCCA2IdealGame (hybridWordKEM kemPQ kemTrad kdf ctx) outLen A n) =
      ProbComp.eval (((fun p? => p?.map Prod.snd) <$>
        generateExpandedKeyPairK ((kemPQ.toKEM n).toComponentKEM (derivePQ n))
          ((kemTrad.toKEM n).toComponentKEM (deriveTrad n))) >>=
        sharedSeedKGameBody kemPQ kemTrad kdf ctx outLen isReal A n) := by
  have hKeyGen : (hybridWordKEM kemPQ kemTrad kdf ctx).keyGen n = (do
      let pq ← kemPQ.keyGen n
      let trad ← kemTrad.keyGen n
      return (encHybridPublicKey ⟨pq.1, trad.1⟩,
        encHybridSecretKey ⟨pq.2, trad.2, pq.1, trad.1⟩)) := rfl
  cases isReal <;>
    simp only [Bool.false_eq_true, ↓reduceIte, kemCCA2RealGame, kemCCA2IdealGame,
      hKeyGen, generateExpandedKeyPairK, KEM.toComponentKEM, WordKEM.toKEM,
      sharedSeedKGameBody, sharedSeedKDecaps, bind_map_left, ProbComp.eval_bind,
      ProbComp.eval_pure, pure_bind, PMF.bind_bind, PMF.pure_bind, Option.bind_some,
      Option.map_some, Option.elim_some, HybridSecretKey.publicKey] <;>
    refine Probability.PMF.bind_congr_on_support _ _ _ fun pq _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun trad _ => ?_ <;>
    · have hP1 := cca2Phase1Oracle_congr encBits
        (d₁ := fun n sk q =>
          if (hybridWordKEM kemPQ kemTrad kdf ctx).ctSpace n q then
            (hybridWordKEM kemPQ kemTrad kdf ctx).decaps n sk q
          else none)
        (d₂ := fun _ _ q =>
          if (hybridWordKEM kemPQ kemTrad kdf ctx).ctSpace n q then
            (hybridWordKEM kemPQ kemTrad kdf ctx).decaps n
              (encHybridSecretKey ⟨pq.2, trad.2, pq.1, trad.1⟩) q
          else none)
        (n := n) (sk₁ := encHybridSecretKey ⟨pq.2, trad.2, pq.1, trad.1⟩) (sk₂ := []) (fun _ => rfl)
      have hP2 (ct : List Bool) := cca2Phase2Oracle_congr encBits
        (d₁ := fun n sk q =>
          if (hybridWordKEM kemPQ kemTrad kdf ctx).ctSpace n q then
            (hybridWordKEM kemPQ kemTrad kdf ctx).decaps n sk q
          else none)
        (d₂ := fun _ _ q =>
          if (hybridWordKEM kemPQ kemTrad kdf ctx).ctSpace n q then
            (hybridWordKEM kemPQ kemTrad kdf ctx).decaps n
              (encHybridSecretKey ⟨pq.2, trad.2, pq.1, trad.1⟩) q
          else none)
        (n := n) (sk₁ := encHybridSecretKey ⟨pq.2, trad.2, pq.1, trad.1⟩) (sk₂ := []) (ct := ct)
        (fun _ => rfl)
      simp only [hP1, hP2]

private theorem advantage_sharedSeedK_single_side_le (kemPQ kemTrad : WordKEM)
    (kdf : KDFInput → List Bool) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (prg : List Bool → List Bool) (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool))
    (isReal : Bool) (A : KEMCCA2Adversary) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (if isReal then
          kemCCA2RealGame (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen seedTradLen
            derivePQ deriveTrad) A n
        else
          kemCCA2IdealGame (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen seedTradLen
            derivePQ deriveTrad) outLen A n))
        (ProbComp.eval (if isReal then
          kemCCA2RealGame (hybridWordKEM kemPQ kemTrad kdf ctx) A n
        else
          kemCCA2IdealGame (hybridWordKEM kemPQ kemTrad kdf ctx) outLen A n)) ≤
      Game.advantage
        (distinguishingGame (generatorEnsemble prg n)
          (sharedSeedKToPRG kemPQ kemTrad kdf ctx outLen seedPQLen seedTradLen
            derivePQ deriveTrad isReal A n))
        (distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n))
          (sharedSeedKToPRG kemPQ kemTrad kdf ctx outLen seedPQLen seedTradLen
            derivePQ deriveTrad isReal A n)) +
      Game.advantage
        (distinguishingGame ((BitString.uniformList (seedPQLen n)).map fun s =>
          encOptKeyPair (derivePQ n s))
          (sharedSeedKToPQDerive kemPQ kemTrad kdf ctx outLen seedTradLen deriveTrad isReal A n))
        (distinguishingGame ((ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptKeyPair (some k))
          (sharedSeedKToPQDerive kemPQ kemTrad kdf ctx outLen seedTradLen deriveTrad isReal A n)) +
      Game.advantage
        (distinguishingGame ((BitString.uniformList (seedTradLen n)).map fun s =>
          encOptKeyPair (deriveTrad n s))
          (sharedSeedKToTradDerive kemPQ kemTrad kdf ctx outLen isReal A n))
        (distinguishingGame ((ProbComp.eval (kemTrad.keyGen n)).map fun k => encOptKeyPair (some k))
          (sharedSeedKToTradDerive kemPQ kemTrad kdf ctx outLen isReal A n)) := by
  let dPRG := sharedSeedKToPRG kemPQ kemTrad kdf ctx outLen seedPQLen seedTradLen
    derivePQ deriveTrad isReal A n
  let dPQ := sharedSeedKToPQDerive kemPQ kemTrad kdf ctx outLen seedTradLen deriveTrad isReal A n
  let dTr := sharedSeedKToTradDerive kemPQ kemTrad kdf ctx outLen isReal A n
  have e0 : ProbComp.eval (if isReal then
        kemCCA2RealGame (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen seedTradLen
          derivePQ deriveTrad) A n
      else
        kemCCA2IdealGame (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen seedTradLen
          derivePQ deriveTrad) outLen A n) =
      distinguishingGame (generatorEnsemble prg n) dPRG := by
    rw [eval_sharedSeedK_eq_expandedKeyDistK]
    simp only [expandedKeyDistK, expandDecapsKeyK, KEM.toComponentKEM, WordKEM.toKEM,
      distinguishingGame_eq_bind, generatorEnsemble, dPRG, sharedSeedKToPRG,
      BitString.eval_sampleList, pmf_norm, Function.comp_def]
  have e1 : distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) dPRG =
      distinguishingGame ((BitString.uniformList (seedPQLen n)).map fun s =>
        encOptKeyPair (derivePQ n s)) dPQ := by
    have hL : distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) dPRG =
        ((BitString.uniformList (seedPQLen n + seedTradLen n)).map
            (splitSeedBits (seedPQLen n) (seedTradLen n))).bind fun seeds? =>
          ProbComp.eval (sharedSeedKGameBody kemPQ kemTrad kdf ctx outLen isReal A n
            (seeds?.bind fun s => (derivePQ n s.1).bind fun pq =>
              (deriveTrad n s.2).map fun trad => ⟨pq.2, trad.2, pq.1, trad.1⟩)) := by
      simp only [distinguishingGame_eq_bind, dPRG, sharedSeedKToPRG, pmf_norm, Function.comp_def]
    rw [hL, map_splitSeedBits_uniformList]
    simp only [distinguishingGame_eq_bind, dPQ, sharedSeedKToPQDerive, encOptKeyPair,
      BitString.eval_sampleList, pmf_norm, Function.comp_def, Decoder.decode_enc, Option.bind_some]
  have e2 : distinguishingGame ((ProbComp.eval (kemPQ.keyGen n)).map fun k =>
        encOptKeyPair (some k)) dPQ =
      distinguishingGame ((BitString.uniformList (seedTradLen n)).map fun s =>
        encOptKeyPair (deriveTrad n s)) dTr := by
    simp only [distinguishingGame_eq_bind, dPQ, dTr, sharedSeedKToPQDerive,
      sharedSeedKToTradDerive, encOptKeyPair, BitString.eval_sampleList, pmf_norm,
      Function.comp_def, Decoder.decode_enc, Option.bind_some]
    exact PMF.bind_comm _ _ _
  have e3 : distinguishingGame ((ProbComp.eval (kemTrad.keyGen n)).map fun k =>
        encOptKeyPair (some k)) dTr =
      ProbComp.eval (if isReal then
        kemCCA2RealGame (hybridWordKEM kemPQ kemTrad kdf ctx) A n
      else
        kemCCA2IdealGame (hybridWordKEM kemPQ kemTrad kdf ctx) outLen A n) := by
    rw [eval_expandedK_eq_generateExpandedKeyPairK _ _ _ _ _ derivePQ deriveTrad]
    simp only [generateExpandedKeyPairK, KEM.toComponentKEM, WordKEM.toKEM,
      distinguishingGame_eq_bind, dTr, sharedSeedKToTradDerive, encOptKeyPair, pmf_norm,
      Function.comp_def, Decoder.decode_enc, Option.bind_some, Option.map_some]
    exact PMF.bind_comm _ _ _
  rw [e0, ← e3]
  game_trans [
    distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) dPRG,
    distinguishingGame ((ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptKeyPair (some k)) dPQ]
    using [le_rfl, le_of_eq (congrArg (fun g => Game.advantage g _) e1),
      le_of_eq (congrArg (fun g => Game.advantage g _) e2)]

/-- **Shared-seed `WordKEM.INDCCA2` transfer (`UK` / `CK` / `X-Wing`)**
([ConnollyBarnesGrubbs2026], Section 5.2 and PR `#130` Section 6.4.1): if `prg` is a
`PseudorandomGenerator`, each component's deterministic `DeriveKeyPair` on a uniform seed is
computationally indistinguishable from `GenerateKeyPair`, and the expanded-key combiner
`hybridWordKEM` is `WordKEM.INDCCA2`-secure, then `sharedSeedWordKEM` is `WordKEM.INDCCA2`-secure.
-/
theorem sharedSeedWordKEM_indCCA2_of_expanded {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {prg : List Bool → List Bool} {seedPQLen seedTradLen : ℕ → ℕ}
    {derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool)}
    (hEffPQ : kemPQ.Efficient) (hEffTrad : kemTrad.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (hderiveTrad : ComputableInPolyTime (fun p : ℕ × List Bool => deriveTrad p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (hPRG : PseudorandomGenerator prg (fun n => seedPQLen n + seedTradLen n))
    (hPQDerive : ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (seedPQLen n)).map fun s => encOptKeyPair (derivePQ n s))
      (fun n => (ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptKeyPair (some k)))
    (hTradDerive : ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (seedTradLen n)).map fun s => encOptKeyPair (deriveTrad n s))
      (fun n => (ProbComp.eval (kemTrad.keyGen n)).map fun k => encOptKeyPair (some k)))
    (hExpanded : (hybridWordKEM kemPQ kemTrad kdf ctx).INDCCA2 outLen) :
    (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen seedTradLen
      derivePQ deriveTrad).INDCCA2 outLen := by
  intro A hA
  let D_prg b := sharedSeedKToPRG kemPQ kemTrad kdf ctx outLen seedPQLen seedTradLen
    derivePQ deriveTrad b A
  let D_pq b := sharedSeedKToPQDerive kemPQ kemTrad kdf ctx outLen seedTradLen deriveTrad b A
  let D_tr b := sharedSeedKToTradDerive kemPQ kemTrad kdf ctx outLen b A
  have hPRG_r := hPRG.indistinguishable (D_prg true) (isPPT_sharedSeedKToPRG hEffPQ hEffTrad hkdf
    hctx houtLen hseedPQ hseedTrad hderivePQ hderiveTrad true hA)
  have hPRG_i := hPRG.indistinguishable (D_prg false) (isPPT_sharedSeedKToPRG hEffPQ hEffTrad hkdf
    hctx houtLen hseedPQ hseedTrad hderivePQ hderiveTrad false hA)
  have hPQ_r := hPQDerive (D_pq true) (isPPT_sharedSeedKToPQDerive hEffPQ hEffTrad hkdf hctx houtLen
    hseedTrad hderiveTrad true hA)
  have hPQ_i := hPQDerive (D_pq false) (isPPT_sharedSeedKToPQDerive hEffPQ hEffTrad hkdf hctx
    houtLen hseedTrad hderiveTrad false hA)
  have hTr_r := hTradDerive (D_tr true) (isPPT_sharedSeedKToTradDerive hEffPQ hEffTrad hkdf hctx
    houtLen true hA)
  have hTr_i := hTradDerive (D_tr false) (isPPT_sharedSeedKToTradDerive hEffPQ hEffTrad hkdf hctx
    houtLen false hA)
  have hExp := hExpanded A hA
  let dPQ₀ n := (BitString.uniformList (seedPQLen n)).map fun s => encOptKeyPair (derivePQ n s)
  let dPQ₁ n := (ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptKeyPair (some k)
  let dTr₀ n := (BitString.uniformList (seedTradLen n)).map fun s => encOptKeyPair (deriveTrad n s)
  let dTr₁ n := (ProbComp.eval (kemTrad.keyGen n)).map fun k => encOptKeyPair (some k)
  have hle : ∀ n, Game.advantage
      (ProbComp.eval (kemCCA2RealGame (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen
        seedTradLen derivePQ deriveTrad) A n))
      (ProbComp.eval (kemCCA2IdealGame (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen
        seedTradLen derivePQ deriveTrad) outLen A n)) ≤
      (Game.advantage (distinguishingGame (generatorEnsemble prg n) (D_prg true n))
        (distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) (D_prg true n)) +
      Game.advantage (distinguishingGame (dPQ₀ n) (D_pq true n))
        (distinguishingGame (dPQ₁ n) (D_pq true n)) +
      Game.advantage (distinguishingGame (dTr₀ n) (D_tr true n))
        (distinguishingGame (dTr₁ n) (D_tr true n))) +
      Game.advantage (ProbComp.eval (kemCCA2RealGame (hybridWordKEM kemPQ kemTrad kdf ctx) A n))
        (ProbComp.eval (kemCCA2IdealGame (hybridWordKEM kemPQ kemTrad kdf ctx) outLen A n)) +
      (Game.advantage (distinguishingGame (generatorEnsemble prg n) (D_prg false n))
        (distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) (D_prg false n)) +
      Game.advantage (distinguishingGame (dPQ₀ n) (D_pq false n))
        (distinguishingGame (dPQ₁ n) (D_pq false n)) +
      Game.advantage (distinguishingGame (dTr₀ n) (D_tr false n))
        (distinguishingGame (dTr₁ n) (D_tr false n))) := fun n => by
    have hr := advantage_sharedSeedK_single_side_le kemPQ kemTrad kdf ctx outLen prg seedPQLen
      seedTradLen derivePQ deriveTrad true A n
    have hi := advantage_sharedSeedK_single_side_le kemPQ kemTrad kdf ctx outLen prg seedPQLen
      seedTradLen derivePQ deriveTrad false A n
    simp only [↓reduceIte, Bool.false_eq_true] at hr hi
    game_trans [ProbComp.eval (kemCCA2RealGame (hybridWordKEM kemPQ kemTrad kdf ctx) A n),
      ProbComp.eval (kemCCA2IdealGame (hybridWordKEM kemPQ kemTrad kdf ctx) outLen A n)]
      using [hr, le_rfl, (Game.advantage_comm _ _).trans_le hi]
  negligible using hle

/-- **Exact-derivation shared-seed `WordKEM.INDCCA2` transfer**: specialization of
`sharedSeedWordKEM_indCCA2_of_expanded` when both components satisfy `DeriveKeyPairDistEq`
([ConnollyBarnesGrubbs2026], PR `#130` Section 4.1). -/
theorem sharedSeedWordKEM_indCCA2_of_expanded_exact {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {prg : List Bool → List Bool} {seedPQLen seedTradLen : ℕ → ℕ}
    {derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool)}
    (hEffPQ : kemPQ.Efficient) (hEffTrad : kemTrad.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (hderiveTrad : ComputableInPolyTime (fun p : ℕ × List Bool => deriveTrad p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (hPRG : PseudorandomGenerator prg (fun n => seedPQLen n + seedTradLen n))
    (hPQExact : ∀ n, DeriveKeyPairDistEq ((kemPQ.toKEM n).toComponentKEM (derivePQ n))
      (BitString.sampleList (seedPQLen n)))
    (hTradExact : ∀ n, DeriveKeyPairDistEq ((kemTrad.toKEM n).toComponentKEM (deriveTrad n))
      (BitString.sampleList (seedTradLen n)))
    (hExpanded : (hybridWordKEM kemPQ kemTrad kdf ctx).INDCCA2 outLen) :
    (sharedSeedWordKEM kemPQ kemTrad kdf ctx prg seedPQLen seedTradLen
      derivePQ deriveTrad).INDCCA2 outLen :=
  sharedSeedWordKEM_indCCA2_of_expanded hEffPQ hEffTrad hkdf hctx houtLen hseedPQ hseedTrad
    hderivePQ hderiveTrad hPRG
    (deriveKeyPair_indistinguishable_of_exact kemPQ seedPQLen derivePQ hPQExact)
    (deriveKeyPair_indistinguishable_of_exact kemTrad seedTradLen deriveTrad hTradExact)
    hExpanded

/-! ### Section 3: Checked Negative Witness (Constant-PRG Attack) -/

/-- Uniform strict-PPT attack breaking `sharedSeedWordKEM` when `prg` is constant (`false` bits):
locally expands the fixed all-`false` seed to recover `sk_H` and checks whether decapsulating
`ct*` matches the challenge key `k*` (zero oracle queries). -/
def constPRGSharedSeedKAttack (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool)) :
    KEMCCA2Adversary where
  phase1 _ _ := pure []
  phase2 n _ challenge :=
    let (_, (kStar, ctStar)) := decKEMChallenge.decode challenge
    let s₁ := List.replicate (seedPQLen n) false
    let s₂ := List.replicate (seedTradLen n) false
    let kRec? := (derivePQ n s₁).bind fun pq => (deriveTrad n s₂).bind fun trad =>
      (hybridWordKEM kemPQ kemTrad kdf ctx).decaps n
        (encHybridSecretKey ⟨pq.2, trad.2, pq.1, trad.1⟩) ctStar
    pure (kRec? == some kStar)

private theorem isPPT_constPRGSharedSeedKAttack {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool}
    {seedPQLen seedTradLen : ℕ → ℕ}
    {derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool)}
    (hEffPQ : kemPQ.Efficient) (hEffTrad : kemTrad.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (hderiveTrad : ComputableInPolyTime (fun p : ℕ × List Bool => deriveTrad p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair) :
    (constPRGSharedSeedKAttack kemPQ kemTrad kdf ctx seedPQLen seedTradLen
      derivePQ deriveTrad).IsPPT where
  phase1 := by unfold constPRGSharedSeedKAttack; realize_ppt
  phase2 := by
    have _ := hEffPQ.ctSpace_poly; have _ := hEffTrad.ctSpace_poly
    have _ := hEffPQ.decaps_poly; have _ := hEffTrad.decaps_poly
    have _ : ComputableInPolyTime (fun n : ℕ => List.replicate (seedPQLen n) false)
        encUnary encBits := by realize_ppt
    have _ : ComputableInPolyTime (fun n : ℕ => List.replicate (seedTradLen n) false)
        encUnary encBits := by realize_ppt
    unfold constPRGSharedSeedKAttack hybridWordKEM
    realize_ppt

/-- **Checked negative witness for `sharedSeedWordKEM`**: replacing the PRG by a constant all-zero
bit string breaks `WordKEM.INDCCA2` with advantage `1 - (2 ^ outLen n)⁻¹ ≥ 1 / 2` (for
`outLen n ≥ 1`), showing the `PseudorandomGenerator` hypothesis cannot be dropped. -/
theorem not_sharedSeedWordKEM_indCCA2_constPRG {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {seedPQLen seedTradLen : ℕ → ℕ}
    {derivePQ deriveTrad : ℕ → List Bool → Option (List Bool × List Bool)}
    (hEffPQ : kemPQ.Efficient) (hEffTrad : kemTrad.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (hderiveTrad : ComputableInPolyTime (fun p : ℕ × List Bool => deriveTrad p.1 p.2)
      (encProd encUnary encBits) encOptKeyPair)
    (hDeriveOK : ∀ n, ∃ pq trad,
      derivePQ n (List.replicate (seedPQLen n) false) = some pq ∧
      deriveTrad n (List.replicate (seedTradLen n) false) = some trad ∧
      (∀ e₁ ∈ (ProbComp.eval (kemPQ.encaps n pq.1)).support,
        kemPQ.ctSpace n e₁.2 = true ∧ kemPQ.decaps n pq.2 e₁.2 = some e₁.1) ∧
      (∀ e₂ ∈ (ProbComp.eval (kemTrad.encaps n trad.1)).support,
        kemTrad.ctSpace n e₂.2 = true ∧ kemTrad.decaps n trad.2 e₂.2 = some e₂.1))
    (houtLen : ∀ n, 1 ≤ outLen n) :
    ¬ (sharedSeedWordKEM kemPQ kemTrad kdf ctx
        (fun s => List.replicate (seedPQLen s.length + seedTradLen s.length) false)
        seedPQLen seedTradLen derivePQ deriveTrad).INDCCA2 outLen := by
  intro hSec
  let S := sharedSeedWordKEM kemPQ kemTrad kdf ctx
    (fun s => List.replicate (seedPQLen s.length + seedTradLen s.length) false)
    seedPQLen seedTradLen derivePQ deriveTrad
  let A := constPRGSharedSeedKAttack kemPQ kemTrad kdf ctx seedPQLen seedTradLen derivePQ deriveTrad
  have hNeg := hSec A (isPPT_constPRGSharedSeedKAttack hEffPQ hEffTrad hkdf hctx hseedPQ hseedTrad
    hderivePQ hderiveTrad)
  have hAdv : ∀ n, (1 / 2 : ℝ≥0) ≤ Game.advantage (ProbComp.eval (kemCCA2RealGame S A n))
      (ProbComp.eval (kemCCA2IdealGame S outLen A n)) := fun n => by
    obtain ⟨pq, trad, hpq, htr, hcpq, hctr⟩ := hDeriveOK n
    have hExp : ∀ seed ∈ (BitString.uniformList n).support,
        expandDecapsKeyK ((kemPQ.toKEM n).toComponentKEM (derivePQ n))
          ((kemTrad.toKEM n).toComponentKEM (deriveTrad n))
          (fun s => splitSeedBits (seedPQLen n) (seedTradLen n)
            (List.replicate (seedPQLen s.length + seedTradLen s.length) false)) seed =
          some ⟨pq.2, trad.2, pq.1, trad.1⟩ := fun seed hseed => by
      have hlen := BitString.length_of_mem_support_uniformList hseed
      simp only [expandDecapsKeyK, splitSeedBits, hlen, List.length_replicate, beq_self_eq_true,
        ↓reduceIte, List.take_replicate, List.drop_replicate,
        Nat.min_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, KEM.toComponentKEM,
        hpq, htr, Option.bind_some, Option.map_some]
    have hReal : ProbComp.eval (kemCCA2RealGame S A n) = PMF.pure true := by
      rw [eval_kemCCA2RealGame_eq_run]
      simp only [S, sharedSeedWordKEM, A, constPRGSharedSeedKAttack, ProbComp.eval_bind,
        ProbComp.eval_pure, BitString.eval_sampleList, ProbOracleComp.run_pure, PMF.bind_bind,
        PMF.pure_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun seed hseed => ?_
      simp only [hExp seed hseed, Option.elim_some, HybridSecretKey.publicKey, hybridWordKEM,
        ProbComp.eval_bind, ProbComp.eval_pure, Decoder.decode_enc, PMF.bind_bind, PMF.pure_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₂ he₂ => ?_
      obtain ⟨hsp1, hdec1⟩ := hcpq e₁ he₁; obtain ⟨hsp2, hdec2⟩ := hctr e₂ he₂
      simp only [hpq, htr, Option.bind_some, isCanonicalHybridCT_enc, hsp1,
        hsp2, Bool.and_self, ↓reduceIte, hdec1, hdec2, Option.elim_some, beq_self_eq_true]
    have hIdeal :
        Game.succProbability (ProbComp.eval (kemCCA2IdealGame S outLen A n)) ≤ 1 / 2 := by
      rw [eval_kemCCA2IdealGame_eq_run]
      simp only [S, sharedSeedWordKEM, A, constPRGSharedSeedKAttack, ProbComp.eval_bind,
        ProbComp.eval_pure, BitString.eval_sampleList, ProbOracleComp.run_pure, PMF.bind_bind,
        PMF.pure_bind, Game.succProbability, ← ENNReal.coe_le_coe,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
      refine Probability.PMF.bind_apply_le_on_support _ fun seed hseed => ?_
      simp only [hExp seed hseed, Option.elim_some, HybridSecretKey.publicKey, hybridWordKEM,
        ProbComp.eval_bind, ProbComp.eval_pure, Decoder.decode_enc, PMF.bind_bind, PMF.pure_bind]
      refine Probability.PMF.bind_apply_le_on_support _ fun e₁ he₁ =>
        Probability.PMF.bind_apply_le_on_support _ fun e₂ he₂ => ?_
      obtain ⟨hsp1, hdec1⟩ := hcpq e₁ he₁; obtain ⟨hsp2, hdec2⟩ := hctr e₂ he₂
      simp only [hpq, htr, Option.bind_some, isCanonicalHybridCT_enc, hsp1,
        hsp2, Bool.and_self, ↓reduceIte, hdec1, hdec2, Option.elim_some]
      have hhalf := ENNReal.coe_le_coe.mpr (uniformList_beq_true_le_half (houtLen n)
        (kdf ⟨e₁.1, e₂.1, ctx ⟨n, e₁.2, e₂.2, pq.1, trad.1⟩⟩))
      rw [Game.coe_succProbability_ennreal] at hhalf
      exact hhalf
    rw [hReal, Game.advantage_pure_true_left, Game.failProbability_eq]
    exact le_tsub_of_add_le_left
      ((add_le_add_left hIdeal (1 / 2)).trans (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 ≤ 1))
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_eventually_le hNeg (Filter.Eventually.of_forall hAdv))

end Cslib.Crypto.Protocols.KEM.HybridCombiner
