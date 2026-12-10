/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.MLDSA.QuantumCommitmentRegister
public import CslibFrontier.Crypto.Computational.MLDSA.SharedDigest
import CslibFrontier.Computability.Circuit.Quantum.Oracle.RandomOracle
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap

/-!
# Public-key hash independence, representative overlap, and coherent key-only extraction

* **The public-key hash in seeded ML-DSA**: In [FIPS 204][NISTFIPS204], Algorithm 6, the SHAKE256
  calls that determine the public key have 34-byte and 66-byte inputs. The final hash reads the
  encoded public key itself. Its length is different from both earlier input lengths at every FIPS
  level. We use this distinction on the actual finite random table, retaining the dependence of the
  encoded key on the short reads. The independence law and its public-key-prefix bound are original
  deductions for this game.
* **Representative and commitment address overlap**: [FIPS 204][NISTFIPS204], Algorithms 7 and 8,
  use the public-key hash as the first 512 bits of a representative input and the message
  representative as the first 512 bits of a commitment input. Both roles use SHAKE256. In a
  fixed-oracle run, searching the successful signing log for a prefix match covers every overlap
  with a commitment for a logged message, for any choice of commitment high bits. The bound for the
  adaptive signing experiment is an original deduction from these encodings.
* **Coherent key-only extraction with the FIPS 204 commitment digest**: A clocked classical
  controller operates a persistent quantum device and can make coherent XOR queries to the matrix
  and commitment tables. Its only input is the rounded public-key bytes. Both the forger and the
  final byte verifier use the same fixed-length raw commitment table. The verifier and the
  systematic lattice check use Algorithm 29 on its digest.
  Dilithium v3.1 [BaiEtAl2021Dilithium], §§6.1–6.2.1, gives the SelfTargetMSIS adversary coherent
  access to a function into the sparse challenge set. FIPS 204 [NISTFIPS204], Algorithms 8 and 29,
  exposes and compares the digest before expanding it. This module proves the forward extraction
  for this byte interface. A reduction to the polynomial-valued oracle must still simulate the
  exposed digest register.
-/

public section

/-! ## The public-key hash in seeded ML-DSA -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability ExtendableOutput
open scoped ENNReal

private abbrev keyBits (s : Level) := 8 * (32 + 320 * s.params.k)

private abbrev KeyCell (s : Level) (a b : ℕ) :=
  {p : Xofs.RawWord a × Fin b // p.1.1.val = keyBits s}

private noncomputable def replaceRows {s : Level} {a b : ℕ}
    (t : Xofs.PrefixTable a b) (g : KeyCell s a b → Byte) : Xofs.PrefixTable a b :=
  Function.extend Subtype.val g t

private theorem short_read {s : Level} {a b : ℕ} (t : Xofs.PrefixTable a b)
    (g : KeyCell s a b → Byte) (base : ExtendableOutput) (x : List Bool) (hx : x.length ≤ 528)
    (n : ℕ) :
    (Xofs.installPrefixTable base (replaceRows t g)).read x n =
      (Xofs.installPrefixTable base t).read x n := by
  refine List.ext_getElem (by simp only [length_read]) fun i hi _ => ?_
  have hin : i < n := by simpa only [length_read] using hi
  rw [getElem_read _ _ hin, getElem_read _ _ hin]
  simp only [Xofs.byteAt_installPrefixTable]
  split
  · apply Function.extend_apply'
    rintro ⟨p, hp⟩
    have len := p.property
    rw [hp] at len
    change x.length = keyBits s at len
    have : 528 < keyBits s := by cases s <;> decide
    lia
  · rfl

private abbrev pub (H : Xofs) (s : Level) (seed : FixedBytes 32) :=
  (H.keyGen s seed).map KeyPair.publicKey

private theorem pub_replaceRows {s : Level} {a b : ℕ} (H : Xofs) (t : Xofs.PrefixTable a b)
    (g : KeyCell s a b → Byte) (seed : FixedBytes 32) :
    pub ⟨H.h128, Xofs.installPrefixTable H.h256 (replaceRows t g)⟩ s seed =
      pub ⟨H.h128, Xofs.installPrefixTable H.h256 t⟩ s seed := by
  let R : Xofs := ⟨H.h128, Xofs.installPrefixTable H.h256 (replaceRows t g)⟩
  let G : Xofs := ⟨H.h128, Xofs.installPrefixTable H.h256 t⟩
  change pub R s seed = pub G s seed
  have exp : R.expandKeySeed s seed = G.expandKeySeed s seed := by
    apply short_read
    rw [length_keySeedInput]; decide
  let rho := ((G.expandKeySeed s seed).drop 32).take 64
  have secret (i : ℕ) : R.secretPoly s rho i = G.secretPoly s rho i := by
    have eq := short_read t g H.h256 (Keccak.bytesToBitsLE (nonceInput rho i)) (by
      have := List.length_take_le 64 ((G.expandKeySeed s seed).drop 32)
      simp only [nonceInput, Keccak.length_bytesToBitsLE, List.length_append, List.length_cons,
        List.length_nil]
      dsimp only [rho]
      lia) 481
    simp only [Xofs.secretPoly, R, G, ExtendableOutput.readBytes, eq]
  have expandS : R.expandS s rho = G.expandS s rho := by
    simp only [Xofs.expandS, secret]
  have mat (r : List Byte) : R.expandA s r = G.expandA s r := rfl
  unfold pub Xofs.keyGen
  rw [exp]
  dsimp only
  rw [show ((G.expandKeySeed s seed).drop 32).take 64 = rho from rfl, expandS, mat]
  cases G.expandA s ((G.expandKeySeed s seed).take 32) with
  | none => simp only [Option.bind_eq_bind, Option.bind_none, Option.map_none]
  | some _ =>
    rcases G.expandS s rho with _ | ⟨_, _⟩
    · simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none]
    · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]

private theorem pub_length {H : Xofs} {s : Level} {seed : FixedBytes 32} {pk : List Byte}
    (h : pub H s seed = some pk) : pk.length = 32 + 320 * s.params.k := by
  obtain ⟨keys, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rho, sk, _, eq, _⟩ := privateKey_of_keyGen hk
  rw [eq, length_encodePublic, FixedBytes.length_toList]

private def rowPos {s : Level} {a b : ℕ} {x : List Bool} (hx : x.length = keyBits s)
    (ha : keyBits s ≤ a) (hb : 64 ≤ b) : Fin 64 ↪ KeyCell s a b where
  toFun i := ⟨(Xofs.rawWord x (hx.le.trans ha), Fin.castLE hb i), hx⟩
  inj' _ _ eq := Fin.ext (congrArg (fun p => p.val.2.val) eq)

private theorem read_at_key {s : Level} {a b : ℕ} (t : Xofs.PrefixTable a b)
    (g : KeyCell s a b → Byte) (base : ExtendableOutput) {x : List Bool}
    (hx : x.length = keyBits s) (ha : keyBits s ≤ a) (hb : 64 ≤ b) :
    (Xofs.installPrefixTable base (replaceRows t g)).read x 64 =
      FixedBytes.toList (g ∘ rowPos hx ha hb) := by
  refine List.ext_getElem (by simp only [length_read, FixedBytes.length_toList]) fun i hi _ => ?_
  have hin : i < 64 := by simpa only [length_read] using hi
  rw [getElem_read _ _ hin, Xofs.byteAt_installPrefixTable,
    dite_eq_left ⟨hx.le.trans ha, hin.trans_le hb⟩]
  change Function.extend Subtype.val g t ((rowPos hx ha hb ⟨i, hin⟩).val) = _
  rw [Subtype.val_injective.extend_apply]
  simp only [FixedBytes.toList, List.getElem_ofFn, Function.comp_apply]

private theorem table_publicKeyHash (H : Xofs) (s : Level) (seed : FixedBytes 32)
    {a b : ℕ} (ha : keyBits s ≤ a) (hb : 64 ≤ b) :
    let stream (t : Xofs.PrefixTable a b) : Xofs := ⟨H.h128, Xofs.installPrefixTable H.h256 t⟩
    ((PMF.uniformOfFintype (Xofs.PrefixTable a b)).map fun t =>
      (pub (stream t) s seed).map fun pk => (pk, (stream t).h256.readBytes pk 64)) =
    (PMF.uniformOfFintype (Xofs.PrefixTable a b)).bind fun t =>
      (PMF.uniformOfFintype (FixedBytes 64)).map fun v =>
        (pub (stream t) s seed).map (fun pk => (pk, v.toList)) := by
  classical
  intro stream
  let U := PMF.uniformOfFintype (Xofs.PrefixTable a b)
  let observe (t : Xofs.PrefixTable a b) := PMF.pure ((pub (stream t) s seed).map fun pk =>
    (pk, (stream t).h256.readBytes pk 64))
  change U.bind observe = _
  rw [← PMF.uniformOfFintype_bind_bind_extend (Subtype.val : KeyCell s a b → _) observe]
  apply congrArg (fun f => U.bind f)
  funext t
  have unchanged (g : KeyCell s a b → Byte) :
      pub (stream (replaceRows t g)) s seed = pub (stream t) s seed :=
    pub_replaceRows H t g seed
  change ((PMF.uniformOfFintype (KeyCell s a b → Byte)).map fun g =>
    (pub (stream (replaceRows t g)) s seed).map fun pk =>
      (pk, (stream (replaceRows t g)).h256.readBytes pk 64)) = _
  simp only [unchanged]
  cases hp : pub (stream t) s seed with
  | none => simp only [Option.map_none, PMF.map, Function.comp_def, PMF.bind_const]
  | some pk =>
    have hx : (Keccak.bytesToBitsLE pk).length = keyBits s := by
      rw [Keccak.length_bytesToBitsLE, pub_length hp]
    have uniform := PMF.uniformOfFintype_pi_map_comp_embedding (α := Byte) (rowPos hx ha hb)
    have eq := congrArg (PMF.map (fun v : FixedBytes 64 => some (pk, v.toList))) uniform
    rw [PMF.map_comp] at eq
    have raw (g : KeyCell s a b → Byte) :
        (Xofs.installPrefixTable H.h256 (replaceRows t g)).read (Keccak.bytesToBitsLE pk) 64 =
          FixedBytes.toList (g ∘ rowPos hx ha hb) := read_at_key t g H.h256 hx ha hb
    simpa only [stream, ExtendableOutput.readBytes, Option.map_some, Function.comp_def, raw]
      using eq

/-- In the finite ideal-XOF experiment, the public key obtained from Algorithm 6 and its
64-byte hash have exactly the law of the same optional public key paired on success with
an independent uniform 64-byte string. This holds for every fixed 32-byte key-generation seed
and retains the probability of Appendix C setup failure. -/
theorem uniformPrefixes_publicKeyHash (base : Xofs) (s : Level) (seed : FixedBytes 32)
    {a b : ℕ} (ha : 8 * (32 + 320 * s.params.k) ≤ a) (hb : 64 ≤ b) :
    ((base.uniformPrefixes a b).map fun H => (H.keyGen s seed).map fun keys =>
      (keys.publicKey, H.h256.readBytes keys.publicKey 64)) =
    (base.uniformPrefixes a b).bind fun H =>
      (PMF.uniformOfFintype (FixedBytes 64)).map fun v =>
        (H.keyGen s seed).map (fun keys => (keys.publicKey, v.toList)) := by
  let U := PMF.uniformOfFintype (Xofs.PrefixTable a b)
  have tables : base.uniformPrefixes a b = U.bind fun t₁ =>
      U.map fun t₂ =>
        ⟨Xofs.installPrefixTable base.h128 t₁, Xofs.installPrefixTable base.h256 t₂⟩ := by
    rw [Xofs.uniformPrefixes_eq_independentTables]
    exact PMF.bind_comm U U _
  rw [tables]
  simp only [pmf_norm]
  congr 1
  funext t
  simpa only [pub, Option.map_map, Function.comp_def] using
    table_publicKeyHash ({base with h128 := Xofs.installPrefixTable base.h128 t}) s seed ha hb

private theorem uniform_hash_hit (pk : List Byte) :
    ((PMF.uniformOfFintype (FixedBytes 64)).map fun v => decide (v.toList = pk.take 64)) true ≤
      (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  change ((PMF.uniformOfFintype (FixedBytes 64)).bind fun v =>
    PMF.pure (decide (v.toList = pk.take 64))) true ≤ _
  rw [PMF.bind_pure_decide_apply_true]
  have bound := PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton
    (s := {v : FixedBytes 64 | v.toList = pk.take 64})
    (fun a ha b hb => List.ofFn_inj.mp (ha.trans hb.symm))
  have card : Fintype.card (FixedBytes 64) = 2 ^ 512 := by
    change Fintype.card (Fin 64 → Fin 256) = 2 ^ 512
    rw [show (512 : ℕ) = 8 * 64 by decide, pow_mul, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    rfl
  simpa only [card, Nat.cast_pow, Nat.cast_ofNat] using bound

/-- Under the actual seeded key-generation law on the finite ideal streams, the probability
of successful setup with the first 64 public-key bytes equal to its SHAKE256 hash is at most
`2⁻⁵¹²`. The random table widths are fixed before drawing the key-generation seed. -/
theorem uniformPrefixes_publicKeyPrefix_le (base : Xofs) (s : Level) {a b : ℕ}
    (ha : 8 * (32 + 320 * s.params.k) ≤ a) (hb : 64 ≤ b) :
    ((base.uniformPrefixes a b).bind fun H => H.keyExperiment s fun keys =>
      PMF.pure (decide (H.h256.readBytes keys.publicKey 64 = keys.publicKey.take 64))) true ≤
      (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  unfold Xofs.keyExperiment
  rw [PMF.bind_comm]
  apply PMF.bind_apply_le_on_support
  intro seed _
  let test (result : Option (List Byte × List Byte)) :=
    result.any fun p => decide (p.2 = p.1.take 64)
  have eq := congrArg (PMF.map test) (uniformPrefixes_publicKeyHash base s seed ha hb)
  simp only [pmf_norm] at eq
  have realize (H : Xofs) :
      PMF.pure (test ((H.keyGen s seed).map fun k =>
        (k.publicKey, H.h256.readBytes k.publicKey 64))) =
      (match H.keyGen s seed with
       | none => PMF.pure false
       | some k => PMF.pure (decide (H.h256.readBytes k.publicKey 64 = k.publicKey.take 64))) := by
    cases H.keyGen s seed <;> rfl
  have game := congrArg (base.uniformPrefixes a b).bind (funext realize)
  apply le_of_eq_of_le (congrArg (fun d : Game => d true) game.symm)
  change ((base.uniformPrefixes a b).map fun H => test ((H.keyGen s seed).map fun k =>
    (k.publicKey, H.h256.readBytes k.publicKey 64))) true ≤ _
  rw [eq]
  apply PMF.bind_apply_le_on_support
  intro H _
  cases H.keyGen s seed with
  | none => simp [test, PMF.map, Function.comp_def]
  | some k => exact uniform_hash_hit k.publicKey

end Cslib.Crypto.MLDSA.FIPS204

end

/-! ## Representative and commitment address overlap in the signed ML-DSA game -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability
open scoped ENNReal NNReal

/-- Raw SHAKE256 input of the first logged message whose 64-byte representative equals the
public-key hash. Comparing this input with the encoded public key tests for a collision. -/
def Xofs.matchingRepresentativeInput (H : Xofs) (pk : List Byte) (log : List Forgery) :
    Option (List Bool) :=
  let tr := H.h256.readBytes pk 64
  let addr (g : Forgery) := representativeInput tr (formattedMessage g)
  (log.find? fun g => H.h256.read (addr g) 64 == tr).map addr

/-- Equality of entire representative and commitment addresses implies that the search finds a
match in the log. This includes new signatures on a previously signed context and message. -/
theorem matchingRepresentativeInput_of_overlap (H : Xofs) (s : Level) (pk : List Byte)
    {log : List Forgery} {g : Forgery} (hg : g ∈ log) (formatted : List Bool)
    (w : Fin s.params.k → Fin 256 → ℤ)
    (overlap : representativeInput (H.h256.readBytes pk 64) formatted =
      commitmentInput s w (H.messageRepresentative pk (formattedMessage g))) :
    (H.matchingRepresentativeInput pk log).isSome := by
  let tr := H.h256.readBytes pk 64
  have ht : (Keccak.bytesToBitsLE tr).length = 512 := by
    rw [Keccak.length_bytesToBitsLE, show tr.length = 64 from H.h256.length_read ..]
  have same : Keccak.bytesToBitsLE tr = H.messageRepresentative pk (formattedMessage g) := by
    have h := congrArg (List.take 512) overlap
    rwa [representativeInput, ← ht, List.take_left, ht,
      ← length_messageRepresentative H pk (formattedMessage g), take_commitmentInput] at h
  have hash : H.h256.read (representativeInput tr (formattedMessage g)) 64 = tr :=
    (Keccak.bytesToBitsLE_injective same).symm
  simp only [Xofs.matchingRepresentativeInput, Option.isSome_map, List.isSome_find?]
  exact List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hash⟩

private theorem match_valid {H : Xofs} {pk : List Byte} {log : List Forgery} {y : List Bool}
    (hit : H.matchingRepresentativeInput pk log = some y) :
    H.h256.read y 64 = H.h256.readBytes pk 64 ∧
      (Keccak.bytesToBitsLE pk ≠ y ∨ H.h256.readBytes pk 64 = pk.take 64) := by
  let tr := H.h256.readBytes pk 64
  let addr (g : Forgery) := representativeInput tr (formattedMessage g)
  let sameHash (g : Forgery) := H.h256.read (addr g) 64 == tr
  change (log.find? sameHash).map addr = some y at hit
  obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨beq_iff_eq.mp (List.find?_some (p := sameHash) found),
    or_iff_not_imp_left.mpr fun h => ?_⟩
  have ht : (Keccak.bytesToBitsLE tr).length = 512 := by
    rw [Keccak.length_bytesToBitsLE, show tr.length = 64 from H.h256.length_read ..]
  have head := congrArg (List.take 512) (not_ne_iff.mp h)
  change _ = (Keccak.bytesToBitsLE tr ++ formattedMessage g).take 512 at head
  rw [← ht, List.take_left, ht, show (512 : ℕ) = 8 * 64 by decide,
    ← Keccak.bytesToBitsLE_take] at head
  exact (Keccak.bytesToBitsLE_injective head).symm

/-- In the actual retained-controller experiment, a match in any successful signing reply
costs at most the probability of the computed SHAKE256 collision plus `2⁻⁵¹²` for the entire
setup. The controller may choose its messages after coherent queries and earlier signing
replies. Both probabilities use the same raw oracles throughout the original capped game. -/
theorem QuantumSigningForger.matchingRepresentative_le (C : QuantumSigningForger) (base : Xofs)
    (s : Level) {a b : ℕ} (ha : 8 * (32 + 320 * s.params.k) ≤ a) (hb : 64 ≤ b) :
    let run (test : Xofs → List Byte → List Forgery → Bool) : Game :=
      (base.uniformPrefixes a b).bind fun H => H.keyExperiment s fun keys =>
        (C.transcript H s keys).map fun z => test H keys.publicKey z.2
    Game.succProbability (run fun H pk log => (H.matchingRepresentativeInput pk log).isSome) ≤
      Game.succProbability (run fun H pk log => (H.matchingRepresentativeInput pk log).any fun y =>
        decide (Keccak.bytesToBitsLE pk ≠ y ∧ H.h256.readBytes pk 64 = H.h256.read y 64)) +
        (2 ^ 512 : ℝ≥0)⁻¹ := by
  intro run
  refine le_trans ?_ (add_le_add le_rfl (Game.succProbability_le_iff_apply_true_le.mpr <| by
    simpa only [ENNReal.coe_inv (pow_ne_zero 512 (two_ne_zero : (2 : ℝ≥0) ≠ 0)), ENNReal.coe_pow,
      ENNReal.coe_ofNat] using uniformPrefixes_publicKeyPrefix_le base s ha hb))
  refine Game.succProbability_bind_le_add_on_support _ fun H _ => ?_
  unfold Xofs.keyExperiment
  refine Game.succProbability_bind_le_add_on_support _ fun seed _ => ?_
  cases H.keyGen s seed with
  | none => simp [Game.succProbability]
  | some keys =>
    by_cases eq : H.h256.readBytes keys.publicKey 64 = keys.publicKey.take 64
    · simp only [eq, decide_true, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
      exact (Game.succProbability_le_one _).trans le_add_self
    · simp only [eq, decide_false, Game.succProbability,
        PMF.pure_apply_of_ne false true (by decide), ENNReal.toNNReal_zero, add_zero]
      refine le_of_eq (congrArg (fun f => ((C.transcript H s keys).map f true).toNNReal)
        (funext fun z => ?_))
      cases h : H.matchingRepresentativeInput keys.publicKey z.2 with
      | none => rfl
      | some y =>
        obtain ⟨hash, distinct⟩ := match_valid h
        simp [distinct.resolve_right eq, hash]

end Cslib.Crypto.MLDSA.FIPS204

end

/-! ## Coherent key-only extraction with the FIPS 204 commitment digest -/

section

namespace Cslib.Crypto.MLDSA.FIPS204.QuantumKeyOnly

open Cslib.Probability Cslib.Quantum Turing Turing.MultiTapeTM OracleComp
open SharedDigest (GridPoint gridAddress)

variable (s : Level)

/-- One raw Algorithm 8 query word, returning all bits of its digest in little-endian order. -/
abbrev DigestTable := BitString s.commitmentInputBits → BitString (8 * digestBytes s)

/-- Read the digest at the literal FIPS word corresponding to a module product. An input
whose message representative has the wrong width is outside the verifier's interface. -/
def pointReply (H : DigestTable s) (p : ModuleSIS.SelfTarget.Point s.params.k 256 8380417) :
    FixedBytes (digestBytes s) :=
  if p.1.length = 512 then
    (Keccak.fixedBytesEquivBitsLE _).symm
      (H (BitString.ofList _ (commitmentInput s (highBitsVec s.params p.2) p.1)))
  else 0

private theorem pointReply_grid (H : DigestTable s) (p : GridPoint s) :
    pointReply s H (List.ofFn p.1, p.2.val) =
      (Keccak.fixedBytesEquivBitsLE _).symm (H (gridAddress s p)) := by
  simp only [pointReply, List.length_ofFn, ite_true]
  rfl

/-- On the full canonical grid the expanded random-oracle table has *independent*
coordinates, each with precisely the pushforward of a uniform digest through Algorithm 29.
This computes its joint law including the probability of exhaustion. -/
theorem expanded_grid_table_law :
    (PMF.uniformOfFintype (DigestTable s)).map (fun (H : DigestTable s) (p : GridPoint s) =>
      expandDigest s (pointReply s H (List.ofFn p.1, p.2.val))) =
        PMF.pi (fun _ : GridPoint s =>
          (PMF.uniformOfFintype (FixedBytes (digestBytes s))).map (expandDigest s)) := by
  classical
  let convertBytes := Equiv.piCongrRight fun _ : GridPoint s =>
    (Keccak.fixedBytesEquivBitsLE (digestBytes s)).symm
  calc
    _ = (PMF.uniformOfFintype (DigestTable s)).map
        (fun H (p : GridPoint s) =>
          expandDigest s ((Keccak.fixedBytesEquivBitsLE _).symm (H (gridAddress s p)))) := by
      apply congrArg (fun f : DigestTable s → GridPoint s → Option Poly =>
        (PMF.uniformOfFintype (DigestTable s)).map f)
      funext H p
      exact congrArg (expandDigest s) (pointReply_grid s H p)
    _ = _ := by
      rw [PMF.pi_map, PMF.pi_uniformOfFintype,
        ← PMF.uniformOfFintype_map_equiv convertBytes,
        ← PMF.uniformOfFintype_pi_map_comp_embedding
          (α := BitString (8 * digestBytes s)) (gridAddress s), PMF.map_comp, PMF.map_comp]
      rfl

/-- The oracle word involves neither truncation nor padding on a verifier input. Substituting
the SHAKE256 commitment-digest register yields FIPS 204 byte verification at the supplied
matrix `A`. -/
theorem verify_readDigestRegister_iff (bytes : List Byte) (A : PublicMatrix s) (f : Forgery) :
    interpret (m := Id) (pointReply s (Xofs.shake.readDigestRegister s))
      (SharedDigest.verify s bytes A f) = true ↔
      verifyWithExpansion s (fun _ => some A) bytes f.message f.context f.signature =
        some true := by
  rw [SharedDigest.interpret_verify_congr (m := Id) bytes A f _ (SharedDigest.shakeReply s)]
  · exact SharedDigest.verify_shakeReply_iff s bytes A f
  · intro p hp _
    funext i
    simp only [pointReply, hp, ite_true, Xofs.readDigestRegister_apply, Equiv.symm_apply_apply,
      BitString.ofFn_ofList (commitmentInput_length s _ hp), SharedDigest.shakeReply,
      commitmentDigest, Xofs.commitmentDigest, List.get_eq_getElem]
    exact (ExtendableOutput.getElem_read _ _ i.isLt).symm

/-- Full matrix response in row, column, coefficient, bit order. Twenty-three low bits
recover the entire canonical representative modulo the FIPS modulus. -/
def matrixRegister : PublicMatrix s ↪ BitString (s.params.k * s.params.ℓ * 256 * 23) where
  toFun A idx :=
    let (coeff, bit) := finProdFinEquiv.symm idx
    let (entry, degree) := finProdFinEquiv.symm coeff
    let (row, col) := finProdFinEquiv.symm entry
    (A row col degree).val.testBit bit.val
  inj' := by
    intro A B h
    funext row col degree
    have bound (z : ZMod 8380417) := (ZMod.val_lt z).trans (by decide : 8380417 < 2 ^ 23)
    apply ZMod.val_injective 8380417
    apply BitString.lowBits_injective_of_lt (bound _) (bound _)
    rw [BitString.lowBits_eq_ofFn, BitString.lowBits_eq_ofFn]
    congr 1
    funext bit
    simpa only [Equiv.symm_apply_apply] using congrFun h
      (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (row, col), degree), bit))

/-- Two native device interfaces act on one joint quantum state. The first query XORs a
commitment digest. The second XORs all matrix entries in row, column, coefficient, bit order.
Both interfaces support gates and measurements on the same active wires. -/
private noncomputable def handler {m : ℕ} (H : DigestTable s)
    (E : FixedBytes 32 → PublicMatrix s) :
    (DeviceOperation ⊕ DeviceOperation) × List Bool →
      StateT (DeviceState m Unit Unit) PMF (List Bool)
  | (.inl op, word) => deviceWordHandler H
      (fun p : Empty × List Bool => p.1.elim (C := StateT Unit PMF (Fin 0 → Bool))) (.inl op, word)
  | (.inr op, word) => deviceWordHandler
      (fun x => matrixRegister s (E ((Keccak.fixedBytesEquivBitsLE 32).symm x)))
      (fun p : Empty × List Bool => p.1.elim (C := StateT Unit PMF (Fin 0 → Bool))) (.inl op, word)

private noncomputable def initial (m : ℕ) : DeviceState m Unit Unit :=
  ⟨pureState (ket ((fun _ => false), ())), isDensityMatrix_pureState (norm_ket _), ()⟩

/-- The output begins with a framed bit-string message and framed context bits, followed
by the signature bits. Non-byte-aligned context or signature fields decode to a rejecting
empty signature. -/
def readForgery (out : List Bool) : Forgery :=
  let tail := dropDelimited out
  let ctx := undelimit tail
  let sig := dropDelimited tail
  if 8 ∣ ctx.length ∧ 8 ∣ sig.length then
    ⟨(bitsToFixedBytesBE (ctx.length / 8) ctx).toList, undelimit out,
      (bitsToFixedBytesBE (sig.length / 8) sig).toList⟩
  else ⟨[], [], []⟩

private theorem decodeBytes_encode (bytes : List Byte) :
    (bitsToFixedBytesBE bytes.length (bytesToBitsBE bytes)).toList = bytes := by
  let out := (bitsToFixedBytesBE bytes.length (bytesToBitsBE bytes)).toList
  have hl : out.length = bytes.length := FixedBytes.length_toList _
  have bits := bytesToBitsBE_bitsToFixedBytesBE bytes.length _ (length_bytesToBitsBE bytes)
  rcases lt_trichotomy out bytes with h | h | h
  · exact absurd (bits ▸ (bytesToBitsBE_lt_iff_lt hl).2 h) (lt_irrefl _)
  · exact h
  · exact absurd (bits ▸ (bytesToBitsBE_lt_iff_lt hl.symm).2 h) (lt_irrefl _)

/-- Every message, context and byte signature is representable by a controller output. -/
theorem readForgery_encoded (f : Forgery) :
    readForgery (delimit f.message ++ delimit (bytesToBitsBE f.context) ++
      bytesToBitsBE f.signature) = f := by
  obtain ⟨ctx, msg, sig⟩ := f
  rw [List.append_assoc]
  unfold readForgery
  dsimp only
  rw [dropDelimited_delimit_append, undelimit_delimit_append, dropDelimited_delimit_append,
    undelimit_delimit_append, length_bytesToBitsBE, length_bytesToBitsBE]
  have div (n : ℕ) : 8 * n / 8 = n := by omega
  simp only [dvd_mul_right, and_self, ite_true, Forgery.mk.injEq, true_and]
  constructor <;> rw [div, decodeBytes_encode]

/-- One retained finite classical machine, clock and active device width. Its output is
interpreted by `readForgery`. Private fair coins and quantum measurements may drive its
later gates or coherent queries. -/
structure Controller where
  /-- Number of work tapes. -/
  tapes : ℕ
  /-- Classical finite control numbered from zero. -/
  states : ℕ
  /-- The machine whose commands control the quantum device. -/
  machine : MultiTapePTM tapes Bool (Fin states) (DeviceOperation ⊕ DeviceOperation)
  /-- Maximum number of machine steps. -/
  clock : ℕ
  /-- Number of zero-initialized active qubits. -/
  qubits : ℕ

private noncomputable def output (C : Controller) (H : DigestTable s)
    (E : FixedBytes 32 → PublicMatrix s) (key : List Byte) : PMF Forgery :=
  (ProbOracleComp.runWith (handler s H E) (C.machine.runOracle C.clock (bytesToBitsBE key))
    (initial C.qubits)).map fun result => readForgery result.1

/-- Fixed-table verification after the native coherent run. -/
noncomputable def forgeryGame (C : Controller) (H : DigestTable s)
    (E : FixedBytes 32 → PublicMatrix s) (rho : FixedBytes 32) (t : Fin s.params.k → Poly) : Game :=
  let bytes := encodePublic s rho.toList t
  (output s C H E bytes).map fun f =>
    interpret (m := Id) (pointReply s H) (SharedDigest.verify s bytes (E rho) f)

/-- Check the canonical full product, shortness and expanded digest of a systematic witness. -/
def accepts (H : DigestTable s)
    (M : Matrix (Fin s.params.k) (Fin (s.params.k + s.params.ℓ + 1)) Poly)
    (y : List Bool × (Fin (s.params.k + s.params.ℓ + 1) → Fin 256 → ℤ)) : Bool :=
  let v := ModuleSIS.SelfTarget.product M y.2
  decide (y.1.length = 512 ∧ SharedDigest.OnCommitmentGrid s v) &&
    ModuleSIS.SelfTarget.accepts (expandDigest s) (compressedSelfTargetRadius s.params 13)
      y.2 (pointReply s H (y.1, v))

/-- Run the same controller once, then extract the message and short systematic witness from
its final word. Quantum registers are discarded only after its final output. -/
noncomputable def solver (C : Controller) (H : DigestTable s)
    (E : FixedBytes 32 → PublicMatrix s) (rho : FixedBytes 32) (t : Fin s.params.k → Poly) :
    PMF (List Bool × (Fin (s.params.k + s.params.ℓ + 1) → Fin 256 → ℤ)) :=
  let bytes := encodePublic s rho.toList t
  (output s C H E bytes).map (SharedDigest.extract s ⟨E rho, t⟩ bytes)

/-- Every accepted byte forgery yields a short witness whose last polynomial is Algorithm 29
of the same oracle digest at its systematic product. This is a straight-line bound for
each table and public key, without measuring, rewinding or resampling any coherent query. -/
theorem forgeryGame_le_solver (C : Controller) (H : DigestTable s)
    (E : FixedBytes 32 → PublicMatrix s) (rho : FixedBytes 32) (t : Fin s.params.k → Poly) :
    forgeryGame s C H E rho t true ≤ ((solver s C H E rho t).map
      (accepts s H (SharedDigest.systematic s (E rho) t))) true := by
  simp only [forgeryGame, solver, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  apply PMF.bind_apply_mono_on_support
  intro f _
  by_cases hv : interpret (m := Id) (pointReply s H)
      (SharedDigest.verify s (encodePublic s rho.toList t) (E rho) f) = true
  · have h := SharedDigest.accepts_extract_of_verify rho (E rho) t (pointReply s H) f hv
    simp [hv, accepts, h.1, h.2]
  · simp [Bool.eq_false_of_not_eq_true hv]

/-- Sample each entire oracle once. Key generation reads the matrix at the published seed,
and the controller continues with the same coherent table. Secrets and errors are sampled
coefficientwise from the Dilithium short law. -/
noncomputable def keyOnlyGame (C : Controller) : Game := do
  let s₁ ← MatrixOracle.shortVectorLaw s s.params.ℓ
  let s₂ ← MatrixOracle.shortVectorLaw s s.params.k
  let rho ← PMF.uniformOfFintype (FixedBytes 32)
  let E ← PMF.uniformOfFintype (FixedBytes 32 → PublicMatrix s)
  Quantum.RandomOracle.sample fun H =>
    forgeryGame s C H E rho (moduleSISMap (E rho) s₁ + s₂)

/-- On the challenge `(A,t)`, program the public seed to `A` in the fixed matrix table before
any coherent query. The device implements XOR against that whole updated function. -/
noncomputable def distinguisher (C : Controller)
    (challenge : PublicMatrix s × (Fin s.params.k → Poly)) : Game := do
  let rho ← PMF.uniformOfFintype (FixedBytes 32)
  let E ← PMF.uniformOfFintype (FixedBytes 32 → PublicMatrix s)
  Quantum.RandomOracle.sample fun H =>
    forgeryGame s C H (Function.update E rho challenge.1) rho challenge.2

/-- Programming an independent challenge matrix at the published seed gives exactly the
honest joint law, including the entire device's coherent access to the matrix function. -/
theorem keyOnlyGame_eq_real (C : Controller) :
    keyOnlyGame s C = (ModuleLWE.sampleLaw (MatrixOracle.shortVectorLaw s s.params.ℓ)
      (MatrixOracle.shortVectorLaw s s.params.k)).bind (distinguisher s C) := by
  have plant (s₁ : Fin s.params.ℓ → Poly) (s₂ : Fin s.params.k → Poly) (rho : FixedBytes 32) :=
    PMF.bind_uniformOfFintype_update rho (fun E : FixedBytes 32 → PublicMatrix s =>
      Quantum.RandomOracle.sample fun H : DigestTable s =>
        forgeryGame s C H E rho (moduleSISMap (E rho) s₁ + s₂))
  simp only [Function.update_self] at plant
  simp only [keyOnlyGame, ModuleLWE.sampleLaw, distinguisher, pmf_norm, plant]
  pmf_swap

/-- The self-target experiment receives the public systematic matrix. It publishes the public
bytes reconstructed from its two nonidentity blocks and runs one coherent controller with
the digest table shared by its final witness test. -/
noncomputable def digestSelfTargetGame (C : Controller)
    (M : Matrix (Fin s.params.k) (Fin (s.params.k + s.params.ℓ + 1)) Poly) : Game := do
  let pk := SharedDigest.fullKey s M
  let rho ← PMF.uniformOfFintype (FixedBytes 32)
  let E ← PMF.uniformOfFintype (FixedBytes 32 → PublicMatrix s)
  Quantum.RandomOracle.sample fun H : DigestTable s =>
    (solver s C H (Function.update E rho pk.A) rho pk.t).map (accepts s H M)

/-- Finite key-only bound with two coherent random oracles. The first term is the explicit
distinguisher's advantage on the short-secret Module-LWE and uniform challenge laws. The
second is its straight-line systematic solver's success with the byte-digest oracle and
Algorithm 29. Both reductions use independent ideal auxiliary tables. -/
theorem keyOnly_le_decision_add_digestSelfTarget (C : Controller) :
    let real := ModuleLWE.sampleLaw (MatrixOracle.shortVectorLaw s s.params.ℓ)
      (MatrixOracle.shortVectorLaw s s.params.k)
    let uniform := PMF.uniformOfFintype (PublicMatrix s × (Fin s.params.k → Poly))
    (keyOnlyGame s C).succProbability ≤
      Game.advantage (real.bind (distinguisher s C)) (uniform.bind (distinguisher s C)) +
        Game.succProbability ((SharedDigest.instances s).bind (digestSelfTargetGame s C)) := by
  let uniform := PMF.uniformOfFintype (PublicMatrix s × (Fin s.params.k → Poly))
  have h : (uniform.bind (distinguisher s C)) true ≤
      ((SharedDigest.instances s).bind (digestSelfTargetGame s C)) true := by
    simp only [uniform, ← PMF.uniformOfFintype_prod, SharedDigest.instances_eq_sample,
      distinguisher, digestSelfTargetGame, Quantum.RandomOracle.sample_eq, pmf_norm,
      SharedDigest.fullKey_systematic]
    iterate 5
      apply PMF.bind_apply_mono_on_support
      intro _ _
    rename_i A _ t _ rho _ E _ H _
    simpa only [Function.update_self] using
      forgeryGame_le_solver s C H (Function.update E rho A) rho t
  rw [keyOnlyGame_eq_real]
  exact (Game.succProbability_le_add_of_advantage_le
    (g₁ := uniform.bind (distinguisher s C)) le_rfl).trans
      (by rw [add_comm]; exact add_le_add le_rfl (Game.succProbability_mono h))

end Cslib.Crypto.MLDSA.FIPS204.QuantumKeyOnly

end
