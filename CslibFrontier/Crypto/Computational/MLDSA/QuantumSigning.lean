/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Handler
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204NTT
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204Signing
public import CslibFrontier.Crypto.Computational.MLDSA.RandomXof
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive quantum queries, matrix-prefix programming, and random-XOF coverage for ML-DSA signing

* **Uniform Module-SIS matrix in a seeded signing experiment**: [FIPS 204][NISTFIPS204], Algorithm
  6 derives the matrix address from a separate SHAKE256 seed expansion. Conditional on that
  expansion, installing an external uniform matrix in the SHAKE128 prefixes preserves the joint law
  of the raw oracle, both generated keys and the matrix recovered from the published bytes. Both
  experiments retain key-generation errors.
  `succProbability_forgery_le_newDigest_add_collision_add_msis` bounds the full classical
  strong-forgery event in this matrix-prefix experiment. It leaves successes on a new digest as one
  event and computes a SHAKE256 collision or a short vector on the supplied uniform matrix for the
  remaining successes. All signing queries and direct reads of either XOF share these streams. The
  fresh-digest probability, the ambient XOF distribution and the solver's resource costs remain to
  be bounded for an end-to-end result.
* **Adaptive quantum queries and classical FIPS 204 signing**: The adversary receives the generated
  public bytes and controls one persistent quantum register. Its elementary gates, coherent XOR
  queries, single-wire measurements and classical requests for hedged signatures may depend on
  previous replies. The two raw XOFs used by the device are also used by [FIPS 204][NISTFIPS204],
  Algorithms 2, 3, 6, 7 and 8. This is the measured-signing access convention of
  [Dilithium v3.1][BaiEtAl2021Dilithium], §6.2, equation (6).
* **Finite random-oracle coverage of the Appendix C capped game**: The implementation of
  [FIPS 204][NISTFIPS204], Algorithms 2, 3 and 6–8, selects the minimum permitted Appendix C caps
  on signing and rejection sampling. It allows 814 signing attempts and up to 894 bytes for
  RejNTTPoly, 481 for RejBoundedPoly and 221 for SampleInBall. For this choice, a fixed message
  budget suffices to cover every raw read, including hashing the public key and the framed external
  bit-string message.
-/

public section

/-! ## The uniform Module-SIS matrix in a seeded ML-DSA signing experiment -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability

private theorem matrix_of_programmed_keyGen (H : Xofs) (s : Level) (seed : FixedBytes 32)
    (t : MatrixPrefixes s) (A : PublicMatrix s) (keys : KeyPair) :
    let rho := (H.expandKeySeed s seed).take 32
    let G := H.withMatrixPrefixes s rho (programMatrixPrefixes s t A)
    G.keyGen s seed = some keys → G.expandA s (keys.publicKey.take 32) = some A := by
  intro rho G hk
  have seedEq : keys.publicKey.take 32 = rho := by
    simpa only [rho, G, Xofs.expandKeySeed, Xofs.withMatrixPrefixes_h256] using
      publicSeed_of_keyGen (H := G) hk
  obtain ⟨_, sk, _, hpk, _, _⟩ := privateKey_of_keyGen hk
  have present : G.expandA s rho = some sk.A := by rwa [← seedEq, hpk, take_encodePublic]
  rw [seedEq]
  dsimp only [G] at present ⊢
  rw [expandA_programMatrixPrefixes] at present ⊢
  cases hm : (H.withMatrixPrefixes s rho t).expandA s rho with
  | none => simp [hm] at present
  | some _ => rfl

/-- Draw an external uniform coefficient matrix and program the literal SHAKE128 matrix
addresses derived by Algorithm 6. The joint law of the entire XOF, both byte keys and the
external matrix agrees with running key generation on fresh matrix prefixes and recovering
the matrix from its published seed. All remaining streams are fixed in both experiments. -/
theorem uniform_keyGen_programMatrixPrefixes (H : Xofs) (s : Level) (seed : FixedBytes 32) :
    let rho := (H.expandKeySeed s seed).take 32
    (PMF.uniformOfFintype (MatrixPrefixes s × PublicMatrix s)).map (fun (t, A) =>
      let G := H.withMatrixPrefixes s rho (programMatrixPrefixes s t A)
      (G, (G.keyGen s seed).map fun keys => (A, keys))) =
    (PMF.uniformOfFintype (MatrixPrefixes s)).map (fun t =>
      let G := H.withMatrixPrefixes s rho t
      (G, do
        let keys ← G.keyGen s seed
        let A ← G.expandA s (keys.publicKey.take 32)
        return (A, keys))) := by
  intro rho
  let read (G : Xofs) : Option (PublicMatrix s × KeyPair) := do
    let keys ← G.keyGen s seed
    let A ← G.expandA s (keys.publicKey.take 32)
    return (A, keys)
  have eq := congrArg (PMF.map fun z : Xofs × Option (PublicMatrix s) => (z.1, read z.1))
    (uniform_expandA_programMatrixPrefixes H s rho)
  rw [PMF.map_comp, PMF.map_comp] at eq
  refine Eq.trans (congrArg (PMF.map · _) (funext fun ⟨t, A⟩ => ?_)) eq
  let G := H.withMatrixPrefixes s rho (programMatrixPrefixes s t A)
  cases hk : G.keyGen s seed with
  | none => simp [G, read, hk]
  | some keys =>
    have hm : G.expandA s (keys.publicKey.take 32) = some A :=
      matrix_of_programmed_keyGen H s seed t A keys hk
    simp [G, read, hk, hm]

/-- Public data used to check a final forgery after the signed execution. -/
structure SignedMatrixTrial (s : Level) where
  /-- Shared raw SHAKE128 and SHAKE256 oracles. -/
  xofs : Xofs
  /-- Matrix at the seed in the public key. -/
  matrix : PublicMatrix s
  /-- Actual encoded public key. -/
  publicKey : List Byte
  /-- Output of the signing forger. -/
  forgery : Forgery
  /-- Successful responses returned by the signer, with their original messages and contexts. -/
  log : List Forgery

/-- Public calls available to the adaptive classical adversary. XOF inputs are raw bit strings,
and the requested output length counts bytes. -/
inductive PublicQuery where
  /-- Request a hedged signature on this external context and message. -/
  | sign (request : SigningQuery)
  /-- Read the requested prefix at a raw SHAKE128 input. -/
  | shake128 (input : List Bool) (bytes : ℕ)
  /-- Read the requested prefix at a raw SHAKE256 input. -/
  | shake256 (input : List Bool) (bytes : ℕ)

/-- Signing may fail, while a raw XOF request returns the requested output bytes. -/
@[expose] def PublicQuery.Reply : PublicQuery → Type
  | .sign _ => Option (List Byte)
  | .shake128 .. | .shake256 .. => List Byte

/-- A classical forger gets the published bytes and can interleave signing, raw XOF reads
and private randomness. -/
abbrev ClassicalForger := List Byte → ProbOracleComp PublicQuery.Reply Forgery

/-- Answer direct reads from the same raw streams as the signer and verifier, forwarding
each signing call unchanged. -/
@[expose] def Xofs.answerPublicReads (H : Xofs) (adv : ClassicalForger) : SigningForger := fun pk =>
  ProbOracleComp.simulate (spec := PublicQuery.Reply) (fun
    | .sign q => ProbOracleComp.query q
    | .shake128 x n => pure (H.h128.read x n)
    | .shake256 x n => pure (H.h256.read x n)) (adv pk)

private def runAtSetup (s : Level) (adv : ClassicalForger)
    (z : Xofs × Option (PublicMatrix s × KeyPair)) : ProbComp (Option (SignedMatrixTrial s)) :=
  match z with
  | (_, none) => pure none
  | (G, some (A, keys)) => do
    let (f, log) ← G.runSigningForger s keys (G.answerPublicReads adv)
    return some ⟨G, A, keys.publicKey, f, log⟩

/-- Sample the seed and the SHAKE128 matrix prefixes at its derived public address. The
entire shared XOF and optional setup are retained for subsequent signing and public queries. -/
@[expose] noncomputable def matrixSetup (H : Xofs) (s : Level) :
    PMF (Xofs × Option (PublicMatrix s × KeyPair)) := do
  let seed ← PMF.uniformOfFintype (FixedBytes 32)
  let t ← PMF.uniformOfFintype (MatrixPrefixes s)
  let G := H.withMatrixPrefixes s ((H.expandKeySeed s seed).take 32) t
  let setup := do
    let keys ← G.keyGen s seed
    let A ← G.expandA s (keys.publicKey.take 32)
    return (A, keys)
  return (G, setup)

/-- Install the given coefficient matrix by programming the literal FIPS SHAKE128 addresses
before key generation. Draw all 32 seed bytes and the 894-byte prefixes explicitly. -/
def programmedMatrixSetup (H : Xofs) (s : Level) (A : PublicMatrix s) :
    ProbComp (Xofs × Option (PublicMatrix s × KeyPair)) := do
  let seed ← OracleComp.replicateFin 32 (ProbComp.unifFin 255)
  let t ← OracleComp.replicateFin s.params.k (OracleComp.replicateFin s.params.ℓ
    (OracleComp.replicateFin 894 (ProbComp.unifFin 255)))
  let G := H.withMatrixPrefixes s ((H.expandKeySeed s seed).take 32) (programMatrixPrefixes s t A)
  return (G, (G.keyGen s seed).map fun keys => (A, keys))

/-- Averaging over the supplied matrix reproduces the complete seeded setup, including errors. -/
theorem uniform_programmedMatrixSetup (H : Xofs) (s : Level) :
    (PMF.uniformOfFintype (PublicMatrix s)).bind
        (fun A => (programmedMatrixSetup H s A).eval) = matrixSetup H s := by
  simp only [programmedMatrixSetup, ProbComp.eval_bind, ProbComp.eval_replicateFin,
    ProbComp.eval_unifFin, PMF.pi_uniformOfFintype, ProbComp.eval_pure,
    matrixSetup, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.bind_comm (PMF.uniformOfFintype (PublicMatrix s))]
  refine congrArg ((PMF.uniformOfFintype (FixedBytes 32)).bind ·) (funext fun seed => ?_)
  have eq := uniform_keyGen_programMatrixPrefixes H s seed
  dsimp only at eq
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind] at eq
  simp only [PMF.map_comp, Function.comp_def] at eq
  exact (PMF.bind_comm _ _ _).trans eq

/-- Every successful programmed setup returns the supplied matrix at the published seed
and a key pair generated with its accompanying XOFs. SHAKE256 remains the original stream. -/
theorem keyGen_of_mem_programmedMatrixSetup {H G : Xofs} {s : Level} {A B : PublicMatrix s}
    {keys : KeyPair} (h : (G, some (B, keys)) ∈ (programmedMatrixSetup H s A).eval.support) :
    G.h256 = H.h256 ∧ B = A ∧ (∃ seed, G.keyGen s seed = some keys) ∧
      G.expandA s (keys.publicKey.take 32) = some A := by
  supp_cases h [programmedMatrixSetup] with ⟨seed, _, t, _, rfl, hk⟩
  let G := H.withMatrixPrefixes s ((H.expandKeySeed s seed).take 32) (programMatrixPrefixes s t A)
  cases hg : G.keyGen s seed with
  | none => simp [G, hg] at hk
  | some pair =>
    obtain ⟨hB, hkeys⟩ := (by simpa [G, hg] using hk : B = A ∧ keys = pair)
    subst B pair
    exact ⟨Xofs.withMatrixPrefixes_h256 .., rfl, ⟨seed, hg⟩,
      matrix_of_programmed_keyGen H s seed t A keys hg⟩

/-- Run the adaptive classical forger after sampling the actual random matrix prefixes. -/
noncomputable def signedMatrixTrial (H : Xofs) (s : Level) (adv : ClassicalForger) :
    PMF (Option (SignedMatrixTrial s)) :=
  (matrixSetup H s).bind fun z => (runAtSetup s adv z).eval

/-- Simulate the signed execution on an externally supplied coefficient matrix. -/
def programmedSigningTrial (H : Xofs) (s : Level) (adv : ClassicalForger) (A : PublicMatrix s) :
    ProbComp (Option (SignedMatrixTrial s)) := do
  let setup ← programmedMatrixSetup H s A
  runAtSetup s adv setup

/-- On a uniform Hermite right block, the program produces exactly the joint transcript law
of the seeded byte signer, including the raw XOFs, final forgery and all failed setups. -/
theorem eval_programmedSigningTrial (H : Xofs) (s : Level) (adv : ClassicalForger) :
    (PMF.uniformOfFintype (PublicMatrix s)).bind
        (fun A => (programmedSigningTrial H s adv A).eval) =
      signedMatrixTrial H s adv := by
  simp only [programmedSigningTrial, ProbComp.eval_bind, signedMatrixTrial,
    ← uniform_programmedMatrixSetup, PMF.bind_bind]

private def SignedMatrixTrial.extracted {s : Level} (u : SignedMatrixTrial s) :=
  u.xofs.extractLoggedDigest s u.publicKey u.matrix u.forgery u.log

/-- Recover the integer vector from an extracted MSIS witness; all other outcomes return zero. -/
def vectorOfTrial {s : Level} (result : Option (SignedMatrixTrial s)) :
    Fin (s.params.k + s.params.ℓ) → Fin s.params.n → ℤ :=
  match result.bind SignedMatrixTrial.extracted with
  | some (.msis v) => v
  | _ => 0

/-- The ordinary Module-SIS solver for the repeated-digest branch. It runs the signed
transcript on its given right block and returns the extracted integer vector. The fallback
zero vector fails the nonzero test in the source experiment. -/
def repeatedDigestMatrixSolver (H : Xofs) (s : Level) (adv : ClassicalForger) (A : PublicMatrix s) :
    ProbComp (Fin (s.params.k + s.params.ℓ) → Fin s.params.n → ℤ) :=
  vectorOfTrial <$> programmedSigningTrial H s adv A

/-- The strong chosen-message win event on the completed trial. -/
@[expose] def SignedMatrixTrial.wins {s : Level} (u : SignedMatrixTrial s) : Bool :=
  u.xofs.winsForgery s u.publicKey u.forgery u.log

/-- The full digest of the output is present in a successful signing reply. -/
@[expose] def SignedMatrixTrial.repeatsDigest {s : Level} (u : SignedMatrixTrial s) : Bool :=
  u.log.any fun g => g.signature.take (digestBytes s) == u.forgery.signature.take (digestBytes s)

/-- A strong forgery whose full digest is absent from the signing log. -/
@[expose] def SignedMatrixTrial.newDigestWin {s : Level} (u : SignedMatrixTrial s) : Bool :=
  u.wins && !u.repeatsDigest

/-- Run the log extractor and check its two raw inputs at the full FIPS digest length in the
same SHAKE256 oracle that answered verification and signing. -/
def SignedMatrixTrial.hashCollision {s : Level} (u : SignedMatrixTrial s) : Bool :=
  match u.extracted with
  | some (.collision x y) =>
    decide (x ≠ y ∧ u.xofs.h256.read x (digestBytes s) = u.xofs.h256.read y (digestBytes s))
  | _ => false

private theorem verified_programmedTrial {H : Xofs} {s : Level} {adv : ClassicalForger}
    {A : PublicMatrix s} {u : SignedMatrixTrial s}
    (hu : some u ∈ (programmedSigningTrial H s adv A).eval.support) :
    u.matrix = A ∧ u.xofs.expandA s (u.publicKey.take 32) = some A ∧
      ∀ f ∈ u.log, u.xofs.verify s u.publicKey f.message f.context f.signature = some true := by
  supp_cases hu [programmedSigningTrial] with ⟨⟨G, _ | ⟨B, keys⟩⟩, hs, h⟩
  · supp_cases h [runAtSetup]
  · obtain ⟨_, rfl, ⟨seed, hg⟩, hm⟩ := keyGen_of_mem_programmedMatrixSetup hs
    supp_cases h [runAtSetup, Option.some.injEq] with ⟨⟨f, log⟩, hr, rfl⟩
    rw [eval_runSigningForger] at hr
    exact ⟨rfl, hm, fun _ hf => verify_of_mem_signingTranscript hg hr hf⟩

/-- A fresh accepting byte triple either uses a new digest or the concrete log extractor
returns a raw collision or a short vector against the published matrix. -/
theorem SignedMatrixTrial.cases_of_win {s : Level} (u : SignedMatrixTrial s)
    (hm : u.xofs.expandA s (u.publicKey.take 32) = some u.matrix)
    (log : ∀ f ∈ u.log, u.xofs.verify s u.publicKey f.message f.context f.signature = some true)
    (win : u.wins) :
    u.newDigestWin ∨ u.hashCollision ∨ ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix u.matrix)
      (max (2 * (s.params.γ₁ - s.params.β)) (4 * s.params.γ₂ + 2)) (vectorOfTrial (some u)) := by
  by_cases rep : u.repeatsDigest
  · simp only [SignedMatrixTrial.wins, Xofs.winsForgery, Bool.and_eq_true, Bool.not_eq_true'] at win
    simp only [SignedMatrixTrial.repeatsDigest, List.any_eq_true, beq_iff_eq] at rep
    have verify : u.xofs.verify s u.publicKey u.forgery.message u.forgery.context
        u.forgery.signature = some true := by
      cases hv : u.xofs.verify s u.publicKey u.forgery.message u.forgery.context
        u.forgery.signature <;> simp_all
    obtain ⟨w, extracted, valid⟩ :=
      extractLoggedDigest_of_verifiedLog hm log (by simpa using win.2) rep verify
    cases w with
    | collision x y => exact .inr (.inl (by simpa [SignedMatrixTrial.hashCollision,
        SignedMatrixTrial.extracted, extracted, RepeatedDigestWitness.Valid] using valid))
    | msis v => exact .inr (.inr (by simpa [vectorOfTrial, SignedMatrixTrial.extracted,
        extracted, RepeatedDigestWitness.Valid] using valid))
  · exact .inl (by simp [SignedMatrixTrial.newDigestWin, win, rep])

/-- Average the three outcomes of `SignedMatrixTrial.cases_of_win` on a uniform right block.
Both the classical signing program and the retained quantum execution use this counting step. -/
theorem SignedMatrixTrial.bound_of_verifiedLog {s : Level}
    (run : PublicMatrix s → PMF (Option (SignedMatrixTrial s)))
    (verified : ∀ A u, some u ∈ (run A).support →
      u.matrix = A ∧ u.xofs.expandA s (u.publicKey.take 32) = some A ∧
      ∀ f ∈ u.log, u.xofs.verify s u.publicKey f.message f.context f.signature = some true) :
    let trial := (PMF.uniformOfFintype (PublicMatrix s)).bind run
    Game.succProbability (trial.map (·.any SignedMatrixTrial.wins)) ≤
      Game.succProbability (trial.map (·.any SignedMatrixTrial.newDigestWin)) +
      (Game.succProbability (trial.map (·.any SignedMatrixTrial.hashCollision)) +
        Game.succProbability ((PMF.uniformOfFintype (PublicMatrix s)).bind fun A =>
          (run A).map fun result => decide (ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A)
            (max (2 * (s.params.γ₁ - s.params.β)) (4 * s.params.γ₂ + 2))
            (vectorOfTrial result)))) := by
  dsimp only
  simp only [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal, PMF.map_bind]
  let U := PMF.uniformOfFintype (PublicMatrix s)
  let rest (r : Option (SignedMatrixTrial s)) := r.any fun u => u.wins && !u.newDigestWin
  refine le_trans ?_ (add_le_add le_rfl (?_ : (U.bind fun A => (run A).map rest) true ≤ _))
  · refine PMF.bind_apply_le_add_on_support _ true fun A _ => PMF.map_true_le_add _ fun
      | none, _, h => by simp at h
      | some u, _, h => by cases hn : u.newDigestWin <;> simp_all [rest]
  · refine PMF.bind_apply_le_add_on_support _ true fun A _ => PMF.map_true_le_add _ fun
      | none, _, h => by simp [rest] at h
      | some u, hr, h => by
        obtain ⟨rfl, hm, log⟩ := verified A u hr
        obtain ⟨hw, hn⟩ := Bool.and_eq_true_iff.mp (show u.wins && !u.newDigestWin from h)
        simpa only [Option.any_some, decide_eq_true_eq] using
          (u.cases_of_win hm log hw).resolve_left (by simpa using hn)

/-- In the experiment with fresh SHAKE128 matrix prefixes, bound the whole strong forgery
event by the remaining fresh-digest event, a computed SHAKE256 collision and success of an
explicit solver on a uniform Hermite Module-SIS matrix. All signing and public hash queries
are adaptive classical queries to the same streams. -/
theorem succProbability_forgery_le_newDigest_add_collision_add_msis (H : Xofs) (s : Level)
    (adv : ClassicalForger) :
    let trial := signedMatrixTrial H s adv
    Game.succProbability (trial.map (·.any SignedMatrixTrial.wins)) ≤
      Game.succProbability (trial.map (·.any SignedMatrixTrial.newDigestWin)) +
      (Game.succProbability (trial.map (·.any SignedMatrixTrial.hashCollision)) +
        Game.succProbability (ModuleSIS.hermiteExperiment
          (max (2 * (s.params.γ₁ - s.params.β)) (4 * s.params.γ₂ + 2))
          (repeatedDigestMatrixSolver H s adv)).eval) := by
  intro trial
  have h := SignedMatrixTrial.bound_of_verifiedLog
    (fun A => (programmedSigningTrial H s adv A).eval)
    (fun _ _ hu => verified_programmedTrial hu)
  simpa only [eval_programmedSigningTrial, ModuleSIS.hermiteExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform, repeatedDigestMatrixSolver, ProbComp.eval_map, PMF.bind_map,
    ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, trial, Function.comp_def] using h

end Cslib.Crypto.MLDSA.FIPS204

end

/-! ## Adaptive quantum queries and classical FIPS 204 signing -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability Cslib.Quantum

/-- An adaptive program runs elementary quantum instructions and asks for classical signatures.
The argument and XOR output registers fit alongside the stated number of work qubits. The only
initial classical input is the published key. -/
structure QuantumSigningForger where
  /-- Longest raw bit string addressable by a coherent query. -/
  addressBits : ℕ
  /-- Number of output bytes XORed by a coherent query. -/
  responseBytes : ℕ
  /-- Additional zero-initialized working qubits. -/
  workQubits : ℕ
  /-- Direct gates, coherent queries, measurements, classical signing calls and private coins. -/
  program : List Byte → ProbOracleComp (OracleSpec.sum
    (fun _ : DeviceRequest (addressBits + 2 + 8 * responseBytes + workQubits) Empty => List Bool)
    (fun _ : SigningQuery => Option (List Byte))) Forgery

namespace QuantumSigningForger

/-- Qubits occupied by the address, response and work registers of the forger. -/
abbrev Width (C : QuantumSigningForger) :=
  C.addressBits + 2 + 8 * C.responseBytes + C.workQubits

/-- State of the retained quantum registers between instructions and signing calls. -/
abbrev Device (C : QuantumSigningForger) := DeviceState (Width C) Unit Unit

/-- An adaptive program on the forger's quantum registers and classical signing service. -/
abbrev Program (C : QuantumSigningForger) := ProbOracleComp (OracleSpec.sum
  (fun _ : DeviceRequest (Width C) Empty => List Bool)
  (fun _ : SigningQuery => Option (List Byte)))

/-- The all-zero registers at the start of a native forgery experiment. -/
noncomputable abbrev initialDevice (C : QuantumSigningForger) : Device C :=
  ⟨pureState (ket ((fun _ => false), ())), isDensityMatrix_pureState (norm_ket _), ()⟩

/-- Combined quantum device state and classical signing transcript log. -/
abbrev State (C : QuantumSigningForger) := Device C × List Forgery

/-- Initial state of a native quantum signing execution: all-zero device and empty log. -/
@[expose] noncomputable def initial (C : QuantumSigningForger) : State C :=
  (C.initialDevice, [])

/-- Execute one coherent device instruction against `H` while preserving an arbitrary classical
side state `σ`. -/
@[expose] noncomputable def deviceCommand (C : QuantumSigningForger) (H : Xofs) {σ : Type}
    (cmd : DeviceRequest (Width C) Empty) : StateT (Device C × σ) PMF (List Bool) :=
  fun st => (deviceHandler (m := Width C) (κ := Unit)
      (H.queryTable C.addressBits C.responseBytes)
      (fun p : Empty × List Bool => p.1.elim (C := StateT Unit PMF (Fin 0 → Bool))) cmd st.1).map
      fun (reply, device) => (reply, device, st.2)

/-- Combined handler for a persistent quantum device and a stateful classical signing service.
The classical service changes its own state and leaves the quantum register untouched. -/
noncomputable abbrev statefulSigningCommands (C : QuantumSigningForger) {σ : Type}
    (raw : σ → Xofs) (sign : SigningQuery → σ → PMF (Option (List Byte) × σ)) :=
  OracleComp.sumHandler (m := StateT (Device C × σ) PMF)
    (spec₁ := fun _ : DeviceRequest (Width C) Empty => List Bool)
    (spec₂ := fun _ : SigningQuery => Option (List Byte))
    (fun cmd st => C.deviceCommand (raw st.2) cmd st)
    (fun q st => (sign q st.2).map fun (r, hist) => (r, st.1, hist))

/-- Oracle handler for the native quantum signing game against raw XOFs `H` and secret key `sk`. -/
@[expose] noncomputable def commands (C : QuantumSigningForger) (H : Xofs) (s : Level)
    (sk : List Byte) :=
  C.statefulSigningCommands (fun _ => H) (H.signingOracle s sk)

/-- The forger receives its classical replies and its conditional post-measurement state.
The final output and signing log are retained, and the residual device is discarded only
after the program terminates. -/
@[expose] noncomputable def transcript (C : QuantumSigningForger) (H : Xofs) (s : Level)
    (keys : KeyPair) : PMF (Forgery × List Forgery) :=
  (ProbOracleComp.runWith (C.commands H s keys.secretKey) (C.program keys.publicKey)
    C.initial).map fun (f, st) => (f, st.2)

/-- Every response in the log of a quantum execution passes the FIPS verifier, including
after coherent queries, measurements and subsequent adaptive signing requests. -/
theorem verify_of_mem_transcript (C : QuantumSigningForger) {H : Xofs} {s : Level}
    {seed : FixedBytes 32} {keys : KeyPair} {f g : Forgery} {log : List Forgery}
    (hg : H.keyGen s seed = some keys) (hr : (f, log) ∈ (C.transcript H s keys).support)
    (hmem : g ∈ log) : H.verify s keys.publicKey g.message g.context g.signature = some true := by
  obtain ⟨⟨out, st⟩, hst, eq⟩ := (PMF.mem_support_map_iff ..).mp hr
  cases eq
  let inv (st : State C) := ∀ g ∈ st.2,
    H.verify s keys.publicKey g.message g.context g.signature = some true
  suffices h : inv st from h _ hmem
  apply ProbOracleComp.runWith_invariant _ inv ?_ _ C.initial (by simp [initial, inv]) _ _ hst
  intro q current ih reply next hs
  dsimp only [inv] at ih ⊢
  cases q with
  | inl cmd =>
    rcases (PMF.mem_support_map_iff ..).mp hs with ⟨⟨_, _⟩, _, ⟨⟩⟩
    exact ih
  | inr sign =>
    rcases (PMF.mem_support_map_iff ..).mp hs with ⟨⟨_, _⟩, hs', ⟨⟩⟩
    exact signingOracle_preserves_verified hg sign current.2 ih hs'

/-- Strong forgery against seeded FIPS at a fixed pair of raw XOFs. The seed and all signing
hedges are random, and a failed setup loses. The parameter `H` may be the concrete FIPS sponges. -/
@[expose] noncomputable def forgeryGame (C : QuantumSigningForger) (H : Xofs) (s : Level) : Game :=
  H.keyExperiment s fun keys =>
    (C.transcript H s keys).map fun (f, log) => H.winsForgery s keys.publicKey f log

/-- The finite random-XOF experiment samples both tables once before the key seed, keeping
them fixed through the coherent execution and final FIPS verification. The sampled widths
can exceed the forger's register widths to cover the honest algorithm inputs and outputs. -/
@[expose] noncomputable def randomPrefixGame (C : QuantumSigningForger) (s : Level)
    (background : Xofs) (a bytes : ℕ) : Game :=
  (background.uniformPrefixes a bytes).bind fun H => C.forgeryGame H s

/-- Run the forger from a completed or failed matrix-setup outcome, packaging the final
transcript as a `SignedMatrixTrial`. -/
@[expose] noncomputable def runAtSetup (C : QuantumSigningForger) (s : Level)
    (z : Xofs × Option (PublicMatrix s × KeyPair)) : PMF (Option (SignedMatrixTrial s)) :=
  match z with
  | (_, none) => pure none
  | (H, some (A, keys)) => (C.transcript H s keys).map fun (f, log) =>
      some ⟨H, A, keys.publicKey, f, log⟩

/-- Program the SHAKE128 rows of the public matrix before running any of the forger's
quantum operations. The solver can run this experiment on an external coefficient matrix. -/
@[expose] noncomputable def programmedTrial (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) : PMF (Option (SignedMatrixTrial s)) := do
  let setup ← (programmedMatrixSetup H s A).eval
  C.runAtSetup s setup

/-- The comparison experiment samples the actual raw matrix prefixes at the derived seed and
recovers the optional matrix by reading the same XOF on the published key. -/
@[expose] noncomputable def matrixTrial (C : QuantumSigningForger) (s : Level) (H : Xofs) :
    PMF (Option (SignedMatrixTrial s)) := do
  let setup ← matrixSetup H s
  C.runAtSetup s setup

/-- Supplying a uniform matrix to the program preserves the joint distribution of the
forger's final output, complete successful signing history, raw XOFs, public key and matrix.
Arbitrary interleaving of coherent queries, measurements and signing requests is permitted. -/
theorem uniform_programmedTrial (C : QuantumSigningForger) (s : Level) (H : Xofs) :
    (PMF.uniformOfFintype (PublicMatrix s)).bind (fun A => C.programmedTrial s H A) =
      C.matrixTrial s H := by
  simp only [programmedTrial, matrixTrial, PMF.monad_bind_eq_bind, ← uniform_programmedMatrixSetup,
    PMF.bind_bind]

/-- The semantic output law of the quantum Hermite MSIS solver. It runs the adversary once
on its supplied matrix, then extracts the vector using only the final classical transcript. -/
@[expose] noncomputable def matrixSolver (C : QuantumSigningForger) (s : Level) (H : Xofs)
    (A : PublicMatrix s) : PMF (Fin (s.params.k + s.params.ℓ) → Fin s.params.n → ℤ) :=
  (C.programmedTrial s H A).map vectorOfTrial

/-- Every non-failing outcome of `programmedTrial` preserves the background SHAKE256 stream,
embeds the supplied matrix `A`, expands `A` from the published seed, and has a verified log. -/
theorem verified_programmedTrial (C : QuantumSigningForger) {H : Xofs} {s : Level}
    {A : PublicMatrix s} {u : SignedMatrixTrial s}
    (hu : some u ∈ (C.programmedTrial s H A).support) :
    u.xofs.h256 = H.h256 ∧ u.matrix = A ∧ u.xofs.expandA s (u.publicKey.take 32) = some A ∧
      ∀ f ∈ u.log, u.xofs.verify s u.publicKey f.message f.context f.signature = some true := by
  simp only [programmedTrial, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hu
  obtain ⟨⟨G, setup⟩, hs, h⟩ := hu
  cases setup with
  | none => simp [runAtSetup] at h
  | some pair =>
    obtain ⟨B, keys⟩ := pair
    obtain ⟨same, rfl, ⟨seed, hg⟩, hm⟩ := keyGen_of_mem_programmedMatrixSetup hs
    obtain ⟨⟨f, log⟩, hr, eq⟩ := (PMF.mem_support_map_iff ..).mp h
    simp only [Option.some.injEq] at eq
    subst u
    exact ⟨same, rfl, hm, fun _ hmem => C.verify_of_mem_transcript hg hr hmem⟩

/-- The full strong-forgery probability in the quantum matrix-prefix hybrid is bounded by
fresh-digest forgeries, computed SHAKE256 collisions and the explicit solver's success on
a uniform Hermite right block. Signing is classical and the two XOFs are coherently accessible
through the persistent device. This inequality concerns success probabilities at the given
register sizes. The fresh-digest bound and gate and query costs remain open. -/
theorem matrixTrial_forgery_le (C : QuantumSigningForger) (s : Level) (H : Xofs) :
    let trial := C.matrixTrial s H
    Game.succProbability (trial.map (·.any SignedMatrixTrial.wins)) ≤
      Game.succProbability (trial.map (·.any SignedMatrixTrial.newDigestWin)) +
      (Game.succProbability (trial.map (·.any SignedMatrixTrial.hashCollision)) +
        Game.succProbability ((PMF.uniformOfFintype (PublicMatrix s)).bind fun A =>
          (C.matrixSolver s H A).map fun v => decide (ModuleSIS.IsSolution
            (ModuleSIS.hermiteMatrix A) (max (2 * (s.params.γ₁ - s.params.β))
              (4 * s.params.γ₂ + 2)) v))) := by
  intro trial
  have h := SignedMatrixTrial.bound_of_verifiedLog (fun A => C.programmedTrial s H A)
    (fun _ _ hu => (C.verified_programmedTrial hu).2)
  simpa only [uniform_programmedTrial, matrixSolver, PMF.map_comp, Function.comp_def, trial] using h

end QuantumSigningForger

end Cslib.Crypto.MLDSA.FIPS204

end

/-! ## Finite random-oracle coverage of the Appendix C capped strong-forgery game -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability

/-- Bits needed to address every honest raw SHAKE input when external messages have at most
`m` bits. The two terms cover the encoded public key and the representative input with the
largest legal context (64 hash bytes, two framing bytes and 255 context bytes). -/
@[expose] def honestAddressBits (s : Level) (m : ℕ) : ℕ :=
  max (8 * (32 + 320 * s.params.k)) (8 * (64 + 2 + 255) + m)

private structure Agreement (H G : Xofs) (a b : ℕ) : Prop where
  shake128 : ∀ x, x.length ≤ a → ∀ n, n ≤ b → H.h128.read x n = G.h128.read x n
  shake256 : ∀ x, x.length ≤ a → ∀ n, n ≤ b → H.h256.read x n = G.h256.read x n

namespace Agreement

variable {H G : Xofs} {a b m : ℕ} {s : Level}

private theorem bytes256 (h : Agreement H G a b) {xs : List Byte} (hx : 8 * xs.length ≤ a)
    {n : ℕ} (hn : n ≤ b) : H.h256.readBytes xs n = G.h256.readBytes xs n :=
  h.shake256 _ (by simpa only [Keccak.length_bytesToBitsLE] using hx) n hn

private theorem fixedWidth (s : Level) : 8704 ≤ 8 * (32 + 320 * s.params.k) := by
  cases s <;> decide

private theorem fixedInputs (ha : honestAddressBits s m ≤ a) : 8704 ≤ a :=
  (fixedWidth s).trans ((le_max_left ..).trans ha)

private theorem matrix (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a) (hb : 894 ≤ b)
    {rho : List Byte} (hr : rho.length ≤ 32) : H.expandA s rho = G.expandA s rho := by
  have hfa := fixedInputs ha
  have raw (i j : Byte) :
      H.h128.readBytes (rho ++ [i, j]) 894 = G.h128.readBytes (rho ++ [i, j]) 894 :=
    h.shake128 _ (by
      simp only [Keccak.length_bytesToBitsLE, List.length_append, List.length_cons, List.length_nil]
      lia) _ hb
  simp only [Xofs.expandA, raw]; rfl

private theorem keyGen (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a) (hb : 894 ≤ b)
    (seed : FixedBytes 32) : H.keyGen s seed = G.keyGen s seed := by
  have af := fixedInputs ha
  have exp : H.expandKeySeed s seed = G.expandKeySeed s seed := h.bytes256
    (by
      simp only [List.length_append, FixedBytes.length_toList, List.length_cons, List.length_nil]
      lia)
    (by lia)
  set e := G.expandKeySeed s seed with he
  have secret (i : ℕ) :
      H.secretPoly s ((e.drop 32).take 64) i = G.secretPoly s ((e.drop 32).take 64) i :=
    congrArg _ (h.bytes256 (n := 481) (by
      simp only [nonceInput, List.length_append, List.length_take, List.length_cons,
        List.length_nil]
      lia) (by lia))
  have pk (t : Fin s.params.k → Poly) :
      H.h256.readBytes (encodePublic s (e.take 32) t) 64 =
        G.h256.readBytes (encodePublic s (e.take 32) t) 64 := by
    have := (le_max_left (8 * (32 + 320 * s.params.k)) _).trans ha
    refine h.bytes256 ?_ (by lia)
    simp only [length_encodePublic, List.length_take]
    lia
  simp only [Xofs.keyGen, Xofs.expandS, exp, ← he,
    h.matrix ha hb (rho := e.take 32) (by simp), secret, pk]

private theorem representative (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a)
    (hb : 894 ≤ b) {tr ctx : List Byte} {msg : List Bool} (ht : tr.length ≤ 64)
    (hc : ctx.length ≤ 255) (hm : msg.length ≤ m) :
    H.representativeFromTr tr (formatMessage msg ctx) =
      G.representativeFromTr tr (formatMessage msg ctx) := by
  unfold Xofs.representativeFromTr
  rw [h.shake256 _ _ 64 (by lia)]
  have := (le_max_right _ (8 * (64 + 2 + 255) + m)).trans ha
  simp only [representativeInput, formatMessage, List.length_append, Keccak.length_bytesToBitsLE,
    List.length_cons]
  lia

private theorem commitment (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a)
    (hb : 894 ≤ b) {μ : List Bool} (hm : μ.length = 512) (w : Fin s.params.k → Fin 256 → ℤ) :
    H.commitmentDigest s w μ = G.commitmentDigest s w μ :=
  h.shake256 _ (by
    rw [commitmentInput_length s w hm]
    exact le_trans (by cases s <;> decide) (fixedInputs ha)) _
    (le_trans (by cases s <;> decide) hb)

private theorem challenge (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a)
    (hb : 894 ≤ b) {d : List Byte} (hd : d.length ≤ digestBytes s) :
    H.sampleInBall s d = G.sampleInBall s d := by
  have := fixedInputs ha
  have : digestBytes s ≤ 64 := by cases s <;> decide
  exact congrArg _ (h.bytes256 (xs := d) (by lia)
    (n := 221) (by lia))

private theorem mask (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a)
    (hb : 894 ≤ b) {seed : List Byte} (hr : seed.length = 64) (κ : ℕ) :
    H.expandMask s seed κ = G.expandMask s seed κ := by
  have := fixedInputs ha
  have raw (i : ℕ) := h.bytes256 (xs := nonceInput seed i)
    (by
      simp only [nonceInput, List.length_append, hr, List.length_cons, List.length_nil]
      lia)
    ((show 32 * (s.params.γ₁.log2 + 1) ≤ 894 by cases s <;> decide).trans hb)
  simp only [Xofs.expandMask, raw]

private theorem attempt (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a)
    (hb : 894 ≤ b) (sk : PrivateKey s) (A : PublicMatrix s) {μ : List Bool} (hm : μ.length = 512)
    {seed : List Byte} (hr : seed.length = 64) :
    H.attempt s sk A μ seed = G.attempt s sk A μ seed := by
  funext κ
  simp only [Xofs.attempt, Xofs.attemptWithMask, h.mask ha hb hr, h.commitment ha hb hm,
    h.challenge ha hb (le_of_eq (length_commitmentDigest ..))]

private theorem signAttempts (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a)
    (hb : 894 ≤ b) (sk : PrivateKey s) (A : PublicMatrix s) {msg : List Bool}
    (hm : msg.length ≤ m) {ctx : List Byte} (hc : ctx.length ≤ 255) (rnd : FixedBytes 32)
    (ht : sk.tr.length ≤ 64) (hk : sk.key.length ≤ 32) :
    (let μ := H.representativeFromTr sk.tr (formatMessage msg ctx)
     H.attempt s sk A μ (H.h256.read (Keccak.bytesToBitsLE (sk.key ++ rnd.toList) ++ μ) 64)) =
    (let μ := G.representativeFromTr sk.tr (formatMessage msg ctx)
     G.attempt s sk A μ (G.h256.read (Keccak.bytesToBitsLE (sk.key ++ rnd.toList) ++ μ) 64)) := by
  dsimp only
  rw [h.representative ha hb ht hc hm]
  let μ := G.representativeFromTr sk.tr (formatMessage msg ctx)
  have len : μ.length = 512 := by
    simp only [μ, Xofs.representativeFromTr, Keccak.length_bytesToBitsLE, G.h256.length_read]
  have := fixedInputs ha
  rw [h.shake256 (Keccak.bytesToBitsLE (sk.key ++ rnd.toList) ++ μ)
    (by
      rw [List.length_append, Keccak.length_bytesToBitsLE, List.length_append,
        FixedBytes.length_toList, len]
      lia) 64 (by lia)]
  exact h.attempt ha hb sk A len (G.h256.length_read ..)

private theorem signInternal (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a)
    (hb : 894 ≤ b) (key : List Byte) {msg : List Bool} (hm : msg.length ≤ m)
    {ctx : List Byte} (hc : ctx.length ≤ 255) (rnd : FixedBytes 32) :
    H.signInternal s key (formatMessage msg ctx) rnd =
      G.signInternal s key (formatMessage msg ctx) rnd := by
  simp only [Xofs.signInternal_eq, Xofs.signingRetries]
  refine Option.bind_congr fun sk hsk => ?_
  obtain ⟨hr, hk, ht⟩ := lengths_of_decodePrivate hsk
  rw [h.matrix ha hb hr]
  exact Option.bind_congr fun A _ => congrArg (fun f => firstAccepted s.params.ℓ f 814 0)
    (h.signAttempts ha hb sk A hm hc rnd ht hk)

private theorem sign (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a)
    (hb : 894 ≤ b) (key : List Byte) {msg : List Bool} (hm : msg.length ≤ m)
    (ctx : List Byte) (rnd : FixedBytes 32) :
    H.sign s key msg ctx rnd = G.sign s key msg ctx rnd := by
  by_cases hc : ctx.length ≤ 255
  · simpa only [Xofs.sign, guard, hc, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some] using h.signInternal ha hb key hm hc rnd
  · simp [Xofs.sign, hc, guard]

private theorem verify (h : Agreement H G a b) (ha : honestAddressBits s m ≤ a)
    (hb : 894 ≤ b) (key : List Byte) {msg : List Bool} (hm : msg.length ≤ m)
    (ctx sig : List Byte) : H.verify s key msg ctx sig = G.verify s key msg ctx sig := by
  apply Xofs.verify_congr_of_reads
  · exact h.matrix ha hb (by simp)
  · exact fun _ hd => h.challenge ha hb hd.le
  · intro hc hk
    have hash := h.bytes256 (xs := key)
      (hk ▸ (le_max_left (8 * (32 + 320 * s.params.k)) _).trans ha) (n := 64) (by lia)
    simp only [Xofs.messageRepresentative, hash]
    exact h.representative ha hb (G.h256.length_read ..).le hc hm
  · exact h.commitment ha hb (length_messageRepresentative ..)

end Agreement

namespace QuantumSigningForger

/-- Every requested signing message and every possible final forgery message has at most
`m` bits. Device responses and private coins may determine both kinds of message. -/
@[expose] def MessagesFit (C : QuantumSigningForger) (m : ℕ) : Prop :=
  ∀ pk, ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => True)
    (fun q : SigningQuery => q.message.length ≤ m)) (C.program pk) ∧
    ∀ f ∈ OracleComp.support (C.program pk), f.message.length ≤ m

private theorem queryTable_eq (C : QuantumSigningForger) {H G : Xofs} {a b : ℕ}
    (h : Agreement H G a b) (ha : C.addressBits ≤ a) (hb : C.responseBytes ≤ b) :
    H.queryTable C.addressBits C.responseBytes = G.queryTable C.addressBits C.responseBytes :=
  Xofs.queryTable_congr (fun x hx => h.shake128 x (hx.trans ha) _ hb)
    (fun x hx => h.shake256 x (hx.trans ha) _ hb)

private theorem forgeryGame_eq (C : QuantumSigningForger) {m a b : ℕ} {s : Level}
    (fit : C.MessagesFit m) {H G : Xofs} (h : Agreement H G a b)
    (hc : C.addressBits ≤ a) (hd : C.responseBytes ≤ b)
    (ha : honestAddressBits s m ≤ a) (hb : 894 ≤ b) : C.forgeryGame H s = C.forgeryGame G s := by
  have run (keys : KeyPair) :
      ProbOracleComp.runWith (C.commands H s keys.secretKey) (C.program keys.publicKey) C.initial =
      ProbOracleComp.runWith (C.commands G s keys.secretKey) (C.program keys.publicKey)
        C.initial := by
    simp only [ProbOracleComp.runWith_eq_run_interpret]
    refine congrArg (fun z : StateT (State C) PMF _ => z.run C.initial)
      (OracleComp.QueriesSatisfy.interpret_congr (fit keys.publicKey).1 fun q hq => ?_)
    rcases q with n | dev | req
    · rfl
    · funext st
      simp only [OracleComp.sumHandler, commands, deviceCommand, C.queryTable_eq h hc hd]
    · funext st
      change ((H.signingOracle s keys.secretKey req st.2).map _) =
        ((G.signingOracle s keys.secretKey req st.2).map _)
      simp only [Xofs.signingOracle_eq, h.sign ha hb keys.secretKey hq]
  unfold forgeryGame Xofs.keyExperiment
  congr 1
  funext seed
  rw [h.keyGen ha hb seed]
  cases G.keyGen s seed with
  | none => rfl
  | some keys =>
    simp only [transcript, run, pmf_norm]
    apply PMF.map_congr_on_support
    rintro ⟨f, st⟩ hr
    simp only [Xofs.winsForgery,
      h.verify ha hb _ ((fit keys.publicKey).2 f (ProbOracleComp.mem_support_of_mem _ hr))]

private def cellEmbedding {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    Xofs.RawWord a × Fin b ↪ Xofs.RawWord A × Fin B :=
  (Function.Embedding.sigmaMap (β := fun i : Fin (a + 1) => BitString i.val)
    (β' := fun i : Fin (A + 1) => BitString i.val) (Fin.castLEEmb (Nat.succ_le_succ ha))
    (fun _ => Function.Embedding.refl _)).prodMap (Fin.castLEEmb hb)

private theorem read_restrict {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (t : Xofs.PrefixTable A B) (lo hi : ExtendableOutput) (x : List Bool) (hx : x.length ≤ a)
    (n : ℕ) (hn : n ≤ b) :
    (Xofs.installPrefixTable lo (fun i => t (cellEmbedding ha hb i))).read x n =
      (Xofs.installPrefixTable hi t).read x n := by
  refine List.ext_getElem (by simp only [ExtendableOutput.length_read]) fun i hlen _ => ?_
  have hin : i < n := by simpa only [ExtendableOutput.length_read] using hlen
  rw [ExtendableOutput.getElem_read _ _ hin, ExtendableOutput.getElem_read _ _ hin]
  simp only [Xofs.byteAt_installPrefixTable, hx, hx.trans ha, hin.trans_le hn,
    (hin.trans_le hn).trans_le hb, and_self, ↓reduceDIte]
  rfl

private theorem restrict_game {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (lo hi : Xofs) (play : Xofs → Game)
    (congr : ∀ H G, Agreement H G a b → play H = play G) :
    (lo.uniformPrefixes a b).bind play = (hi.uniformPrefixes A B).bind play := by
  classical
  have unif : (PMF.uniformOfFintype (Xofs.PrefixTable A B)).map
      (fun t i => t (cellEmbedding ha hb i)) =
      PMF.uniformOfFintype (Xofs.PrefixTable a b) :=
    PMF.uniformOfFintype_pi_map_comp_embedding (cellEmbedding ha hb)
  rw [Xofs.uniformPrefixes_eq_independentTables, Xofs.uniformPrefixes_eq_independentTables]
  simp only [pmf_norm, ← unif]
  refine congrArg _ (funext fun t₂ => congrArg _ (funext fun t₁ => congr _ _
    ⟨read_restrict ha hb t₁ lo.h128 hi.h128, read_restrict ha hb t₂ lo.h256 hi.h256⟩))

/-- The Appendix C capped strong-forgery game has the same law at every larger address or
output width and for every background outside the sampled SHAKE streams. The smaller widths
cover the coherent register, the message budget and the selected minimum permitted caps.
Both widths and the resource budget are fixed before key generation. -/
theorem randomPrefixGame_stable (C : QuantumSigningForger) (s : Level) {m a b A B : ℕ}
    (fit : C.MessagesFit m) (ha : max C.addressBits (honestAddressBits s m) ≤ a)
    (hb : max C.responseBytes 894 ≤ b) (ha' : a ≤ A) (hb' : b ≤ B) (lo hi : Xofs) :
    C.randomPrefixGame s lo a b = C.randomPrefixGame s hi A B := by
  exact restrict_game ha' hb' lo hi (fun H => C.forgeryGame H s)
    fun _ _ h => C.forgeryGame_eq fit h ((le_max_left ..).trans ha) ((le_max_left ..).trans hb)
      ((le_max_right ..).trans ha) ((le_max_right ..).trans hb)

end QuantumSigningForger

end Cslib.Crypto.MLDSA.FIPS204

end
