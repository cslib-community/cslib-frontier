# Crypto Subtree Guide

Local rules for `CslibFrontier/Crypto/`. Read [AGENTS.md](../../AGENTS.md),
[statements](../../policy/statements.md), [taste](../../policy/taste.md),
[probabilistic workflows](../../manual/workflows/probabilistic-workflows.md),
[choosing models](../../manual/workflows/choosing-models.md), and trap cards
[crypto](../../review/rubrics/traps/crypto-and-concrete-security.md) /
[UC/MPC](../../review/rubrics/traps/uc-mpc-and-protocols.md).

## Single-Def Rule & Core Spine

Every core primitive has ONE canonical spine below; import and instantiate it (`OracleCodec` /
`WordInterface`), no parallel games or custom `Advantage`.

- **Games:** `Game.lean` (`Game.advantage`, `Game.Indistinguishable`), `Game/CloseTo.lean`,
  `Negligible.lean`, `Languages/Probabilistic/Notation.lean` (`Pr[e]`, `$ᵗ α`),
  `Computational/TwoStage.lean` (`TwoStage`, `MessagePair`, `lrExperiment`). Advantages in `ℝ≥0`,
  probs in `ℝ`, hops via `ProbComp.eval`, `ℝ≥0∞` private.
- **UC:** `Protocols/UC/{Execution,Emulation,Computational,WordInterface,Norm}.lean` (`Witness`,
  `EmulatesOn`, `WordInterface`, `uc_norm`).
- **Tactics:** `structure` + `enc_structure`/`dec_structure` (no `.1.2`), `OracleCodec`,
  `pmf_norm`, `runWith_norm`, `pmf_swap`/`pmf_hoist`, `peel_binds`/`game_trans`, `supp_cases`,
  `ppt`/`realize_ppt`, `negligible`, `do`.

## Canonical Primitive Games Index

Under `CslibFrontier/Crypto/Computational/` unless prefixed `Languages/`, `Protocols/`, or `Primitives/`.

| Primitive | Canonical module | Canonical declarations |
|---|---|---|
| `NonceAEAD` | `Encryption/NonceBased{,/Basic}.lean` | `NonceCipher`, `INDCPA`, `INDCPAAD`, `INTCTXT`, `CiphertextIntegrity`, `AEAD`, `AE`, `MRAE`, `CMT1`, `CMT4` |
| `KEM` | `Encryption/{KEM,Hybrid,Hybrid/CCA}.lean` | `KEM`, `cpaExperiment`, `KEMINDCPA`, `kemCCARealGame`/`kemCCAIdealGame` |
| `PKE` | `Encryption/{Scheme,Basic,PublicKeyCPA,CCA}.lean` | `PKE`, `cpaExperiment`, `INDCPAOn`/`WordINDCPA`, `WordINDCPAOracle`, `INDCCA2On`/`WordINDCCA2` |
| `Signature` | `{Signature,WordSignature,Signature/{Scheme,VerificationQueries}}.lean` | `Signature.Scheme`, `SignatureScheme.EUFCMA`, `WordSignatureScheme.{EUFCMA,SUFCMA}` |
| `MAC` | `MAC.lean` | `MACScheme.{EUFCMA,SUFCMA}`, `NonceMACScheme.{SUFCMA,EUFCMA}` |
| `PRF` | `PseudorandomFunction.lean` | `prfRealGame`, `prfIdealGame`, `PseudorandomFunctionOver`, `PseudorandomFunction` |
| `PRP` | `PseudorandomPermutation.lean` | `BlockCipher`, `PRP`, `StrongPRP` |
| `PRG` | `PseudorandomGenerator.lean` (`Primitives/PRG/Game.lean`) | `PseudorandomGenerator`, `PRG.wordFamily`, `PRG.Family.Secure` |
| `CRHF` | `CollisionResistant.lean` | `CollisionResistantForOn`, `CollisionResistantOn`, `CollisionResistant`, `HashFamily` |
| `KDF` | `KeyDerivation.lean` | `KeyDerivation.{realGame,idealGame,Secure}` |
| `RO` | `Languages/Probabilistic/RandomOracle.lean`; `Protocols/UC/Functionality/RandomOracle.lean` | `RandomOracle.answer`, `memoize`; `UC.fro`, `UC.froDyadic` |
| `G_RO` | `Protocols/UC/{GlobalSetup,Constructions/UCGlobalSetup/GlobalRO}.lean` | `UC.gRO`, `UC.GlobalSetup`, `GlobalExec`, `GRealizes` |

## Quick Map

1. **AEAD/SIV/chunked:** `NonceCipher` (`NonceBased/Basic.lean` zero-TM; spine `NonceBased.lean`) -> `AE`/`MRAE`/`CMT1`/`CMT4`/`AEAD`.
2. **KEM/HPKE/PQ:** `KEM` + `KEMINDCPA`/`kemCCARealGame` + `KeyDerivation.Secure`.
3. **Sig/MAC/hash:** `WordSignatureScheme` / `MACScheme` / `NonceMACScheme` / `CollisionResistantOn`.
4. **ROM/UC:** `RandomOracle.answer` or `UC.fro` (local) / `UC.gRO`, `UC.GlobalSetup` (global).

## Security & Hygiene

- Explicit reductions/simulators (`IsPPTOn`/`IsOraclePPTOn`), scaling families only (no asymptotic
  hardness on fixed-width/curve types or `encUnit`; [statements](../../policy/statements.md#security-theorems)).
  Register in [assumptions](../../manual/programs-crypto-and-probability/assumptions.md); run
  `check_hardness_assumptions.py` + `check_security_premises.py`.
- Minimal `public import`s, no `import all`; edit registries only.
