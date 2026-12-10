# Crypto Subtree Guide

Local conventions for `CslibFrontier/Crypto/`. Read root [AGENTS.md](../../AGENTS.md),
[policy/statements.md](../../policy/statements.md), and [policy/taste.md](../../policy/taste.md)
first; see [probabilistic-workflows.md](../../manual/workflows/probabilistic-workflows.md) and
[choosing-models.md](../../manual/workflows/choosing-models.md). Paths below are under
`CslibFrontier/`.

## Canonical Spine (Use These — Do Not Duplicate)

- **Games, probabilities, negligibility:** Use `Crypto/Game.lean` (`Game.advantage`,
  `Game.Indistinguishable`, `Game.IndistinguishableWithError`), `Crypto/Game/CloseTo.lean`,
  `Crypto/Negligible.lean`, and `Languages/Probabilistic/Notation.lean` (`Pr[e]`, `$ᵗ α`).
  State advantages in `ℝ≥0` and standalone probabilities as `Pr[e] : ℝ`; keep exact hops as
  `ProbComp.eval G₁ = ProbComp.eval G₂` and keep `ℝ≥0∞` masses private.
- **Two-stage adversaries and LR games:** Use `Crypto/Computational/TwoStage.lean` (`TwoStage`,
  `TwoStage.IsPPT`, `MessagePair`, `lrExperiment`) rather than per-scheme wrappers or message-pair
  tuples.
- **Universal Composability (UC):** Build on `Crypto/Protocols/UC/{Execution,Emulation,Computational}.lean`
  (`Witness`, `EmulatesOn`) and `Crypto/Protocols/UC/WordInterface.lean` (`WordPort`,
  `WordInterface`, `WordInterface.toOracleCodec`). Normalize pull-step and execution goals via
  `uc_norm` (`Crypto/Protocols/UC/Norm.lean`); do not add per-file `local macro` normalizers.
- **Encodings, decoders, and oracle lowering:** Define domain objects (keys, ciphertexts,
  instances, transcripts, certificates, states) as documented `structure`s — never bare tuple
  `abbrev`s or `.1.2` projection chains. Generate encodings and decoders via `enc_structure`,
  `enc_inductive`, and `dec_structure` / `dec_inductive` / `dec_enc%` in
  `Computability/Machines/Turing/MultiTape/Encodings/{Structure,Inductive,Decoder/Commands}.lean`.
  Preserve encoded bitstrings with checked tests. Lower typed oracles via `OracleCodec`
  (`{Languages,Computability}/Probabilistic/Oracle/Codec.lean`) or `UC/WordInterface`.
- **Proof and runtime tactics:** Normalize via `pmf_norm` (`Languages/Probabilistic/Norm.lean`)
  and `runWith_norm` (`Languages/Probabilistic/Oracle/Norm.lean`); align draws/hops via
  `pmf_swap` / `pmf_hoist` (`Tactic/PMFSwap.lean`), `peel_binds` / `game_trans`
  (`Tactic/GameHop.lean`), and `supp_cases` (`Tactic/SuppCases.lean`); prove runtime/negligibility
  via `ppt` (`Tactic/PPT.lean`), `realize_ppt` (`Tactic/RealizePPT.lean`), and
  `Tactic/Negligible.lean`. Prefer `do` notation for sequential experiments.

## Security Theorems and Assumptions

- Write reductions, simulators, extractors, and hybrids as explicit programs with `IsPPTOn` /
  `IsOraclePPTOn` witnesses proved from the adversary's certificate; state asymptotic theorems
  before concrete bounds.
- Follow the [security-theorem policy](../../policy/statements.md#security-theorems) for
  [assumptions.md](../../manual/programs-crypto-and-probability/assumptions.md) categories and the
  `locator not verified` source check; validate with `scripts/check_hardness_assumptions.py` and
  `scripts/SecurityPremises.lean`.

## Module Hygiene

- **Ordinary imports by default:** prefer public lemmas or `@[expose]` over `import all`, keeping
  only documented companion/internal exceptions per
  [CONTRIBUTING.md](../../CONTRIBUTING.md#public-surface-under-the-module-system).
- **Minimal `public import`s:** demote proof-only imports to plain `import`.
- **Cohesive modules:** group coupled definitions, laws, and PPT witnesses; avoid micro-file
  sprawl and empty re-export facades.
- **Frozen manual pages:** do not edit frozen chapters under
  `manual/programs-crypto-and-probability/`; update only maintained registries (`assumptions.md`,
  `manual/sources.md`, `results/`).
