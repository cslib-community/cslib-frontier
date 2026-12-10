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
  State named advantages in `ℝ≥0` and standalone probabilities as `Pr[e] : ℝ`; keep exact hops as
  `ProbComp.eval G₁ = ProbComp.eval G₂` and keep `ℝ≥0∞` masses private.
- **Two-stage adversaries and LR games:** Use `Crypto/Computational/TwoStage.lean` (`TwoStage`,
  `TwoStage.IsPPT`, `MessagePair`, `lrExperiment`) instead of per-scheme adversary wrappers or bare
  message-pair tuples.
- **Universal Composability (UC):** Build on `Crypto/Protocols/UC/{Execution,Emulation,Computational}.lean`
  (`Witness`, `EmulatesOn`) and `Crypto/Protocols/UC/WordInterface.lean` (`WordPort`,
  `WordInterface`, `WordInterface.toOracleCodec`). Normalize pull-step and execution goals with
  `uc_norm` (`Crypto/Protocols/UC/Norm.lean`); do not add per-file `local macro` normalizers.
- **Encodings, decoders, and oracle lowering:** Model domain objects (keys, ciphertexts,
  instances, transcripts, certificates, states) as documented `structure`s — never bare tuple
  `abbrev`s or `.1.2` projection chains. Generate encodings and decoders via `enc_structure`,
  `enc_inductive`, and `dec_structure` / `dec_inductive` / `dec_enc%` in
  `Computability/Machines/Turing/MultiTape/Encodings/{Structure,Inductive,Decoder/Commands}.lean`.
  Preserve encoded bitstrings on refactors with checked tests. Lower typed oracles via
  `OracleCodec` (`{Languages,Computability}/Probabilistic/Oracle/Codec.lean`) or `UC/WordInterface`
  rather than parallel word-wrapper stacks.
- **Proof and runtime tactics:** Normalize via `pmf_norm` (`Languages/Probabilistic/Norm.lean`)
  and `runWith_norm` (`Languages/Probabilistic/Oracle/Norm.lean`); align draws and hops via
  `pmf_swap` / `pmf_hoist` (`Tactic/PMFSwap.lean`), `peel_binds` / `game_trans`
  (`Tactic/GameHop.lean`), and `supp_cases` (`Tactic/SuppCases.lean`); prove runtime and
  negligibility via `ppt` (`Tactic/PPT.lean`), `realize_ppt` (`Tactic/RealizePPT.lean`), and
  `Tactic/Negligible.lean`. Prefer `do` notation for sequential probabilistic statements.

## Security Theorems and Assumptions

- Write reductions, simulators, extractors, and hybrids as explicit programs, prove
  `IsPPTOn` / `IsOraclePPTOn` witnesses from the adversary's certificate, and state asymptotic
  theorems before concrete bound lemmas.
- Never assume properties of proof-constructed objects, accept caller-supplied reductions or
  simulators, idealize construction algorithms, or ship a stand-in under a cited headline.
- Register named hardness assumptions in
  [assumptions.md](../../manual/programs-crypto-and-probability/assumptions.md) with verified
  locators; check with `scripts/check_hardness_assumptions.py` and `scripts/SecurityPremises.lean`.

## Module Hygiene

- **No `import all`** in library code; expose explicit definitions or lemmas instead.
- **Minimal `public import`s:** demote proof-only imports to plain `import`.
- **Cohesive modules:** group coupled definitions, laws, and PPT witnesses; avoid micro-file
  sprawl and empty re-export facades.
- **Frozen manual pages:** do not edit frozen chapters under
  `manual/programs-crypto-and-probability/`; update only maintained registries (`assumptions.md`,
  `manual/sources.md`, `results/`).
