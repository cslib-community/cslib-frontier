# Statements and definitions

This file is part of the project instructions. [AGENTS.md](../AGENTS.md) states the rules in
brief and says when to read this file; the full text here governs the details.

## New statements and definitions

When a declaration claims to formalize a cited result, give its precise source version and locator
and map the source claim to Lean: quantifiers, hypotheses, models, encodings and resource
conventions. An accurate paraphrase is sufficient; identify material differences or weaker scope.
Reviewers check the primary source and mapping. Verify quotations and locators against the source
itself; invented or misattributed ones block approval. New mathematics and new proof ideas need no
source; label them original without implying that a cited endpoint was proved.

Reviewers may ask for checked examples where a new definition holds and where it fails when it
could be vacuous or trivially satisfied. When a new problem set, game, predicate, construction or
transcribed algorithm has subtle model boundaries (self-loops or parallel edges in a multigraph, an
asymmetric matrix where transpose conventions differ, repeated or malformed oracle queries), add a
checked witness to the tests that exercises the boundary, so that an off-by-one guard, transposed
convention or unintended restriction fails elaboration.

Search for existing notions before adding public definitions; reuse or extend them when they
express the intended mathematics, and explain a parallel notion. Syntactic similarity is a prompt
to inspect reuse, not proof that models should be identified. Generalize only when it improves
concrete clients without obscuring semantics or making inference and usage harder.

### Faithful headlines

A *headline* is a theorem presented as a cited result or as the property its name advertises
("security", "soundness", "hardness", "proof of knowledge", "is PPT"), whether by its name, its
docstring, its module documentation, a manual page, a PR title or a
[results inventory](../results/README.md) entry. Lean checks proofs, not whether a statement says what
its presentation claims, so this is the part of a change that review exists to check.

1. **A headline states the result it names.** For a cited result, its quantifiers, hypotheses,
   model, admitted adversaries or inputs, resource conventions and conclusion match the source,
   apart from deviations that the docstring names and that review accepts as the same theorem in a
   different formal setting (for example, the library's two-world advantage in place of the
   source's `|Pr[b' = b] - 1/2|`, with the factor of two carried through). Original mathematics
   and internal infrastructure need no source; their names, docstrings and PR titles state their
   actual hypotheses and scope, and do not imply that a cited endpoint was proved.
2. **Disclosure does not license a weaker headline.** A result is a *stand-in* when it assumes a
   step of the cited proof, something about an object that its own proof builds (a reduction,
   simulator, extractor, hybrid or decoder), or a caller-supplied object whose existence or
   efficiency is what the result proves. It is also a stand-in when it replaces the construction's
   algorithms with idealized ones, proves a fixed finite instance instead of a family, weakens the
   notion, model or adversary class (including parameters chosen after the adversary), or rests on
   an assumption that the source's assumption is not proved in the library or cited to imply
   ([Security theorems](#security-theorems)). A theorem the source itself states conditionally,
   such as a hardness-magnification implication, is not a stand-in when its hypothesis is the
   source's.
   A useful, non-vacuous stand-in may land as an intermediate step, never as the headline: its name
   states the condition (`…_of_reduction_le`, `…_of_realization`), its docstring opens by saying it
   is a step and not the cited result, it cites the source as "a step of" or "after", the cited
   objective stays open, and neither the PR title nor the results inventory presents it as the
   cited result. Listing the gap under "Limitations", in the PR body, at the end of a docstring or
   in an inventory scope note does not meet this rule.
3. **No vacuous headlines.** A headline, or a step landed under rule 2, whose hypotheses cannot
   hold together or whose conclusion follows trivially (an extractor that ignores the transcript)
   is a misformalization even when documented. When a hypothesis might be unsatisfiable, check a
   satisfying instance.
4. **The faithful statement supersedes its stand-ins.** The change that proves it deletes or
   demotes every stand-in it supersedes, with their docstrings, maintained manual text,
   `ROADMAP.md` lines and inventory entries. Search by conclusion, by `_of_…` names and in the
   milestone's issue, not only by name.

Stand-ins already on `main` are misformalizations to fix, not precedents; record them in an issue
(#5293 for cryptography). Domain contracts such as [Security theorems](#security-theorems) refine
what counts as a named assumption and a generic component in their area.

### Complexity claims

Every claim of computational complexity is a checked theorem about a model whose costs come from
the model's semantics, not from the author. This covers running time, space, query, round and
communication counts, circuit size and depth, and membership in a complexity class, wherever the
claim is made: a theorem, a name, a docstring, module documentation, a manual page, a roadmap or
results-inventory entry, or a PR title or description. Admissible models:

- **Word-RAM** (`Computability/WordRAM/`, `RAMTIME`): instruction counts at a stated word width
  and basis; the default for algorithm running times. Dijkstra (`Algorithms/Lean/Dijkstra/Native/`,
  exported in `Algorithms/WordRAM/Dijkstra/`) and Karger (`Algorithms/WordRAM/KargerMinCut.lean`,
  `Algorithms/WordRAM/KargerStein.lean`) are worked examples;
  [Choose a model](../manual/workflows/choosing-models.md) is the entry point.
- **Multi-tape Turing machines** (`ComputableInO`, `ComputableInPolyTime`): polynomial-time and
  complexity-class claims, and bounds the source states on Turing machines.
- **A model's own cost measure** where the claim is about that model: the size or depth of a
  circuit, the rounds or bits of a protocol, the queries of a decision tree or of a
  `PFunctor.FreeM` program read off by its interpreter. A query count is admissible only when the
  claim is itself a query bound.

Without such a theorem, the library makes no complexity claim. A docstring may report a bound that
a source proves only by attributing it to the source and saying that the library does not prove
it; a name, title or inventory entry never presents an unproved bound.

**`TimeM` is permanently forbidden (#7636, #6301).** Its `time` field holds exactly the charges the
author wrote with `tick`, and nothing checks them against the program's cost (`pure xs.mergeSort`
costs zero). `scripts/check_timem.py` rejects any use of `TimeM`, tick notation `✓`, `time_simps`,
`time_spec` and `Cslib.Algorithms.Lean.MergeSort.MergeSort`. Moving hand-placed charges into another
writer or cost monad is also forbidden.

### The cited result is the unit of quality

Quality is judged one cited result at a time, by whether the theorem that carries the result's
name says what the source says. Counts of declarations, certificates and baseline entries are not
that judgement, because they can change while no theorem does.

A headline for a cited result is in one of two states; original mathematics and useful named steps
are not cited results and need not invent one.

- **Registered.** A `register_result` entry under `CslibFrontierResults/` (existing entries in
  [`CslibFrontierResults/Entries.lean`](../CslibFrontierResults/Entries.lean), new ones in topic
  modules under `CslibFrontierResults/Entries/`, aggregated by `lake exe mk_all`), the collection
  behind the [results inventory](../results/README.md), names the source theorem and lists this
  theorem as stating it.
- **A step**, meeting every condition of [Faithful headlines](#faithful-headlines) rule 2.

Registration requires a source check by a non-author: someone who took no part in the
implementation or design, working in a separate context, who may be an agent of the authoring
fleet. It is separate from the ordinary independent review, which is still required. A new theorem
that presents a cited result lands with its entry and the check made on its pull request, or lands
as a step and is registered later. The checker reads the cited passages in the source itself, not
locators copied from the PR, opens the definitions the statement names (games, schemes, predicates,
assumptions), and records in a comment who checked (agent, session or person; an agent's check
says so), which source version and passages were read, what was not checked, and in prose:

1. the adversary class: which machines, with what resource bound;
2. how randomness is sampled in the game: by the scheme's own samplers, or from an exact or ideal
   distribution;
3. whether the object proved secure is the object proved correct;
4. the quantifiers and parameters, compared with the source's;
5. the assumptions used, and that each is the source's or is implied by it;
6. every accepted deviation.

For a result with no adversary or game, the first three points are answered for the machines,
inputs and objects it is about, or marked as not applying. When the statement or a definition it
names changes in meaning, the affected points are checked again as a delta
([Review cycle](review.md#review-cycle)); an edit that changes no meaning needs no new check.

A hardness assumption stated for a fixed efficient adversary class already forces an efficiency
proof for any reduction applied to it. An assumption that takes the adversary class as a free
parameter gives no such guarantee, so a headline does not use it with the class left open.

This applies to every new theorem and every theorem whose statement or docstring changes. An
existing unregistered theorem that presents a cited result is registered, or reworded as a step,
when it is next touched; existing headlines are brought in by area, cryptography first.

### Structures for domain objects and records

Define domain objects, problem instances, certificates, configurations and multi-field algorithm
contexts, states or records as documented `structure`s with named, documented fields, not as tuple
type synonyms (`abbrev HittingSetInstance := (List ℕ × List (List ℕ)) × ℕ`) or bare products in
problem sets (`Set (Graph × ℕ)`). Named fields appear in hover and `doc-gen4`, support
dot-notation, prevent swapping homogeneous components and avoid the `.1.2` projection chains banned
by [#1764](https://github.com/cslib-community/cslib-frontier/issues/1764). Encode field-tuple
structures with `enc_structure` ([Encodings in statements](#encodings-in-statements)).

Keep plain `×` where the pair is not a domain record: generic binary combinators, mathematical
products, and uncurried inputs that pair an instance with a witness or operand (an NP verifier
`Instance × List Bool → Bool`, a binary operation `α × β → γ`). Existing tuple abbreviations and
bare-product problem sets are migrated under
[#4385](https://github.com/cslib-community/cslib-frontier/issues/4385).

### Encodings in statements

An encoding is part of what a statement claims, so statements show every encoding; but a reader
should not have to parse the same nested encoding again and again. New and changed declarations
follow these rules; existing code is swept under
[#1656](https://github.com/cslib-community/cslib-frontier/issues/1656), and the
encoding-readability lint checks rule 1 against a per-module baseline that may only fall.

1. **Name repeated compound encodings.** A *compound encoding* is a term of type
   `α ↪ List Bool` in which one of `encProd`, `encList`, `encOption`, `encSum`, `encSigma`,
   `encDelimited`, `encPi` or `encDPi` is applied to another application of one of them, such as
   `encProd encS (encOption encBool)`. When the same compound encoding, up to local variable
   names, occurs in the types of three or more public declarations of a module, including inside
   larger terms such as `fun p => (encProd encS (encOption encBool) p).length`, give it a named
   `abbrev` whose parameters are the varying encodings, define it in that module or the lowest
   module its users share, and use the name everywhere.
2. **Document the layout.** The `abbrev`'s docstring says what is encoded and how: the order of
   the parts, which are framed, and any tag bits (`QueryMachine.encStateRead`: "a state paired with
   the bit read; the state is framed").
3. **Keep it reducible.** Use `abbrev`, not `def`: `enc_len`, `fun_prop`, instance search, `simp`
   and `rw` (except where the name heads the rewritten term) see through it. `omega` treats
   `(encX e p).length` and its spelled-out form as different atoms, so the facts it combines must
   use one form. Never abbreviate an encoding with a `local notation`, which hides a compound
   from the lint; replace any you meet with a documented `abbrev`.
4. **Name domain encodings.** Encode a formula, graph, circuit or problem instance by a named,
   documented definition, not a compound spelled out inside a larger encoding, even if used once.
5. **Declare structure encodings with `enc_structure`.** When a structure is encoded as the tuple
   of its fields in order, `enc_structure` generates the embedding, its `_apply` equation and its
   `fun_prop` certificates
   ([manual](../manual/workflows/choosing-models.md#write-the-contract-before-the-proof)). It frames
   every field but the last, so it reproduces a right-nested tuple `encProd a (encProd b c)` but
   not a left-grouped one; for those, nest sub-records whose layout matches, or define the encoding
   by `encOfEquiv` into the former tuple encoding. A migration keeps the encoded words (which
   `IsPPTOn` and the other machine predicates read), adds a checked equality
   `encX r = <former tuple encoding> (…)` to the tests (usually `rfl`), and says "encoded words
   unchanged" in the PR. Changing a layout needs a coordinator's scope decision and a checked
   transport of efficiency and security in both directions; a claim that the
   re-association is polynomial-time equivalent is not enough.
6. **Show meaning-bearing choices.** Unary or binary numbers, graph and matrix representations, and
   framing that changes a length bound are stated in the name or the first docstring line
   (`encUnaryPair`, not `encArgs`).
7. **No hidden defaults.** No elaborator or typeclass chooses an encoding (`enc%`, #1830, is
   parked).
8. **Keep restricted-class results on the general encoding.** When a cited result restricts inputs
   by a property (planar, bounded degree, bounded treewidth, read-once), state a restricted language
   as `{x | x ∈ Problem ∧ Restricted x}` and a promise or conditional algorithm with `Restricted x`
   as a hypothesis on the general instance type (without claiming to recognize it), unless the source itself takes another
   representation as input. Replacing the input with a caller-supplied witness or decomposition (a
   rotation system, a tree decomposition) changes the problem and belongs to an honestly named step
   (`TreeDecomp…`) under [Faithful headlines](#faithful-headlines) rule 2.

### Security theorems

A security theorem may assume only (a) named hardness assumptions, that is, Prop-valued
definitions documented as assumptions (`F.DDH setup`, `DecisionLWE …`, `OneWay f`, or a named
collision-resistance or circular-security assumption on a component the scheme uses), stated
relative to the setup sampler or component they concern; (b) that the adversary is in the
admitted class (`A.IsPPT`, `IsOraclePPT …`, or the model's circuit bound); and (c) properties of
components that the cited result itself takes as given, supplied by the caller.

It must not assume anything about an object its proof constructs, from the adversary or not (a
reduction, distinguisher, simulator, extractor or hybrid): not its advantage, its membership in an
adversary class, or its efficiency. It must not take from the caller an object whose existence or
efficiency is the content of the cited result, such as a proof of knowledge's extractor or a
zero-knowledge simulator; assume that the scheme's own algorithms behave like idealized ones unless
the cited result names that as an assumption; or stop at a bound for parameters an `∃` chooses
after the adversary (`∃ m₀ m₁, Adv(A) ≤ Adv(B A m₀ m₁)`).

Every named assumption, including a security notion assumed of a caller's component, is listed in
the [assumptions inventory](../manual/programs-crypto-and-probability/assumptions.md) as one of:

- **Standard.** A cited source states it, up to deviations that do not strengthen it. Its
  docstring cites the source definition with a locator checked at the source and names every
  material difference (uniform instead of non-uniform adversaries, decision instead of search, a
  restricted modulus, noise law or parameter range, a setup law that need not be efficiently
  samplable).
- **Novel.** No cited source states it. A deviation that strengthens a source's assumption (more
  adversaries, more information, a dropped restriction) makes it novel unless a source states that
  form or the library proves it from the standard one. Its docstring says it is novel, how it
  relates to standard assumptions and why it is plausible; where an insecure instance is easy to
  give, a test shows that the assumption fails for it.
- **Vocabulary.** A generic notion parameterized by the objects whose security it states, such as
  `Game.Indistinguishable` or `ComputationallyIndistinguishable`. It becomes an assumption only
  through the instance a theorem supplies. A primitive's own security notion is never vocabulary.

A row says "locator not verified" until its locator has been read at the source; the phrase is
removed only in a PR whose body records that check and after a reviewer confirms it. Whether a
parametric assumption or a vocabulary notion is the source's depends on the instance a theorem
supplies, so review checks that instance: `DecisionLWEWithErrors` with a correlated error law is
not plain LWE, and `ComputationallyIndistinguishable` of the scheme's keys and an ideal key law is
a premise about the scheme's own algorithms.

A novel assumption may support a result presented as original and named for the assumption. A
theorem claiming a cited result rests on the source's assumption, on one review accepts as the same
in another formal setting and the inventory documents as such, or on one the source's implies, with
the implication proved or cited; otherwise it is a stand-in.

Write each reduction as an explicit program with an efficiency witness proved from the adversary's
certificate (an `isPPT_…` or `isOraclePPT_…` lemma, or the model's efficiency certificate), and
prove the asymptotic theorem by applying the assumption through that witness, as
`DDH.kemINDCPA_hashedElGamalEncapsProb` does
([pattern](../manual/programs-crypto-and-probability/security-games-and-primitives.md#security-theorems-and-efficiency-witnesses)).
Asymptotic statements come first (#4088). A concrete bound `Adv(A) ≤ f(Adv(B_A))` is a lemma; one
that takes a bound on `B_A`'s advantage or `B_A ∈ 𝒟` as a premise is an algebraic helper named
`…_of_reduction_le`, and no headline stops at it.

Names and docstrings state the model (standard, random-oracle, ideal, query-bounded or
information-theoretic), the notion (single- or multi-challenge, one- or many-time, honest-verifier
or malicious zero knowledge, semi-honest, static) and any deviation from the source.

`scripts/check_hardness_assumptions.py` checks the inventory. `scripts/check_security_premises.py`
(advisory) and `scripts/check_reduction_witnesses.py` (a baseline enforced on changed modules)
point reviewers at premises about constructed objects
([details](../CONTRIBUTING.md#library-quality-standard)). A flagged item is a prompt to open the
statement; a baseline entry is a note, not a clearance, and entry counts measure nothing. Do not
open a PR whose purpose is to move entries between kinds.
