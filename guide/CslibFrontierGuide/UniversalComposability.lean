/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/
import VersoManual
import CslibFrontier.Crypto.Protocols.UC.Adaptive
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment
import CslibFrontier.Crypto.Protocols.UC.JointState

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Universal Composability" =>
%%%
tag := "universal-composability"
%%%

Standalone security definitions—such as IND-CPA or IND-CCA encryption from the previous chapter,
or EUF-CMA signatures—fix a single game against one isolated adversary. Real cryptographic
protocols do not run in isolation: they run alongside unrelated sessions, share setups, interact
with other protocols as subroutines, and see adversarial schedules interleaved between their own
steps. _Universal Composability_ (UC) models security against an arbitrary interactive environment
and guarantees that once a protocol realizes an ideal specification, substituting the protocol for
that specification inside a larger hybrid protocol preserves security.

In `cslib-frontier`, the UC stack connects the interactive machine algebra to the strict
polynomial-time Turing-machine layer through two cleanly separated tiers: a statistical,
call-bounded layer (`Realizes` / `Emulates`, where adversaries, environments, and simulators are
computationally unbounded) used for algebraic reductions and structural theorems, and a uniform
strict-PPT computational layer (`Computational.EmulatesOn`) over explicit bit-string word
interfaces. Neither layer is proved equivalent to Canetti's interactive Turing machine (ITM) model
in either direction, and neither layer is proved to imply the other.

```
import CslibFrontier.Crypto.Protocols.UC.Adaptive
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment
import CslibFrontier.Crypto.Protocols.UC.JointState

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal
```

```lean -show
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal
```

# Why Universal Composability?
%%%
tag := "uc-why"
%%%

In a stand-alone game, the challenger fixes the order of operations and exposes a fixed oracle API.
When a protocol runs as a component inside a larger system, its caller is an interactive program—an
{name}`Environment` `Z`—that feeds honest party inputs, drives network scheduling through an
{name}`Adversary` `A`, observes outputs as they arrive, and outputs a final decision bit.

UC security asks for an _ideal-world_ specification—an {name}`IdealFunctionality` `F`—that achieves
the task by definition, together with an emulation guarantee: for every real-world adversary `A`,
there exists an ideal-world simulator `S` such that no bounded environment `Z` can distinguish
interacting with `(π, A)` from interacting with `(F.toProtocol, S)` except with
{name}`Negligible` distinguishing {name}`advantage`.

```
  REAL WORLD                              IDEAL WORLD
  +----------+   party I/O   +---+        +----------+   party I/O   +---+
  |Protocol π| <===========> |   |        | Ideal F  | <===========> |   |
  +----------+               | Z |        +----------+               | Z |
       ^                     |   |             ^                     |   |
       | routed net          +---+             | routed net          +---+
       v                       ^               v                       ^
  +----------+   adv I/O       |          +----------+   adv I/O       |
  |Adversary | <---------------+          |Simulator | <---------------+
  |    A     |                            |    S     |
  +----------+                            +----------+
```

Why insist on such a demanding simulator condition? Because UC emulation is _modular_: once `π`
realizes `F`, and an outer {name}`HybridProtocol` `ρ` realizes `G` while calling `F` as an oracle,
composition replaces `F` inside `ρ` by `π` without reproving the outer protocol's security from
scratch.

That requirement is genuinely strong—stronger than stand-alone hiding and binding. A classical
example is bit commitment. In the plain model (without trusted setup such as a common reference
string or random oracle), {name}`not_realizes_fcom` and
{name}`not_realizes_fcom_of_perfectlyComplete` prove a special case of the Canetti–Fischlin
impossibility theorem for {name}`fcom`: no plain-model scheme with one commitment message, one
opening message, polynomial-call-bounded verification, and nontrivial completeness
(`acceptProb κ false + acceptProb κ true` eventually at least `1 + c` for some `c > 0`;
{name}`not_realizes_fcom_of_perfectlyComplete` specializes this to perfectly complete schemes)
realizes {name}`fcom` in the call-bounded sense of {name}`Realizes`, because a simulator that must
both extract from a corrupted committer and equivocate to a corrupted receiver could be turned
against binding (the computational UC impossibility case remains open). Seeing why `fcom` is
impossible in the plain model—and later in *Computational Strict-PPT UC* below how adding a local
random oracle (`froDyadic`) bypasses the obstruction—motivates every piece of the UC machinery.

# Interactive Machines, Protocols, and Ideal Functionalities
%%%
tag := "uc-machines-and-functionalities"
%%%

Every interactive component in `Cslib.Crypto.Protocols.UC` is built from {name}`Machine`: a
stateful probabilistic oracle transducer parameterized by an internal oracle signature `I` and an
external handler signature `E`. A machine holds a `State : Type`, an initialization program
`init : ProbComp State`, and a stateful handler
`handle : (q : ιE) → StateT State (ProbOracleComp I) (E q)`. Two machines compose vertically along
matching ports via {name}`Machine.comp`, and a machine closes against an interactive tester via
{name}`Machine.link`.

From {name}`Machine`, the UC execution layer defines the standard participant roles for an
`n`-party protocol with honest input type `In`, honest output type `Out`, network query/reply types
`NetQ`/`NetR`, and adversarial control port `AdvQ`/`AdvR`:

* {name}`Protocol`: for each security parameter `κ : ℕ` and static corruption set
  `C : Finset (Fin n)`, a closed-oracle machine implementing {name}`protocolSpec`
  `n In Out NetQ NetR` (a disjoint sum of {name}`partySpec` for `(i, x) : Fin n × In` returning
  `Option Out` and {name}`netSpec` for network queries `NetQ → NetR`).
* {name}`IdealFunctionality`: an idealized trusted party with
  `init : ℕ → Finset (Fin n) → ProbComp State`,
  `onInput : Fin n → In → StateT State ProbComp (Option Out)`, and
  `onBackdoor : BackQ → StateT State ProbComp BackR`, embedded as a protocol via
  {name}`IdealFunctionality.toProtocol`.
* {name}`Adversary` and {name}`ExecAdversary`: an {name}`Adversary` is a machine parameterized by
  generic internal network port types `NetQ`/`NetR` and external port `AdvQ → AdvR` exposed to the
  environment; {name}`ExecAdversary` specializes `NetQ`/`NetR` to the routed network
  {name}`RoutedNetQ` / {name}`RoutedNetR` (which redirects party I/O for corrupted parties `i ∈ C`
  to the adversary via {name}`corruptRouter`).
* {name}`Environment`: a finite oracle program
  `ℕ → List Bool → ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool` given security parameter `κ`
  and auxiliary input `z : List Bool`, executed against the linked protocol and adversary via
  {name}`exec`.

Note an important property of static corruptions in this representation: {name}`corruptRouter` only
redirects party-port I/O for `i ∈ C`. Key exposure or Byzantine control exists only where `π κ C`
or `F.init κ C` explicitly branch on `C`. Because a monolithic {name}`Protocol` is a single
{name}`Machine`, Lean types do not prevent one party's handler from reading another party's state;
inter-party state isolation must be verified inside each `π`.

A second crucial architectural choice separates this library's execution semantics from Canetti's
textbook ITM model: *every activation here is synchronous and pull-based*. In textbook ITMs, a party
or functionality can proactively write a message to a subroutine output tape and transfer activation
directly. In {name}`exec`, only {name}`Environment` `Z` initiates steps: calling `(i, x)`
immediately runs the party handler and returns `Option Out` (often `none` while a message is still
in flight), while the adversary drives delivery and inspects permitted leakage by issuing explicit
scheduling or polling queries on `BackQ` / `NetQ`. (Separately, `Push.PushSystem` provides a
fixed-`m`, fuel-bounded push runner matching `exec` for the three-node embedding of `Z`, `A`, and
the monolithic protocol under suitable query and fuel bounds.) Keeping the core activation order
pull-driven makes every execution an algebraic `ProbComp Bool` tree with zero asynchronous
scheduling ambiguity, at the cost that interactive protocols must be written in polling style and
no automatic equivalence to Canetti's push ITM scheduling is claimed.

Consider the authenticated single-message channel {name}`fauth`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.Channel`), which models one authenticated
transmission from party `0` to party `1` for messages satisfying a length/domain predicate
`dom : ℕ → List Bool → Bool`:

```
  +----------------------------------------------------------------------+
  | Functionality fauth(dom)                          State: AuthState   |
  |                                                                      |
  | 1. onInput 0 (.send w): if dom κ w and slot empty, store msg := w;   |
  |                         return none.                                 |
  | 2. onBackdoor .leak:    return current stored message (leakage!).    |
  | 3. onBackdoor .release: if a message is stored, set released := true |
  | 4. onInput 1 .recv:     if released, return some msg; else none.     |
  +----------------------------------------------------------------------+
```

Notice the two-phase pull rhythm in Lean: party `0` deposits `w` and gets `none`; `.release` has no
effect until a message is stored; and party `1`'s `.recv` polls `none` until the adversary calls
`.release`, after which `.recv` returns `some w`:

```lean
example (κ : ℕ) (w : List Bool) :
    ((fauth fun _ _ => true).onInput 0 (.send w)).run
        ({ secParam := κ } : AuthState) =
      pure (none,
        ({ secParam := κ, slot := { msg := some w } } : AuthState)) :=
  rfl

example (κ : ℕ) (w : List Bool) (dom : ℕ → List Bool → Bool) :
    ((fauth dom).onInput 1 .recv).run
        ({ secParam := κ, slot := { msg := some w } } : AuthState) =
      pure (none,
        ({ secParam := κ, slot := { msg := some w } } : AuthState)) ∧
    ((fauth dom).onInput 1 .recv).run
        ({ secParam := κ,
           slot := { msg := some w, released := true } } : AuthState) =
      pure (some w,
        ({ secParam := κ,
           slot := { msg := some w, released := true } } : AuthState)) :=
  ⟨rfl, rfl⟩
```

Other core functionalities in `CslibFrontier.Crypto.Protocols.UC.Functionality` follow the same
clean state-machine discipline: {name}`fsmt` (secure message transmission, hiding plaintext and
showing the adversary only the flags `submitted`, `live` and `receiverActive`), {name}`fke` (ideal
key exchange), {name}`fcom` / {name}`fcomVal` (ideal bit and value commitment), {name}`fsig` (ideal
signatures), and {name}`froDyadic` (a local programmable random oracle).

# Emulation, the Dummy Adversary, and Universal Composition
%%%
tag := "uc-emulation-and-composition"
%%%

`cslib-frontier` provides two formal notions of UC security:

* *Call-bounded statistical UC* ({name}`EmulatesWithin`, {name}`RealizesWithin`, {name}`Emulates`,
  {name}`Realizes`): budgets ({name}`Protocol.PolyBounded`, {name}`Adversary.PolyBounded`,
  {name}`Environment.PolyBounded`) bound `IsQueryBounded` counts—where each oracle call and each
  private `ProbComp.unifFin` draw counts as `1` call (rather than raw fair coin flips)—per
  activation or globally, while leaving local computation, state size, and message lengths unbounded
  for adversaries, environments, and simulators alike. This layer gives a weaker security guarantee
  than Canetti's Section 4.4 statistical UC (because the simulator is computationally
  unbounded—i.e., more powerful—rather than PPT), and lets us prove structural theorems without
  bit-string Turing-machine encodings.
* *Uniform strict-PPT computational UC* ({name}`Computational.EmulatesOn`): the adversary, the
  simulator, and the environment carry explicit multi-tape Turing-machine certificates
  ({name}`Adversary.IsPPT`, {name}`Environment.IsPPT`) over bit-string {name}`WordPort` encodings,
  and the auxiliary input is drawn by a strict-PPT sampler. The running time of the protocol itself
  ({name}`Protocol.IsPPT`) is a separate statement and is not part of
  {name}`Computational.EmulatesOn` (developed in *Computational Strict-PPT UC* below).

With {name}`Realizes` defined, the plain-model commitment impossibility from the opening section is
a single line:

```lean
example (CommitMsg OpenMsg : Type) [DecidableEq CommitMsg]
    [DecidableEq OpenMsg] (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (pV : Polynomial ℕ)
    (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (hc : scheme.PerfectlyComplete) :
    ¬ Realizes scheme.toProtocol fcom :=
  not_realizes_fcom_of_perfectlyComplete hV hc
```

In the call-bounded setting, quantifying over _every_ adversary `A` seems daunting until we notice
that an adversary can always be absorbed into the environment. The {name}`dummyAdversary` simply
forwards every query between `Z` and the routed network. Given a simulator `S_D` built specifically
against {name}`dummyAdversary`, wrapping any general adversary `A` behind `S_D` via {name}`compSim`
`S_D A` yields an exact execution equivalence against {name}`absorbAdversary` `C A Z`
({name}`exec_compSim` and {name}`exec_eq_exec_dummy`). Consequently, call-bounded black-box UC
emulation is equivalent to {name}`EmulatesDummy`—simulating the dummy adversary alone:

```lean
example {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    (π : Protocol n In Out NetQ₁ NetR₁)
    (φ : Protocol n In Out NetQ₂ NetR₂) :
    Emulates π φ ↔ EmulatesDummy π φ :=
  emulates_iff_emulatesDummy π φ
```

In the strict-PPT layer this absorption is not free. Linking a PPT adversary into a PPT environment
needs a polynomial cap on the replies ({name}`Computational.AdversaryCap`); without one, the
linked environment can fail {name}`Environment.IsPPT` (witnessed by
`link_without_isReplyBounded_not_isPPT` in the test suite), and there is no general computational
dummy-adversary equivalence theorem. That is why the computational profiles below carry such caps.

Once protocols compose, modular proofs split into two independent obligations. Given a
{name}`HybridProtocol` `ρ` that makes internal calls on a subroutine party port, {name}`compose`
`ρ σ` wires `ρ` to a sub-protocol `σ` while exposing both `ρ`'s network port and `σ`'s routed
network port (`corruptRouter` applies the same corruption set `C` to both). A simulator `S_D` for
`π` against `φ` lifts mechanically to {name}`hybridSim` `S_D` by forwarding `ρ`'s traffic and
letting {name}`absorbHybrid` move `ρ` into the environment. In the call-bounded layer,
{name}`Realizes.compose` replaces `F` with any protocol `π` realizing `F`, and
{name}`Realizes.compose_trans` chains the realization through an outer ideal functionality `G`:

```lean
example {n : ℕ} {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR GQ GR : Type}
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ NR)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (G : IdealFunctionality n In Out GQ GR)
    (pρ : Polynomial ℕ) (hρ : ρ.PolyBounded pρ) (hπ : Realizes π F)
    (hρG : Realizes (compose ρ F.toProtocol) G) :
    Realizes (compose ρ π) G :=
  hπ.compose_trans hρ hρG
```

The call-bounded layer also covers a fixed number of sessions (`composeMulti` / `composeFamily`) and
depth-1 lazy dynamic sessions (`composeDyn`). For computational strict-PPT security,
{name}`Computational.oneChild_of_emulates` and {name}`Computational.oneChildWitness` provide a
conditional single-child replacement rule once the outer profile's resource-preservation and
reply-cap obligations are discharged (nested dynamic sub-sessions and multi-session PPT composition
remain open).

# A Complete Worked Proof: One-Time-Pad Secure Channel
%%%
tag := "uc-otp-secure-channel"
%%%

To see UC simulation work end-to-end on a concrete protocol, consider realizing secure message
transmission {name}`fsmt` in the heterogeneous ({name}`fke`, {name}`fauth`)-hybrid model, where
{name}`padProtocol` calls {name}`fke` as subroutine session `0` and {name}`fauth` as subroutine
session `1`, composed via {name}`composeHetFamily` into {name}`padHybridProtocol`. A {name}`PadScheme` `P` supplies a key
generator `P.keyGen`, a key/message domain `P.keyDom`/`P.msgDom`, a dummy ciphertext distribution
`P.ctGen`, and functions `mask`, `unmask`, and `unkey` satisfying `P.mask κ (P.unkey κ c m) m = c`
for valid `c` and `m`, together with perfect secrecy in the form a simulator needs: for a valid
`m`, a fresh key together with its ciphertext `(k, P.mask κ k m)` has the same law as a fresh
ciphertext together with the key it determines `(P.unkey κ c m, c)`. For {name}`PadScheme.xor`, all
three operations are bitwise XOR:

```lean
example :
    PadScheme.xor.mask 3 [true, false, true] [true, true, false] =
      [false, true, true] ∧
    PadScheme.xor.unmask 3 [true, false, true] [false, true, true] =
      [true, true, false] ∧
    PadScheme.xor.unkey 3 [false, true, true] [true, true, false] =
      [true, false, true] :=
  ⟨rfl, rfl, rfl⟩
```

In {name}`padHybridProtocol` `P` (`composeHetFamily (padProtocol P) (padSubProtocols P)`), session `0`
runs {name}`fke` and session `1` runs {name}`fauth`. When party `0` sends a message `m`, it queries
session `0` ({name}`fke`) for the shared key (holding `m` in `pending` until the adversary issues
`deliver 0`), computes `c := P.mask κ k m`, and sends `c` to session `1` ({name}`fauth`). When the
adversary leaks from session `1`, it sees `c`; once it releases `fauth` and delivers `1`'s key from
`fke`, party `1` reads `c` from session `1` and unmasks `P.unmask κ k c = m`.

How does the simulator {name}`padSim` work against `fsmt` without knowing `m` when both parties are
honest?

* *No corruption (`C = ∅`):* once `fsmt` reports the message `live`, {name}`padSim` draws a _dummy_
  ciphertext `c ← P.ctGen κ` into its copy of `fauth`. Its copy of `fke` holds only a placeholder
  key, because the adversary never sees the key. `PadScheme.secrecy` says that a real key with its
  ciphertext has the law of `(P.unkey κ c m, c)`, and the proof uses that to relate the
  simulator's state to the real one.
* *Corrupted receiver (`1 ∈ C`, honest sender):* with any corruption the adversary chooses the
  `fke` key `k` itself (`setKey`), so the simulator knows it. It has the live message delivered,
  reads `m` as the corrupted receiver, and shows `P.mask κ k m`.
* *Corrupted sender (`0 ∈ C`):* the adversary writes any word `c` to `fauth`. When the honest
  receiver would read it, the simulator submits `P.unmask κ k c` to `fsmt` as the sender and has it
  delivered.

By tracking a joint invariant kernel matching the real protocol and subroutine states (`PadState`,
`KeState`, `AuthState`) with the simulator's `PadSimState` (and `SmtState`), {name}`eval_exec_pad_eq`
proves *exact equality* of the two execution distributions for every corruption set `C` and every
environment `Z`, yielding statistical call-bounded realization {name}`padProtocol_realizes` /
{name}`xorPad_realizes` with error `0`, and modular replacement of either or both functionalities
via {name}`padProtocol_realizes_compose`:

```lean
example (P : PadScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR)
    (κ : ℕ) (z : List Bool) :
    (exec (padHybridProtocol P) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fsmt P.msgDom).toProtocol (padSim P) C Z κ z).eval :=
  eval_exec_pad_eq P C Z κ z

example :
    Realizes (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom) :=
  xorPad_realizes

example (P : PadScheme) {NQ NR : Fin 2 → Type}
    (π : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j))
    (pπ : Fin 2 → Polynomial ℕ) (pKey pCt : Polynomial ℕ)
    (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hkey : ∀ κ, (P.keyGen κ).IsQueryBounded (pKey.eval κ))
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (pCt.eval κ))
    (hReal : ∀ j, Realizes (π j) (padSubFuncs P j)) :
    Realizes (composeHetFamily (padProtocol P) π) (fsmt P.msgDom) :=
  padProtocol_realizes_compose P hπ hkey hct hReal
```

# Computational Strict-PPT UC
%%%
tag := "uc-computational-ppt"
%%%

To apply computational hardness assumptions (such as `OneWay` or `WordSignatureScheme.EUFCMA`),
call counts are no longer enough: a reduction built out of `Z`, `A`, and `π` must actually run in
strict polynomial time on bit strings. `CslibFrontier.Crypto.Protocols.UC` connects algebraic UC
machines to multi-tape probabilistic Turing machines via four components:

1. *Total bit-string ports* ({name}`WordPort`, {name}`WordInterface`): every query/reply boundary is
   paired with injective encodings with total polynomial-time decoders (which map malformed
   off-image bit strings safely to fallback defaults).
2. *Bounded reply lowering* ({name}`ProbOracleComp.lowerWith`): a Turing-machine execution takes a
   `replyBound : ℕ` cap from its parameter ({name}`PPTParam` for stateful machines,
   {name}`EnvParam` for environments) and truncates incoming oracle reply words at `replyBound` bits
   before decoding. This guarantees strict polynomial runtime on every tape even if a mathematical
   oracle type could encode arbitrarily large words.
3. *Strict-PPT certificates* ({name}`PPTCertificate`, {name}`Adversary.IsPPT`,
   {name}`Protocol.IsPPT`, and stateless {name}`Environment.IsPPT`): for a stateful machine
   ({name}`Adversary.IsPPT` and the separate honest-protocol certificate {name}`Protocol.IsPPT`), a
   {name}`PPTCertificate` over {name}`PPTParam` fixes a bit-string `codec` for the machine's state,
   proves that initialization and each lowered word activation are realized by uniform strict
   (oracle-)PPT machines, proves `enc ∘ decode` (`normalize`) is polynomial-time, and bounds
   encoded-state growth by a polynomial (`growth`, `preserve`) per activation. By contrast, an
   {name}`Environment` is a stateless `ProbOracleComp` program rather than a `Machine`, so
   {name}`Environment.IsPPT` uses no `PPTCertificate`, `PPTParam`, state `codec`, `init`,
   `normalize`, or `growth`/`preserve`; it directly asserts `IsOraclePPTOn encEnvParam encBool` on
   `ProbOracleComp.lowerWith (WordInterface.exec party adv) e.replyBound (Z e.secParam e.aux)`,
   taking `replyBound` from {name}`EnvParam`. To compose a simulator with an adversary
   (`compSim S A`) without blowing up tape lengths, we pair machine certificates with reply-length
   bounds ({name}`Machine.IsReplyBounded`) and reachable cap predicates
   ({name}`Computational.ReplyCap`, {name}`Computational.AdversaryCap`).
4. *Source and target profiles* ({name}`Computational.Profile`): a {name}`Computational.Profile`
   packages the network `WordPort`, an `adversary` eligibility predicate, and a `tester`
   admissibility predicate `(A, C, Z)`. The headline predicate {name}`Computational.EmulatesOn`
   `party control source target π φ` asserts that every `A` satisfying `source.Eligible control A`
   has a simulator `S` satisfying `target.Eligible control S` that preserves all admitted testers
   and achieves {name}`Computational.Close` (negligible advantage for every uniform strict-PPT
   auxiliary-input sampler; non-uniform advice is not part of `EmulatesOn`).

Returning to the XOR one-time pad exposes a subtle trap in strict Turing-machine simulation.
{name}`Machine.IsReplyBounded` quantifies universally over _every_ state, including unreachable
ones, and from an off-invariant state `.leak` on the unsanitized simulator returns an arbitrarily
long stored word ({name}`not_isReplyBounded_padSimWith`). The computational layer replaces `padSim`
with {name}`padSimClean`, which normalizes the state on entry to each activation and agrees with
`padSim` on every run ({name}`eval_exec_padSimCleanWith_eq`). Wired through {name}`padSource` and
{name}`padTarget`, {name}`xorPad_emulatesOn` establishes uniform strict-PPT emulation
unconditionally with zero extra profile restrictions:

```lean
example (Q R : Type) (ctl : WordPort Q R) :
    Computational.EmulatesOn smtParty ctl (padSource Q R) (padTarget Q R)
      (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom).toProtocol :=
  xorPad_emulatesOn ctl
```

Unlike the unconditional XOR pad, several current cryptographic realizations in the library impose
explicit admissibility hypotheses in their source {name}`Computational.Profile` so the library's
`compSim S A` PPT-composition and reduction-cut machinery goes through; reading those predicates is
essential when auditing a theorem.

In *Random-Oracle Bit Commitment* (`Constructions.ROCommitment`), the protocol
{name}`roCommitProtocol` commits to a bit `b` with fresh `saltBits κ`-bit randomness `r` by querying
a local programmable random oracle {name}`froDyadic` at `(b, r)` over an authenticated `0 → 1`
channel. With zero computational hardness assumption in the local programmable RO model
(`κ ≤ saltBits κ` and `κ ≤ outBits κ` eventually, together with {name}`ROCommitParamsEfficient`),
{name}`roCommit_emulatesOn_admissible` proves {name}`Computational.EmulatesOn` against {name}`fcom`,
while {name}`roCommit_dummy_witness` certifies the dummy adversary directly:

```lean
example (saltBits outBits : ℕ → ℕ)
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    (AdvQ AdvR : Type) (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn fcomPartyPort control (roCommitSource control)
      (roCommitTarget AdvQ AdvR) (roCommitProtocol saltBits outBits)
      fcom.toProtocol :=
  roCommit_emulatesOn_admissible hp hSalt hOut control
```

Looking inside {name}`roCommitSource` reveals two restrictions arising from the strict-PPT
simulator-composition infrastructure (removing them remains open): {name}`SteadyAdversaryAdmissible`
(restricting the adversary class by excluding adversaries whose `steady` field fails—retaining
replies across activations—or whose `sends` request lengths depend on untruncated replies) and
{name}`Computational.AdversaryCap` (ensuring encoded adversary-to-environment replies fit under a
polynomial cut). {name}`roCommitSource_tests_dummy` shows that {name}`dummyAdversary` together with
_every_ strict-PPT environment is admitted unconditionally, though without a computational
dummy-adversary equivalence theorem that does not yield the general-adversary statement.

In *Existentially Unforgeable Signatures* (`Constructions.UCSignature`), {name}`sigProtocol` `S`
realizes {name}`fsig` from `S.EUFCMA` alone:

```lean
example (S : WordSignatureScheme) (hS : S.EUFCMA) (Q R : Type)
    (ctl : WordPort Q R) :
    Computational.EmulatesOn sigPartyPort ctl (sigSource S ctl)
      (sigTarget Q R) (sigProtocol S) fsig.toProtocol :=
  sig_emulatesOn S hS ctl
```

Inspecting {name}`sigSource` shows that its restriction sits on the _tester_ via
{name}`Computational.AdversaryCap` and {name}`Computational.ProtocolCap` (bundled by
{name}`Computational.Profile.execCut` as a computable cap on encoded protocol replies to
`absorbAdversary C A Z`): the reduction builds a strict-PPT EUF-CMA forger (`sigCutForger`) that
intercepts `Z`'s session at a polynomial reply cut, and {name}`Computational.ProtocolCap` ensures
the cut does not alter `Z`'s real-world view even when `S` emits long signatures. Unlike
`ROCommitment`, this tester restriction still applies with the dummy adversary
({name}`sig_dummy_witness` still imposes {name}`Computational.ProtocolCap` via `sigSource`, with
no unrestricted "every PPT `Z`" companion), and the converse direction (`UCSignature.Converse`) is
proved under the exact same profiles. Note also the corrupted-signer scope documented in
`UCSignature`: when signer `0 ∈ C`, the signing key pair lives inside `sigResource`, so a
corrupted signer neither learns the secret key nor chooses the public key.

# Beyond Static Stand-Alone Setup
%%%
tag := "uc-beyond-static"
%%%

Many cryptographic protocols go beyond a single static-corruption session with local setup.
`cslib-frontier` models three foundational extensions as self-contained layers atop the core
call-bounded machine semantics.

## Joint-State Composition
%%%
tag := "uc-joint-state"
%%%

Running an independent setup (such as a signature key or CRS) inside every protocol session is
wasteful; instead, `m` protocol instances share one multiplexed ideal specification
{name}`IdealFunctionality.multiSession` (or its budget-preserving variant
{name}`IdealFunctionality.multiSessionProtocol`), which models `m` independent copies behind a
session-tagged interface. A realizing protocol `ρHat` then shares one underlying state across
sessions (`JointStateSignature`), while {name}`MultiHybridProtocol.toJoint` rewires an `m`-session
hybrid protocol `ρ` into session-tagged calls, and {name}`Realizes.compose_toJoint` /
{name}`Realizes.compose_toJoint_trans` prove fixed-`m` static call-bounded joint-state
replacement:

```lean
example {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR GQ GR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (G : IdealFunctionality n In Out GQ GR)
    (ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR)
    (pρ : Polynomial ℕ) (hρ : ρ.PolyBounded pρ)
    (h : Realizes ρHat (F.multiSession (Fin m)))
    (hρG : Realizes (composeMulti ρ F.toProtocol) G) :
    Realizes (compose ρ.toJoint ρHat) G :=
  h.compose_toJoint_trans hρ hρG
```

## Adaptive Corruptions
%%%
tag := "uc-adaptive"
%%%

Static corruption fixes `C : Finset (Fin n)` before execution starts. {name}`AdaptiveProtocol`
instead bundles `machine`, `view`, `onCorrupt`, and {name}`PartyMemory` (`.erasing` vs.
`.nonErasing`), and `adaptiveExec` runs it under {name}`CorruptionMode` (`.static` vs. `.adaptive`).
The adaptive router records view snapshots, `.corrupt` queries return {name}`CorruptionReport`
values, and {name}`AdaptiveEmulates` captures snapshot-corruption emulation. When an adversary uses
{name}`AdaptiveAdversary.ofStatic` and never sends `.corrupt` queries,
{name}`AdaptiveProtocol.toStatic` and {name}`adaptiveExec_adaptive_ofStatic` recover the static
execution identically:

```lean
example {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : ℕ → Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    adaptiveExec .adaptive P (AdaptiveAdversary.ofStatic A C)
        Z.toAdaptive κ z =
      exec P.toStatic A (C κ) Z κ z :=
  adaptiveExec_adaptive_ofStatic P A C Z κ z
```

Note the boundary documented in `Adaptive.lean` and `AdaptiveStorage.lean`: the base module
models algebraic snapshot corruptions, and `AdaptiveStorage.lean` adds a call-bounded
`withWriteOnce` coin-logging wrapper recording per-party inputs, outputs, `ProbComp.unifFin` draws,
and post-views, still short of Canetti 2020 (§7.1.1) write-once PPT ITM worktapes and adaptive
PPT composition.

## Global Setup and Non-Programmability
%%%
tag := "uc-global-setup"
%%%

When an ideal functionality like {name}`froDyadic` is composed via {name}`compose`, it is _local_ to
the protocol, so the simulator can intercept queries and program answers. In contrast,
{name}`GlobalSetup`, {name}`GlobalProtocol`, and {name}`GlobalExec` provide a call-bounded,
static, single-session layer exposing a shared setup oracle directly to _all_ parties, the
adversary/simulator, and the environment `Z` simultaneously. Shared-setup composition
{name}`GRealizes.compose` still holds under {name}`GRealizes`, but non-programmability strictly
separates global from local setup: {name}`localCoinProto` UC-realizes {name}`indepCoinFunc` with
zero error when `coinSetup` is private, whereas {name}`coinReaderProto` _cannot_ GUC-realize
{name}`indepCoinFunc` when `coinSetup` is global ({name}`not_gRealizes_coinSetup`), because `Z`
queries `coinSetup` directly and checks equality with party `0`'s output:

```lean
example :
    Realizes localCoinProto indepCoinFunc ∧
      ¬ GRealizes coinSetup coinReaderProto indepCoinFunc :=
  ⟨localCoinProto_realizes_indepCoinFunc, not_gRealizes_coinSetup⟩
```

# Auditing a UC Theorem
%%%
tag := "uc-auditing"
%%%

Before citing a UC realization theorem in this library—or building a larger protocol on top of
one—walk through the six-point audit checklist below, summarized from the
[UC TCB audit sheet and deviation ledger][uc-tcb-audit] alongside the
[hardness assumptions inventory][assumptions]:

1. *Identify the security layer:* Is the theorem proved in the algebraic call-bounded statistical
   model ({name}`Realizes`, {name}`Emulates`, `GRealizes`, `AdaptiveEmulates`, where local
   computation and the simulator are unbounded), or the uniform strict-PPT layer
   ({name}`Computational.EmulatesOn`)?
2. *Unfold every profile* ({name}`Computational.Profile`): Inspect both `adversary` eligibility and
   `tester` admissibility (`SteadyAdversaryAdmissible`, `Computational.AdversaryCap`,
   {name}`Computational.ProtocolCap`, etc.). Confirm that {name}`dummyAdversary` and standard
   honest/PPT environments are actually admitted so the quantification is non-vacuous.
3. *Check corruption and party isolation:* Verify what `C` can corrupt and inspect. For instance,
   does a corrupted party choose its own secret state arbitrarily, or does a setup resource hold
   sealed keys (`UCSignature`)? Are corruptions static, snapshot-adaptive, or global?
4. *Check pull scaffolding and honest completeness:* Because `exec` is pull-driven, look for a
   companion honest-run completeness theorem confirming that honest executions actually deliver
   outputs rather than blocking (neither `Realizes` nor `EmulatesOn` implies liveness), and inspect
   `WordPort` decoders for safe off-image defaults.
5. *Check setup locality and composition scope:* Local setups (`froDyadic`, `fke`, `fauth` inside
   `compose` or `composeHetFamily`) allow simulator programming; {name}`GlobalSetup` does not. Note
   whether a composition step covers a single child (`Realizes.compose_trans`,
   {name}`Computational.oneChild_of_emulates`) or fixed-`m` joint state ({name}`Realizes.compose_toJoint`).
6. *Verify hardness assumptions and trust boundaries:* Check every named cryptographic hypothesis
   (such as `WordSignatureScheme.EUFCMA` or `PrimeOrderGroupFamily.DDH`) in the
   [hardness assumptions inventory][assumptions]. Lean verifies all simulators, reductions,
   adversary/environment PPT certificates (honest {name}`Protocol.IsPPT` is separate), and
   distinguishing bounds; what you must audit as part of the _trusted computing base_ (TCB) are the
   execution semantics ({name}`Machine`, {name}`exec`, {name}`GlobalExec`), word interfaces and
   concrete codecs ({name}`WordPort`, {name}`ProbOracleComp.lowerWith`), `Profile` predicates, the
   ideal functionalities themselves (`fauth`, `fsmt`, `fcom`, `fsig`, `froDyadic`), and the stated
   deviation ledger against textbook ITM UC.

[uc-tcb-audit]: https://github.com/cslib-community/cslib-frontier/blob/main/manual/workflows/uc-tcb-audit.md
[assumptions]: https://github.com/cslib-community/cslib-frontier/blob/main/manual/programs-crypto-and-probability/assumptions.md
