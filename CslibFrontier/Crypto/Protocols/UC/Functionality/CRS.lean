/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Probabilistic.PPT.Composition

/-!
# Ideal Common Reference String Functionality `F_crs`

This module defines the single-session local ideal Common Reference String functionality `fcrs`
for `n` parties in the static-corruption UC framework
(`CslibFrontier.Crypto.Protocols.UC.Execution`, #8377).

## Functionality box (textbook style)

```text
+-----------------------------------------------------------------------------------------+
| Ideal Functionality fcrs (n : N, sample : N -> ProbComp CRS)                            |
| Parties: i : Fin n. Static C routed externally by corruptRouter C.                      |
| Locality: LOCAL single-session setup. As a fixed subroutine in UC.compose, fcrs samples |
|   at init and its backdoor only reads; an ideal-world simulator for an outer            |
|   functionality may simulate its own (e.g., trapdoor) CRS internally.                   |
| Init:    Draw crs <- sample kappa once; state := crs (immutable thereafter).            |
+-----------------------------------------------------------------------------------------+
| Party i -- ():                                                                          |
|   Return some crs without changing state.  (Synchronous, non-consuming read.)           |
| Backdoor -- ():                                                                         |
|   Return crs without changing state.  (Pullable public backdoor; no adversary delay.)   |
+-----------------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* **Eager local setup and implicit session**: Canetti–Fischlin ([CanettiFischlin2001]) models an
  ideal CRS functionality that samples on the first `(value, sid)` request from a registered party
  and returns that value on subsequent requests. Here `fcrs n sample` models a single implicit
  session (no explicit `sid`) and eagerly draws `crs ← sample κ` once in `init`, storing `crs`
  directly as its immutable state `State := CRS`. Every party input `(i, ())` returns `some crs`
  without changing state, and every adversary backdoor query `()` returns `crs` without changing
  state (a synchronous pullable public backdoor with no adversarial delay or blocking). The
  external `corruptRouter` gates which party routes are accessible for a static corruption set `C`.
  Eager sampling keeps `State` free of a security-parameter copy, uses zero coins per
  post-initialization activation, and enforces cross-party consistency. This is a *local* setup
  functionality: as a fixed real-world subroutine under `UC.compose`, `fcrs` samples once in
  `init` and its backdoor only reads `crs` (no overwrite or trapdoor hook), whereas an
  ideal-world simulator realizing a higher-level functionality simulates the hybrid protocol
  internally and may generate a trapdoor CRS of its own. Global or reusable CRS setup is out of
  scope (contrast `GlobalSetup`).
* **Sampler-conditional certificates**: `fcrs_isBounded`, `fcrs_polyBounded`, and `fcrs_isPPT`
  certify `fcrs` conditionally on the corresponding bound or uniform strict-PPT certificate for
  `sample`.
* **Reachable reply bounds**: For an arbitrary type `CRS`, an unreachable state word could be
  arbitrarily long, so global `Machine.IsReplyBounded` does not hold in general. Instead,
  `fcrs_repliesFitOn` certifies `RepliesFitOn` with cap `B + 2` along every reachable run whenever
  every supported output of `sample κ` has encoded length at most `B`.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. Any theorem using `fcrs`
depends on `fcrs` below (plus `crsPartyPort` and `crsBackPort` for word-level theorems) and on the
distribution and efficiency of the caller-supplied `sample` (note that reusing a local `fcrs`
across sessions leaves this model).

## Main definitions

* `Cslib.Crypto.Protocols.UC.fcrs`: single-session ideal functionality $\mathcal{F}_{\mathrm{crs}}$.
* `Cslib.Crypto.Protocols.UC.crsIOPort`, `Cslib.Crypto.Protocols.UC.crsPartyPort`,
  `Cslib.Crypto.Protocols.UC.crsBackPort`: word-port presentations of `fcrs` using `Decoder.unit`.

## Main results

* `Cslib.Crypto.Protocols.UC.fcrs_isBounded`, `Cslib.Crypto.Protocols.UC.fcrs_polyBounded`:
  sampler-conditional call-budget bounds.
* `Cslib.Crypto.Protocols.UC.fcrs_isPPT`: sampler-conditional strict-PPT certificate in the word
  model.
* `Cslib.Crypto.Protocols.UC.fcrs_repliesFitOn`: reachable reply-length bound (`B + 2`) for
  `corruptRouter` around `fcrs.toProtocol` when every CRS in `(sample κ).eval.support` fits in
  `B` bits.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: ideal CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$ and local-setup CRS model (full version: Cryptology
  ePrint Archive, Report 2001/055).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability Turing.MultiTapeTM

/-! ### Ideal functionality `fcrs` -/

/-- Single-session local ideal Common Reference String functionality `F_crs`
([CanettiFischlin2001], adapted to Frontier's eager initialization, single implicit session, and
pullable backdoor) for `n` parties: samples `crs ← sample κ` once at initialization and returns
the same immutable `crs` to every party (`onInput`) and to the adversary (`onBackdoor`). -/
def fcrs (n : ℕ) {CRS : Type} (sample : ℕ → ProbComp CRS) :
    IdealFunctionality n Unit CRS Unit CRS where
  State := CRS
  init κ _ := sample κ
  onInput _ _ crs := pure (some crs, crs)
  onBackdoor _ crs := pure (crs, crs)

/-- `fcrs` makes at most `t` oracle calls at initialization (inherited from `sample κ`) and `0`
calls on every subsequent party or backdoor activation. -/
theorem fcrs_isBounded {n : ℕ} {CRS : Type} {sample : ℕ → ProbComp CRS} {κ t : ℕ}
    (hsample : (sample κ).IsQueryBounded t) (C : Finset (Fin n)) :
    ((fcrs n sample).toProtocol κ C).IsBounded t := by
  refine ⟨hsample, fun q crs => ?_⟩
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩ <;> exact OracleComp.IsCostBounded.pure _ t

/-- `fcrs.toProtocol` has polynomial call budget `p` whenever `sample κ` makes at most `p.eval κ`
calls. -/
theorem fcrs_polyBounded {n : ℕ} {CRS : Type} {sample : ℕ → ProbComp CRS} {p : Polynomial ℕ}
    (hsample : ∀ κ, (sample κ).IsQueryBounded (p.eval κ)) :
    (fcrs n sample).toProtocol.PolyBounded p :=
  fun κ C => fcrs_isBounded (hsample κ) C

/-! ### Word ports, strict-PPT certificates, and reachable reply bounds -/

/-- Single-party I/O word port for `fcrs`: unit queries decoded via `Decoder.unit` and `CRS`
replies encoded by `enc`. -/
def crsIOPort {CRS : Type} {enc : CRS ↪ List Bool} (dec : Decoder enc) : WordPort Unit CRS where
  query := encUnit
  queryDecoder := Decoder.unit
  reply := enc
  replyDecoder := dec

/-- Party-port word presentation for `fcrs` with `n ≥ 1` parties. -/
abbrev crsPartyPort (n : ℕ) [NeZero n] {CRS : Type} {enc : CRS ↪ List Bool} (dec : Decoder enc) :
    WordPort (Fin n × Unit) (Option CRS) :=
  WordPort.party (crsIOPort dec)

/-- Backdoor word presentation for `fcrs`. -/
abbrev crsBackPort {CRS : Type} {enc : CRS ↪ List Bool} (dec : Decoder enc) :
    WordPort Unit CRS :=
  crsIOPort dec

/-- Library infrastructure (no cited result): `fcrs n sample` is strict PPT in the word model
whenever its CRS sampler `sample` is uniform strict PPT (`IsPPTOn encUnary enc sample`). -/
theorem fcrs_isPPT {n : ℕ} [NeZero n] {CRS : Type} {enc : CRS ↪ List Bool} (dec : Decoder enc)
    {sample : ℕ → ProbComp CRS} (hsample : IsPPTOn encUnary enc sample) :
    (fcrs n sample).IsPPT (crsPartyPort n dec) (crsBackPort dec) := by
  let codec : WordCodec CRS := { enc := enc, decode := dec.decode, decode_enc := dec.decode_enc }
  have hnorm : ComputableInPolyTime (fun w : List Bool => enc (dec.decode w)) encBits encBits :=
    dec.computableInPolyTime.of_enc_eq fun _ => rfl
  have hsnd : ComputableInPolyTime (fun p : List Bool × List Bool => enc (dec.decode p.2))
      (encProd encBits encBits) encBits :=
    hnorm.comp (ComputableInPolyTime.snd encBits encBits)
  have honInput : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((crsPartyPort n dec).reply (some (dec.decode p.2)), enc (dec.decode p.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.of_enc_eq (encD := encBits)
      ((ComputableInPolyTime.optionSome encBits).comp hsnd) (fun _ => rfl)).prod hsnd
  refine ⟨{
    stateCodec := codec
    init := isPPTOn_iff_encoded.mp
      (hsample.preprocess (ComputableInPolyTime.fst encUnary (encFinite (Finset (Fin n)))))
    onInput := honInput.isPPTOn.congr fun p => by
      simp only [IdealFunctionality.wordStep, fcrs, codec, StateT.run, map_pure]; rfl
    onBackdoor := (hsnd.prod hsnd).isPPTOn.congr fun p => by
      simp only [IdealFunctionality.wordStep, fcrs, codec, StateT.run, map_pure]; rfl
    normalize := hnorm
    growth := fun _ => 0
    growth_poly := ⟨fun _ => 0, polynomiallyBounded_iff_le.mpr ⟨0, 0, fun _ => Nat.zero_le _⟩,
      fun _ => Nat.le_refl 0⟩
    preserve_onInput := fun _ (crs : CRS) (result : Option CRS × CRS) hres => by
      change result ∈ (PMF.pure (some crs, crs)).support at hres
      rw [PMF.mem_support_pure_iff] at hres; subst hres; exact Nat.le_refl _
    preserve_onBackdoor := fun _ (crs : CRS) (result : CRS × CRS) hres => by
      change result ∈ (PMF.pure (crs, crs)).support at hres
      rw [PMF.mem_support_pure_iff] at hres; subst hres; exact Nat.le_refl _ }⟩

private theorem fcrs_handle_step {n : ℕ} [NeZero n] {CRS : Type} {enc : CRS ↪ List Bool}
    (dec : Decoder enc) (sample : ℕ → ProbComp CRS) (κ : ℕ) (C : Finset (Fin n))
    (b : ℕ) {State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (q : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit) (crs : CRS) (s : State)
    {r : protocolSpec n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) q}
    {nextCrs : CRS} {nextState : State}
    (hx : ((r, nextCrs), nextState) ∈ (ProbOracleComp.runWith oracle
      (ProbOracleComp.lowerWith WordInterface.empty b
        (((corruptRouter C ((fcrs n sample).toProtocol κ C)).handle q).run crs)) s).support) :
    nextCrs = crs ∧
      ((WordInterface.protocol (crsPartyPort n dec)
        (WordPort.sum (crsPartyPort n dec) (crsBackPort dec))).reply q r).length ≤
          (enc crs).length + 2 := by
  let iface := WordInterface.protocol (crsPartyPort n dec)
    (WordPort.sum (crsPartyPort n dec) (crsBackPort dec))
  have ofPure : ∀ {r₀ : protocolSpec n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) q},
      ((r, nextCrs), nextState) ∈ (PMF.pure ((r₀, crs), s)).support →
      (iface.reply q r₀).length ≤ (enc crs).length + 2 →
      nextCrs = crs ∧ (iface.reply q r).length ≤ (enc crs).length + 2 := by
    intro r₀ hp hlen
    rw [PMF.mem_support_pure_iff] at hp
    cases hp
    exact ⟨rfl, hlen⟩
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi] at hx
      exact ofPure hx (Nat.zero_le _)
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hx
      refine ofPure hx ?_
      change (encSilentOption enc (some crs)).length ≤ (enc crs).length + 2
      simp only [encSilentOption_some, List.length_cons]; omega
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi] at hx
      refine ofPure hx ?_
      change (encSum (encSilentOption enc) enc (Sum.inl (some crs))).length ≤ (enc crs).length + 2
      simp only [encSum_inl, encSilentOption_some, List.length_cons]; omega
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi] at hx
      refine ofPure hx ?_
      change (encSum (encSilentOption enc) enc (Sum.inl none)).length ≤ (enc crs).length + 2
      simp only [encSum_inl, encSilentOption_none, List.length_cons, List.length_nil]; omega
  · rw [corruptRouter_handle_inr_inr] at hx
    refine ofPure hx ?_
    change (encSum (encSilentOption enc) enc (Sum.inr crs)).length ≤ (enc crs).length + 2
    simp only [encSum_inr, List.length_cons]; omega

private theorem fcrs_repliesFitOn_of_le {n : ℕ} [NeZero n] {CRS : Type} {enc : CRS ↪ List Bool}
    (dec : Decoder enc) (sample : ℕ → ProbComp CRS) (κ : ℕ) (C : Finset (Fin n))
    {B : ℕ} (b : ℕ) {α State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp
      (protocolSpec n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS)) α)
    {crs : CRS} (hcrs : (enc crs).length ≤ B) (s : State) :
    RepliesFitOn (corruptRouter C ((fcrs n sample).toProtocol κ C))
      WordInterface.empty
      (WordInterface.protocol (crsPartyPort n dec)
        (WordPort.sum (crsPartyPort n dec) (crsBackPort dec)))
      b (B + 2) oracle prog crs s := by
  induction prog generalizing crs s with
  | pure a =>
    exact RepliesFitOn.pure (m := corruptRouter C ((fcrs n sample).toProtocol κ C)) a crs s
  | liftBind q cont ih =>
    cases q with
    | inl k => exact .coin fun a => ih a hcrs s
    | inr q =>
      refine .query (fun x hx => ?_) (fun x hx => ?_)
      · rcases x with ⟨⟨reply, nextCrs⟩, nextState⟩
        exact (fcrs_handle_step dec sample κ C b oracle q crs s hx).2.trans
          (Nat.add_le_add_right hcrs 2)
      · rcases x with ⟨⟨reply, nextCrs⟩, nextState⟩
        have hnext : nextCrs = crs := (fcrs_handle_step dec sample κ C b oracle q crs s hx).1
        exact ih reply (hnext ▸ hcrs) nextState

/-- Every reachable run of `corruptRouter C ((fcrs n sample).toProtocol κ C)` fits its exported
word replies in `B + 2` bits whenever every CRS supported by `sample κ` has encoded length at most
`B`. (This is a reachable-state bound on initial strings in `(sample κ).eval.support`, not a global
bound on arbitrary unreachable stored strings.) -/
theorem fcrs_repliesFitOn {n : ℕ} [NeZero n] {CRS : Type} {enc : CRS ↪ List Bool}
    (dec : Decoder enc) (sample : ℕ → ProbComp CRS) (κ : ℕ) (C : Finset (Fin n))
    {B : ℕ} (hB : ∀ crs ∈ (sample κ).eval.support, (enc crs).length ≤ B)
    (b : ℕ) {α State : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp
      (protocolSpec n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS)) α)
    {crs : CRS}
    (hcrs : crs ∈ (corruptRouter C ((fcrs n sample).toProtocol κ C)).init.eval.support)
    (s : State) :
    RepliesFitOn (corruptRouter C ((fcrs n sample).toProtocol κ C))
      WordInterface.empty
      (WordInterface.protocol (crsPartyPort n dec)
        (WordPort.sum (crsPartyPort n dec) (crsBackPort dec)))
      b (B + 2) oracle prog crs s :=
  fcrs_repliesFitOn_of_le dec sample κ C b oracle prog (hB crs hcrs) s

end Cslib.Crypto.Protocols.UC
