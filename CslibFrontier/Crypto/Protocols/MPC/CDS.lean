/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.PSM
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Probability.PMF.RestrictSupport

/-!
# Conditional Disclosure of Secrets (GIKM '98 / '00) and `AccessScheme` Bridges

Formalizes the unbundled multiparty Conditional Disclosure of Secrets (CDS) model of Gertner,
Ishai, Kushilevitz, and Malkin ([GertnerIshaiKushilevitzMalkin1998],
[GertnerIshaiKushilevitzMalkin2000]) with party-indexed input and message alphabets and
`Prop`-valued predicates, together with reductions from Private Simultaneous Messages (`PSMScheme`)
and bidirectional bridges with secret sharing (`Cslib.Crypto.Protocols.SecretSharing.AccessScheme`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CDSScheme`, `CDSScheme.msg`, `CDSScheme.msgDist`,
  `CDSScheme.IsCorrect`, `CDSScheme.IsPrivate`: dependent-alphabet multiparty CDS protocol and
  correctness/privacy predicates over `Prop`-valued predicates `(∀ i, X i) → Prop`.
* `Cslib.Crypto.Protocols.MPC.cdsOfPSM`, `cdsOfPSMBool`: reductions from conditional-release and
  1-bit `PSMScheme` to `CDSScheme`.
* `Cslib.Crypto.Protocols.MPC.cdsActiveCoalition`, `accessPred`, `cdsOfAccessScheme`,
  `accessSchemeOfCDS`: bidirectional translations between `AccessScheme` and silent-on-false
  `CDSScheme` (with `@[simp]` accessors `accessSchemeOfCDS_access`, `accessSchemeOfCDS_sources`,
  and `accessSchemeOfCDS_share`).

## Main results

* `Cslib.Crypto.Protocols.MPC.CDSScheme.isCorrect_iff_forall_support`,
  `CDSScheme.isCorrect_of_forall`: support-level and universal correctness criteria.
* `Cslib.Crypto.Protocols.MPC.cds_of_psm`, `cds_of_psm_bool`: correctness and perfect privacy of
  CDS built from conditional-release PSM.
* `Cslib.Crypto.Protocols.MPC.cds_of_accessScheme`: correctness, privacy, and silent inactive
  parties for `cdsOfAccessScheme`.

## Implementation notes

* This module unifies the library's CDS abstraction over arbitrary universes and party-indexed
  `X M : ι → Type*` with `Prop`-valued predicates and separate `IsCorrect`/`IsPrivate` predicates,
  allowing both `AccessScheme` bridges (`Option (Share i)` for dependent `Share : Party → Type*`)
  and GIKM PIR compilers (`CslibFrontier/Crypto/Protocols/PIR/Symmetric/GIKM/Malicious.lean`).
* `accessSchemeOfCDS` restricts the key space of the induced `AccessScheme` to
  `{r : R // r ∈ cds.randDist.support}` (`PMF.restrictSupport`) because `AccessScheme.correct`
  quantifies universally over all keys `k : Key`, whereas `CDSScheme.IsCorrect` guarantees decoding
  over `m ∈ (C.msgDist x s).support`.
* Bibliographic metadata for [GertnerIshaiKushilevitzMalkin1998] and
  [GertnerIshaiKushilevitzMalkin2000] was verified via Crossref / OpenAlex records; internal theorem
  and page locators are omitted and `CslibFrontierResults` registration is deferred.

## References

* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting data privacy in private information
  retrieval schemes*][GertnerIshaiKushilevitzMalkin1998], STOC 1998, pp. 151–160.
* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting Data Privacy in Private
  Information Retrieval Schemes*][GertnerIshaiKushilevitzMalkin2000], J. Comput. Syst. Sci. 60(3),
  pp. 592–629, 2000.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

/-- A Conditional Disclosure of Secrets (CDS) protocol with parties `ι`, input types `X`, message
types `M`, secret space `S`, and shared randomness distribution `randDist` over `R`
([GertnerIshaiKushilevitzMalkin1998], [GertnerIshaiKushilevitzMalkin2000]). -/
structure CDSScheme (ι : Type*) (X M : ι → Type*) (S R : Type*) where
  /-- Unified distribution of the common randomness shared by the parties. -/
  randDist : PMF R
  /-- Party `i`'s encoder given its input `x i`, the secret `s`, and shared randomness `r`. -/
  enc : ∀ i, X i → S → R → M i
  /-- Referee's decoder given public inputs `x` and received message tuple `m`. -/
  dec : (∀ i, X i) → (∀ i, M i) → S

namespace CDSScheme

variable {ι : Type*} {X M : ι → Type*} {S R : Type*}

/-- Deterministic message tuple produced on inputs `x`, secret `s`, and randomness `r`. -/
@[expose] def msg (C : CDSScheme ι X M S R) (x : ∀ i, X i) (s : S) (r : R) : ∀ i, M i :=
  fun i => C.enc i (x i) s r

/-- Message distribution induced by `C.randDist` on inputs `x` and secret `s`. -/
@[expose] noncomputable def msgDist (C : CDSScheme ι X M S R) (x : ∀ i, X i) (s : S) :
    PMF (∀ i, M i) :=
  C.randDist.map (C.msg x s)

/-- CDS correctness for predicate `P`: whenever `P x` holds, every supported message tuple
decodes to the secret `s`. -/
@[expose] def IsCorrect (C : CDSScheme ι X M S R) (P : (∀ i, X i) → Prop) : Prop :=
  ∀ x s m, P x → m ∈ (C.msgDist x s).support → C.dec x m = s

/-- CDS perfect secret-hiding privacy for predicate `P`: whenever `¬ P x`, any two secrets induce
the exact same message distribution. -/
@[expose] def IsPrivate (C : CDSScheme ι X M S R) (P : (∀ i, X i) → Prop) : Prop :=
  ∀ x s s', ¬ P x → C.msgDist x s = C.msgDist x s'

/-- Correctness holds iff every randomness outcome in `randDist.support` decodes to `s`. -/
theorem isCorrect_iff_forall_support (C : CDSScheme ι X M S R) (P : (∀ i, X i) → Prop) :
    C.IsCorrect P ↔ ∀ x, P x → ∀ s r, r ∈ C.randDist.support → C.dec x (C.msg x s r) = s := by
  constructor
  · intro h x hx s r hr
    exact h x s (C.msg x s r) hx ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, hr, rfl⟩)
  · intro h x s m hx hm
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    exact h x hx s r hr

/-- Universal deterministic decoding implies exact CDS correctness. -/
theorem isCorrect_of_forall (C : CDSScheme ι X M S R) (P : (∀ i, X i) → Prop)
    (h : ∀ x, P x → ∀ s r, C.dec x (C.msg x s r) = s) : C.IsCorrect P :=
  (C.isCorrect_iff_forall_support P).mpr fun x hx s r _ => h x hx s r

end CDSScheme

/-- Construct a `CDSScheme` for `P` from a `PSMScheme` computing
`fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none`. -/
@[expose] def cdsOfPSM {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S)) (s₀ : S) :
    CDSScheme ι X M S R where
  randDist := psm.randDist
  enc i xi s r := psm.enc i (xi, s) r
  dec _ m := (psm.dec m).getD s₀

/-- **GIKM PSM → CDS Reduction**: any correct and perfectly private PSM for the conditional release
function `if P x then some s else none` yields a correct and perfectly private CDS scheme for
`fun x => P x = true` ([GertnerIshaiKushilevitzMalkin1998],
[GertnerIshaiKushilevitzMalkin2000]). -/
theorem cds_of_psm {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S))
    (P : (∀ i, X i) → Bool) (i₀ : ι) (s₀ : S)
    (hcorr : psm.IsCorrect fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none)
    (hpriv : psm.IsPerfectlyPrivate
      fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none) :
    (cdsOfPSM psm s₀).IsCorrect (fun x => P x = true) ∧
      (cdsOfPSM psm s₀).IsPrivate (fun x => P x = true) := by
  refine ⟨fun x s m hPx hm => ?_, fun x s s' hPx => ?_⟩
  · have hdec := hcorr (fun i => (x i, s)) m hm
    simp only [cdsOfPSM, hdec, hPx, ↓reduceIte, Option.getD_some]
  · have hfalse : P x = false := Bool.eq_false_iff.mpr hPx
    exact psm.msgDist_eq_of_isPerfectlyPrivate hpriv (by simp [hfalse])

/-- Construct a 1-bit `CDSScheme` for `P` from a `PSMScheme` computing `P x && s`. -/
@[expose] def cdsOfPSMBool {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool) :
    CDSScheme ι X M Bool R where
  randDist := psm.randDist
  enc i xi s r := psm.enc i (xi, s) r
  dec _ m := psm.dec m

/-- **GIKM 1-Bit PSM → CDS Reduction**: any correct and perfectly private PSM for
`fun xs => P x && s` yields a correct and perfectly private 1-bit CDS scheme for
`fun x => P x = true` ([GertnerIshaiKushilevitzMalkin1998],
[GertnerIshaiKushilevitzMalkin2000]). -/
theorem cds_of_psm_bool {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool)
    (P : (∀ i, X i) → Bool) (i₀ : ι)
    (hcorr : psm.IsCorrect fun xs => P (fun i => (xs i).1) && (xs i₀).2)
    (hpriv : psm.IsPerfectlyPrivate fun xs => P (fun i => (xs i).1) && (xs i₀).2) :
    (cdsOfPSMBool psm).IsCorrect (fun x => P x = true) ∧
      (cdsOfPSMBool psm).IsPrivate (fun x => P x = true) := by
  refine ⟨fun x s m hPx hm => ?_, fun x s s' hPx => ?_⟩
  · have hdec := hcorr (fun i => (x i, s)) m hm
    simpa [cdsOfPSMBool, hPx] using hdec
  · have hfalse : P x = false := Bool.eq_false_iff.mpr hPx
    exact psm.msgDist_eq_of_isPerfectlyPrivate hpriv (by simp [hfalse])

/-- Coalition of parties whose indicator bit in `x : Party → Bool` is `true`. -/
@[expose] def cdsActiveCoalition {Party : Type*} [Fintype Party] (x : Party → Bool) :
    Finset Party :=
  Finset.univ.filter fun i => x i = true

/-- Indicator-set predicate of a monotone access structure `A`. -/
@[expose] def accessPred {Party : Type*} [Fintype Party] (A : AccessStructure Party)
    (x : Party → Bool) : Prop :=
  A.authorized (cdsActiveCoalition x)

/-- Construct a `CDSScheme` for the authorized-set predicate of an `AccessScheme` under any
allowed key source `μ`. Active parties reveal their share; inactive parties send `none`. -/
@[expose] def cdsOfAccessScheme {Secret Key Party : Type*} [Fintype Party]
    {Share : Party → Type*} (scheme : AccessScheme Secret Key Party Share) (μ : PMF Key) :
    CDSScheme Party (fun _ => Bool) (fun i => Option (Share i)) Secret Key where
  randDist := μ
  enc i b s k := if b then some (scheme.share k s i) else none
  dec x m :=
    let S := cdsActiveCoalition x
    if h : ∀ i : S, (m i.val).isSome then
      scheme.reconstruct S fun i => (m i.val).get (h i)
    else
      scheme.reconstruct ∅ fun i => False.elim (Finset.notMem_empty i.val i.property)

/-- **`AccessScheme` → CDS Bridge**: every `AccessScheme` with an allowed source `μ ∈ sources`
induces a correct and perfectly private `CDSScheme` for `accessPred scheme.access`, and inactive
parties deterministically send `none`. -/
theorem cds_of_accessScheme {Secret Key Party : Type*} [Fintype Party]
    {Share : Party → Type*} (scheme : AccessScheme Secret Key Party Share)
    {μ : PMF Key} (hμ : μ ∈ scheme.sources) :
    (cdsOfAccessScheme scheme μ).IsCorrect (accessPred scheme.access) ∧
      (cdsOfAccessScheme scheme μ).IsPrivate (accessPred scheme.access) ∧
      ∀ i s k, (cdsOfAccessScheme scheme μ).enc i false s k = none := by
  refine ⟨fun x s m hauth hm => ?_, fun x s₀ s₁ hunauth => ?_, fun _ _ _ => rfl⟩
  · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    have hsome : ∀ i : cdsActiveCoalition x,
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).isSome := fun i => by
      have hi : x i.val = true := (Finset.mem_filter.mp i.property).2
      simp [CDSScheme.msg, cdsOfAccessScheme, hi]
    change (if h : ∀ i : cdsActiveCoalition x,
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).isSome then
      scheme.reconstruct (cdsActiveCoalition x) fun i =>
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).get (h i)
      else _) = s
    have hview : (fun i : cdsActiveCoalition x =>
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).get (hsome i)) =
        fun i : cdsActiveCoalition x => scheme.share k s i.val := by
      funext i
      have hi : x i.val = true := (Finset.mem_filter.mp i.property).2
      simp [CDSScheme.msg, cdsOfAccessScheme, hi]
    rw [dite_eq_left_of_eq_true (eq_true hsome), hview]
    exact scheme.correct k s (cdsActiveCoalition x) hauth
  · let lift : ((i : cdsActiveCoalition x) → Share i.val) → ∀ i : Party, Option (Share i) :=
      fun v i => if hi : x i = true then
        some (v ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) else none
    have hmsg (s : Secret) :
        (cdsOfAccessScheme scheme μ).msgDist x s =
          (scheme.viewDist μ (cdsActiveCoalition x) s).map lift := by
      rw [CDSScheme.msgDist, AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp]
      refine congrArg (fun g => μ.map g) (funext fun k => funext fun i => ?_)
      by_cases hi : x i = true <;> simp [CDSScheme.msg, cdsOfAccessScheme, lift, hi]
    rw [hmsg s₀, hmsg s₁, scheme.viewDist_eq_of_not_authorized hμ hunauth s₀ s₁]

private theorem accessSchemeOfCDS_correct {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] {M : Party → Type*} (A : AccessStructure Party)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R) (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i) (hcorr : cds.IsCorrect (accessPred A))
    (k : {r : R // r ∈ cds.randDist.support}) (s : Secret) (S : Finset Party)
    (hauth : A.authorized S) :
    cds.dec (fun i => decide (i ∈ S))
      (fun i => if _ : i ∈ S then cds.enc i true s k.val else bot i) = s := by
  let x : Party → Bool := fun i => decide (i ∈ S)
  have hcoal : cdsActiveCoalition x = S := by
    ext i
    simp [cdsActiveCoalition, x]
  have hPx : accessPred A x := by
    simpa [accessPred, hcoal] using hauth
  have hmsg : (fun i => if _ : i ∈ S then cds.enc i true s k.val else bot i) =
      cds.msg x s k.val := by
    funext i
    by_cases hi : i ∈ S <;> simp [CDSScheme.msg, x, hi, hsilent]
  rw [hmsg]
  exact hcorr x s (cds.msg x s k.val) hPx
    ((PMF.mem_support_map_iff _ _ _).mpr ⟨k.val, k.property, rfl⟩)

private theorem accessSchemeOfCDS_view_indist {Secret Party R : Type*} [Fintype Party]
    {M : Party → Type*} (A : AccessStructure Party)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R) (hpriv : cds.IsPrivate (accessPred A))
    (P : PMF {r : R // r ∈ cds.randDist.support})
    (hP : P ∈ SourceClass.singleton (restrictSupport cds.randDist))
    (S : Finset Party) (hunauth : ¬ A.authorized S) (s₀ s₁ : Secret) :
    AccessStructure.viewDistOf P (fun k s i => cds.enc i true s k.val) S s₀ =
      AccessStructure.viewDistOf P (fun k s i => cds.enc i true s k.val) S s₁ := by
  classical
  rw [Set.mem_singleton_iff.mp hP]
  let x : Party → Bool := fun i => decide (i ∈ S)
  have hcoal : cdsActiveCoalition x = S := by
    ext i
    simp [cdsActiveCoalition, x]
  have hPx : ¬ accessPred A x := by
    simpa [accessPred, hcoal] using hunauth
  let proj : (∀ i : Party, M i) → ((i : S) → M i.val) := fun m i => m i.val
  have hview (s : Secret) :
      AccessStructure.viewDistOf (restrictSupport cds.randDist)
        (fun k s' i => cds.enc i true s' k.val) S s =
        (cds.msgDist x s).map proj := by
    rw [AccessStructure.viewDistOf, CDSScheme.msgDist, PMF.map_comp]
    conv_rhs => rw [← PMF.restrictSupport_map_val cds.randDist, PMF.map_comp]
    congr 1
    funext k i
    simp [CDSScheme.msg, proj, x, i.property]
  rw [hview s₀, hview s₁, hpriv x s₀ s₁ hPx]

/-- Construct an `AccessScheme` over an arbitrary monotone `AccessStructure` from a silent-on-false
correct and private `CDSScheme` for `accessPred A`. -/
noncomputable def accessSchemeOfCDS {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] {M : Party → Type*} (A : AccessStructure Party)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R) (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A)) (hpriv : cds.IsPrivate (accessPred A)) :
    AccessScheme Secret {r : R // r ∈ cds.randDist.support} Party M where
  access := A
  sources := SourceClass.singleton (restrictSupport cds.randDist)
  share k s i := cds.enc i true s k.val
  reconstruct S v :=
    cds.dec (fun i => decide (i ∈ S)) fun i => if hi : i ∈ S then v ⟨i, hi⟩ else bot i
  correct := accessSchemeOfCDS_correct A cds bot hsilent hcorr
  view_indist := accessSchemeOfCDS_view_indist A cds hpriv

/-- The access structure of `accessSchemeOfCDS A ...` is `A`. -/
@[simp]
theorem accessSchemeOfCDS_access {Secret Party R : Type*} [Fintype Party] [DecidableEq Party]
    {M : Party → Type*} (A : AccessStructure Party)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R) (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A)) (hpriv : cds.IsPrivate (accessPred A)) :
    (accessSchemeOfCDS A cds bot hsilent hcorr hpriv).access = A := by
  rfl

/-- The source class of `accessSchemeOfCDS A cds ...` is `{restrictSupport cds.randDist}`. -/
@[simp]
theorem accessSchemeOfCDS_sources {Secret Party R : Type*} [Fintype Party] [DecidableEq Party]
    {M : Party → Type*} (A : AccessStructure Party)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R) (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A)) (hpriv : cds.IsPrivate (accessPred A)) :
    (accessSchemeOfCDS A cds bot hsilent hcorr hpriv).sources =
      SourceClass.singleton (restrictSupport cds.randDist) := by
  rfl

/-- Party `i`'s share under `accessSchemeOfCDS` is `cds.enc i true s k.val`. -/
@[simp]
theorem accessSchemeOfCDS_share {Secret Party R : Type*} [Fintype Party] [DecidableEq Party]
    {M : Party → Type*} (A : AccessStructure Party)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R) (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A)) (hpriv : cds.IsPrivate (accessPred A))
    (k : {r : R // r ∈ cds.randDist.support}) (s : Secret) (i : Party) :
    (accessSchemeOfCDS A cds bot hsilent hcorr hpriv).share k s i = cds.enc i true s k.val := by
  rfl

end Cslib.Crypto.Protocols.MPC
