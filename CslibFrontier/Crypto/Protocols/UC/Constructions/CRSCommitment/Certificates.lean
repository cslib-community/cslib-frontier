/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.SimStep
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition

/-!
# Strict-PPT certificates for the simulator of the dual-mode DDH commitment

This module certifies the dummy-adversary simulator `crsCommitSim F d` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Core.lean` in the uniform strict-PPT
word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#8377, #5293). Its two steps are
certified as word programs in
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/SimStep.lean`; this module adds the
size bounds and assembles the certificate.

The simulator sanitizes its state on every entry and exit of an activation
(`sanitizeSimState`): stored words are clamped to `elemLenBound`, stored exponents are reduced
modulo the group order. So every reply it exports and every state it reaches after an activation
has size polynomial in the security parameter, from every state. Hence the simulator composes with
every strict-PPT adversary, with no admissibility condition on the adversary.

## Model boundary

Everything here is stated in this library's static-corruption, pull-based, uniform strict-PPT word
model; no equivalence with ITM UC [Canetti2020] is claimed. The only hypothesis is that the family
of group descriptions `d : ℕ → F.Desc` hard-wired into the simulator is computable in polynomial
time from the unary security parameter.

## Main definitions

* `Cslib.Crypto.Protocols.UC.crsCommitSimCertificate`: the strict-PPT certificate of
  `crsCommitSim F d` over `crsCommitIdealNetPort` and `crsCommitRealNetPort`, with states presented
  by `crsSimWordCodec`.

## Main results

* `Cslib.Crypto.Protocols.UC.crsCommitSim_isReplyBounded`: every exported reply of `crsCommitSim`
  is polynomially bounded, from every state.
* `Cslib.Crypto.Protocols.UC.crsCommitSim_isPPT`: `crsCommitSim F d` is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.crsCommitSim_boundedState`: every state reached by an activation has
  an encoding of polynomially bounded length, from every state.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_crsCommitSim`: the composition of `crsCommitSim F d`
  with every strict-PPT adversary is strict PPT.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: the ideal
  functionalities for commitments and for a common reference string.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Size of a sanitized state -/

private theorem length_encOption_simCommit_sanitize_le {q : ℕ} (hq : 0 < q) (B : ℕ)
    (st : CRSSimState) :
    (encOption encCRSSimCommit (sanitizeSimState B q st).simCommit).length ≤
      6 * B + (encNat q).length + 4 := by
  cases hc : st.simCommit with
  | none => simp [sanitizeSimState, hc]
  | some sc =>
    have h₁ := length_clampWord_le B sc.msg.c₁
    have h₂ := length_clampWord_le B sc.msg.c₂
    have hr := length_encNat_mod_le sc.rand hq
    simp only [sanitizeSimState, hc, Option.map_some, encOption_some, List.length_cons,
      encCRSSimCommit_apply, encCRSSimCommitFields, length_encProd, length_encCRSCommitMsg]
    omega

private theorem length_encCRSSimRec_sanitize_le (B q : ℕ) (st : CRSSimState) :
    (encCRSSimRec (sanitizeSimState B q st).recState).length ≤ 3 * B + 3 := by
  have hsome (c : CRSCommitMsg) (h : c.c₁.length ≤ B ∧ c.c₂.length ≤ B) :
      (encCRSSimRec (.committed (some c))).length ≤ 3 * B + 3 := by
    change (true :: true :: encCRSCommitMsg c).length ≤ _
    rw [List.length_cons, List.length_cons, length_encCRSCommitMsg]
    omega
  have hnone : (encCRSSimRec (.committed none)).length ≤ 3 * B + 3 :=
    (by decide : ([true] : List Bool).length ≤ 3).trans (Nat.le_add_left 3 _)
  rcases hr : st.recState with _ | (_ | c) | _
  · simp only [sanitizeSimState, hr]
    exact (by decide : ([false, false] : List Bool).length ≤ 3).trans (Nat.le_add_left 3 _)
  · simp only [sanitizeSimState, hr]
    exact hnone
  · simp only [sanitizeSimState, hr]
    split_ifs with h
    · exact hsome c h
    · exact hnone
  · simp only [sanitizeSimState, hr]
    exact (by decide : ([false, true] : List Bool).length ≤ 3).trans (Nat.le_add_left 3 _)

/-- The encoding of a sanitized simulator state has length at most
`26 * B + 6 * (encNat q).length + 24`, for the clamp bound `B` and every positive modulus `q`. -/
private theorem length_encCRSSimState_sanitizeSimState_le {q : ℕ} (hq : 0 < q) (B : ℕ)
    (st : CRSSimState) :
    (encCRSSimState (sanitizeSimState B q st)).length ≤ 26 * B + 6 * (encNat q).length + 24 := by
  have hx : (encNat (sanitizeSimState B q st).x).length ≤ (encNat q).length :=
    length_encNat_mod_le st.x hq
  have hs : (encNat (sanitizeSimState B q st).s).length ≤ (encNat q).length :=
    length_encNat_mod_le st.s hq
  have h₁ : (sanitizeSimState B q st).wh.length ≤ B := length_clampWord_le B st.wh
  have h₂ : (sanitizeSimState B q st).wu.length ≤ B := length_clampWord_le B st.wu
  have h₃ : (sanitizeSimState B q st).wv.length ≤ B := length_clampWord_le B st.wv
  have h₄ : (sanitizeSimState B q st).wDelta.length ≤ B := length_clampWord_le B st.wDelta
  have hsc := length_encOption_simCommit_sanitize_le hq B st
  have hrec := length_encCRSSimRec_sanitize_le B q st
  have hex : (encOption encBool (sanitizeSimState B q st).extracted).length ≤ 2 := by
    change (encOption encBool st.extracted).length ≤ 2
    cases st.extracted <;> simp
  simp only [encCRSSimState_apply, encCRSSimStateFields, length_encProd, encBits_apply]
  omega

/-! ### Replies and states of one activation -/

/-- Every possible result of a typed program satisfies `P`, whatever the replies to its calls. -/
private def AllOut {ι : Type} {spec : ι → Type} {α : Type} (P : α → Prop)
    (prog : ProbOracleComp spec α) : Prop :=
  ∀ y ∈ OracleComp.support prog, P y

private theorem allOut_pure {ι : Type} {spec : ι → Type} {α : Type} {P : α → Prop} {a : α}
    (h : P a) : AllOut P (pure a : ProbOracleComp spec α) := fun y hy => by
  rw [OracleComp.eq_of_mem_supportWith_pure hy]
  exact h

private theorem allOut_bind {ι : Type} {spec : ι → Type} {α β : Type} {P : β → Prop}
    {x : ProbOracleComp spec α} {f : α → ProbOracleComp spec β} (h : ∀ a, AllOut P (f a)) :
    AllOut P (x >>= f) := fun y hy => by
  obtain ⟨a, -, ha⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  exact h a y ha

private theorem support_lowerWith_subset {ι : Type} {E : ι → Type} {α : Type}
    (I : WordInterface E) (limit : ℕ) (prog : ProbOracleComp E α) :
    OracleComp.support (ProbOracleComp.lowerWith I limit prog) ⊆ OracleComp.support prog := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.support,
    OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) prog

private theorem simCommit_sanitize_fits {B q : ℕ} (hq : 0 < q) {s : CRSSimState}
    {sc : CRSSimCommit} (h : (sanitizeSimState B q s).simCommit = some sc) :
    (sc.msg.c₁.length ≤ B ∧ sc.msg.c₂.length ≤ B) ∧ sc.rand < q := by
  cases hs : s.simCommit with
  | none => simp [sanitizeSimState, hs] at h
  | some sc₀ =>
    simp only [sanitizeSimState, hs, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨⟨length_clampWord_le _ _, length_clampWord_le _ _⟩, Nat.mod_lt _ hq⟩

private theorem length_encNat_openRand_le {q : ℕ} (hq : 0 < q) (b : Bool) {r : ℕ} (hr : r < q)
    (s : ℕ) : (encNat (if b then (r + q - s) % q else r)).length ≤ (encNat q).length := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact length_encNat_mono hr.le
  · simp only [↓reduceIte]
    exact length_encNat_mod_le _ hq

/-- The postcondition of one activation of the simulator at the description `desc`: the reply fits
the size predicate of the real network port, and the new state is sanitized. -/
private abbrev SimPost (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (y : RoutedNetR CommitmentOutput CRSCommitFullNetR × CRSSimState) : Prop :=
  CRSCommitReplyFits (elemLenBound F desc) (encNat (F.order desc)).length y.1 ∧
    ∃ st, y.2 = sanitizeSimState (elemLenBound F desc) (F.order desc) st

private theorem crsCommitSimWith_handle_post (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (sI sR : ProbComp ℕ)
    (qIn : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ) (s : CRSSimState) :
    AllOut (SimPost F desc) (((crsCommitSimWith F desc C sI sR).handle qIn).run s) := by
  have hq := (F.prime_order desc).pos
  rcases qIn with p | (_ | _ | c | o) | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
    dsimp only [crsCommitSimWith, StateT.run] <;>
    repeat' first
      | exact allOut_pure ⟨trivial, _, rfl⟩
      | exact allOut_pure
          ⟨⟨length_clampWord_le _ _, length_clampWord_le _ _, length_clampWord_le _ _⟩, _, rfl⟩
      | exact allOut_pure
          ⟨⟨length_smul_encode_le F desc _ _, length_smul_encode_le F desc _ _⟩, _, rfl⟩
      | exact allOut_pure ⟨(simCommit_sanitize_fits hq (by assumption)).1, _, rfl⟩
      | exact allOut_pure
          ⟨length_encNat_openRand_le hq _ (simCommit_sanitize_fits hq (by assumption)).2 _, _, rfl⟩
      | exact allOut_pure ⟨length_encNat_openRand_le hq _ (Nat.mod_lt _ hq) _, _, rfl⟩
      | refine allOut_bind fun _ => ?_
      | split

/-! ### Polynomial bounds in the security parameter -/

private theorem polyBounded_elemLenBound (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => elemLenBound F (d p.secParam)) := by
  have hκ : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  simpa using (computableInPolyTime_elemLenBound F (hd.comp hκ)).polyBounded_length

private theorem polyBounded_length_order (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => (encNat (F.order (d p.secParam))).length) := by
  have hκ : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  simpa using
    (PrimeOrderGroupFamily.computableInPolyTime_order_comp (hd.comp hκ)).polyBounded_length

/-- Every encoded reply that `crsCommitSim F d` exports on `crsCommitRealNetPort`, in any
activation from any state, has length polynomial in the security parameter: at most
`5 * elemLenBound F (d κ) + (encNat (F.order (d κ))).length + 8` bits (#8377, #5293;
static-corruption, pull-based word model, not ITM UC [Canetti2020]). -/
theorem crsCommitSim_isReplyBounded (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    Machine.IsReplyBounded (crsCommitSim F d)
      (WordInterface.net crsCommitIdealNetPort) (WordInterface.net crsCommitRealNetPort) :=
  ⟨fun p => 5 * elemLenBound F (d p.secParam) + (encNat (F.order (d p.secParam))).length + 8,
    (((PolyBounded.const 5).mul (polyBounded_elemLenBound F hd)).add
      (polyBounded_length_order F hd)).add (PolyBounded.const 8),
    fun p q s x hx => length_crsCommitRealNetPort_reply_le
      (crsCommitSimWith_handle_post F (d p.secParam) p.corrupted _ _ q s x
        (support_lowerWith_subset _ _ _ hx)).1⟩

/-! ### The certificate -/

/-- The state bound of one activation at the parameter `p`. -/
private noncomputable abbrev stateBound (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) : ℕ :=
  26 * elemLenBound F (d p.secParam) + 6 * (encNat (F.order (d p.secParam))).length + 24

private theorem polyBounded_stateBound (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (stateBound F d) :=
  (((PolyBounded.const 26).mul (polyBounded_elemLenBound F hd)).add
    ((PolyBounded.const 6).mul (polyBounded_length_order F hd))).add (PolyBounded.const 24)

private theorem length_encCRSSimState_handle_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) (q : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ) (s : CRSSimState)
    (y : RoutedNetR CommitmentOutput CRSCommitFullNetR × CRSSimState)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net crsCommitIdealNetPort) p.replyBound
        (((crsCommitSim F d p.secParam p.corrupted).handle q).run s))) :
    (encCRSSimState y.2).length ≤ stateBound F d p := by
  obtain ⟨st, hst⟩ := (crsCommitSimWith_handle_post F (d p.secParam) p.corrupted _ _ q s y
    (support_lowerWith_subset _ _ _ hy)).2
  rw [hst]
  exact length_encCRSSimState_sanitizeSimState_le (F.prime_order _).pos _ _

/-- Strict-PPT certificate of the simulator `crsCommitSim F d` over `crsCommitIdealNetPort` and
`crsCommitRealNetPort`, for group descriptions `d κ` computable in polynomial time from the unary
security parameter (#8377, #5293; static-corruption, pull-based word model, not ITM UC
[Canetti2020]). States are presented by `crsSimWordCodec` at every security parameter and
corruption set. The growth bound `26 * elemLenBound F (d κ) + 6 * (encNat (F.order (d κ))).length +
24` does not depend on the request: it bounds the encoding of every state reached by an activation,
because every activation ends in a sanitized state. -/
noncomputable def crsCommitSimCertificate (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PPTCertificate (crsCommitSim F d)
      (WordInterface.net crsCommitIdealNetPort) (WordInterface.net crsCommitRealNetPort) where
  codec _ _ := crsSimWordCodec
  init := crsCommitSim_init_isPPTOn F hd
  handle := crsCommitSim_handle_isOraclePPTOn F hd
  normalize := (crsSimStateDecoder.computableInPolyTime.encoding_comp.comp
    (ComputableInPolyTime.snd (encPPTParam 2) encBits)).of_enc_eq fun _ => by
    simp only [Function.comp_apply, crsSimWordCodec_enc, crsSimWordCodec_decode]; rfl
  growth p _ := stateBound F d p
  growth_poly := (polyBounded_stateBound F hd).comp (g := Prod.fst)
    (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  preserve p request s result hresult := by
    unfold wordHandle at hresult
    dsimp only at hresult
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    change (crsSimWordCodec.enc y.2).length ≤ _
    rw [crsSimWordCodec_enc]
    exact (length_encCRSSimState_handle_le F d p _ _ y hy).trans (Nat.le_add_left _ _)

/-- The simulator `crsCommitSim F d` is uniform strict PPT over `crsCommitIdealNetPort` and
`crsCommitRealNetPort`, when the group descriptions `d κ` are computable in polynomial time from
the unary security parameter (#8377, #5293; static-corruption, pull-based word model, not ITM UC
[Canetti2020]). -/
theorem crsCommitSim_isPPT (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (crsCommitSim F d).IsPPT crsCommitIdealNetPort crsCommitRealNetPort :=
  ⟨crsCommitSimCertificate F hd⟩

/-- Every state that `crsCommitSim F d` reaches by one activation, from any state, is encoded by
the codec of `crsCommitSimCertificate` in at most `B p` bits, for a bound `B` polynomial in the
activation parameter: `26 * elemLenBound F (d κ) + 6 * (encNat (F.order (d κ))).length + 24`
(#8377, #5293; static-corruption, pull-based word model, not ITM UC [Canetti2020]). -/
theorem crsCommitSim_boundedState (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ∃ B : PPTParam 2 → ℕ, PolyBounded (fun p => (encPPTParam 2 p).length) B ∧
      ∀ (p : PPTParam 2) q s y,
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net crsCommitIdealNetPort)
          p.replyBound (((crsCommitSim F d p.secParam p.corrupted).handle q).run s)) →
        (((crsCommitSimCertificate F hd).codec p.secParam p.corrupted).enc y.2).length ≤ B p := by
  refine ⟨stateBound F d, polyBounded_stateBound F hd, fun p q s y hy => ?_⟩
  change (crsSimWordCodec.enc y.2).length ≤ _
  rw [crsSimWordCodec_enc]
  exact length_encCRSSimState_handle_le F d p q s y hy

/-- Composing `crsCommitSim F d` with any uniform strict-PPT real adversary `A` yields a uniform
strict-PPT ideal adversary `compSim (crsCommitSim F d) A`, with no admissibility condition on `A`,
via `PPTCertificate.isPPT_comp_of_replyBounded_boundedState` (#8377, #5293; static-corruption,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem isPPT_compSim_crsCommitSim (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR Q R}
    (hA : A.IsPPT crsCommitRealNetPort ctl) :
    (compSim (crsCommitSim F d) A).IsPPT crsCommitIdealNetPort ctl := by
  obtain ⟨certA⟩ := hA
  obtain ⟨B, hB, hstate⟩ := crsCommitSim_boundedState F hd
  exact certA.isPPT_comp_of_replyBounded_boundedState (crsCommitSimCertificate F hd)
    (crsCommitSim_isReplyBounded F hd) B hB
    fun p q s y hy => (hstate p q s y hy).trans (le_max_left _ _)

end Cslib.Crypto.Protocols.UC
