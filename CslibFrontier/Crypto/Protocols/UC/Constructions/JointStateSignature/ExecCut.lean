/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Realize
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.StateCodec
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for Joint-State Signatures

Advancing `#10521` (and still subject to static corruption `C : Finset (Fin 2)`, fixed session
count `m ≥ 1`, pulled scheduling `#8377`, and the shared ideal copy of `fsig` `#6043`; see Scope
below).

`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Realize.lean` hardens the
uncapped ideal target `jucSigTarget m Q R := Computational.Profile.all (jucIdealNetPort m)` with
`jucSigExecCutTarget m control := Computational.Profile.execCut (jucPartyPort m) (jucBackPort m)
control (fsig.multiSession (Fin m)).toProtocol`, and proves `Computational.Witness` / `EmulatesOn`
along with closed `IsPPT` laws under `JucSigAdversaryAdmissible` (which enforces `.steady`).

This module closes the remaining `#10521` gaps for `jucSigProtocol m` without duplicating
`Realize.lean`:

* **Unrouted real network port and concrete `RuntimeBudget` profiles:** defines
  `jucSigProtocolNetPort m` (splitting `jucRealNetPort m = WordPort.sum (jucPartyPort m)
  (jucSigProtocolNetPort m)`), lifts `jucSigExecCutSource` / `jucSigExecCutTarget` to
  zero-error `Computational.RuntimeBudget` concrete profiles `jucSigExecCutRuntimeSource` and
  `jucSigExecCutRuntimeTarget`, and proves `jucSig_execCut_concreteWitness` and
  `jucSig_execCut_concreteEmulates` across arbitrary control ports.
* **Steadiness-free `ExecCap` on both endpoints:** proves ideal-side
  `execCap_multiSig_compSim_jucSigSim_of_cost` (via `Computational.adversaryCap_compSim_of_cost`
  and a `vk`-length invariant for `jucSigSim`) and real-side `execCap_jucSigProtocol_of_cost`
  (via a structural word-length invariant on `(JucState m, SigState)`) requiring only
  `Adversary.IsPPT`, `AdversaryRequestCostBounded`, and a `PolyBounded`
  `WordInterface.requestCost` bound on `Z` (without requiring `ComputableInPolyTime` on the bound)
  — with zero `SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypotheses.
* **Steadiness-free closed strict-PPT output laws:** derives `isPPT_ideal_exec_jucSig_of_cost`
  and `isPPT_real_exec_jucSig_of_cost` directly by absorbing any `AdversaryRequestCostBounded`
  strict-PPT `A` into `Z` before closing `jucSigSim m` against `fsig.multiSession (Fin m)`, again
  with zero `SteadyAdversaryAdmissible` hypotheses (`#5293`, `#10521`).

## Scope

* Fixed `m ≥ 1`, static corruption `C : Finset (Fin 2)`, pulled adversarial scheduling (`#8377`),
  and the shared ideal `fsig` functionality (`#6043`); replacing `fsig` by an EUF-CMA signature
  scheme belongs to `JointStateSignature/Composed/`.
* Removing `JucSigAdversaryAdmissible.steady` from `Computational.Witness` / `EmulatesOn`
  (`jucSigExecCutTarget` requires `(compSim (jucSigSim m) A).IsPPT`) and lifting the environment
  `PolyBounded` `WordInterface.requestCost` bound to unrestricted `Computational.BoundedEmulation`
  remain open under `#5293` and `#10521`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucSigProtocolNetPort`: unrouted network port of `jucSigProtocol m`.
* `Cslib.Crypto.Protocols.UC.jucSigExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.jucSigExecCutRuntimeTarget`: zero-error `RuntimeBudget` source and
  ideal target profiles wrapping `jucSigExecCutSource` and `jucSigExecCutTarget`.

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_multiSig_compSim_jucSigSim_of_cost`: steadiness-free
  ideal-side `Computational.ExecCap` for `fsig.multiSession (Fin m)` and `compSim (jucSigSim m) A`.
* `Cslib.Crypto.Protocols.UC.execCap_jucSigProtocol_of_cost`: steadiness-free real-side
  `Computational.ExecCap` for `jucSigProtocol m` and `A`.
* `Cslib.Crypto.Protocols.UC.jucSig_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.jucSig_execCut_concreteEmulates`: zero-error `RuntimeBudget`
  concrete witness and emulation into `jucSigExecCutRuntimeTarget`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_jucSig_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_jucSig_of_cost`: steadiness-free uniform closed
  strict-PPT output laws for untruncated ideal and real executions.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Unrouted real network port and concrete `RuntimeBudget` profiles -/

/-- Unrouted network port of `jucSigProtocol m` (scheduling ticks `jucTickPort m` summed with the
shared `fsig` routed network port `sigIdealNetPort`), so `jucRealNetPort m` equals
`WordPort.sum (jucPartyPort m) (jucSigProtocolNetPort m)` definitionally. -/
def jucSigProtocolNetPort (m : ℕ) [NeZero m] :
    WordPort (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (Unit ⊕ RoutedNetR SigOutput SigBackR) :=
  WordPort.sum (jucTickPort m) sigIdealNetPort

/-- Concrete `Computational.RuntimeBudget` source profile wrapping `jucSigExecCutSource` at control
port `control`. -/
def jucSigExecCutRuntimeSource (m : ℕ) [NeZero m] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (jucPartyPort m) control
    (jucSigExecCutSource m control) (fun _ => 0)

/-- Concrete `Computational.RuntimeBudget` ideal target profile wrapping `jucSigExecCutTarget` at
control port `control`. -/
def jucSigExecCutRuntimeTarget (m : ℕ) [NeZero m] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (jucPartyPort m) control
    (jucSigExecCutTarget m control) (fun _ => 0)

/-! ### Private `jucSigSim` `ProtocolCap` helper (steadiness-free) -/

private theorem length_jucBackPort_query_le (m : ℕ) [NeZero m] (j : Fin m) (b : SigBackQ) :
    ((jucIdealNetPort m).query (.inr ⟨j, b⟩)).length ≤
      2 * m + (sigBackPort.query b).length + 3 := by
  have hj := j.isLt
  change (true :: encProd (encFinEnum (Fin m)) sigBackPort.query (j, b)).length ≤ _
  enc_len [encFinEnum_fin_apply]

private theorem sigRoutedCall_vk_eq (C : Finset (Fin 2)) (i : Fin 2) (x : SigInput)
    (e : SigState) : (sigRoutedCall C i x e).2.vk = e.vk := by
  unfold sigRoutedCall
  split_ifs <;> rfl

private theorem jucSigSim_vk_subset (m κ : ℕ) [NeZero m] (C : Finset (Fin 2)) (q : JucRoutedQ m)
    (e : SigState) {y : JucRoutedR × SigState}
    (hy : y ∈ OracleComp.support (((jucSigSim m κ C).handle q).run e)) {pk : List Bool}
    (hpk : y.2.vk = some pk) :
    e.vk = some pk ∨ pk.length ≤ ((jucRealNetPort m).query q).length := by
  rcases q with p | (j | ⟨i, j⟩) | nq
  · supp_cases hy [jucSigSim, StateT.run] with ⟨_, -, rfl⟩
    exact Or.inl hpk
  · supp_cases hy [jucSigSim, StateT.run] with ⟨r, -, ⟨-, _, -, rfl⟩ | ⟨-, rfl⟩⟩
    · exact Or.inl (sigRoutedCall_vk_eq C 0 .keyGen e ▸ hpk)
    · exact Or.inl hpk
  · dsimp only [jucSigSim, StateT.run] at hy
    split_ifs at hy
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact Or.inl hpk
    · supp_cases hy with ⟨r, -, rfl⟩
      cases hr : jucReported r <;>
        simp only [hr, Option.map_none, Option.map_some, Option.elim_none, Option.elim_some,
          sigRoutedCall_vk_eq] at hpk
      all_goals exact Or.inl hpk
  · have hye : y.2 = (sigRoutedNet C nq e).2 := by
      cases hf : jucForward (m := m) C e nq <;>
        simp only [jucSigSim, StateT.run, hf, pure_bind] at hy
      · exact congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hy)
      · supp_cases hy with ⟨_, -, rfl⟩
        rfl
    rw [hye] at hpk
    rcases nq with ⟨i, x⟩ | b
    · rw [sigRoutedNet_inl] at hpk
      split_ifs at hpk <;> exact Or.inl hpk
    · rcases b with _ | pk' | _ | _ | _ | _
      · simp only [sigRoutedNet_inr, fsigOnBackdoor] at hpk
        exact Or.inl hpk
      · simp only [sigRoutedNet_inr, fsigOnBackdoor] at hpk
        split_ifs at hpk
        · cases hpk
          have hlen : (sigBackPort.query (.deliverKeyGen pk)).length = pk.length + 2 := by
            change (true :: false :: pk).length = pk.length + 2
            simp only [List.length_cons]
          have hnet : (sigBackPort.query (.deliverKeyGen pk)).length ≤
              ((jucRealNetPort m).query (.inr (.inr (.inr (.deliverKeyGen pk))))).length := by
            rw [length_jucRealNetPort_query_inr_inr]
            change (sigBackPort.query (.deliverKeyGen pk)).length ≤
              (sigBackPort.query (.deliverKeyGen pk)).length + 1 + 2
            omega
          exact Or.inr (by omega)
        · exact Or.inl hpk
      all_goals simp only [sigRoutedNet_inr, fsigOnBackdoor] at hpk
      all_goals grind

private theorem jucSigSim_query_cost {m : ℕ} [NeZero m] {α : Type} (q' : JucIdealQ m)
    (f : RoutedNetR SigOutput SigBackR → α) {M : ℕ}
    (hle : ((jucIdealNetPort m).query q').length + 1 ≤ M) :
    OracleComp.IsCostBounded (WordInterface.net (jucIdealNetPort m)).requestCost
      (queryNet (NetR := RoutedNetR SigOutput SigBackR) q' >>= fun r => pure (f r)) M :=
  ((OracleComp.IsCostBounded.query (Sum.inr q')).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero _ ▸ hle)

private theorem jucForward_cost_le (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (e : SigState)
    (nq : RoutedNetQ 2 SigInput SigBackQ) (d : SubSessionBackdoor (Fin m) SigBackQ)
    (hd : jucForward C e nq = some d) :
    ((jucIdealNetPort m).query (.inr d)).length ≤
      2 * m + ((jucRealNetPort m).query (.inr (.inr nq))).length + 9 := by
  have h1 := length_jucBackPort_query_le m d.ssid d.query
  rcases nq with ⟨_, _⟩ | (_ | _ | _ | sig | _ | ok) <;>
    simp only [jucForward, reduceCtorEq] at hd
  · split_ifs at hd
    cases hp : e.pendingSign <;> simp only [hp, reduceCtorEq] at hd
    split_ifs at hd
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd
    change _ ≤ 2 * m + ((sigBackPort.query (.deliverSign sig)).length + 3) + 9
    dsimp only at h1
    omega
  · split_ifs at hd
    cases hp : e.pendingVerify <;> simp only [hp, reduceCtorEq] at hd
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd
    have h2 : ∀ b : Bool, (sigBackPort.query (.deliverVerify b)).length ≤ 6 := by decide
    dsimp only at h1
    exact h1.trans (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (h2 _) _) _) (by omega))

private theorem jucSigSim_handle_cost_le (m κ B₀ : ℕ) [NeZero m] (C : Finset (Fin 2))
    (q : JucRoutedQ m) (e : SigState) (hvk : ∀ pk, e.vk = some pk → pk.length ≤ B₀)
    (hq : ((jucRealNetPort m).query q).length + 1 ≤ B₀) :
    OracleComp.IsCostBounded (WordInterface.net (jucIdealNetPort m)).requestCost
      (((jucSigSim m κ C).handle q).run e) (2 * (2 * m + B₀ + 10)) := by
  rcases q with pq | (j | ⟨i, j⟩) | nq <;> dsimp only [jucSigSim, StateT.run]
  · exact jucSigSim_query_cost (.inl pq) _ (hq.trans (by omega))
  · have hpoll := length_jucBackPort_query_le m j .pollKeyGen
    have hpoll1 : (sigBackPort.query .pollKeyGen).length = 1 := rfl
    refine ((OracleComp.IsCostBounded.query
        (Sum.inr (.inr ⟨j, .pollKeyGen⟩ : JucIdealQ m))).bind
      (m := 2 * m + B₀ + 6) fun r => ?_).mono ?_
    · split_ifs
      · cases hk : sigKeyOf (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1 with
        | none => simpa only [pure_bind] using OracleComp.IsCostBounded.pure _ _
        | some pk =>
          have hpk : pk.length ≤ B₀ := hvk pk (by
            by_cases h0 : (0 : Fin 2) ∈ C
            · simp [sigRoutedCall, h0, sigKeyOf] at hk
            · simpa only [sigRoutedCall, h0, ↓reduceIte, fsigOnInput_zero, SigSlots.onSigner,
                sigKeyOf_map_key] using hk)
          have hd := length_jucBackPort_query_le m j (.deliverKeyGen pk)
          have hdel : (sigBackPort.query (.deliverKeyGen pk)).length = pk.length + 2 := by
            change (true :: false :: pk).length = pk.length + 2
            simp only [List.length_cons]
          simpa only [bind_assoc, pure_bind] using
            jucSigSim_query_cost (M := 2 * m + B₀ + 6) (.inr ⟨j, .deliverKeyGen pk⟩) _ (by omega)
      · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only [WordInterface.requestCost, WordInterface.net, Sum.elim_inr]
      omega
  · split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · have hp1 := length_jucBackPort_query_le m j (sigBackPoll i)
      have hp2 : (sigBackPort.query (sigBackPoll i)).length ≤ 5 := by fin_cases i <;> decide
      exact jucSigSim_query_cost (.inr ⟨j, sigBackPoll i⟩) _ (by omega)
  · cases hf : jucForward (m := m) C e nq with
    | none => simpa only [pure_bind] using OracleComp.IsCostBounded.pure _ _
    | some d =>
      have hd := jucForward_cost_le m C e nq d hf
      simpa only [bind_assoc, pure_bind] using
        jucSigSim_query_cost (M := 2 * (2 * m + B₀ + 10)) (.inr d) _ (by omega)

private theorem protocolCap_multiSig_jucSigSim_of_absCost (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR)
    (hCost : HasPolyRequestCost (jucPartyPort m) (jucRealNetPort m) Z) :
    Computational.ProtocolCap (jucPartyPort m) (jucBackPort m)
      (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C Z := by
  obtain ⟨B, hB, hZ⟩ := hCost
  refine ((fsig_multiSession_isPPT m).toProtocol.corruptRouter
      (WordPort.computable_partyIndex (jucIOPort m))).replyCapOn_of_cost C
    (absorbAdversary C (jucSigSim m) Z)
    ⟨fun p => B p * max 1 (2 * (2 * m + B p + 10)), by realize_ppt, fun κ z =>
      isCostBounded_absorbAdversary_of_inv (jucPartyPort m) (jucIdealNetPort m)
        (jucRealNetPort m) (jucSigSim m) C Z κ z (B (κ, z)) (2 * (2 * m + B (κ, z) + 10))
        (fun s => ∀ pk, s.vk = some pk → pk.length ≤ B (κ, z))
        (fun _ hs _ h => nomatch ((PMF.mem_support_pure_iff _ _).mp hs ▸ h))
        (fun q e hvk hq => ⟨jucSigSim_handle_cost_le m κ (B (κ, z)) C q e hvk hq, fun y hy pk hpk =>
          (jucSigSim_vk_subset m κ C q e hy hpk).elim (hvk pk) fun hle =>
            hle.trans (Nat.le_of_succ_le hq)⟩)
        (hZ κ z)⟩

/-! ### Private `jucSigProtocol` word-length invariant and real `ProtocolCap` -/

private def SigSlotsWordBounded (L : ℕ) (p : SigSlots) : Prop :=
  (∀ msg, p.pendingSign = some msg → msg.length ≤ L) ∧
  (∀ sig, p.sigOut = some sig → sig.length ≤ L) ∧
  (∀ pk msg sig, p.pendingVerify = some (pk, msg, sig) →
    pk.length ≤ L ∧ msg.length ≤ L ∧ sig.length ≤ L)

private def SigStateWordBounded (Lout Lmsg : ℕ) (e : SigState) : Prop :=
  (∀ msg, e.pendingSign = some msg → msg.length ≤ Lmsg) ∧
  (∀ sig, e.sigOut = some sig → sig.length ≤ Lout) ∧
  (∀ pk msg sig, e.pendingVerify = some (pk, msg, sig) →
    pk.length ≤ Lout ∧ msg.length ≤ Lmsg ∧ sig.length ≤ Lout) ∧
  (∀ pk, e.vk = some pk → pk.length ≤ Lout)

private def JucRealWordBounded (m L : ℕ) (st : JucState m × SigState) : Prop :=
  (∀ i j, SigSlotsWordBounded L ((st.1.side i).slots j)) ∧
  (∀ j pk, st.1.keys j = some pk → pk.length ≤ L) ∧
  SigStateWordBounded L (L + m) st.2

private def sigInputWordFits (Lout Lmsg : ℕ) : SigInput → Prop
  | .sign msg => msg.length ≤ Lmsg
  | .verify pk msg sig => pk.length ≤ Lout ∧ msg.length ≤ Lmsg ∧ sig.length ≤ Lout
  | _ => True

private theorem sigSlotsWordBounded_onInput {L : ℕ} {p : SigSlots} (hp : SigSlotsWordBounded L p)
    (vk : Option (List Bool)) {x : SigInput} (hx : sigInputWordSize x ≤ L) :
    SigSlotsWordBounded L (p.onInput vk 0 x).2 ∧
      SigSlotsWordBounded L (p.onInput vk 1 x).2 := by
  refine ⟨?_, ?_⟩
  · rw [SigSlots.onInput, ite_eq_left rfl]
    cases x with
    | keyGen =>
      dsimp only [SigSlots.onSigner]
      split_ifs <;> exact hp
    | sign msg =>
      dsimp only [SigSlots.onSigner]
      split_ifs
      · refine ⟨fun m hm => ?_, fun _ h => by simp at h, hp.2.2⟩
        cases hm
        exact hx
      · exact hp
    | _ => exact hp
  · rw [SigSlots.onInput, ite_eq_right (by decide)]
    cases x with
    | verify pk msg sig =>
      dsimp only [SigSlots.onVerifier]
      split_ifs
      · refine ⟨hp.1, hp.2.1, fun pk' msg' sig' hm => ?_⟩
        cases hm
        simp only [sigInputWordSize] at hx
        exact ⟨by omega, by omega, by omega⟩
      · exact hp
    | _ => exact hp

private theorem sigSlotsWordBounded_onInput_mem {m L : ℕ} [NeZero m] {p : SigSlots}
    (hp : SigSlotsWordBounded L p) {vk : Option (List Bool)}
    (hvk : ∀ pk, vk = some pk → pk.length ≤ L) (i : Fin 2) {x : SigInput}
    (hx : sigInputWordSize x ≤ L) :
    SigSlotsWordBounded L (p.onInput vk i x).2 ∧
      (∀ out, (p.onInput vk i x).1 = some out →
        ((jucPartyPort m).reply (some out)).length ≤ L + 4) := by
  obtain ⟨h0, h1⟩ := sigSlotsWordBounded_onInput hp vk hx
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · refine ⟨h0, fun out hout => ?_⟩
    rw [SigSlots.onInput, ite_eq_left rfl] at hout
    cases x <;> dsimp only [SigSlots.onSigner] at hout
    · cases hout
    · obtain ⟨pk, hpk, rfl⟩ := Option.map_eq_some_iff.mp hout
      have := hvk pk hpk
      simp only [juc_simps]
      omega
    · cases hout
    · obtain ⟨sig, hsig, rfl⟩ := Option.map_eq_some_iff.mp hout
      have := hp.2.1 sig hsig
      simp only [juc_simps]
      omega
    · cases hout
    · cases hout
  · refine ⟨h1, fun out hout => ?_⟩
    rw [SigSlots.onInput, ite_eq_right (by decide)] at hout
    cases x <;> dsimp only [SigSlots.onVerifier] at hout
    all_goals try cases hout
    obtain ⟨ok, -, rfl⟩ := Option.map_eq_some_iff.mp hout
    simp only [juc_simps]
    omega

private theorem jucSide_collect_wordBounded {m L : ℕ} {d : JucSide m}
    (hd : ∀ j, SigSlotsWordBounded L (d.slots j)) {r : Option SigOutput}
    (hr : ∀ sig, r = some (.signature sig) → sig.length ≤ L) (j : Fin m) :
    SigSlotsWordBounded L ((d.collect r).slots j) := by
  cases r with
  | none => exact hd j
  | some out =>
    cases hact : d.active with
    | none => simpa only [JucSide.collect_of_idle hact] using hd j
    | some a =>
      simp only [JucSide.collect_some hact]
      by_cases hj : j = a
      · rw [hj, Function.update_self]
        cases out with
        | signature sig =>
          refine ⟨fun _ h => by simp at h, fun _ hs => ?_, (hd a).2.2⟩
          cases hs
          exact hr sig rfl
        | verified ok => exact ⟨(hd a).1, (hd a).2.1, fun _ _ _ h => by simp at h⟩
        | key _ => exact hd a
      · rw [Function.update_of_ne hj]
        exact hd j

private theorem length_of_sigPolled_eq_signature {m L : ℕ} {s : JucState m} {e : SigState}
    (h : JucRealWordBounded m L (s, e)) (C : Finset (Fin 2)) (i : Fin 2) (sig : List Bool)
    (hsig : sigPolled C i e = some (.signature sig)) : sig.length ≤ L := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [sigPolled_zero, h0, ↓reduceIte] at hsig
      cases hsig
    · simp only [sigPolled_zero, h0, ↓reduceIte] at hsig
      cases hs : e.sigOut with
      | none =>
        simp only [hs, Option.map_none] at hsig
        cases hsig
      | some sig' =>
        simp only [hs, Option.map_some] at hsig
        cases hsig
        exact h.2.2.2.1 _ hs
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [sigPolled_one, h1, ↓reduceIte] at hsig
      cases hsig
    · simp only [sigPolled_one, h1, ↓reduceIte] at hsig
      cases hv : e.verifyOut with
      | none =>
        simp only [hv, Option.map_none] at hsig
        cases hsig
      | some ok =>
        simp only [hv, Option.map_some] at hsig
        cases hsig

private theorem sigStateWordBounded_onInput {Lout Lmsg : ℕ} {e : SigState}
    (he : SigStateWordBounded Lout Lmsg e) (i : Fin 2) {x : SigInput}
    (hp : sigInputWordFits Lout Lmsg x) :
    SigStateWordBounded Lout Lmsg (fsigOnInput i x e).2 ∧
      (∀ out, (fsigOnInput i x e).1 = some out →
        (sigPartyPort.reply (some out)).length ≤ Lout + 4) := by
  have hpk := he.2.2.2
  have hsig := he.2.1
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · cases x with
    | keyGen =>
      dsimp only [fsigOnInput_zero, SigSlots.onSigner]
      split_ifs <;> exact ⟨he, fun _ h => by cases h⟩
    | sign msg =>
      dsimp only [fsigOnInput_zero, SigSlots.onSigner]
      split_ifs
      · refine ⟨⟨fun _ h => ?_, fun _ h => by simp at h, he.2.2⟩, fun _ h => by cases h⟩
        cases h
        exact hp
      · exact ⟨he, fun _ h => by cases h⟩
    | pollKey =>
      refine ⟨he, fun out hout => ?_⟩
      obtain ⟨pk, h1, rfl⟩ := Option.map_eq_some_iff.mp hout
      have := hpk pk h1
      simp only [uc_sig_simps]
      omega
    | pollSign =>
      refine ⟨he, fun out hout => ?_⟩
      obtain ⟨sig, h1, rfl⟩ := Option.map_eq_some_iff.mp hout
      have := hsig sig h1
      simp only [uc_sig_simps]
      omega
    | _ => exact ⟨he, fun _ h => by cases h⟩
  · cases x with
    | verify pk msg sig =>
      dsimp only [fsigOnInput_one, SigSlots.onVerifier]
      split_ifs
      · refine ⟨⟨he.1, he.2.1, fun _ _ _ h => ?_, hpk⟩, fun _ h => by cases h⟩
        cases h
        exact hp
      · exact ⟨he, fun _ h => by cases h⟩
    | pollVerify =>
      refine ⟨he, fun out hout => ?_⟩
      obtain ⟨ok, _, rfl⟩ := Option.map_eq_some_iff.mp hout
      simp only [uc_sig_simps]
      omega
    | _ => exact ⟨he, fun _ h => by cases h⟩

private theorem sigRoutedCall_wordBounded {Lout Lmsg : ℕ} {e : SigState}
    (he : SigStateWordBounded Lout Lmsg e) (C : Finset (Fin 2)) (i : Fin 2) {x : SigInput}
    (hx : sigInputWordFits Lout Lmsg x) :
    SigStateWordBounded Lout Lmsg (sigRoutedCall C i x e).2 := by
  unfold sigRoutedCall
  split_ifs
  · exact he
  · exact (sigStateWordBounded_onInput he i hx).1

private theorem sigBackdoor_verify_wordBounded {m L : ℕ} {e : SigState}
    (he : SigStateWordBounded L (L + m) e) {b : SigBackQ}
    (hb : b = .pollVerify ∨ ∃ ok, b = .deliverVerify ok) :
    SigStateWordBounded L (L + m) (fsigOnBackdoor b e).2 ∧
      (sigBackPort.reply (fsigOnBackdoor b e).1).length + 1 ≤ 12 * (L + m) + 28 := by
  rcases hb with rfl | ⟨ok, rfl⟩
  · refine ⟨he, ?_⟩
    dsimp only [fsigOnBackdoor]
    cases hv : e.pendingVerify with
    | none =>
      have hnil : (sigBackPort.reply
          (.verifyPending (none : Option (List Bool × List Bool × List Bool)))).length ≤ 10 := by
        decide
      omega
    | some p =>
      obtain ⟨pk, msg, sig⟩ := p
      obtain ⟨hpk, hmsg, hsig⟩ := he.2.2.1 pk msg sig hv
      have hlen : (sigBackPort.reply (.verifyPending (some (pk, msg, sig)))).length =
          2 * pk.length + 2 * msg.length + sig.length + 6 := by
        change (true :: true :: false :: true :: encSigVerifyTriple (pk, msg, sig)).length = _
        enc_len [encSigVerifyTriple]
      omega
  · have hack : (sigBackPort.reply .ack).length = 3 := rfl
    refine ⟨?_, ?_⟩
    · dsimp only [fsigOnBackdoor]
      cases e.pendingVerify with
      | none => exact he
      | some _ => exact ⟨he.1, he.2.1, fun _ _ _ h => by simp at h, he.2.2.2⟩
    · simp only [fsigOnBackdoor, hack]
      omega

private theorem sigRoutedNet_backdoor_wordBounded {m L : ℕ} {e : SigState}
    (he : SigStateWordBounded L (L + m) e) {b : SigBackQ} (hb : (sigBackPort.query b).length ≤ L) :
    SigStateWordBounded L (L + m) (fsigOnBackdoor b e).2 ∧
      (sigBackPort.reply (fsigOnBackdoor b e).1).length + 1 ≤ 12 * (L + m) + 28 := by
  rcases b with _ | pk | _ | sig | _ | ok
  · refine ⟨he, ?_⟩
    have h1 : (sigBackPort.reply (.keyGenPending e.keyGenPending)).length ≤ 3 := by
      cases e.keyGenPending <;> decide
    simp only [fsigOnBackdoor]
    omega
  · have hpk : pk.length ≤ L := by
      have hlen : (sigBackPort.query (.deliverKeyGen pk)).length = pk.length + 2 := by
        change (true :: false :: pk).length = pk.length + 2
        simp only [List.length_cons]
      omega
    have hack : (sigBackPort.reply .ack).length = 3 := rfl
    refine ⟨?_, ?_⟩
    · dsimp only [fsigOnBackdoor]
      split_ifs
      · refine ⟨he.1, he.2.1, he.2.2.1, fun pk' h => ?_⟩
        cases h
        exact hpk
      · exact he
    · simp only [fsigOnBackdoor, hack]
      omega
  · refine ⟨he, ?_⟩
    dsimp only [fsigOnBackdoor]
    cases hs : e.pendingSign with
    | none =>
      have hnil : (sigBackPort.reply (.signPending (none : Option (List Bool)))).length ≤ 10 := by
        decide
      omega
    | some msg =>
      have hmsg := he.1 msg hs
      have hlen : (sigBackPort.reply (.signPending (some msg))).length = msg.length + 3 := by
        change (true :: false :: true :: msg).length = msg.length + 3
        simp only [List.length_cons]
      omega
  · have hsig : sig.length ≤ L := by
      have hlen : (sigBackPort.query (.deliverSign sig)).length = sig.length + 4 := by
        change (true :: true :: true :: false :: sig).length = sig.length + 4
        simp only [List.length_cons]
      omega
    have hack : (sigBackPort.reply .ack).length = 3 := rfl
    refine ⟨?_, ?_⟩
    · dsimp only [fsigOnBackdoor]
      cases hs : e.pendingSign with
      | none => exact he
      | some msg =>
        dsimp only
        split_ifs
        · refine ⟨fun _ h => by simp at h, fun s h => ?_, he.2.2⟩
          cases h
          exact hsig
        · exact he
    · simp only [fsigOnBackdoor, hack]
      omega
  · exact sigBackdoor_verify_wordBounded he (.inl rfl)
  · exact sigBackdoor_verify_wordBounded he (.inr ⟨ok, rfl⟩)

private theorem sigRoutedNet_wordBounded {m L : ℕ} {e : SigState} (C : Finset (Fin 2))
    (he : SigStateWordBounded L (L + m) e) {nq : RoutedNetQ 2 SigInput SigBackQ}
    (hq : (sigIdealNetPort.query nq).length ≤ L) :
    SigStateWordBounded L (L + m) (sigRoutedNet C nq e).2 ∧
      (sigIdealNetPort.reply (sigRoutedNet C nq e).1).length ≤ 12 * (L + m) + 28 := by
  rcases nq with ⟨i, x⟩ | b
  · have hx : sigInputWordSize x ≤ L := by
      have h1 := sigInputWordSize_le_query x
      have h2 := length_sigIOPort_query_le_party (i, x)
      have h3 : (sigPartyPort.query (i, x)).length ≤ (sigIdealNetPort.query (.inl (i, x))).length :=
        Nat.le_succ _
      dsimp only at h2
      omega
    have hx' : sigInputWordFits L (L + m) x := by
      cases x <;> simp only [sigInputWordFits, sigInputWordSize] at hx ⊢ <;> omega
    obtain ⟨h1, h2⟩ := sigStateWordBounded_onInput he i hx'
    rw [sigRoutedNet_inl]
    split_ifs
    · refine ⟨h1, ?_⟩
      cases hr : (fsigOnInput i x e).1 with
      | none =>
        simp only [uc_sig_simps]
        omega
      | some out =>
        have h3 := h2 out hr
        simp only [uc_sig_simps, length_sigPartyPort_reply_some] at h3 ⊢
        omega
    · refine ⟨he, ?_⟩
      simp only [uc_sig_simps]
      omega
  · have hb : (sigBackPort.query b).length ≤ L := Nat.le_trans (Nat.le_succ _) hq
    rw [sigRoutedNet_inr, length_sigIdealNetPort_reply_inr]
    exact sigRoutedNet_backdoor_wordBounded he hb

private theorem length_sigInput_le_jucParty (m : ℕ) [NeZero m]
    (q : Fin 2 × SubSessionInput (Fin m) SigInput) :
    sigInputWordSize q.2.input ≤ ((jucPartyPort m).query q).length := by
  have h1 := sigInputWordSize_le_query q.2.input
  change _ ≤ (encProd (encFinEnum (Fin 2))
    (encProd (encFinEnum (Fin m)) sigIOPort.query) (q.1, (q.2.ssid, q.2.input))).length
  enc_len

private theorem jucRealParty_wordBounded {m L : ℕ} [NeZero m] (C : Finset (Fin 2))
    {s : JucState m} {e : SigState} (h : JucRealWordBounded m L (s, e)) (i : Fin 2)
    {req : SubSessionInput (Fin m) SigInput} (hreq : sigInputWordSize req.input ≤ L) :
    JucRealWordBounded m L (jucRealParty C i req (s, e)).2 ∧
      ((jucPartyPort m).reply (jucRealParty C i req (s, e)).1).length ≤ L + 4 := by
  have hcol : ∀ j, SigSlotsWordBounded L (((s.side i).collect (sigPolled C i e)).slots j) :=
    jucSide_collect_wordBounded (h.1 i) fun sig hsig =>
      length_of_sigPolled_eq_signature h C i sig hsig
  obtain ⟨hsl, hrep⟩ := sigSlotsWordBounded_onInput_mem (m := m) (hcol req.ssid)
    (h.2.1 req.ssid) i hreq
  refine ⟨⟨fun i' j' => ?_, h.2.1, h.2.2⟩, ?_⟩
  · by_cases hi : i' = i
    · rw [hi]
      dsimp only [jucRealParty, JucState.onParty]
      rw [Function.update_self]
      dsimp only
      by_cases hj : j' = req.ssid
      · rw [hj, Function.update_self]
        exact hsl
      · rw [Function.update_of_ne hj]
        exact hcol j'
    · dsimp only [jucRealParty, JucState.onParty]
      rw [Function.update_of_ne hi]
      exact h.1 i' j'
  · cases hr : (jucRealParty C i req (s, e)).1 with
    | none =>
      simp only [juc_simps]
      omega
    | some out => exact hrep out hr

private theorem jucRealNet_key_wordBounded {m L : ℕ} (C : Finset (Fin 2))
    {s : JucState m} {e : SigState} (h : JucRealWordBounded m L (s, e)) (j : Fin m) :
    JucRealWordBounded m L (jucRealNet C (.inr (.inl (.key j))) (s, e)).2 := by
  have hcol := jucSide_collect_wordBounded (h.1 0) fun sig hsig =>
    length_of_sigPolled_eq_signature h C 0 sig hsig
  change JucRealWordBounded m L
    (_, if (((s.side 0).collect (sigPolled C 0 e)).slots j).keyGenPending then _ else _).2
  dsimp only
  split_ifs
  · refine ⟨fun i' j' => ?_, fun j' pk' hpk' => ?_,
        sigRoutedCall_wordBounded h.2.2 C 0 (x := .keyGen) trivial⟩
    · by_cases hi : i' = 0
      · rw [hi]
        dsimp only [JucState.fetchKey]
        cases sigKeyOf (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1 with
        | none =>
          dsimp only
          rw [Function.update_self]
          exact hcol j'
        | some pk =>
          dsimp only
          rw [Function.update_self]
          dsimp only
          by_cases hj : j' = j
          · rw [hj, Function.update_self]
            exact hcol j
          · rw [Function.update_of_ne hj]
            exact hcol j'
      · dsimp only [JucState.fetchKey]
        cases sigKeyOf (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1 <;>
          dsimp only <;> rw [Function.update_of_ne hi] <;> exact h.1 i' j'
    · dsimp only [JucState.fetchKey] at hpk'
      cases hk : sigKeyOf (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1 <;>
        simp only [hk] at hpk'
      · exact h.2.1 j' pk' hpk'
      · by_cases hj : j' = j
        · rw [hj, Function.update_self] at hpk'
          cases hpk'
          rw [sigRoutedCall] at hk
          split_ifs at hk
          · cases hk
          · rw [fsigOnInput_zero, SigSlots.onSigner, sigRoutedCall_vk_eq, sigKeyOf_map_key] at hk
            exact h.2.2.2.2.2 _ hk
        · rw [Function.update_of_ne hj] at hpk'
          exact h.2.1 j' pk' hpk'
  · refine ⟨fun i' j' => ?_, h.2.1, h.2.2⟩
    by_cases hi : i' = 0
    · rw [hi]
      dsimp only
      rw [Function.update_self]
      exact hcol j'
    · dsimp only
      rw [Function.update_of_ne hi]
      exact h.1 i' j'

private theorem jucRealNet_submit_wordBounded {m L : ℕ} (C : Finset (Fin 2))
    {s : JucState m} {e : SigState} (h : JucRealWordBounded m L (s, e)) (i : Fin 2) (j : Fin m) :
    JucRealWordBounded m L (jucRealNet C (.inr (.inl (.submit i j))) (s, e)).2 := by
  have hcol := jucSide_collect_wordBounded (h.1 i) fun sig hsig =>
    length_of_sigPolled_eq_signature h C i sig hsig
  rw [jucRealNet_submit]
  dsimp only
  cases hx : ((s.side i).collect (sigPolled C i e)).next i j with
  | none =>
    dsimp only [Option.elim_none]
    refine ⟨fun i' j' => ?_, h.2.1, h.2.2⟩
    by_cases hi : i' = i
    · rw [hi]
      dsimp only
      rw [Function.update_self]
      exact hcol j'
    · dsimp only
      rw [Function.update_of_ne hi]
      exact h.1 i' j'
  | some x =>
    dsimp only [Option.elim_some]
    refine ⟨fun i' j' => ?_, h.2.1, sigRoutedCall_wordBounded h.2.2 C i ?_⟩
    · by_cases hi : i' = i
      · rw [hi]
        dsimp only
        rw [Function.update_self]
        exact hcol j'
      · dsimp only
        rw [Function.update_of_ne hi]
        exact h.1 i' j'
    · have hidle : ((s.side i).collect (sigPolled C i e)).active = none := by
        by_contra hne
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
        rw [JucSide.next_of_active_some ha] at hx
        cases hx
      rw [JucSide.next_of_active_none hidle] at hx
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · simp only [SigSlots.unanswered_zero, Option.map_eq_some_iff] at hu
        obtain ⟨msg, hm, rfl⟩ := hu
        have h1 := (hcol j).1 msg hm
        have h2 := length_tagSession_le j msg
        change (tagSession j msg).length ≤ L + m
        omega
      · simp only [SigSlots.unanswered_one, Option.map_eq_some_iff] at hu
        obtain ⟨⟨pk, msg, sig⟩, hv, rfl⟩ := hu
        obtain ⟨hpk, hmsg, hsig⟩ := (hcol j).2.2 pk msg sig hv
        have h2 := length_tagSession_le j msg
        change pk.length ≤ L ∧ (tagSession j msg).length ≤ L + m ∧ sig.length ≤ L
        exact ⟨hpk, by omega, hsig⟩

private theorem jucRealNet_wordBounded {m L : ℕ} [NeZero m] (C : Finset (Fin 2))
    {s : JucState m} {e : SigState} (h : JucRealWordBounded m L (s, e)) {q : JucRoutedQ m}
    (hq : ((jucRealNetPort m).query q).length ≤ L) :
    JucRealWordBounded m L (jucRealNet C q (s, e)).2 ∧
      ((jucRealNetPort m).reply (jucRealNet C q (s, e)).1).length ≤ 12 * (L + m) + 30 := by
  rcases q with ⟨i, req⟩ | (j | ⟨i, j⟩) | nq
  · have hreq : sigInputWordSize req.input ≤ L := by
      have h1 := length_sigInput_le_jucParty m (i, req)
      have h2 : ((jucPartyPort m).query (i, req)).length ≤
          ((jucRealNetPort m).query (.inl (i, req))).length := Nat.le_succ _
      dsimp only at h1
      omega
    obtain ⟨hst, hrep⟩ := jucRealParty_wordBounded C h i hreq
    rw [jucRealNet_inl]
    split_ifs
    · refine ⟨hst, ?_⟩
      rw [length_jucRealNetPort_reply_inl, ← length_jucPartyPort_reply m]
      omega
    · refine ⟨h, ?_⟩
      simp only [juc_simps]
      omega
  · refine ⟨jucRealNet_key_wordBounded C h j, ?_⟩
    have hr : (jucRealNet C (.inr (.inl (.key j))) (s, e)).1 = .inr (.inl ()) := rfl
    rw [hr, length_jucRealNetPort_reply_tick]
    omega
  · refine ⟨jucRealNet_submit_wordBounded C h i j, ?_⟩
    have hr : (jucRealNet C (.inr (.inl (.submit i j))) (s, e)).1 = .inr (.inl ()) := rfl
    rw [hr, length_jucRealNetPort_reply_tick]
    omega
  · have hnq : (sigIdealNetPort.query nq).length ≤ L := by
      have : (sigIdealNetPort.query nq).length ≤
          ((jucRealNetPort m).query (.inr (.inr nq))).length := by
        rw [length_jucRealNetPort_query_inr_inr]
        omega
      omega
    obtain ⟨hst, hrep⟩ := sigRoutedNet_wordBounded C h.2.2 hnq
    refine ⟨⟨h.1, h.2.1, hst⟩, ?_⟩
    change ((jucRealNetPort m).reply (.inr (.inr (sigRoutedNet C nq e).1))).length ≤ _
    rw [length_jucRealNetPort_reply_inr_inr]
    dsimp only at hrep
    omega

private theorem jucRealWordBounded_init (m L : ℕ) (C : Finset (Fin 2)) :
    JucRealWordBounded m L (({} : JucState m), ({ signerCorrupt := decide ((0 : Fin 2) ∈ C) } :
      SigState)) := by
  simp [JucRealWordBounded, SigSlotsWordBounded, SigStateWordBounded]

private theorem eq_of_lowerWith_eq_pure {ι : Type} {I : ι → Type} (i : WordInterface I)
    (b : ℕ) {α : Type} {prog : ProbOracleComp I α} {a y : α}
    (hstep : prog = pure a)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith i b prog)) : y = a := by
  subst hstep
  rw [ProbOracleComp.lowerWith_pure] at hy
  exact OracleComp.eq_of_mem_supportWith_pure hy

private theorem protocolCap_jucSigProtocol_of_absCost (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    (Z' : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR)
    (hCost : HasPolyRequestCost (jucPartyPort m) (jucRealNetPort m) Z') :
    Computational.ReplyCap (fun k set => corruptRouter set (jucSigProtocol m k set))
      WordInterface.empty (jucPartyPort m) (jucRealNetPort m) C Z' := by
  obtain ⟨B, hB, hZ⟩ := hCost
  refine ⟨fun e => 12 * (B (e.secParam, e.aux) + m) + 30, by realize_ppt, fun e _ o sO s0 hs0 => ?_⟩
  have hs0' : s0 = ({}, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }) := by
    have hinit : ((jucRealMachine m e.secParam C).init).eval =
        PMF.pure ({}, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }) := by
      change (ProbComp.eval (pure ({} : JucState m) >>= fun s =>
        pure (s, ({ signerCorrupt := decide ((0 : Fin 2) ∈ C) } : SigState)))) = _
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      rfl
    have hs0'' : s0 ∈ ((jucRealMachine m e.secParam C).init).eval.support := hs0
    rw [hinit] at hs0''
    exact (PMF.mem_support_pure_iff _ _).mp hs0''
  subst hs0'
  refine repliesFitOn_of_cost_inv (iI := WordInterface.empty)
    (iJ := WordInterface.exec (jucPartyPort m) (jucRealNetPort m))
    (b := e.replyBound) (L := 12 * (B (e.secParam, e.aux) + m) + 30)
    (B := B (e.secParam, e.aux)) (JucRealWordBounded m (B (e.secParam, e.aux))) ?_ o
    (Z' e.secParam e.aux) (hZ e.secParam e.aux) _
    (jucRealWordBounded_init m (B (e.secParam, e.aux)) C) sO
  rintro (⟨i, req⟩ | q) ⟨s, st⟩ y hbd hq hy
  · by_cases hi : i ∈ C
    · obtain rfl := eq_of_lowerWith_eq_pure WordInterface.empty e.replyBound
        (jucRealMachine_handle_inl_of_mem m e.secParam C hi req s st) hy
      refine ⟨?_, hbd⟩
      change ((jucPartyPort m).reply none).length ≤ _
      simp only [juc_simps]
      omega
    · obtain rfl := eq_of_lowerWith_eq_pure WordInterface.empty e.replyBound
        (jucRealMachine_handle_inl_of_notMem m e.secParam C hi req s st) hy
      have h1 := length_sigInput_le_jucParty m (i, req)
      have hq' : ((jucPartyPort m).query (i, req)).length + 1 ≤ B (e.secParam, e.aux) := hq
      have hreq : sigInputWordSize req.input ≤ B (e.secParam, e.aux) := by
        dsimp only at h1
        omega
      have hthis := jucRealParty_wordBounded C hbd i (req := req) hreq
      exact ⟨hthis.2.trans (by omega), hthis.1⟩
  · obtain rfl := eq_of_lowerWith_eq_pure WordInterface.empty e.replyBound
      (jucRealMachine_handle_net m e.secParam C q s st) hy
    have hq' : ((jucRealNetPort m).query q).length ≤ B (e.secParam, e.aux) := by
      change ((jucRealNetPort m).query q).length + 1 ≤ _ at hq
      omega
    exact ⟨(jucRealNet_wordBounded C hbd hq').2, (jucRealNet_wordBounded C hbd hq').1⟩

/-! ### Public steadiness-free `ExecCap`, concrete `RuntimeBudget`, and closed `IsPPT` laws -/

private theorem hasPolyRequestCost_of_polyBounded {m : ℕ} [NeZero m] {Q R : Type}
    {control : WordPort Q R}
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    HasPolyRequestCost (jucPartyPort m) control Z := by
  obtain ⟨B, hB, hZ⟩ := hCost
  obtain ⟨c, d, hcd⟩ := hB.exists_le
  refine ⟨fun p => c * (2 * p.1 + p.2.length + 2) ^ d, by realize_ppt, fun κ z =>
    (hZ κ z).mono ((hcd (κ, z)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))⟩
  enc_len

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (with zero
`SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypothesis) and every
environment `Z` with a `PolyBounded` `WordInterface.requestCost` bound (not required to be
`ComputableInPolyTime`), the untruncated ideal execution of `fsig.multiSession (Fin m)` with
`compSim (jucSigSim m) A` carries full `Computational.ExecCap` (`#10521`, `#5293`). -/
theorem execCap_multiSig_compSim_jucSigSim_of_cost (m : ℕ) [NeZero m] {Q R : Type}
    {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT (jucRealNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (jucPartyPort m) (jucBackPort m) control
      (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z := by
  have hCost' := hasPolyRequestCost_of_polyBounded hCost
  refine ⟨Computational.adversaryCap_compSim_of_cost (jucPartyPort m) (jucRealNetPort m)
      (jucIdealNetPort m) control (isPPT_jucSigSim m) hA hAcost C Z hCost', ?_⟩
  change Computational.ReplyCap _ _ _ _ _ (absorbAdversary C (compSim (jucSigSim m) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_multiSig_jucSigSim_of_absCost m C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucRealNetPort m) control hAcost C Z
      hCost')

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (with zero
`SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypothesis) and every
environment `Z` with a `PolyBounded` `WordInterface.requestCost` bound (not required to be
`ComputableInPolyTime`), the untruncated real execution of `jucSigProtocol m` with `A` carries full
`Computational.ExecCap` (`#10521`, `#5293`). -/
theorem execCap_jucSigProtocol_of_cost (m : ℕ) [NeZero m] {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT (jucRealNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (jucPartyPort m) (jucSigProtocolNetPort m) control (jucSigProtocol m)
      A C Z :=
  let hCost' := hasPolyRequestCost_of_polyBounded hCost
  ⟨(hA.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost',
    protocolCap_jucSigProtocol_of_absCost m C (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucRealNetPort m) control hAcost C Z
        hCost')⟩

/-- Zero-error `Computational.RuntimeBudget` concrete witness pairing any `jucSigExecCutSource`
eligible adversary `A` with `compSim (jucSigSim m) A` into `jucSigExecCutRuntimeTarget`
(`#10521`). -/
theorem jucSig_execCut_concreteWitness (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : (jucSigExecCutSource m control).Eligible control A) :
    Computational.ConcreteWitness (jucSigExecCutRuntimeSource m control)
      (jucSigExecCutRuntimeTarget m control) (jucSigProtocol m)
      (fsig.multiSession (Fin m)).toProtocol A (compSim (jucSigSim m) A)
      (fun _ b => b) (fun _ _ => 0) :=
  let hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A :=
    let ⟨c, k, hsends⟩ := hA.2.sends
    have hcomp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
        c * (x.1.secParam + (control.query (control.queryDecoder.decode x.2)).length + 1) ^ k)
        (encProd (encPPTParam 2) encBits) encUnary := by
      realize_ppt
    ⟨fun p w =>
        c * (p.secParam + (control.query (control.queryDecoder.decode w)).length + 1) ^ k,
      by simpa only [encUnary_apply, List.length_replicate] using hcomp.polyBounded_length,
      fun p w s => hsends p.secParam p.corrupted (control.queryDecoder.decode w) s⟩
  Computational.ConcreteWitness.of_eval_eq ⟨isPPT_compSim_jucSigSim m hA.2, trivial⟩
    (fun _ _ C Z _ h =>
      let ⟨B, hB, hZ⟩ := h.1
      ⟨execCap_multiSig_compSim_jucSigSim_of_cost m hA.1 hAcost C Z
        ⟨B, by simpa only [encUnary_apply, List.length_replicate] using hB.polyBounded_length, hZ⟩,
        h.2⟩)
    (eval_exec_jucSig_compSim_eq m A)

/-- Zero-error `Computational.RuntimeBudget` concrete emulation of
`(fsig.multiSession (Fin m)).toProtocol` by `jucSigProtocol m` from `jucSigExecCutRuntimeSource`
into `jucSigExecCutRuntimeTarget` (`#10521`). -/
theorem jucSig_execCut_concreteEmulates (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (jucSigExecCutRuntimeSource m control)
      (jucSigExecCutRuntimeTarget m control) (jucSigProtocol m)
      (fsig.multiSession (Fin m)).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, jucSig_execCut_concreteWitness m control hA⟩

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (with zero
`SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypothesis) and every
strict-PPT environment `Z` with a `PolyBounded` `WordInterface.requestCost` bound (not required to
be `ComputableInPolyTime`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output
law of the untruncated ideal execution of `fsig.multiSession (Fin m)` with
`compSim (jucSigSim m) A` (`#5293`, `#10521`, `#8377`, `#6043`). -/
theorem isPPT_ideal_exec_jucSig_of_cost (m : ℕ) [NeZero m] {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT (jucRealNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin m)).toProtocol
      (compSim (jucSigSim m) A) C Z κ z) := by
  have hCost' := hasPolyRequestCost_of_polyBounded hCost
  have hAbs := hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucRealNetPort m) control
    hAcost C Z hCost'
  have hS := isPPT_jucSigSim m
  have hZA := hZ.absorbAdversary_of_reachable hA C
    ((hA.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost')
  have hcapA := (hS.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C
    (absorbAdversary C A Z) hAbs
  have hcapP := protocolCap_multiSig_jucSigSim_of_absCost m C (absorbAdversary C A Z) hAbs
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (jucIOPort m))
    (fsig_multiSession_isPPT m).toProtocol hS hZA C hcapA hcapP).congr fun κ z => by
      simp only [exec_compSim]

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (with zero
`SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypothesis) and every
strict-PPT environment `Z` with a `PolyBounded` `WordInterface.requestCost` bound (not required to
be `ComputableInPolyTime`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output
law of the untruncated real execution of `jucSigProtocol m` with `A` (`#5293`, `#10521`, `#8377`,
`#6043`). -/
theorem isPPT_real_exec_jucSig_of_cost (m : ℕ) [NeZero m] {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT (jucRealNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (jucSigProtocol m) A C Z κ z) :=
  (isPPT_ideal_exec_jucSig_of_cost m hA hAcost C hZ hCost).congr fun κ z =>
    (eval_exec_jucSig_compSim_eq m A C Z κ z).symm

end Cslib.Crypto.Protocols.UC

end
