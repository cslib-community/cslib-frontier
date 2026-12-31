/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousChannel.Defs
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousChannel.Silence
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannelConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model UC Impossibility and Quantitative Unlinkability Trade-Off for `fanon`

This module proves an unconditional plain-model impossibility and concrete quantitative
unlinkability trade-off against the `(n + 1)`-party ideal UC anonymous request-reply channel
functionality `fanon` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannel.lean`)
without a trusted sender-stripping mix/setup or mandatory synchronized cover traffic from idle
clients.

All definitions and results in this module are original library formulations (no cited theorem
from external literature and no computational hardness assumption).

## Model and scope

* **Plain-model sender-tagged network (`PlainAnonProtocol`):** Defined in
  `CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousChannel/Defs.lean`. Each party
  initializes an isolated local state independently (`initParty`), the network starts with empty
  inboxes and empty sender-tagged outboxes (`PlainAnonNetState.empty`), and party `i` appends its
  outgoing packets to its sender-tagged `outbox i`.
* **Single-active-client multi-round schedules (`AnonSchedStep`):** For two distinct honest clients
  `c1, c2 != 0` (`c1 != c2`, `0, c1, c2 not in C`), a schedule `sched` may run arbitrarily many
  interactive rounds between client `c1`, issuer `0`, and any other parties `j != c1, c2`
  (including intermediate honest relays/mixes), without activating the idle peer `c2`.
* **Quantitative trade-off:** Every `k` pairwise-distinct payloads `m : Fin k -> List Bool`
  satisfy:
  1. *No-communication (silence) bound (`deliverProb_sum_le_one_add_emitProb`, from
     `CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousChannel/Silence.lean`):*
     `sum_j deliverProb P sched C kappa c1 (m j) <= 1 + sum_j emitProb P sched C kappa c1 (m j)`.
  2. *Passive traffic-analysis linking (`emitProb_le_advantage_add`):* `senderEmitEnv sched c1 m`
     makes `sched.length + 2` queries and succeeds with probability `emitProb`, whereas
     `permuteEnv (Equiv.swap c1 c2) (senderEmitEnv sched c1 m)` never activates `c1` and succeeds
     with probability `0` in the real world, yet has identical distribution in the ideal world
     `fanon` (`exec_fanon_anonPermuteEnv_eq`). Hence
     `emitProb <= adv(senderEmitEnv) + adv(permuteEnv (swap c1 c2) senderEmitEnv)`.
  Combining both yields `sum_j deliverProb <= 1 + sum_j (adv_j + adv_swap_j)`, refuting
  `Game.IndistinguishableWithin`, `UC.EmulatesDummyWithin`, `UC.RealizesWithin`, `UC.Realizes`,
  `UC.Computational.ConcreteWitness`, and `UC.Computational.Close` whenever single-active-client
  delivery completeness exceeds `1` across `k` distinct payloads.
* **Honest model boundary:** The bound applies to single-active-client schedules without activating
  `c2` over a sender-tagged network with independent party initialization. Protocols requiring
  synchronized cover traffic from `c2` (such as DC-nets or batched cover-traffic mixnets where `c2`
  must also be activated before delivery) or assuming a trusted anonymous-ingress hybrid do not
  meet the single-active-client completeness hypothesis. Static corruptions, fixed `n + 1` parties,
  single session, and pull-port execution; no equivalence with interactive Turing machine UC
  [Canetti2020] is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_real_permute_senderEmitEnv_eq_false`: swapped-client
  traffic-analysis environment succeeds with exact probability `0` in the real world.
* `Cslib.Crypto.Protocols.UC.emitProb_le_advantage_add`: passive sender-linking lower bound
  against every ideal `fanon` simulator.
* `Cslib.Crypto.Protocols.UC.deliverProb_sum_le_one_add_advantage`,
  `Cslib.Crypto.Protocols.UC.deliverProb_add_le_one_add_advantage`: pointwise quantitative
  completeness-vs-unlinkability trade-offs against `fanon`.
* `Cslib.Crypto.Protocols.UC.deliverProb_sum_le_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.deliverProb_add_le_of_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` lower bounds.
* `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fanon`,
  `Cslib.Crypto.Protocols.UC.not_realizesWithin_fanon`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fanon`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fanon_of_complete`: concrete and asymptotic
  call-bounded UC impossibility of realizing `fanon` in the plain model.
* `Cslib.Crypto.Protocols.UC.deliverProb_sum_le_of_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.not_close_fanon`: concrete-profile and `UC.Computational.Close`
  lower bounds and impossibility.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open OracleComp (sumHandler)
open scoped NNReal

section Impossibility

variable {n : ℕ} {Msg : Type}

private abbrev PlainExecSpec (n : ℕ) (Msg : Type) :=
  execSpec (n + 1) AnonInput AnonOutput
    (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
    (RoutedNetR AnonOutput (PlainAnonNetR n Msg))

private abbrev plainPermHandler (σ : Equiv.Perm (Fin (n + 1))) :
    (q : ℕ ⊕ ((Fin (n + 1) × AnonInput) ⊕
      RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))) →
    OracleComp (probOracleSpec (PlainExecSpec n Msg))
      (probOracleSpec (PlainExecSpec n Msg) q) :=
  sumHandler
    (fun k => OracleComp.query (spec := probOracleSpec (PlainExecSpec n Msg)) (.inl k))
    (fun
      | .inl (i, x) => ProbOracleComp.query (spec := PlainExecSpec n Msg) (.inl (σ i, x))
      | .inr a => ProbOracleComp.query (spec := PlainExecSpec n Msg) (.inr a))

/-! ### Passive traffic-analysis lower bound -/

private theorem plainAnon_outbox_empty_after_permuted_sched (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    (s : DistributedState (n + 1) P.PartyState (PlainAnonNetState n Msg))
    (hempty : s.net.outbox c₁ = []) :
    ∀ u s', (u, s') ∈ (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
      (OracleComp.interpret (plainPermHandler (Msg := Msg) (Equiv.swap c₁ c₂))
        (runAnonSched (Msg := Msg) c₁ sched)) s)).support →
      s'.net.outbox c₁ = [] := by
  induction sched generalizing s with
  | nil =>
    intro u s' h
    uc_norm [runAnonSched] at h
    cases (PMF.mem_support_pure_iff _ _).mp h
    exact hempty
  | cons st rest ih =>
    intro u s' h
    have hrest := fun st' hm => hsched st' (List.mem_cons_of_mem _ hm)
    cases st with
    | clientInput x =>
      simp only [runAnonSched, queryParty, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_query] at h
      uc_norm at h
      supp_cases h with ⟨⟨out, s₁⟩, hs₁, hs₂⟩
      exact ih hrest s₁ ((plainAnon_outbox_preserve_party P C κ
        ((Equiv.swap_apply_left c₁ c₂).symm ▸ hne.symm) x s out s₁ hs₁).trans hempty) u s' hs₂
    | otherInput j x =>
      have hst := hsched (.otherInput j x) (List.mem_cons_self ..)
      simp only [runAnonSched, queryParty, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_query] at h
      uc_norm at h
      supp_cases h with ⟨⟨out, s₁⟩, hs₁, hs₂⟩
      exact ih hrest s₁ ((plainAnon_outbox_preserve_party P C κ
        ((Equiv.swap_apply_of_ne_of_ne hst.1 hst.2).symm ▸ hst.1)
        x s out s₁ hs₁).trans hempty) u s' hs₂
    | deliverClient idx | deliverOther src idx =>
      simp only [runAnonSched, queryAdv, ProbOracleComp.query, OracleComp.interpret_bind,
        OracleComp.interpret_query] at h
      uc_norm at h
      rw [plainAnon_handle_net] at h
      uc_norm at h
      exact ih hrest _ ((plainAnon_outbox_preserve_net c₁ _ s.net).trans hempty) u s' h

private theorem permute_senderEmitEnv_support_false (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    (m : List Bool) (κ : ℕ) (z : List Bool) (b : Bool)
    (hb : b ∈ (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
      (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m)) κ z).eval.support) :
    b = false := by
  have hperm : permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv (Msg := Msg) sched c₁ m) κ z =
      (queryParty (Equiv.swap c₁ c₂ c₁) (.sendReq m) >>= fun _ =>
        OracleComp.interpret (plainPermHandler (Msg := Msg) (Equiv.swap c₁ c₂))
          (runAnonSched (Msg := Msg) c₁ sched) >>= fun _ =>
        queryAdv (.inr (.readOutbox c₁)) >>= fun r =>
          match r with | .inr (.outbox pkts) => pure !pkts.isEmpty | _ => pure false) := by
    simp only [permuteEnv, senderEmitEnv, queryParty, queryAdv, ProbOracleComp.query,
      OracleComp.interpret_bind, OracleComp.interpret_query, sumHandler]
    refine bind_congr fun _ =>
      congr (congrArg Bind.bind (congrArg (fun h => OracleComp.interpret h _)
        (funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl)))
        (funext fun _ => bind_congr (fun r => by rcases r with _ | (_ | _) <;> rfl))
  rw [exec_dummyAdversary, hperm] at hb
  uc_norm [Machine.run, Machine.link, queryParty, queryAdv] at hb
  supp_cases hb with ⟨s₀, hs₀, ⟨out₁, s₁⟩, hs₁, ⟨u, s₂⟩, hs₂, ⟨r, s₃⟩, hr, ⟨b', s₄⟩, hb', rfl⟩
  have hem₂ := plainAnon_outbox_empty_after_permuted_sched P C κ hne sched hsched s₁
    ((plainAnon_outbox_preserve_party P C κ ((Equiv.swap_apply_left c₁ c₂).symm ▸ hne.symm)
      (.sendReq m) s₀ out₁ s₁ hs₁).trans (by
        simp [(PMF.mem_support_pure_iff _ _).mp ((P.toDistributed.mem_support_init_iff κ s₀).mp
          hs₀).2, PlainAnonNetState.empty])) u s₂ hs₂
  rw [plainAnon_handle_net P C κ (.readOutbox c₁) s₂] at hr
  uc_norm [plainAnonNetStep, hem₂] at hr
  cases (PMF.mem_support_pure_iff _ _).mp hr
  uc_norm at hb'
  exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hb')).1

/-- **Real-world zero-emission law on the swapped client:** when `c1 != c2` and `sched` is valid
for `(c1, c2)`, running `permuteEnv (Equiv.swap c1 c2) (senderEmitEnv sched c1 m)` in the real
world with `dummyAdversary` never activates `c1`, so `outbox c1` stays empty and the environment
outputs `false` with probability `1`. -/
theorem eval_exec_real_permute_senderEmitEnv_eq_false (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    (m : List Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
      (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m)) κ z).eval = PMF.pure false :=
  (PMF.map_id _).symm.trans <| Probability.PMF.map_eq_pure_iff.mpr fun b hb =>
    permute_senderEmitEnv_support_false P C hne sched hsched m κ z b hb

/-- **Passive traffic-analysis linking bound:** for any ideal `fanon` simulator `S`, any static
corruption set `C` leaving honest clients `c1, c2` uncorrupted, and any schedule valid for
`(c1, c2)`, the packet-emission probability `P.emitProb sched C kappa c1 m` is bounded by the sum
of dummy-adversary distinguishing advantages on `senderEmitEnv` and its `c1 <-> c2` swap. -/
theorem emitProb_le_advantage_add (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (S : PlainAnonSim n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    (m : List Bool) (κ : ℕ) (z : List Bool) :
    P.emitProb sched C κ c₁ m ≤
      advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (senderEmitEnv sched c₁ m) κ z +
      advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m)) κ z := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap c₁ c₂
  have h0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hc₁0.symm hc₂0.symm
  have hfix : ∀ i ∈ C, σ i = i := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hc₁C (h ▸ hi)) (fun h => hc₂C (h ▸ hi))
  have hideal :
      exec (fanon n reqDom repDom).toProtocol S C (permuteEnv σ (senderEmitEnv sched c₁ m)) κ z =
        exec (fanon n reqDom repDom).toProtocol S C (senderEmitEnv sched c₁ m) κ z :=
    exec_fanon_anonPermuteEnv_eq reqDom repDom S C σ h0 hfix (senderEmitEnv sched c₁ m) κ z
  have hswap :
      (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
        (permuteEnv σ (senderEmitEnv sched c₁ m)) κ z).eval = PMF.pure false :=
    eval_exec_real_permute_senderEmitEnv_eq_false P C hne sched hsched m κ z
  have h1 := Game.advantage_triangle
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) C (senderEmitEnv sched c₁ m) κ z).eval
    (exec (fanon n reqDom repDom).toProtocol S C (senderEmitEnv sched c₁ m) κ z).eval
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
      (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m)) κ z).eval
  rw [hswap, Game.advantage_pure_false,
    show (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
        (senderEmitEnv sched c₁ m) κ z).eval =
      (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
        (senderEmitEnv sched c₁ m) κ []).eval from rfl] at h1
  rw [PlainAnonProtocol.emitProb, advantage, advantage,
    show (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
        (senderEmitEnv sched c₁ m) κ z).eval =
      (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
        (senderEmitEnv sched c₁ m) κ []).eval from rfl,
    Game.advantage_comm
      (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m)) κ z).eval,
    hideal, hswap]
  exact h1

/-! ### Quantitative trade-offs and UC impossibility theorems -/

theorem sched_avoid_of_valid {c₁ c₂ : Fin (n + 1)} {sched : List (AnonSchedStep n)}
    (hsched : ∀ st ∈ sched, st.Valid c₁ c₂) :
    ∀ st ∈ sched, match st with
      | .otherInput j _ => j ≠ c₁
      | .deliverOther src _ => src ≠ c₁
      | _ => True := fun st hm => by
  have h := hsched st hm
  cases st with
  | clientInput _ | deliverClient _ => trivial
  | otherInput _ _ => exact h.1
  | deliverOther _ _ => exact h

/-- **Quantitative completeness-vs-unlinkability trade-off (`k` payloads):** for any plain-model
protocol `P`, any simulator `S` for `fanon`, any `C` leaving honest clients `c1, c2` uncorrupted,
any schedule valid for `(c1, c2)`, and any `k` distinct payloads `m : Fin k -> List Bool`, the sum
of delivery probabilities is bounded by `1` plus the `2 * k` dummy-adversary distinguishing
advantages on `senderEmitEnv` and its `c1 <-> c2` swap. -/
theorem deliverProb_sum_le_one_add_advantage (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (S : PlainAnonSim n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m) (κ : ℕ) (z : List Bool) :
    ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j) ≤
      1 + ∑ j : Fin k,
        (advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
          (senderEmitEnv sched c₁ (m j)) κ z +
         advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
          (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) κ z) :=
  (deliverProb_sum_le_one_add_emitProb P C κ hc₁0 sched (sched_avoid_of_valid hsched) hinj).trans <|
    add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      emitProb_le_advantage_add P reqDom repDom S C hc₁0 hc₂0 hne hc₁C hc₂C sched hsched
        (m j) κ z)

/-- Two-payload specialization of `deliverProb_sum_le_one_add_advantage` for `m0 != m1`. -/
theorem deliverProb_add_le_one_add_advantage (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (S : PlainAnonSim n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {m₀ m₁ : List Bool} (hm : m₀ ≠ m₁) (κ : ℕ) (z : List Bool) :
    P.deliverProb sched C κ c₁ m₀ + P.deliverProb sched C κ c₁ m₁ ≤
      1 +
      advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (senderEmitEnv sched c₁ m₀) κ z +
      advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m₀)) κ z +
      advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (senderEmitEnv sched c₁ m₁) κ z +
      advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m₁)) κ z := by
  let m : Fin 2 → List Bool := ![m₀, m₁]
  have hinj : Function.Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [m, hm.symm]
  have h := deliverProb_sum_le_one_add_advantage P reqDom repDom S C hc₁0 hc₂0 hne hc₁C hc₂C
    sched hsched hinj κ z
  simpa only [Fin.sum_univ_two, m, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc] using h

private theorem deliverProb_sum_le_of_adv_le (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (S : PlainAnonSim n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m) (κ : ℕ) (z : List Bool)
    (b : ℝ≥0)
    (h1 : ∀ j : Fin k,
      advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (senderEmitEnv sched c₁ (m j)) κ z ≤ b)
    (h2 : ∀ j : Fin k,
      advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) κ z ≤ b) :
    ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j) ≤ 1 + 2 * (k : ℝ≥0) * b := by
  have htr := deliverProb_sum_le_one_add_advantage P reqDom repDom S C hc₁0 hc₂0 hne hc₁C hc₂C
    sched hsched hinj κ z
  calc
    ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j)
      ≤ 1 + ∑ _j : Fin k, (2 * b) :=
        htr.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
          (add_le_add (h1 j) (h2 j)).trans_eq (two_mul b).symm))
    _ = 1 + 2 * (k : ℝ≥0) * b := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Concrete `Game.IndistinguishableWithin` lower bound (`k` payloads):** any simulator `S`
achieving query-bounded `Game.IndistinguishableWithin` with error `eps` at `C` forces
`sum_j deliverProb P sched C kappa c1 (m j) <= 1 + 2 * k * eps kappa (sched.length + 2)`. -/
theorem deliverProb_sum_le_of_indistinguishableWithin (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (S : PlainAnonSim n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m)
    {κ : ℕ} (z : List Bool) {ε : ℕ → ℕ → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun (Z : Environment (n + 1) AnonInput AnonOutput
        (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
        (RoutedNetR AnonOutput (PlainAnonNetR n Msg))) κ' =>
        (exec P.toProtocol (dummyAdversary (n + 1) _ _) C Z κ' z).eval)
      (fun Z κ' => (exec (fanon n reqDom repDom).toProtocol S C Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε) :
    ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j) ≤
      1 + 2 * (k : ℝ≥0) * ε κ (sched.length + 2) :=
  deliverProb_sum_le_of_adv_le P reqDom repDom S C hc₁0 hc₂0 hne hc₁C hc₂C sched hsched hinj κ z
    (ε κ (sched.length + 2))
    (fun j => hind κ (sched.length + 2) _ (isQueryBounded_senderEmitEnv sched c₁ (m j) κ z))
    (fun j => hind κ (sched.length + 2) _
      (isQueryBounded_permuteEnv (Equiv.swap c₁ c₂)
        (isQueryBounded_senderEmitEnv sched c₁ (m j) κ z)))

/-- Two-payload concrete `Game.IndistinguishableWithin` lower bound:
`deliverProb ... m0 + deliverProb ... m1 <= 1 + 4 * eps kappa (sched.length + 2)`. -/
theorem deliverProb_add_le_of_indistinguishableWithin (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (S : PlainAnonSim n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {m₀ m₁ : List Bool} (hm : m₀ ≠ m₁) {κ : ℕ} (z : List Bool) {ε : ℕ → ℕ → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun (Z : Environment (n + 1) AnonInput AnonOutput
        (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
        (RoutedNetR AnonOutput (PlainAnonNetR n Msg))) κ' =>
        (exec P.toProtocol (dummyAdversary (n + 1) _ _) C Z κ' z).eval)
      (fun Z κ' => (exec (fanon n reqDom repDom).toProtocol S C Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε) :
    P.deliverProb sched C κ c₁ m₀ + P.deliverProb sched C κ c₁ m₁ ≤
      1 + 4 * ε κ (sched.length + 2) := by
  let m : Fin 2 → List Bool := ![m₀, m₁]
  have hinj : Function.Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [m, hm.symm]
  have h := deliverProb_sum_le_of_indistinguishableWithin P reqDom repDom S C hc₁0 hc₂0 hne
    hc₁C hc₂C sched hsched hinj (κ := κ) z hind
  have h4 : (2 : ℝ≥0) * ((2 : ℕ) : ℝ≥0) * ε κ (sched.length + 2) =
      4 * ε κ (sched.length + 2) := by ring
  simpa only [Fin.sum_univ_two, m, Matrix.cons_val_zero, Matrix.cons_val_one, h4] using h

/-- **Concrete impossibility against the dummy adversary (`EmulatesDummyWithin`):** if at security
parameter `kappa`, `1 + 2 * k * eps (C (sched.length + 2)) kappa < sum_j deliverProb`, then `P`
does not emulate `fanon` against `dummyAdversary` within `(pD, eps)`. -/
theorem not_emulatesDummyWithin_fanon (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 2 * (k : ℝ≥0) * ε (Polynomial.C (sched.length + 2)) κ <
      ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j)) :
    ¬ EmulatesDummyWithin P.toProtocol (fanon n reqDom repDom).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  refine not_lt_of_ge ?_ hgap
  exact deliverProb_sum_le_of_adv_le P reqDom repDom S C hc₁0 hc₂0 hne hc₁C hc₂C sched hsched hinj
    κ [] (ε (Polynomial.C (sched.length + 2)) κ)
    (fun j => hadv C _ _ (senderEmitEnv_polyBounded sched c₁ (m j)) κ [])
    (fun j => hadv C _ _
      ((senderEmitEnv_polyBounded sched c₁ (m j)).permuteEnv (Equiv.swap c₁ c₂)) κ [])

/-- **Concrete impossibility of UC anonymous channel (`RealizesWithin`):** if at `kappa`,
`1 + 2 * k * eps 1 (C (sched.length + 2)) kappa < sum_j deliverProb`, then `P` does not
UC-realize `fanon` within `(g, eps)`. -/
theorem not_realizesWithin_fanon (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 2 * (k : ℝ≥0) * ε 1 (Polynomial.C (sched.length + 2)) κ <
      ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j)) :
    ¬ RealizesWithin P.toProtocol (fanon n reqDom repDom) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fanon P reqDom repDom C hc₁0 hc₂0 hne hc₁C hc₂C sched hsched hinj
      pD (ε 1) κ hgap hd

/-- **Asymptotic plain-model UC impossibility of `fanon` (`Realizes`):** no plain-model protocol
over a sender-tagged point-to-point network whose single-active-client delivery completeness across
`k` distinct payloads eventually sums to at least `1 + c` (for constant `c > 0`) UC-realizes
`fanon`. -/
theorem not_realizes_fanon (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, 1 + c ≤ ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j)) :
    ¬ Realizes P.toProtocol (fanon n reqDom repDom) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε, hε_neg, hε⟩ := hsim (Polynomial.C (sched.length + 2))
  have ht : Filter.Tendsto (fun κ => 2 * (k : ℝ≥0) * ε κ) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using (hε_neg.const_mul (2 * (k : ℝ≥0))) 0
  obtain ⟨κ, hκ_comp, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_of_le_of_lt (le_refl (1 : ℝ≥0)) hκ_lt)
  exact hκ_comp.trans (deliverProb_sum_le_of_adv_le P reqDom repDom S C hc₁0 hc₂0 hne hc₁C hc₂C
    sched hsched hinj κ [] (ε κ)
    (fun j => hε C _ (senderEmitEnv_polyBounded sched c₁ (m j)) κ [])
    (fun j => hε C _ ((senderEmitEnv_polyBounded sched c₁ (m j)).permuteEnv (Equiv.swap c₁ c₂))
      κ []))

/-- Plain-model UC impossibility for protocols achieving delivery completeness `1` on two distinct
payloads `m0 != m1`. -/
theorem not_realizes_fanon_of_complete (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {m₀ m₁ : List Bool} (hm : m₀ ≠ m₁)
    (hm₀ : ∀ κ, P.deliverProb sched C κ c₁ m₀ = 1)
    (hm₁ : ∀ κ, P.deliverProb sched C κ c₁ m₁ = 1) :
    ¬ Realizes P.toProtocol (fanon n reqDom repDom) := by
  let m : Fin 2 → List Bool := ![m₀, m₁]
  have hinj : Function.Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [m, hm.symm]
  refine not_realizes_fanon P reqDom repDom C hc₁0 hc₂0 hne hc₁C hc₂C sched hsched hinj
    (c := 1) zero_lt_one (Filter.Eventually.of_forall fun κ => ?_)
  simp only [Fin.sum_univ_two, m, Matrix.cons_val_zero, Matrix.cons_val_one, hm₀, hm₁, le_rfl]

/-! ### Computational `ConcreteWitness` and `Close` lower bounds -/

private theorem sampled_pure_nil_eq (G : ℕ → List Bool → ProbComp Bool) (κ : ℕ) :
    Computational.sampled G (fun _ => pure []) κ = (G κ []).eval := by
  simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]

theorem negligible_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ≥0) (hf : ∀ i ∈ s, Negligible (f i)) :
    Negligible (fun κ => ∑ i ∈ s, f i κ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (show Negligible (fun _ => 0) from fun _ => by simp)
  | @insert a s ha ih =>
    have hsum : (fun κ => ∑ i ∈ insert a s, f i κ) = fun κ => f a κ + ∑ i ∈ s, f i κ :=
      funext fun κ => Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Concrete-profile UC lower bound (`Computational.ConcreteWitness`):** for any
`ConcreteWitness` on `dummyAdversary` with concrete error `eps` whose source profile admits
`senderEmitEnv sched c1 (m j)` and its `c1 <-> c2` swap at `(kappa, r)` with auxiliary sampler
`fun _ => pure []`, we have `sum_j deliverProb <= 1 + 2 * k * eps kappa r`. -/
theorem deliverProb_sum_le_of_concreteWitness {Res₁ Res₂ : Type*}
    (P : PlainAnonProtocol n Msg) (reqDom repDom : ℕ → List Bool → Bool)
    {p : Computational.ConcreteProfile (n + 1) AnonInput AnonOutput
      (PlainAnonNetQ n Msg) (PlainAnonNetR n Msg)
      (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
      (RoutedNetR AnonOutput (PlainAnonNetR n Msg)) Res₁}
    {t : Computational.ConcreteProfile (n + 1) AnonInput AnonOutput
      AnonBackQ AnonBackR
      (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
      (RoutedNetR AnonOutput (PlainAnonNetR n Msg)) Res₂}
    {S : PlainAnonSim n Msg} {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (hw : Computational.ConcreteWitness p t P.toProtocol (fanon n reqDom repDom).toProtocol
      (dummyAdversary (n + 1) _ _) S Φ ε)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m) (κ : ℕ) (r : Res₁)
    (hAdmit : ∀ j : Fin k,
      p.tester κ r (dummyAdversary (n + 1) _ _) C (senderEmitEnv sched c₁ (m j))
        (fun _ => pure []))
    (hAdmitSwap : ∀ j : Fin k,
      p.tester κ r (dummyAdversary (n + 1) _ _) C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) (fun _ => pure [])) :
    ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j) ≤ 1 + 2 * (k : ℝ≥0) * ε κ r :=
  deliverProb_sum_le_of_adv_le P reqDom repDom S C hc₁0 hc₂0 hne hc₁C hc₂C sched hsched hinj κ []
    (ε κ r)
    (fun j => by
      have h1 := hw.bound κ r C _ _ (hAdmit j)
      rwa [sampled_pure_nil_eq, sampled_pure_nil_eq] at h1)
    (fun j => by
      have h2 := hw.bound κ r C _ _ (hAdmitSwap j)
      rwa [sampled_pure_nil_eq, sampled_pure_nil_eq] at h2)

/-- **`UC.Computational.Close` impossibility:** no simulator `S` can make both `senderEmitEnv`
and its `c1 <-> c2` swap `Computational.Close` across `k` distinct payloads whose delivery
completeness eventually sums to at least `1 + c` (`c > 0`). -/
theorem not_close_fanon (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (S : PlainAnonSim n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, 1 + c ≤ ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j))
    (hclose : ∀ j : Fin k,
      Computational.Close
        (exec P.toProtocol (dummyAdversary (n + 1) _ _) C (senderEmitEnv sched c₁ (m j)))
        (exec (fanon n reqDom repDom).toProtocol S C (senderEmitEnv sched c₁ (m j))))
    (hcloseSwap : ∀ j : Fin k,
      Computational.Close
        (exec P.toProtocol (dummyAdversary (n + 1) _ _) C
          (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))))
        (exec (fanon n reqDom repDom).toProtocol S C
          (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))))) : False := by
  have hdraw : Probability.IsPPTOn Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
      (fun _ : ℕ => (pure [] : ProbComp (List Bool))) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hneg : Negligible (fun κ => ∑ j ∈ (Finset.univ : Finset (Fin k)),
      (advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (senderEmitEnv sched c₁ (m j)) κ [] +
       advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) κ [])) := by
    refine negligible_finset_sum Finset.univ _ fun j _ => ?_
    have h1 : Negligible (fun κ => advantage P.toProtocol (fanon n reqDom repDom).toProtocol
        (dummyAdversary (n + 1) _ _) S C (senderEmitEnv sched c₁ (m j)) κ []) := by
      simpa only [advantage, sampled_pure_nil_eq] using hclose j _ hdraw
    have h2 : Negligible (fun κ => advantage P.toProtocol (fanon n reqDom repDom).toProtocol
        (dummyAdversary (n + 1) _ _) S C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) κ []) := by
      simpa only [advantage, sampled_pure_nil_eq] using hcloseSwap j _ hdraw
    exact h1.add h2
  have ht : Filter.Tendsto (fun κ => ∑ j : Fin k,
      (advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (senderEmitEnv sched c₁ (m j)) κ [] +
       advantage P.toProtocol (fanon n reqDom repDom).toProtocol (dummyAdversary (n + 1) _ _) S C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) κ []))
      Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hneg 0
  obtain ⟨κ, hκ_comp, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_of_le_of_lt (le_refl (1 : ℝ≥0)) hκ_lt)
  exact hκ_comp.trans (deliverProb_sum_le_one_add_advantage P reqDom repDom S C hc₁0 hc₂0 hne
    hc₁C hc₂C sched hsched hinj κ [])

end Impossibility

/-- Closed non-vacuous witness: `directPlainAnonProtocol 2` achieves completeness `1` on distinct
payloads `[false]` and `[true]`, emits with probability `1`, fails `UC.Realizes` against `fanon`,
and refutes `Game.IndistinguishableWithin` at error `1/5 < 1/4`. -/
private example :
    let P := directPlainAnonProtocol 2
    let dom : ℕ → List Bool → Bool := fun _ _ => true
    let F := fanon 2 dom dom
    (P.deliverProb [.deliverClient 0] ∅ 0 1 [false] = 1) ∧
    (P.deliverProb [.deliverClient 0] ∅ 0 1 [true] = 1) ∧
    (P.emitProb [.deliverClient 0] ∅ 0 1 [false] = 1) ∧
    (¬ Realizes P.toProtocol F) ∧
    (∀ (S : PlainAnonSim 2 (List Bool)),
      ¬ Game.IndistinguishableWithin
        (fun (Z : Environment 3 AnonInput AnonOutput
          (RoutedNetQ 3 AnonInput (PlainAnonNetQ 2 (List Bool)))
          (RoutedNetR AnonOutput (PlainAnonNetR 2 (List Bool)))) κ' =>
          (exec P.toProtocol (dummyAdversary 3 _ _) ∅ Z κ' []).eval)
        (fun Z κ' => (exec F.toProtocol S ∅ Z κ' []).eval)
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q)
        (fun _ _ => (1 : ℝ≥0) / 5)) := by
  intro P dom F
  have hsched : ∀ st ∈ ([.deliverClient 0] : List (AnonSchedStep 2)), st.Valid 1 2 := by
    intro st hm
    simp only [List.mem_singleton] at hm
    subst hm
    trivial
  refine ⟨directPlainAnonProtocol_deliverProb_eq_one 2 ∅ 0 (by decide) (by decide) (by decide) _,
    directPlainAnonProtocol_deliverProb_eq_one 2 ∅ 0 (by decide) (by decide) (by decide) _,
    directPlainAnonProtocol_emitProb_eq_one 2 ∅ 0 (by decide) (by decide) _,
    not_realizes_fanon_of_complete P dom dom ∅ (by decide) (by decide) (by decide) (by decide)
      (by decide) [.deliverClient 0] hsched (by decide)
      (fun κ => directPlainAnonProtocol_deliverProb_eq_one 2 ∅ κ (by decide) (by decide)
        (by decide) [false])
      (fun κ => directPlainAnonProtocol_deliverProb_eq_one 2 ∅ κ (by decide) (by decide)
        (by decide) [true]),
    fun S hind => ?_⟩
  have hle := deliverProb_add_le_of_indistinguishableWithin P dom dom S ∅ (by decide) (by decide)
    (by decide) (by decide) (by decide) [.deliverClient 0] hsched (m₀ := [false]) (m₁ := [true])
    (by decide) (κ := 0) [] hind
  rw [directPlainAnonProtocol_deliverProb_eq_one 2 ∅ 0 (by decide) (by decide) (by decide) [false],
    directPlainAnonProtocol_deliverProb_eq_one 2 ∅ 0 (by decide) (by decide) (by decide) [true]]
    at hle
  rw [← NNReal.coe_le_coe] at hle
  push_cast at hle
  linarith

end Cslib.Crypto.Protocols.UC
