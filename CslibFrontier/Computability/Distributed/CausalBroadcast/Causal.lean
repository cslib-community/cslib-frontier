/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CausalBroadcast.Causal.Safety
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Single-Group Vector-Clock Asynchronous Causal Broadcast Step

This module re-exports the Birman–Schiper–Stephenson `CBCAST` protocol definitions (`Causal.Defs`)
and safety theorems (`Causal.Safety`), and proves weak-fairness stability
(`deliverable_stable_until_delivered`) and liveness (`bss_live_of_packetSentTo`,
`bss_live_of_atomic_multicast`, `bss_solves_atomicMulticast_causalBroadcast`) under arbitrary
static crash-fault sets `F : Set P` (toward #7297, after [BirmanSchiperStephenson1991], §§4.2–4.3,
§5.1, and [HadzilacosToueg1994], §§3.1, 3.3, 3.8–3.9).

## Main definitions

* `Cslib.Distributed.CausalBroadcast.Packet`, `Cslib.Distributed.CausalBroadcast.vtWeight`,
  `Cslib.Distributed.CausalBroadcast.Deliverable`, `Cslib.Distributed.CausalBroadcast.NetMsg`,
  `Cslib.Distributed.CausalBroadcast.BSSProcState`, `Cslib.Distributed.CausalBroadcast.BSSState`,
  `Cslib.Distributed.CausalBroadcast.BSSAction`, `Cslib.Distributed.CausalBroadcast.bssInit`,
  `Cslib.Distributed.CausalBroadcast.bssStep`, `Cslib.Distributed.CausalBroadcast.bssLTS`,
  `Cslib.Distributed.CausalBroadcast.BroadcastIn`, `Cslib.Distributed.CausalBroadcast.CausalStep`,
  `Cslib.Distributed.CausalBroadcast.CausalPrec`: re-exported from `Causal.Defs`.
* `Cslib.Distributed.CausalBroadcast.BSSFair`,
  `Cslib.Distributed.CausalBroadcast.PacketSentTo`,
  `Cslib.Distributed.CausalBroadcast.OmegaCausalPrec`,
  `Cslib.Distributed.CausalBroadcast.IsAtomicMulticastAction`,
  `Cslib.Distributed.CausalBroadcast.BSSSolvesAtomicMulticastCausalBroadcast`: weak
  eventual-delivery fairness, packet transmission, infinite-trace causal precedence, and bundled
  safety + atomic-multicast liveness specification.

## Main results

* `Cslib.Distributed.CausalBroadcast.sup_ts_eq_update_of_deliverable`,
  `Cslib.Distributed.CausalBroadcast.bss_integrity`,
  `Cslib.Distributed.CausalBroadcast.bss_no_duplicates`,
  `Cslib.Distributed.CausalBroadcast.bss_causalPrec_iff_ts_lt`,
  `Cslib.Distributed.CausalBroadcast.bss_causal_delivery`: re-exported from `Causal.Defs` and
  `Causal.Safety`.
* `Cslib.Distributed.CausalBroadcast.bss_omega_delivered_mono`,
  `Cslib.Distributed.CausalBroadcast.deliverable_stable_until_delivered`: monotonicity of delivery
  logs and persistence of buffered deliverable packets.
* `Cslib.Distributed.CausalBroadcast.bss_live_of_packetSentTo`,
  `Cslib.Distributed.CausalBroadcast.bss_live_of_atomic_multicast`,
  `Cslib.Distributed.CausalBroadcast.bss_solves_atomicMulticast_causalBroadcast`: crash-tolerant
  liveness for arbitrary `F : Set P` via strong induction on `vtWeight b.ts`.

## References

* [K. Birman, A. Schiper, P. Stephenson, *Lightweight causal and atomic group
  multicast*][BirmanSchiperStephenson1991]
* [V. Hadzilacos, S. Toueg, *A modular approach to fault-tolerant broadcasts and related
  problems*][HadzilacosToueg1994]
-/

public section

namespace Cslib.Distributed.CausalBroadcast

open Cslib Cslib.ωSequence

/-- Strict vector-timestamp inequality `u < v` strictly increases `vtWeight`. -/
private theorem vtWeight_strictMono {P : Type*} [Fintype P] {u v : P → ℕ} (h : u < v) :
    vtWeight u < vtWeight v := by
  rw [Pi.lt_def] at h
  obtain ⟨r, hr⟩ := h.2
  exact Finset.sum_lt_sum (fun p _ => h.1 p) ⟨r, Finset.mem_univ r, hr⟩

section Liveness

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-! ### Fairness and infinite-execution specification -/

/-- Weak eventual-delivery fairness for `bssLTS F` on an infinite execution `(ss, xs)`:
1. Every network packet `m` addressed to a non-faulty process `m.dest ∉ F` is eventually received.
2. Every buffered packet at `q ∉ F` that satisfies `Deliverable` is eventually delivered at `q`.
(See `deliverable_stable_until_delivered` showing `Deliverable` remains continuously enabled until
`pkt` is delivered.) -/
structure BSSFair (F : Set P) (ss : ωSequence (BSSState P V))
    (xs : ωSequence (BSSAction P V)) : Prop where
  /-- Fair point-to-point network reception at non-faulty destinations. -/
  fair_recv : ∀ m : NetMsg P V, m.dest ∉ F → ∀ k, m ∈ (ss k).inFlight →
    ∃ j, k ≤ j ∧ xs j = .recv m
  /-- Weak local delivery fairness at non-faulty processes. -/
  fair_deliver : ∀ q, q ∉ F → ∀ pkt k,
    pkt ∈ ((ss k).proc q).pending → Deliverable ((ss k).proc q).vt pkt →
    ∃ j, k ≤ j ∧ pkt ∈ ((ss j).proc q).delivered

/-- Packet `b` was emitted along `(ss, xs)` and its copy to `q` was placed in flight (or `b`
originated at `q` itself). -/
@[expose]
def PacketSentTo (q : P) (ss : ωSequence (BSSState P V)) (xs : ωSequence (BSSAction P V))
    (b : Packet P V) : Prop :=
  ∃ k, emittedPacket (ss k) (xs k) = some b ∧ (b.sender = q ∨ ⟨q, b⟩ ∈ (ss (k + 1)).inFlight)

/-- Causal precedence between packets along an infinite execution `(ss, xs)`. -/
@[expose]
def OmegaCausalPrec (_ss : ωSequence (BSSState P V)) (xs : ωSequence (BSSAction P V))
    (b₁ b₂ : Packet P V) : Prop :=
  ∃ N, b₁ ∈ BroadcastIn (xs.extract 0 N) ∧ b₂ ∈ BroadcastIn (xs.extract 0 N) ∧
    CausalPrec (xs.extract 0 N) b₁ b₂

private theorem extract_take_eq {α : Type*} (xs : ωSequence α) {i N : ℕ} (hi : i ≤ N) :
    (xs.extract 0 N).take i = xs.extract 0 i := by
  rw [← ωSequence.append_extract_extract (Nat.zero_le i) hi,
    List.take_left' (by simp [ωSequence.length_extract])]

private theorem omega_mTr_prefix {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)} (hinit : ss 0 = bssInit P V)
    (he : (bssLTS F).OmegaExecution ss xs) (n : ℕ) :
    (bssLTS F).MTr (bssInit P V) (xs.extract 0 n) (ss n) :=
  hinit ▸ he.extract_mTr (Nat.zero_le n)

private theorem omega_vt_mono {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)} (he : (bssLTS F).OmegaExecution ss xs)
    {i j : ℕ} (hij : i ≤ j) (q : P) :
    ((ss i).proc q).vt ≤ ((ss j).proc q).vt := by
  rw [((bssLTS_mTr_iff F (ss i) (xs.extract i j) (ss j)).mp (he.extract_mTr hij)).2]
  exact bssRun_vt_le (ss i) (xs.extract i j) q

/-- Monotonicity of `delivered` along an `OmegaExecution` of `bssLTS F`: once `pkt` has been
delivered at `q` at step `i`, it remains in `((ss j).proc q).delivered` at every step `j ≥ i`. -/
theorem bss_omega_delivered_mono {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)} (he : (bssLTS F).OmegaExecution ss xs)
    {i j : ℕ} (hij : i ≤ j) {q : P} {pkt : Packet P V}
    (h : pkt ∈ ((ss i).proc q).delivered) :
    pkt ∈ ((ss j).proc q).delivered := by
  rw [((bssLTS_mTr_iff F (ss i) (xs.extract i j) (ss j)).mp (he.extract_mTr hij)).2]
  exact (bssRun_delivered_prefix (ss i) (xs.extract i j) q).subset h

/-! ### Stability of buffered deliverable packets -/

private theorem omega_pending_persist {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)} (he : (bssLTS F).OmegaExecution ss xs)
    {k j : ℕ} (hkj : k ≤ j) {q : P} {pkt : Packet P V}
    (hpend : pkt ∈ ((ss k).proc q).pending)
    (hnot_del : pkt ∉ ((ss j).proc q).delivered) :
    pkt ∈ ((ss j).proc q).pending := by
  induction j, hkj using Nat.le_induction with
  | base => exact hpend
  | succ m hm ih =>
    have hnot_m : pkt ∉ ((ss m).proc q).delivered := fun hd =>
      hnot_del (bss_omega_delivered_mono he (Nat.le_succ m) hd)
    have hpend_m : pkt ∈ ((ss m).proc q).pending := ih hnot_m
    obtain ⟨_, hstep⟩ := he m
    rw [hstep] at hnot_del ⊢
    cases hact : xs m <;> simp only [hact, bssStep, bssExecBroadcast, bssExecCrashBroadcast,
      bssExecRecv, bssExecDeliver, bssExecCrash, Function.update_apply] at hnot_del ⊢ <;>
      (try split_ifs at hnot_del ⊢) <;> simp_all [Multiset.mem_erase_of_ne]

private theorem vt_sender_lt_of_not_delivered {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)} (hinit : ss 0 = bssInit P V)
    (he : (bssLTS F).OmegaExecution ss xs) {j : ℕ} {q : P} {pkt : Packet P V}
    (hpkt_in : pkt ∈ BroadcastIn (xs.extract 0 j))
    (hnot_del : pkt ∉ ((ss j).proc q).delivered) :
    ((ss j).proc q).vt pkt.sender < pkt.ts pkt.sender :=
  not_le.mp (mt (bss_mem_delivered_of_ts_le (omega_mTr_prefix hinit he j) hpkt_in) hnot_del)

/-- Once a buffered packet `pkt` at `q` satisfies `Deliverable` at step `k`, it remains buffered
and `Deliverable` at every subsequent step `j ≥ k` until `q` delivers `pkt`. -/
theorem deliverable_stable_until_delivered {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)} (hinit : ss 0 = bssInit P V)
    (he : (bssLTS F).OmegaExecution ss xs) {q : P} {pkt : Packet P V} {k j : ℕ} (hkj : k ≤ j)
    (hpend : pkt ∈ ((ss k).proc q).pending) (hdeliv : Deliverable ((ss k).proc q).vt pkt)
    (hnot_del : pkt ∉ ((ss j).proc q).delivered) :
    pkt ∈ ((ss j).proc q).pending ∧ Deliverable ((ss j).proc q).vt pkt := by
  have hpend_j := omega_pending_persist he hkj hpend hnot_del
  have hvt_le := omega_vt_mono he hkj q
  refine ⟨hpend_j, ?_, fun r hr => le_trans (hdeliv.2 r hr) (hvt_le r)⟩
  have hlt := vt_sender_lt_of_not_delivered hinit he
    (bss_pending_mem_broadcastIn (omega_mTr_prefix hinit he j) q hpend_j) hnot_del
  have hle : ((ss k).proc q).vt pkt.sender ≤ ((ss j).proc q).vt pkt.sender := hvt_le pkt.sender
  have hd : pkt.ts pkt.sender = ((ss k).proc q).vt pkt.sender + 1 := hdeliv.1
  omega

private theorem broadcastIn_extract_mono (xs : ωSequence (BSSAction P V)) {M N : ℕ}
    (hMN : M ≤ N) :
    BroadcastIn (xs.extract 0 M : List (BSSAction P V)) ⊆
      BroadcastIn (xs.extract 0 N : List (BSSAction P V)) :=
  extract_take_eq xs hMN ▸ broadcastIn_take_subset (xs.extract 0 N) M

private theorem emittedPacket_extract {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)} (hinit : ss 0 = bssInit P V)
    (he : (bssLTS F).OmegaExecution ss xs) {i N : ℕ} (hi : i < (xs.extract 0 N).length) :
    emittedPacket (bssStateAt (xs.extract 0 N) i) (xs.extract 0 N)[i] =
      emittedPacket (ss i) (xs i) := by
  simp only [ωSequence.length_extract, Nat.sub_zero] at hi
  obtain ⟨_, hrun⟩ := (bssLTS_mTr_iff F _ _ _).mp (omega_mTr_prefix hinit he i)
  simp [bssStateAt, extract_take_eq xs hi.le, ← hrun, hi]

private theorem emittedPacket_mem_broadcastIn {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)} (hinit : ss 0 = bssInit P V)
    (he : (bssLTS F).OmegaExecution ss xs) {k : ℕ} {b : Packet P V}
    (hem : emittedPacket (ss k) (xs k) = some b) :
    b ∈ BroadcastIn (xs.extract 0 (k + 1)) :=
  ⟨k, by simp, (emittedPacket_extract hinit he _).trans hem⟩

private theorem causalPrec_extract_mono {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)} (hinit : ss 0 = bssInit P V)
    (he : (bssLTS F).OmegaExecution ss xs) {M N : ℕ} (hMN : M ≤ N)
    {b₁ b₂ : Packet P V}
    (hb₁ : b₁ ∈ BroadcastIn (xs.extract 0 M))
    (hb₂ : b₂ ∈ BroadcastIn (xs.extract 0 M))
    (hprec : CausalPrec (xs.extract 0 M) b₁ b₂) :
    CausalPrec (xs.extract 0 N) b₁ b₂ :=
  (bss_causalPrec_iff_ts_lt (omega_mTr_prefix hinit he N) (broadcastIn_extract_mono xs hMN hb₁)
    (broadcastIn_extract_mono xs hMN hb₂)).mpr
    ((bss_causalPrec_iff_ts_lt (omega_mTr_prefix hinit he M) hb₁ hb₂).mp hprec)

/-- A packet emitted by one step carries its sender's incremented clock and is delivered locally
by that step. -/
private theorem emittedPacket_spec {s : BSSState P V} {act : BSSAction P V} {b : Packet P V}
    (h : emittedPacket s act = some b) :
    b.ts = bssNextTimestamp (s.proc b.sender).vt b.sender ∧
      b ∈ ((bssStep s act).proc b.sender).delivered := by
  cases act <;> simp only [emittedPacket, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [bssBroadcastPacket, bssStep, bssExecBroadcast, bssExecCrashBroadcast]

/-! ### Liveness under packet transmission and atomic multicast -/

/-- Single-group single-hop `CBCAST` liveness step under causal-ancestor packet transmission (toward
#7297, after [BirmanSchiperStephenson1991], §5.1, Liveness, p. 283): for any crash-fault set
`F : Set P` (without any quorum or majority bound), in any fair infinite execution `(ss, xs)`
starting from `bssInit P V`, if `q ∉ F` and `b` (along with every causal predecessor `b' ≺_bcast b`)
was transmitted to `q` (`PacketSentTo q ss xs`), then `q` eventually delivers `b`.

Proved by strong induction on total vector-timestamp weight `vtWeight b.ts = ∑ r, b.ts r`. -/
theorem bss_live_of_packetSentTo {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)}
    (hinit : ss 0 = bssInit P V) (he : (bssLTS F).OmegaExecution ss xs)
    (hfair : BSSFair F ss xs) {q : P} (hq : q ∉ F) {b : Packet P V}
    (hsent_b : PacketSentTo q ss xs b)
    (hsent_pred : ∀ b', OmegaCausalPrec ss xs b' b → PacketSentTo q ss xs b') :
    ∃ k, b ∈ ((ss k).proc q).delivered := by
  induction b using (_root_.measure fun b : Packet P V => vtWeight b.ts).wf.induction
  rename_i b ih
  obtain ⟨k₀, hem_b, hdest_b⟩ := hsent_b
  have hb_in := emittedPacket_mem_broadcastIn hinit he hem_b
  obtain ⟨hb_ts, hb_del⟩ := emittedPacket_spec hem_b
  obtain ⟨_, hstep₀⟩ := he k₀
  rcases hdest_b with hself | hinFlight
  · exact ⟨k₀ + 1, by simpa [hstep₀, ← hself] using hb_del⟩
  obtain ⟨k₁, hk₁_ge, hrecv⟩ := hfair.fair_recv ⟨q, b⟩ hq (k₀ + 1) hinFlight
  have hb_pend : b ∈ ((ss (k₁ + 1)).proc q).pending := by
    simp [(he k₁).2, hrecv, bssStep, bssExecRecv]
  have hmTr₀ := omega_mTr_prefix hinit he k₀
  have hcoord : ∀ r, ∃ kr, ((ss k₀).proc b.sender).vt r ≤ ((ss kr).proc q).vt r := by
    intro r
    rcases Nat.eq_zero_or_pos (((ss k₀).proc b.sender).vt r) with h0 | h1
    · exact ⟨0, by omega⟩
    obtain ⟨b_r, hb_r_del, rfl, hb_r_ts⟩ := bss_exists_delivered_of_le_vt hmTr₀ b.sender r h1 le_rfl
    have hb_r_in := broadcastIn_extract_mono xs (Nat.le_succ k₀)
      (bss_integrity hmTr₀ b.sender hb_r_del)
    have hb_r_lt : b_r.ts < b.ts := lt_of_le_of_lt (bss_delivered_ts_le_vt hmTr₀ b.sender hb_r_del)
      (hb_ts ▸ lt_update_self_iff.mpr (Nat.lt_succ_self _))
    have hprec_r :=
      (bss_causalPrec_iff_ts_lt (omega_mTr_prefix hinit he (k₀ + 1)) hb_r_in hb_in).mpr hb_r_lt
    obtain ⟨kr, hkr⟩ := ih b_r (vtWeight_strictMono hb_r_lt)
      (hsent_pred b_r ⟨k₀ + 1, hb_r_in, hb_in, hprec_r⟩)
      (fun b'' ⟨M, hb''_M, hb_r_M, hprec''⟩ => hsent_pred b'' ⟨max M (k₀ + 1),
        broadcastIn_extract_mono xs (le_max_left _ _) hb''_M,
        broadcastIn_extract_mono xs (le_max_right _ _) hb_in,
        (causalPrec_extract_mono hinit he (le_max_left _ _) hb''_M hb_r_M hprec'').trans
          (causalPrec_extract_mono hinit he (le_max_right _ _) hb_r_in hb_in hprec_r)⟩)
    exact ⟨kr, hb_r_ts.symm.trans_le
      (bss_delivered_ts_le_vt (omega_mTr_prefix hinit he kr) q hkr b_r.sender)⟩
  choose krFn hkrFn using hcoord
  let K := max (k₁ + 1) (Finset.univ.sup krFn)
  have hk₁_le_K : k₁ + 1 ≤ K := le_max_left _ _
  by_cases hdel_K : b ∈ ((ss K).proc q).delivered
  · exact ⟨K, hdel_K⟩
  have hvt (r : P) : ((ss k₀).proc b.sender).vt r ≤ ((ss K).proc q).vt r :=
    (hkrFn r).trans (omega_vt_mono he
      ((Finset.le_sup (f := krFn) (Finset.mem_univ r)).trans (le_max_right _ _)) q r)
  have hlt := vt_sender_lt_of_not_delivered hinit he
    (broadcastIn_extract_mono xs (by omega) hb_in) hdel_K
  refine (hfair.fair_deliver q hq b K (omega_pending_persist he hk₁_le_K hb_pend hdel_K)
    ⟨?_, fun r hr => ?_⟩).imp fun _ h => h.2
  · rw [hb_ts, bssNextTimestamp, Function.update_self] at hlt ⊢
    have := hvt b.sender
    omega
  · simpa only [hb_ts, bssNextTimestamp, Function.update_of_ne hr] using hvt r

/-- Predicate stating that an action is not a mid-multicast partial crash (`crashBroadcast`). -/
@[expose]
def IsAtomicMulticastAction {P V : Type*} : BSSAction P V → Prop
  | .crashBroadcast _ _ _ => False
  | _ => True

/-- Single-group `CBCAST` liveness step under atomic multicast steps without mid-send crashes
(toward #7297, after [BirmanSchiperStephenson1991], §5.1, p. 283): in any fair execution where
`IsAtomicMulticastAction` holds at every step (no torn `crashBroadcast`), every broadcast packet `b`
is eventually delivered by every non-faulty process `q ∉ F`, for arbitrary `F : Set P`. -/
theorem bss_live_of_atomic_multicast {F : Set P} {ss : ωSequence (BSSState P V)}
    {xs : ωSequence (BSSAction P V)}
    (hinit : ss 0 = bssInit P V) (he : (bssLTS F).OmegaExecution ss xs)
    (hfair : BSSFair F ss xs) (hatomic : ∀ k, IsAtomicMulticastAction (xs k))
    {q : P} (hq : q ∉ F) {k₀ : ℕ} {b : Packet P V}
    (hem : emittedPacket (ss k₀) (xs k₀) = some b) :
    ∃ k, b ∈ ((ss k).proc q).delivered := by
  have hsent_all (k' : ℕ) (b' : Packet P V) (hem' : emittedPacket (ss k') (xs k') = some b') :
      PacketSentTo q ss xs b' := by
    refine ⟨k', hem', or_iff_not_imp_left.mpr fun hsq => ?_⟩
    have hat := hatomic k'
    rw [(he k').2]
    cases hact : xs k' <;> simp only [hact, emittedPacket, reduceCtorEq, Option.some.injEq,
      IsAtomicMulticastAction] at hem' hat
    subst hem'
    simp only [bssBroadcastPacket] at hsq
    simp [bssStep, bssExecBroadcast, Multiset.mem_erase_of_ne (Ne.symm hsq)]
  refine bss_live_of_packetSentTo hinit he hfair hq (hsent_all k₀ b hem) ?_
  rintro b' ⟨N, ⟨i, hi, hbi⟩, -⟩
  exact hsent_all i b' ((emittedPacket_extract hinit he hi).symm.trans hbi)

/-- Bundled single-group `CBCAST` safety and atomic-multicast liveness specification (toward #7297)
satisfied by `bssLTS F` for an arbitrary crash-fault set `F : Set P`: uniform integrity, duplicate
freedom, uniform causal delivery order, and fair liveness at `q ∉ F` under
`IsAtomicMulticastAction`. -/
@[expose]
def BSSSolvesAtomicMulticastCausalBroadcast (P V : Type*)
    [Fintype P] [DecidableEq P] [DecidableEq V] (F : Set P) : Prop :=
  (∀ xl s, (bssLTS (P := P) (V := V) F).MTr (bssInit P V) xl s →
    (∀ q pkt, pkt ∈ (s.proc q).delivered → pkt ∈ BroadcastIn xl) ∧
    (∀ q, (s.proc q).delivered.Nodup) ∧
    (∀ b₁ ∈ BroadcastIn xl, ∀ b₂ ∈ BroadcastIn xl, CausalPrec xl b₁ b₂ →
      ∀ q, b₂ ∈ (s.proc q).delivered →
        b₁ ∈ (s.proc q).delivered ∧
          (s.proc q).delivered.idxOf b₁ < (s.proc q).delivered.idxOf b₂)) ∧
  (∀ ss xs, ss 0 = bssInit P V → (bssLTS (P := P) (V := V) F).OmegaExecution ss xs →
    BSSFair F ss xs → (∀ k, IsAtomicMulticastAction (xs k)) →
    ∀ q ∉ F, ∀ k₀ b, emittedPacket (ss k₀) (xs k₀) = some b →
      ∃ k, b ∈ ((ss k).proc q).delivered)

/-- Single-group single-hop `CBCAST` safety and atomic-multicast liveness step (toward #7297, after
[BirmanSchiperStephenson1991], §5.1): for every static crash-fault set `F : Set P` (without any
quorum or majority restriction), `bssLTS F` satisfies
`BSSSolvesAtomicMulticastCausalBroadcast P V F`. -/
theorem bss_solves_atomicMulticast_causalBroadcast (F : Set P) :
    BSSSolvesAtomicMulticastCausalBroadcast P V F :=
  ⟨fun _ _ hmtr => ⟨bss_integrity hmtr, bss_no_duplicates hmtr,
      fun _ hb₁ _ hb₂ => bss_causal_delivery hmtr hb₁ hb₂⟩,
    fun _ _ hinit he hfair hatomic _ hq _ _ =>
      bss_live_of_atomic_multicast hinit he hfair hatomic hq⟩

end Liveness

end Cslib.Distributed.CausalBroadcast
