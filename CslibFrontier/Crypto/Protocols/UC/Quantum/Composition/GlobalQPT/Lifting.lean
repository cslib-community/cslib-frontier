/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Testing
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Certificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.GlobalQPT.Lowering
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.QPT.Handler
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Lifting a child simulator under authenticated setup

A simulator for the child receives only child requests. The lifted simulator also
accepts party and network requests for the outer protocol, which it forwards without
changing the simulator state. Shared setup calls keep their authenticated origins.

* `LiveQPT.liftCore` adapts the child simulator to the composite dummy boundary.
* `LiveQPT.exists_liftCore_cert` transports a strict-QPT certificate with the same
  state threshold. In particular, a polynomial bound on that threshold still applies.
* `LiveQPT.liftCore_replyBounded` transports a polynomial bound on supported child
  simulator replies to the lifted controller without a constant width bound on replies.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.LiveQPT

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface Computational
open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {In Out SubIn SubOut NQ NR Q R Q' R' : Type}
  {d : Global.Deployment n} {y : FixedPort (Fin n × SubIn) (Option SubOut)} {a : FixedPort Q R}

variable (E : ∀ k, Set (d.position k)) (x : FixedPort (Fin n × In) (Option Out))
  (m : FixedPort NQ NR) (b : FixedPort Q' R')
  (D : Global.Adversary d (y.boundary a) (Network.const b.wires R'))

/-- Lift the child simulator to the outer reservation and routed network.
The child retains its original setup permissions. -/
abbrev liftCore :
    Global.Adversary (reserve d E) (x.boundary (m.sum (y.sum a)))
      (Network.const (m.sum (y.sum b)).wires (NR ⊕ RoutedNetR SubOut R')) :=
  fun k => Live.lifted (E k) x.wires m.wires Out NR (D k)

private theorem routed_liftCore :
    Global.Adversary.routed (liftCore E x m b D) =
      fun k C => Live.controller (x.wires k) (m.wires k) Out NR
        (Stamped (d.position k) (d.lend k k)) (Stamped (d.position k) (d.reply k))
        id (Global.Adversary.routed D k C) := by
  funext k C
  exact (Live.routeAccess_lifted (E k) x.wires m.wires Out NR (D k) k C).trans
    (Live.controller_bindRight (x.wires k) (m.wires k) Out NR
      (Stamped (d.position k) (d.lend k k)) (Stamped (d.position k) (d.reply k))
      id (install (access (d.held k) (d.owner k) C)) ((D k).machine k C)).symm

/-- Lift the child's controller and preserve its state length threshold for every
supported transition. The target child port must decode the empty reply as rejection.
The outer loan count must be efficient on the source port. -/
theorem exists_liftCore_cert
    (cert : DepQPTCertificate (Global.Adversary.routed D)
      ((y.routed a b).words.sum d.port.words) (y.routed a a).words
      (lendSum (y.routed a b).lend d.port.lend) (y.routed a a).lend)
    {size : PPTParam n → ℕ} (hs : cert.StateThreshold size)
    (hz : (y.sum b).word.replyDecoder.decode [] = .inl none)
    (hc : HasLendCard n (.const (WordInterface.net (x.sum (m.sum (y.sum a))).word))
      (x.sum (m.sum (y.sum a))).count) :
    let original := m.sum (y.sum a)
    let target := x.routed original (m.sum (y.sum b))
    let source := x.routed original original
    ∃ lifted : DepQPTCertificate (Global.Adversary.routed (liftCore E x m b D))
      (target.words.sum d.port.words) source.words
      (lendSum target.lend d.port.lend) source.lend,
      lifted.StateThreshold size := by
  suffices h : (liftCert x.word m.word x.lend m.lend cert hz hc).StateThreshold size by
    rw [routed_liftCore]
    exact ⟨_, h⟩
  rintro p (q | q | j) pos s out h
  all_goals rw [liftCert_codec]
  case inr.inr =>
    simp only [Live.controller, StateT.run, qLowerWith_map] at h
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    have he := lower_child x.word m.word (y.sum b).word x.lend m.lend (y.sum b).lend
      (iG := d.port.words) (lG := d.port.lend) hz p.secParam pos p.replyBound
      (((Global.Adversary.routed D p.secParam p.corrupted).handle j).run s)
    exact hs p j pos s r (ProbOracleComp.support_simulate_subset _ _ (he ▸ hr))
  all_goals
    simp only [Live.controller, StateT.run, StateT.lift, bind_pure_comp, qLowerWith_map] at h
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact le_max_right _ _

/-- Lowering a forwarded outer party or network call of `Live.controller` yields a single
truncated network query mapped through `outerReply`. -/
private theorem lower_outer {V α : Type}
    (p : PPTParam n)
    (j : RoutedNetQ n In (NQ ⊕ RoutedNetQ n SubIn Q'))
    (e : Sum.elim (x.wires p.secParam)
      (Sum.elim (m.wires p.secParam) ((y.sum b).wires p.secParam)) j ↪ V)
    (pos : WirePos V) (s : α) :
    let iT := ((x.routed (m.sum (y.sum a)) (m.sum (y.sum b))).words.sum d.port.words).atParam
      p.secParam
    let lT := lendSum (x.routed (m.sum (y.sum a)) (m.sum (y.sum b))).lend d.port.lend p.secParam
    qLowerWith iT lT pos p.replyBound
        ((StateT.lift (outerReply (OuterR₁ := RoutedNetR SubOut R) <$>
          ProbOracleComp.query
            (spec := QPorts V (Sum.elim (Sum.elim (x.wires p.secParam)
              (Sum.elim (m.wires p.secParam) ((y.sum b).wires p.secParam)))
              (Stamped (d.position p.secParam) (d.lend p.secParam p.secParam)))
              (netSpec (RoutedNetQ n In (NQ ⊕ RoutedNetQ n SubIn Q'))
                (RoutedNetR Out (NR ⊕ RoutedNetR SubOut R')) ⊕ₒ
                Stamped (d.position p.secParam) (d.reply p.secParam)))
            (.inr ⟨.inl j, e⟩))).run s) =
      (fun w : List Bool =>
        (outerReply ((x.sum (m.sum (y.sum b))).word.replyDecoder.decode (w.take p.replyBound)),
          s)) <$>
        ProbOracleComp.query
          (spec := fun _ : (DeviceOperation ⊕ (Unit ⊕ d.port.words.Channel)) × List Bool =>
            List Bool)
          (.inr (.inl ()), encProd encBits (encList encUnary)
            ((x.sum (m.sum (y.sum b))).word.query j, lentPositions pos (lT (.inl j)) e)) := by
  intro iT lT
  exact (congrArg (qLowerWith iT lT pos p.replyBound)
    (((StateT.run_lift _ _).trans (bind_pure_comp _ _)).trans (Functor.map_map _ _ _))).trans
    ((qLowerWith_map iT lT pos p.replyBound _ _).trans
      ((congrArg _ (qLowerWith_query_inr iT lT pos p.replyBound (Sum.inl j) e)).trans
        ((Functor.map_map (f := FunctionOracleComp _) _ _ _).trans
          (Functor.map_map (f := FunctionOracleComp _) _ _ _))))

/-- Lifting a child simulator preserves a polynomial bound on supported replies. Child
replies gain two routing tags, and forwarded outer party or network replies are normalized
after truncation to `p.replyBound` (or replaced by a fixed party refusal). -/
theorem liftCore_replyBounded
    (hD : QMachine.IsDepReplyBounded (Global.Adversary.routed D)
      ((y.routed a b).words.sum d.port.words) (y.routed a a).words
      (lendSum (y.routed a b).lend d.port.lend))
    (hz : (y.sum b).word.replyDecoder.decode [] = .inl none) :
    let original := m.sum (y.sum a)
    let target := x.routed original (m.sum (y.sum b))
    let source := x.routed original original
    QMachine.IsDepReplyBounded (Global.Adversary.routed (liftCore E x m b D))
      (target.words.sum d.port.words) source.words
      (lendSum target.lend d.port.lend) := by
  rw [routed_liftCore]
  obtain ⟨g, hg, hb⟩ := hD
  obtain ⟨f, hf, hu⟩ := (UniformNormalization.const
    (WordInterface.net (x.word.sum (m.word.sum (y.sum a).word)))).exists_reply_take_bound n
  refine ⟨fun p => g p + 2 + f p + (x.word.reply none).length + 1,
    (((hg.add (.const _)).add hf).add (.const _)).add (.const _), fun p q pos s out hout => ?_⟩
  have hr (w : List Bool) :
      (ReplacementQPT.outerNorm x.word m.word (y.sum a).word (w.take p.replyBound)).length ≤
        g p + 2 + f p + (x.word.reply none).length + 1 := by
    have ht : ((WordInterface.net (x.word.sum (m.word.sum (y.sum a).word))).replyNormalize ()
        (w.take p.replyBound)).length ≤ f p := hu p q w
    unfold ReplacementQPT.outerNorm
    split
    · rw [List.length_cons]
      omega
    · omega
  rcases q with qp | qm | j
  · have hlow := lower_outer (a := a) (d := d) (y := y) x m b p (.inl qp) Function.Embedding.inr
      pos s
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hlow ▸ hout)
    simpa only [← ReplacementQPT.reply_outerReply x.word m.word (b := (y.sum b).word),
      DepWordInterface.const, WordInterface.net] using hr w
  · have hlow := lower_outer (a := a) (d := d) (y := y) x m b p (.inr (.inl qm))
      Function.Embedding.inr pos s
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hlow ▸ hout)
    simpa only [← ReplacementQPT.reply_outerReply x.word m.word (b := (y.sum b).word),
      DepWordInterface.const, WordInterface.net] using hr w
  · have hlow := (qLowerWith_map (((DepWordInterface.const (WordInterface.net
        (x.word.sum (m.word.sum (y.sum b).word)))).sum d.port.words).atParam p.secParam)
        (lendSum (lendSum x.lend (lendSum m.lend (y.sum b).lend)) d.port.lend p.secParam)
        pos p.replyBound
        (fun r : RoutedNetR SubOut R × (Global.Adversary.routed D p.secParam p.corrupted).State =>
          ((Sum.inr (Sum.inr r.1) : RoutedNetR Out (NR ⊕ RoutedNetR SubOut R)), r.2)) _).trans
      (congrArg _ (lower_child x.word m.word (y.sum b).word x.lend m.lend (y.sum b).lend
        (iG := d.port.words) (lG := d.port.lend) hz p.secParam pos p.replyBound
        (((Global.Adversary.routed D p.secParam p.corrupted).handle j).run s)))
    obtain ⟨r, hr', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hlow ▸ hout)
    have ht := hb p j pos s r (ProbOracleComp.support_simulate_subset _ _ hr')
    exact (Nat.succ_le_succ (Nat.succ_le_succ ht)).trans (by dsimp only; omega)

end Cslib.Crypto.Protocols.UC.Quantum.LiveQPT
end
