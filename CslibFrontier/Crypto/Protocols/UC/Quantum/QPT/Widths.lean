/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.LinkSemantics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Polynomial widths of words on a quantum UC port

A bound on the port's reply encoding applies to every handler, even on
unreachable states. It can therefore discharge the reply premise of linking.
Widths alone give no bound on the number of lent wires or algorithm for computing it.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.DepWordInterface

open Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM

/-- Upper bounds on both message lengths, as polynomials in the security parameter. -/
structure Widths {ι : ℕ → Type} {E : ∀ k, ι k → Type} (i : DepWordInterface E) where
  /-- Polynomial bound on request length. -/
  request : Polynomial ℕ
  /-- Polynomial bound on reply length. -/
  reply : Polynomial ℕ
  /-- Every typed request fits. -/
  request_le : ∀ k x, (i.request k x).length ≤ request.eval k
  /-- Every typed reply fits. -/
  reply_le : ∀ k x y, (i.reply k x y).length ≤ reply.eval k

/-- Either component of a disjoint sum uses at most the sum of the two widths. -/
@[expose] def Widths.sum {I J : ℕ → Type} {S : ∀ k, I k → Type} {T : ∀ k, J k → Type}
    {u : DepWordInterface S} {v : DepWordInterface T} (a : Widths u) (b : Widths v) :
    Widths (u.sum v) where
  request := a.request + b.request
  reply := a.reply + b.reply
  request_le k x := by
    rw [Polynomial.eval_add]
    cases x with
    | inl q => exact (a.request_le k q).trans (Nat.le_add_right _ _)
    | inr q => exact (b.request_le k q).trans (Nat.le_add_left _ _)
  reply_le k x y := by
    rw [Polynomial.eval_add]
    cases x with
    | inl q => exact (a.reply_le k q y).trans (Nat.le_add_right _ _)
    | inr q => exact (b.reply_le k q y).trans (Nat.le_add_left _ _)

/-- A bounded reply alphabet gives a uniform reply bound after lowering. -/
theorem Widths.bounded {n : ℕ} {ιJ ιI O : ℕ → Type}
    {LJ J : ∀ k, ιJ k → Type} {LI I : ∀ k, ιI k → Type}
    {j : DepWordInterface J} (b : Widths j)
    (M : ∀ k, Finset (Fin n) → QMachine (O k) (LI k) (I k) (LJ k) (J k))
    (i : DepWordInterface I) {c : ∀ k, ιI k → ℕ} (li : ∀ k q, LI k q ≃ Fin (c k q)) :
    QMachine.IsDepReplyBounded M i j li := by
  have hsec : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    fun_prop
  exact ⟨fun p => b.reply.eval p.secParam,
    ((ComputableInPolyTime.unary_eval b.reply).comp hsec).polyBounded,
    fun p q _ _ x _ => b.reply_le p.secParam q x.1⟩

/-- A presented port whose encoded requests and replies have polynomial widths. -/
structure BoundedPort {ι : ℕ → Type} (L E : ∀ k, ι k → Type) where
  /-- Word encodings for requests and replies. -/
  words : DepWordInterface E
  /-- Uniform polynomial bounds for both encodings. -/
  width : Widths words
  /-- Number of wires lent with each request. -/
  card : ∀ k, ι k → ℕ
  /-- Positions of the lent wires in the request register. -/
  lend : ∀ k i, L k i ≃ Fin (card k i)

namespace BoundedPort

variable {I J : ℕ → Type} {L S : ∀ k, I k → Type} {M T : ∀ k, J k → Type}

/-- Route on a public sum tag and use the selected port's wire order. -/
abbrev sum (p : BoundedPort L S) (q : BoundedPort M T) :
    BoundedPort (fun k => Sum.elim (L k) (M k)) (fun k => S k ⊕ₒ T k) :=
  ⟨p.words.sum q.words, p.width.sum q.width, fun k => Sum.elim (p.card k) (q.card k),
    lendSum p.lend q.lend⟩

/-- Reindex the requests, replies, and wires while preserving encoded words. -/
@[expose] def pull (p : BoundedPort L S) (e : ∀ k, J k ≃ I k)
    (l : ∀ k j, M k j ≃ L k (e k j)) (r : ∀ k j, T k j ≃ S k (e k j)) :
    BoundedPort M T where
  words := {
    Channel := p.words.Channel
    channel k j := p.words.channel k (e k j)
    request k j := p.words.request k (e k j)
    decodeQuery k c w := (e k).symm (p.words.decodeQuery k c w)
    decodeQuery_request k j := by rw [p.words.decodeQuery_request, Equiv.symm_apply_apply]
    reply k j := (r k j).toEmbedding.trans (p.words.reply k (e k j))
    decodeReply k j w := (r k j).symm (p.words.decodeReply k (e k j) w)
    decodeReply_reply k j y := by
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        p.words.decodeReply_reply, Equiv.symm_apply_apply]
    replyNormalize := p.words.replyNormalize
    reply_decodeReply k j w := by
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Equiv.apply_symm_apply, p.words.reply_decodeReply]
    computable_replyNormalize := p.words.computable_replyNormalize
    requestNormalize := p.words.requestNormalize
    request_decodeQuery k c w := by
      simp only [Equiv.apply_symm_apply]
      exact p.words.request_decodeQuery k c w
    computable_requestNormalize := p.words.computable_requestNormalize }
  width := {
    request := p.width.request
    reply := p.width.reply
    request_le k j := p.width.request_le k (e k j)
    reply_le k j y := p.width.reply_le k (e k j) (r k j y) }
  card k j := p.card k (e k j)
  lend k j := (l k j).trans (p.lend k (e k j))

end BoundedPort

end Cslib.Crypto.Protocols.UC.DepWordInterface
