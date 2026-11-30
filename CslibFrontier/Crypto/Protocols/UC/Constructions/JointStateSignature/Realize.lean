/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PPT

/-!
# Joint-state signatures emulate multi-session signatures computationally

The joint-state signature protocol `jucSigProtocol m` of [CanettiRabin2003] has the same output
law as the multi-session signature functionality `fsig.multiSession (Fin m)` run with the
simulator `jucSigSim m`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature.lean`). This module adds the
strict polynomial-time side and states the result as `Computational.EmulatesOn`, the computational
notion of emulation of this library. There is no hardness assumption: the two experiments are
identically distributed.

For the dummy adversary the simulator is `jucSigSim m` itself, with the certificate
`jucSigSimCertificate`. For another adversary `A` the simulator is `compSim (jucSigSim m) A`, and
it has to be strict polynomial time as well. This does not follow from the certificates of `A`
and of `jucSigSim m` alone. A certificate bounds the growth of the state word in one activation
by an additive term, which may depend on the reply bound: the replies that a machine reads from
its network are cut at that bound. Inside `compSim (jucSigSim m) A` the replies of `jucSigSim m`
reach `A` uncut, and `jucSigSim m` stores what `A` sends and repeats stored words in its replies.

For example (an informal remark; nothing about this adversary is proved here), let the signer be
corrupted and a key be registered. In one activation `A` can deliver a signature for the pending
signing request, send its whole state `s` to the shared copy as the next signing request, read
`s` back with the backdoor poll for that request, and append the reply to its state. Read through
the cut, the reply adds a number of bits that the reply bound limits. Inside the composed
simulator the reply is `s` in full, and the state doubles in every activation.

`JucSigAdversaryAdmissible` is a condition on `A` alone that excludes this: the growth bound of
some certificate of `A` does not depend on the reply bound, and what `A` sends in one activation
is polynomial in the security parameter and in the request that it received. The dummy adversary
satisfies it. Removing the restriction to admissible adversaries is tracked in #5293. As the
example indicates, the growth bound of a certificate, which is additive per activation, is not
kept when an adversary is composed with a simulator that returns stored words uncut, so some
condition of this kind is needed as long as certificates have this form.

The model is that of the library: a fixed number `m ≥ 1` of sessions, static corruption and
pulled messages (#8377), and polynomial time on word interfaces (#5293), not on the interactive
Turing machines of [Canetti2020], Section 3.2.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JucSigAdversaryAdmissible`: the condition on adversaries.
* `Cslib.Crypto.Protocols.UC.jucSigSource`, `Cslib.Crypto.Protocols.UC.jucSigTarget`: the classes
  of adversaries and of simulators on the two sides.

## Main results

* `Cslib.Crypto.Protocols.UC.jucSig_dummy_witness`: the dummy adversary is simulated by
  `jucSigSim m` itself.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_jucSigSim`: the composed simulator of an admissible
  adversary is strict polynomial time.
* `Cslib.Crypto.Protocols.UC.jucSig_witness`, `Cslib.Crypto.Protocols.UC.jucSig_emulatesOn`: the
  protocol emulates the multi-session functionality on admissible adversaries.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Composition with a callee whose state grows with the requests -/

section Composition

variable {n : ℕ} {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}

/-- The cost of a step of a caller of the interface `iJ`: a private sample costs nothing, and a
call costs the length of its request word plus one. -/
private abbrev requestCost (iJ : WordInterface J) : ℕ ⊕ ιJ → ℕ :=
  Sum.elim (fun _ => 0) fun q => (iJ.request q).length + 1

/-- A reply whose encoding fits the prefix is among the outcomes of the lowered query.
`CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean` proves the same fact as a private lemma,
which another module cannot use. -/
private theorem mem_support_lowerWith_query (iJ : WordInterface J) (q : ιJ) (r : J q) (L : ℕ)
    (hr : (iJ.reply q r).length ≤ L) :
    r ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L (ProbOracleComp.query q)) := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery]
  refine OracleComp.mem_supportWith_map_iff.mpr ⟨iJ.reply q r,
    OracleComp.mem_supportWith_map_iff.mpr ⟨iJ.reply q r, ?_, List.take_of_length_le hr⟩,
    iJ.decodeReply_reply q r⟩
  simp [ProbOracleComp.query]

/-- A machine whose replies and whose state exceed the size of its state by at most `K` per unit
of request cost answers a caller of budget `B` from a state `s0` with replies of length at most
`size s0 + K * B`: the remaining budget pays for the growth of the state. -/
private theorem repliesFitOn_of_cost (m : Machine I J) (iI : WordInterface I)
    (iJ : WordInterface J) (b K M : ℕ) (size : m.State → ℕ)
    (step : ∀ q s (y : J q × m.State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ size s + K * ((iJ.request q).length + 1) ∧
        size y.2 ≤ size s + K * ((iJ.request q).length + 1))
    {State α : Type} (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp J α) (B : ℕ)
    (hB : OracleComp.IsCostBounded (requestCost iJ) prog B)
    (s0 : m.State) (hs : size s0 + K * B ≤ M) (s : State) :
    RepliesFitOn m iI iJ b M oracle prog s0 s := by
  induction prog generalizing B s0 s with
  | pure a => exact .pure a s0 s
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hB
    cases op with
    | inl k => exact .coin fun a => ih a (B - 0) (hcont a) s0 (by rwa [Nat.sub_zero]) s
    | inr q =>
      have hle' : (iJ.request q).length + 1 ≤ B := hle
      have hsplit : K * ((iJ.request q).length + 1) + K * (B - ((iJ.request q).length + 1)) =
          K * B := by rw [← Nat.mul_add, Nat.add_sub_cancel' hle']
      refine .query (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨⟨reply, nextMachine⟩, nextOracle⟩ := x
        exact (step q s0 _ (ProbOracleComp.mem_support_of_mem oracle hx)).1.trans
          ((Nat.add_le_add_left (Nat.mul_le_mul_left K hle') _).trans hs)
      · obtain ⟨⟨reply, nextMachine⟩, nextOracle⟩ := x
        have h := (step q s0 _ (ProbOracleComp.mem_support_of_mem oracle hx)).2
        exact ih reply (B - ((iJ.request q).length + 1)) (hcont reply) nextMachine
          ((Nat.add_le_add_right h _).trans (by rw [Nat.add_assoc, hsplit]; exact hs)) nextOracle

/-- The cost-budgeted form of the run invariant: the projected result of the caller is supported
at the prefix `M`, and the state of the machine has grown by at most `K * B`. -/
private theorem runFrom_cost_bounds {α : Type} (m : Machine I J) (iI : WordInterface I)
    (iJ : WordInterface J) (b K M : ℕ) (size : m.State → ℕ)
    (step : ∀ q s (y : J q × m.State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ size s + K * ((iJ.request q).length + 1) ∧
        size y.2 ≤ size s + K * ((iJ.request q).length + 1))
    (prog : ProbOracleComp J α) (B : ℕ)
    (hB : OracleComp.IsCostBounded (requestCost iJ) prog B)
    (s : m.State) (hs : size s + K * B ≤ M) (x : α × m.State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ M prog) ∧
      size x.2 ≤ size s + K * B := by
  induction prog generalizing B s x with
  | pure a =>
    change x ∈ OracleComp.support (pure (a, s) : WordOracleComp iI.Channel _) at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], Nat.le_add_right _ _⟩
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hB
    cases op with
    | inl k =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (m.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at hx
      obtain ⟨u, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨hu', bound⟩ := ih u (B - 0) (hcont u) s (by rwa [Nat.sub_zero]) x hu
      refine ⟨?_, by rwa [Nat.sub_zero] at bound⟩
      change x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ M
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample]
      exact OracleComp.mem_supportWith_bind_iff.mpr ⟨u, by simp [PMF.uniformOfFintype_apply], hu'⟩
    | inr q =>
      have hle' : (iJ.request q).length + 1 ≤ B := hle
      have hsplit : K * ((iJ.request q).length + 1) + K * (B - ((iJ.request q).length + 1)) =
          K * B := by rw [← Nat.mul_add, Nat.add_sub_cancel' hle']
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (m.runFrom (ProbOracleComp.query q >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_query] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hx
      obtain ⟨y, hy, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨hq, hsz⟩ := step q s y hy
      have hgrow : size y.2 + K * (B - ((iJ.request q).length + 1)) ≤ size s + K * B :=
        (Nat.add_le_add_right hsz _).trans (le_of_eq (by rw [Nat.add_assoc, hsplit]))
      obtain ⟨hout, hend⟩ := ih y.1 (B - ((iJ.request q).length + 1)) (hcont y.1) y.2
        (hgrow.trans hs) x hx'
      refine ⟨?_, hend.trans hgrow⟩
      change x.1 ∈ OracleComp.support
        (ProbOracleComp.lowerWith iJ M (ProbOracleComp.query q >>= cont))
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨y.1, mem_support_lowerWith_query iJ q y.1 M
          (hq.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left K hle') _).trans hs)), hout⟩

variable {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
  {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}

/-- A strict polynomial-time certificate for a composite whose callee has no bound on its state.
The callee `D`, with certificate `d`, answers a request with a reply that exceeds its encoded
state by at most `K p` per unit of request cost, and lengthens its encoded state by at most as
much. The caller `A`, with certificate `a`, has a growth bound that does not depend on the reply
bound (`steady`), and the cost of its calls in one activation is at most `budget`, a
polynomial-time function of the parameter and the request word (`sends`). The reply cap of the
composite is the length of the callee's state plus `K p * budget`, and the joint state grows by
`2 * a.growth + K p * budget`. -/
private theorem isPPTFamily_comp_of_steady (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ)
    (steady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encPair (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded (requestCost iJ)
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2))
    (K : PPTParam n → ℕ) (hK : ComputableInPolyTime K (encPPTParam n) encUnary)
    (step : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ ((d.codec p.secParam p.corrupted).enc s).length +
          K p * ((iJ.request q).length + 1) ∧
        ((d.codec p.secParam p.corrupted).enc y.2).length ≤
          ((d.codec p.secParam p.corrupted).enc s).length +
            K p * ((iJ.request q).length + 1)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  let W := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have hp : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.1) W (encPPTParam n) := by
    unfold W encHandlerCall; fun_prop
  have hreq : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.2) W encBits := by
    unfold W encHandlerCall; fun_prop
  have hw : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.2) W encBits := by
    unfold W encHandlerCall; fun_prop
  have hsize := (ComputableInPolyTime.length_bits).comp
    (d.normalize.comp (hp.prod (ComputableInPolyTime.dropFrame.comp hw)))
  let cap : PPTParam n × (iE.Channel × List Bool) × List Bool → ℕ := fun x =>
    ((d.codec x.1.secParam x.1.corrupted).enc
      ((d.codec x.1.secParam x.1.corrupted).decode (dropFrame x.2.2))).length +
      K x.1 * budget x.1 x.2.1.2
  have hcap : ComputableInPolyTime cap W encUnary :=
    hsize.unary_add' ((hK.comp hp).unary_mul' (hbudget.comp (hp.prod hreq)))
  have hunary : ∀ k : ℕ, k ≤ (encUnary k).length := fun k => by simp
  have hKpoly : PolyBounded (fun p => (encPPTParam n p).length) K :=
    hK.polyBounded_length.mono fun p => hunary (K p)
  have hbudgetPoly : PolyBounded
      (fun x : PPTParam n × List Bool => (encPair (encPPTParam n) encBits x).length)
      (fun x => budget x.1 x.2) :=
    hbudget.polyBounded_length.mono fun x => hunary _
  let growth : PPTParam n → List Bool → ℕ := fun p w => 2 * a.growth p w + K p * budget p w
  refine ⟨PPTCertificate.compOfReachable a d cap hcap ?_ growth
    (((PolyBounded.const 2).mul a.growth_poly).add
      ((hKpoly.comp (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length).mul
        hbudgetPoly)) ?_⟩
  · rintro ⟨p, ⟨channel, request⟩, stateWord⟩ σ o t
    exact repliesFitOn_of_cost (D p.secParam p.corrupted) iI iJ p.replyBound (K p) _
      (fun s => ((d.codec p.secParam p.corrupted).enc s).length) (step p) o _
      (budget p request) (sends p (channel, request) _) _ le_rfl t
  · intro p req st
    dsimp only
    intro r hr
    let q := iE.decodeQuery req.1 req.2
    simp only [wordHandle, Machine.comp, StateT.run,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hr
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    erw [WordCodec.decode_enc] at hv
    let M := ((d.codec p.secParam p.corrupted).enc st.2).length + K p * budget p req.2
    have leaf := runFrom_cost_bounds (D p.secParam p.corrupted) iI iJ p.replyBound (K p) M
      (fun s => ((d.codec p.secParam p.corrupted).enc s).length) (step p)
      (((A p.secParam p.corrupted).handle q).run st.1) (budget p req.2) (sends p req st.1)
      st.2 le_rfl v hv
    have caller := a.preserve ⟨p.secParam, M, p.corrupted⟩ req st.1
        (iE.reply q v.1.1, (a.codec p.secParam p.corrupted).enc v.1.2) (by
      unfold wordHandle
      rw [WordCodec.decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨v.1, leaf.1, rfl⟩)
    change ((a.codec p.secParam p.corrupted).enc v.1.2).length ≤
      ((a.codec p.secParam p.corrupted).enc st.1).length +
        a.growth ⟨p.secParam, M, p.corrupted⟩ req.2 at caller
    have hsteady := steady p M req.2
    have callee : ((d.codec p.secParam p.corrupted).enc v.2).length ≤
        ((d.codec p.secParam p.corrupted).enc st.2).length + K p * budget p req.2 := leaf.2
    change (encPair (a.codec p.secParam p.corrupted).enc (d.codec p.secParam p.corrupted).enc
      (v.1.2, v.2)).length ≤ (encPair (a.codec p.secParam p.corrupted).enc
      (d.codec p.secParam p.corrupted).enc (st.1, st.2)).length + growth p req.2
    simp only [length_encPair, growth]
    generalize K p * budget p req.2 = kb at callee ⊢
    omega

/-- A certificate of a family with at most one state can be given the growth bound zero, which
does not depend on the reply bound. -/
private theorem exists_steady_of_subsingleton {M : ℕ → Finset (Fin n) → Machine I E}
    (a : PPTCertificate M iI iE) (hM : ∀ κ C, Subsingleton (M κ C).State) :
    ∃ a' : PPTCertificate M iI iE, ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      a'.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a'.growth p w := by
  refine ⟨{ a with
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun p request s result hresult => ?_ }, fun _ _ _ => le_rfl⟩
  obtain ⟨⟨s', hs'⟩, -⟩ := a.preserve_wordHandle p request _ ⟨s, rfl⟩ result hresult
  have := hM p.secParam p.corrupted
  rw [← hs', Subsingleton.elim s' s]
  exact Nat.le_add_right _ _

end Composition

/-! ### Admissible adversaries -/

/-- Library definition (no cited definition): the adversaries against the joint-state signature
protocol for which this module certifies the composed simulator `compSim (jucSigSim m) A`. The
condition speaks about `A` alone. It is needed because `jucSigSim m` stores what `A` sends and
repeats stored words in its replies: an adversary that sends its whole state and stores the reply
doubles the joint state in every activation. -/
structure JucSigAdversaryAdmissible (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R) :
    Prop where
  /-- Some strict polynomial-time certificate of `A` has a growth bound that does not increase
  when the reply bound of the parameter changes: the state of `A` does not grow with the length
  of the replies that it reads. -/
  steady : ∃ a : PPTCertificate A (WordInterface.net (jucRealNetPort m))
      (WordInterface.net control), ∀ (p : PPTParam 2) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w
  /-- In one activation, from every state, the network requests that `A` sends have total length
  (counting one more per request) at most a polynomial of the security parameter and of the
  length of the request that `A` received. -/
  sends : ∃ c k : ℕ, ∀ (κ : ℕ) (C : Finset (Fin 2)) (q : Q) (s : (A κ C).State),
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) fun x => ((jucRealNetPort m).query x).length + 1)
        (((A κ C).handle q).run s) (c * (κ + (control.query q).length + 1) ^ k)

/-- Library infrastructure (no cited result): the dummy adversary is admissible. It keeps no
state, and in an activation it sends exactly the request that it received. -/
theorem jucSigAdversaryAdmissible_dummy (m : ℕ) [NeZero m] :
    JucSigAdversaryAdmissible m (jucRealNetPort m)
      (dummyAdversary 2 (JucRoutedQ m) JucRoutedR) where
  steady := by
    obtain ⟨a⟩ := Adversary.isPPT_dummyAdversary 2 (jucRealNetPort m)
    exact exists_steady_of_subsingleton a fun _ _ => (inferInstance : Subsingleton PUnit)
  sends := ⟨1, 1, fun κ C q s => by
    have h : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) fun x => ((jucRealNetPort m).query x).length + 1)
        (((dummyAdversary 2 (JucRoutedQ m) JucRoutedR κ C).handle q).run s)
        (((jucRealNetPort m).query q).length + 1 + 0) :=
      OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr q))
        fun a => OracleComp.IsCostBounded.pure (a, s) 0
    refine h.mono ?_
    rw [Nat.pow_one]
    omega⟩

/-- Library infrastructure (no cited result): for an admissible adversary `A`, the composed
simulator `compSim (jucSigSim m) A` is strict polynomial time in the word model of this library.
The proof combines the certificate of `A` whose growth bound ignores the reply bound, the bound
on what `A` sends, and `jucSigSim_activation_le`: the joint state then grows by a polynomial of
the parameter and of the request in every activation. -/
theorem isPPT_compSim_jucSigSim (m : ℕ) [NeZero m] {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : JucSigAdversaryAdmissible m control A) :
    (compSim (jucSigSim m) A).IsPPT (jucIdealNetPort m) control := by
  obtain ⟨⟨a, hsteady⟩, c, k, hsends⟩ := hA
  obtain ⟨K, hK, hstep⟩ := jucSigSim_activation_le m
  have hsec : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam)
      (encPair (encPPTParam 2) encBits) encUnary := by
    fun_prop
  have hlen : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        (control.query (control.queryDecoder.decode x.2)).length)
      (encPair (encPPTParam 2) encBits) encUnary :=
    (ComputableInPolyTime.length_bits).comp
      (control.queryDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits))
  have clock : ComputableInPolyTime (fun l : ℕ => c * (l + 1) ^ k) encUnary encUnary := by
    fun_prop
  exact isPPTFamily_comp_of_steady a (jucSigSimCertificate m) hsteady
    (fun p w => c * (p.secParam + (control.query (control.queryDecoder.decode w)).length + 1) ^ k)
    (clock.comp (hsec.unary_add' hlen))
    (fun p req s => hsends p.secParam p.corrupted (control.queryDecoder.decode req.2) s)
    K hK hstep

/-! ### The emulation statements -/

/-- Library definition (no cited definition): the class of adversaries on the side of the
joint-state signature protocol. An adversary is strict polynomial time over the network port
`jucRealNetPort m` and admissible (`JucSigAdversaryAdmissible`); an environment is any strict
polynomial-time environment. -/
@[expose] def jucSigSource (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Q R where
  network := jucRealNetPort m
  adversary A := JucSigAdversaryAdmissible m control A
  tester _ _ _ := True

/-- Library definition (no cited definition): the class of simulators on the side of the
multi-session signature functionality. A simulator is strict polynomial time over the network
port `jucIdealNetPort m`; nothing else is asked of it or of the environment. -/
@[expose] def jucSigTarget (m : ℕ) [NeZero m] (Q R : Type) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R where
  network := jucIdealNetPort m
  adversary _ := True
  tester _ _ _ := True

/-- Library construction (not the cited theorem, which is stated in another model): the simulator
`jucSigSim m` itself is a witness that the joint-state signature protocol `jucSigProtocol m`
emulates the multi-session signature functionality against the dummy adversary, at the control
port `jucRealNetPort m`, for every strict polynomial-time environment. There is no assumption:
the simulator is strict polynomial time (`isPPT_jucSigSim`) and the two executions have the same
output law (`eval_exec_jucSig_eq`). After the joint-state theorem for signatures of
[CanettiRabin2003], in the model of this library (#8377, #5293). -/
theorem jucSig_dummy_witness (m : ℕ) [NeZero m] :
    Computational.Witness (jucPartyPort m) (jucRealNetPort m)
      (jucSigSource m (jucRealNetPort m)) (jucSigTarget m _ _)
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 _ _) (jucSigSim m) where
  eligible := ⟨isPPT_jucSigSim m, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ := Computational.Close.of_eval_eq fun κ z => eval_exec_jucSig_eq m C Z κ z

/-- Library construction (not the cited theorem, which is stated in another model): for an
adversary `A` that is strict polynomial time and admissible, the composed simulator
`compSim (jucSigSim m) A` is a witness that `jucSigProtocol m` emulates the multi-session
signature functionality against `A`, for every strict polynomial-time environment. There is no
hardness assumption: the composed simulator is strict polynomial time
(`isPPT_compSim_jucSigSim`) and the two executions have the same output law (`jucSig_close`). -/
theorem jucSig_witness (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (hA : (jucSigSource m control).Eligible control A) :
    Computational.Witness (jucPartyPort m) control (jucSigSource m control) (jucSigTarget m Q R)
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol A
      (compSim (jucSigSim m) A) where
  eligible := ⟨isPPT_compSim_jucSigSim m hA.2, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ := jucSig_close m A C Z

/-- Library construction (not the cited theorem, which is stated in another model): the
joint-state signature protocol `jucSigProtocol m` emulates the multi-session signature
functionality `fsig.multiSession (Fin m)` computationally, from the class `jucSigSource m control`
of strict polynomial-time admissible adversaries to the class `jucSigTarget m Q R` of strict
polynomial-time simulators, for every number `m ≥ 1` of sessions and every control port. No
hardness assumption is used. This is the joint-state theorem for signatures of [CanettiRabin2003]
in the model of this library: a fixed number of sessions, static corruption, pulled messages and
polynomial time on word interfaces (#8377, #5293). The restriction to admissible adversaries is
a limitation of this statement, not of the cited theorem. Removing it is tracked in #5293: the
growth bound of a certificate is additive per activation, and the module docstring describes,
informally, an adversary whose composed simulator does not keep such a bound. -/
theorem jucSig_emulatesOn (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control (jucSigSource m control)
      (jucSigTarget m Q R) (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol :=
  fun A hA => ⟨_, jucSig_witness m control A hA⟩

end Cslib.Crypto.Protocols.UC
