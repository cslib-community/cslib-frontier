/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.RealizePPT

/-!
# Construction and Composition of Steady Adversaries

`SteadyAdversaryAdmissible` adversaries are the callers that compose with every strict-PPT callee
(`SteadyAdversaryAdmissible.isPPT_compSim`). `SteadyAdversaryAdmissible.of_decoder` builds one from
a typed handler with a polynomial bound on its state growth and request cost. The class is
closed under black-box simulator composition: if `S` and `A` are both steady and the replies of `S`
are linear in the request, then `compSim S A` is steady. A simulator built by layering a relay on
top of another simulator can therefore be placed beneath a further simulator, for example through
`SteadyAdversaryAdmissible.singleSlotSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.of_decoder`: steady adversaries from typed
  handlers.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.compSim`: closure under `UC.compSim`.
* `Cslib.Crypto.Protocols.UC.Machine.isCostBounded_runFrom`: request cost of a run, from the request
  cost of the caller and of each activation it triggers.

These are library constructions for strict PPT in this library's word-port UC model, not statements
about interactive Turing machine UC (#5293).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Runs of cost-bounded programs -/

/-- If a caller spends at most `B` on requests to `m`, and `m` spends at most `H` on each activation
by a request of cost at most `B₀ ≥ B`, then the run spends at most `B * H`. -/
theorem Machine.isCostBounded_runFrom {ιI ιJ α : Type} {I : ιI → Type} {J : ιJ → Type}
    (m : Machine I J) (iJ : WordInterface J) {cost : ℕ ⊕ ιI → ℕ} (hcoin : ∀ k, cost (.inl k) = 0)
    {B₀ H : ℕ} (step : ∀ q s, (iJ.request q).length + 1 ≤ B₀ →
      OracleComp.IsCostBounded cost ((m.handle q).run s) H)
    {prog : ProbOracleComp J α} {B : ℕ} (hB₀ : B ≤ B₀)
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B) (s : m.State) :
    OracleComp.IsCostBounded cost (m.runFrom prog s) (B * H) := by
  induction hB generalizing s with
  | pure a k => exact .pure _ _
  | liftBind q cont k _ ih =>
    rw [Machine.runFrom_bind]
    rcases q with u | q
    · have hc : OracleComp.IsCostBounded cost
          (m.runFrom (OracleComp.query (spec := probOracleSpec J) (.inl u)) s) 0 := by
        rw [Machine.runFrom_query_inl]
        refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        rw [ProbOracleComp.sample_unifFin]
        simpa only [hcoin] using OracleComp.IsCostBounded.query (cost := cost) (Sum.inl u)
      exact (hc.bind fun x => ih x.1 (by simpa using hB₀) x.2).mono (by simp)
    · simp only [Sum.elim_inr] at hB₀ ⊢
      have hq : OracleComp.IsCostBounded cost (m.runFrom (OracleComp.query (.inr q)) s) H := by
        rw [show m.runFrom (OracleComp.query (.inr q)) s = (m.handle q).run s from
          Machine.runFrom_query m q s]
        exact step q s (by omega)
      refine (hq.bind fun x => ih x.1 (by omega) x.2).mono ?_
      nlinarith

/-- A lowered run of a program of request cost at most `B` against a machine whose replies have
length at most `L` and whose state grows by at most `K` per unit of request cost: the caller's
result is supported at reply bound `L`, and the state grows by at most `K * B`. -/
private theorem runFrom_growth {ιI ιJ α : Type} {I : ιI → Type} {J : ιJ → Type} (m : Machine I J)
    (iI : WordInterface I) (iJ : WordInterface J) (b K L B₀ : ℕ) (size : m.State → ℕ)
    (step : ∀ q s (y : J q × m.State), (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ L ∧ size y.2 ≤ size s + K * ((iJ.request q).length + 1))
    {prog : ProbOracleComp J α} {B : ℕ} (hB₀ : B ≤ B₀)
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B) (s : m.State) (x : α × m.State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L prog) ∧
      size x.2 ≤ size s + K * B := by
  induction hB generalizing s x with
  | pure a k =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (by exact hx)
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], Nat.le_add_right _ _⟩
  | liftBind q cont k _ ih =>
    rw [Machine.runFrom_bind] at hx
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hx ⊢
    obtain ⟨y, hy, hx⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    rcases q with u | q
    · simp only [Sum.elim_inl, Nat.add_zero] at hB₀ ⊢
      rw [Machine.runFrom_query_inl] at hy
      simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample] at hy
      obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      obtain ⟨h1, h2⟩ := ih a hB₀ s x hx
      refine ⟨OracleComp.mem_supportWith_bind_iff.mpr ⟨a, ?_, h1⟩, h2⟩
      rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.simulate_sample]
      exact ha
    · simp only [Sum.elim_inr] at hB₀ ⊢
      rw [show m.runFrom (OracleComp.query (.inr q)) s = (m.handle q).run s from
        Machine.runFrom_query m q s] at hy
      obtain ⟨hr, hs⟩ := step q s y (by omega) hy
      obtain ⟨h1, h2⟩ := ih y.1 (by omega) y.2 x hx
      refine ⟨OracleComp.mem_supportWith_bind_iff.mpr
        ⟨y.1, WordInterface.mem_support_lowerWith_query iJ q y.1 L hr, h1⟩, ?_⟩
      nlinarith

/-! ### Closure of `SteadyAdversaryAdmissible` -/

/-- The activation parameter with its reply bound erased. -/
private abbrev baseParam {n : ℕ} (p : PPTParam n) : PPTParam n := ⟨p.secParam, 0, p.corrupted⟩

/-- One activation of a composed adversary grows its paired state by the outer growth and by an
amount linear in the total length of the inner requests. -/
private theorem compSim_growth {n : ℕ} {NetQ NetR BackQ BackR AdvQ AdvR : Type}
    {net : WordPort NetQ NetR} {back : WordPort BackQ BackR} {control : WordPort AdvQ AdvR}
    {A : Adversary n AdvQ AdvR NetQ NetR} {S : Adversary n NetQ NetR BackQ BackR}
    (a : PPTCertificate A (WordInterface.net net) (WordInterface.net control))
    (ha : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w)
    {p : PPTParam n} (codec : WordCodec (S p.secParam p.corrupted).State)
    {req : (WordInterface.net control).Channel × List Bool} {G L B : ℕ}
    {st : (A p.secParam p.corrupted).State × (S p.secParam p.corrupted).State}
    (hA : OracleComp.IsCostBounded (WordInterface.net net).requestCost
      (((A p.secParam p.corrupted).handle (control.queryDecoder.decode req.2)).run st.1) B)
    (hS : ∀ q s y, (net.query q).length + 1 ≤ B →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net back) p.replyBound
        (((S p.secParam p.corrupted).handle q).run s)) →
      (net.reply y.1).length ≤ L ∧
        (codec.enc y.2).length ≤ (codec.enc s).length + G * ((net.query q).length + 1))
    {z : AdvR × ((A p.secParam p.corrupted).State × (S p.secParam p.corrupted).State)}
    (hz : z ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net back) p.replyBound
      (Equiv.prodAssoc _ _ _ <$> (S p.secParam p.corrupted).runFrom
        (((A p.secParam p.corrupted).handle (control.queryDecoder.decode req.2)).run st.1) st.2))) :
    (encProd (a.codec p.secParam p.corrupted).enc codec.enc z.2).length ≤
      (encProd (a.codec p.secParam p.corrupted).enc codec.enc st).length +
        (2 * a.growth ⟨p.secParam, 0, p.corrupted⟩ req.2 + G * B) := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hz
  obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
  obtain ⟨h1, h2⟩ := runFrom_growth (S p.secParam p.corrupted) (WordInterface.net back)
    (WordInterface.net net) p.replyBound G L B (fun s => (codec.enc s).length) hS le_rfl hA st.2
    v hv
  have h3 := (a.preserve ⟨p.secParam, L, p.corrupted⟩ req st.1
    (control.reply v.1.1, (a.codec p.secParam p.corrupted).enc v.1.2) (by
      unfold wordHandle
      rw [WordCodec.decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨v.1, h1, rfl⟩)).trans
        (Nat.add_le_add_left (ha (baseParam p) _ req.2) _)
  change ((a.codec p.secParam p.corrupted).enc v.1.2).length ≤
    ((a.codec p.secParam p.corrupted).enc st.1).length + a.growth (baseParam p) req.2 at h3
  change (encProd (a.codec p.secParam p.corrupted).enc codec.enc (v.1.2, v.2)).length ≤
    (encProd (a.codec p.secParam p.corrupted).enc codec.enc (st.1, st.2)).length +
      (2 * a.growth (baseParam p) req.2 + _)
  generalize G * B = gb at h2 ⊢
  rw [length_encProd, length_encProd]
  dsimp only
  omega

namespace SteadyAdversaryAdmissible

/-- A steady adversary from a typed handler over a decoder-backed state: for every state, both the
state growth and the request cost of an activation by `q` must be bounded by one polynomial in the
security parameter and the length of `q`. -/
theorem of_decoder {n : ℕ} {S NetQ NetR AdvQ AdvR : Type} {encS : S ↪ List Bool}
    (dS : Decoder encS) {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {s₀ : ℕ → Finset (Fin n) → S}
    {handle : ℕ → Finset (Fin n) → (q : AdvQ) →
      StateT S (ProbOracleComp (netSpec NetQ NetR)) (netSpec AdvQ AdvR q)}
    (hinit : ComputableInPolyTime (fun p : PPTParam n => s₀ p.secParam p.corrupted)
      (encPPTParam n) encS)
    (hhandle : IsOraclePPTOn (encProd (encProd (encPPTParam n) encS) control.query)
      (encProd control.reply encS) fun x : (PPTParam n × S) × AdvQ =>
        ProbOracleComp.lowerWith (WordInterface.net net) x.1.1.replyBound
          ((handle x.1.1.secParam x.1.1.corrupted x.2).run x.1.2))
    (c e : ℕ)
    (hgrowth : ∀ κ C q s, ∀ y ∈ OracleComp.support ((handle κ C q).run s),
      (encS y.2).length ≤ (encS s).length + c * (κ + (control.query q).length + 1) ^ e)
    (hcost : ∀ κ C q s, OracleComp.IsCostBounded (WordInterface.net net).requestCost
      ((handle κ C q).run s) (c * (κ + (control.query q).length + 1) ^ e)) :
    SteadyAdversaryAdmissible net control
      (fun κ C => ⟨S, pure (s₀ κ C), handle κ C⟩ : Adversary n AdvQ AdvR NetQ NetR) := by
  have hb : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      c * (x.1.secParam + (control.query (control.queryDecoder.decode x.2)).length + 1) ^ e)
      (encProd (encPPTParam n) encBits) encUnary := by
    have hl := ComputableInPolyTime.length_bits.comp
      (control.queryDecoder.computableInPolyTime.encoding_comp.comp
        (.snd (encPPTParam n) encBits))
    have hp := (ComputableInPolyTime.unary_pow e).comp (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        x.1.secParam + (control.query (control.queryDecoder.decode x.2)).length + 1)
      (encProd (encPPTParam n) encBits) encUnary)
    realize_ppt
  have hpoly := hb.polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hpoly
  exact ⟨⟨{
      codec := fun _ _ => WordCodec.ofDecoder dS
      init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => rfl
      handle := (PPTCertificate.ofDecoder_branch dS control hhandle).congr fun _ _ _ _ => rfl
      normalize := WordCodec.computable_normalize_ofDecoder dS
      growth := fun p w =>
        c * (p.secParam + (control.query (control.queryDecoder.decode w)).length + 1) ^ e
      growth_poly := hpoly
      preserve := fun p req s res hres => by
        dsimp only [wordHandle] at hres
        rw [dS.decode_enc] at hres
        obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
        exact hgrowth _ _ _ _ y (ProbOracleComp.support_lowerWith_subset _ _ _ hy) },
    fun _ _ _ => le_rfl⟩, _, hb, fun p w s => hcost p.secParam p.corrupted _ s⟩

/-- Uniform budgets for a steady adversary: over all requests of length below a polynomial-time
budget `B`, its state growth, for every reply bound `L`, and its backdoor request cost are bounded
by polynomial-time budgets in the same variables. -/
theorem exists_uniform_budget {n : ℕ} {NetQ NetR BackQ BackR : Type} {net : WordPort NetQ NetR}
    {back : WordPort BackQ BackR} {S : Adversary n NetQ NetR BackQ BackR}
    (hS : SteadyAdversaryAdmissible back net S) (B : PPTParam n → List Bool → ℕ)
    (hB : ComputableInPolyTime (fun x : PPTParam n × List Bool => B x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary) :
    ∃ (d : PPTCertificate S (WordInterface.net back) (WordInterface.net net))
      (G H : PPTParam n → List Bool → ℕ),
      ComputableInPolyTime (fun x : PPTParam n × List Bool => G x.1 x.2)
        (encProd (encPPTParam n) encBits) encUnary ∧
      ComputableInPolyTime (fun x : PPTParam n × List Bool => H x.1 x.2)
        (encProd (encPPTParam n) encBits) encUnary ∧
      ∀ (p : PPTParam n) (L : ℕ) (w : List Bool) (q : NetQ)
        (s : (S p.secParam p.corrupted).State),
        (net.query q).length + 1 ≤ B p w →
        (∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net back) L
            (((S p.secParam p.corrupted).handle q).run s)),
          ((d.codec p.secParam p.corrupted).enc y.2).length ≤
            ((d.codec p.secParam p.corrupted).enc s).length +
              G p w * ((net.query q).length + 1)) ∧
        OracleComp.IsCostBounded (WordInterface.net back).requestCost
          (((S p.secParam p.corrupted).handle q).run s) (H p w) := by
  obtain ⟨⟨d, hd⟩, bS, hbS, hsS⟩ := hS
  obtain ⟨cG, eG, hG⟩ := d.growth_poly.exists_le
  obtain ⟨cS, eS, hcS⟩ := hbS.polyBounded_length.exists_le
  let N (p : PPTParam n) (w : List Bool) : ℕ := 2 * (encPPTParam n (baseParam p)).length + B p w + 1
  have hbase : ComputableInPolyTime (fun p : PPTParam n => baseParam p) (encPPTParam n)
      (encPPTParam n) := by realize_ppt
  have hN : ComputableInPolyTime (fun x : PPTParam n × List Bool => N x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
    have hl := ComputableInPolyTime.length_bits.comp
      (hbase.encoding_comp.comp (ComputableInPolyTime.fst (encPPTParam n) encBits))
    realize_ppt [N]
  have hsize (p : PPTParam n) (w : List Bool) {q : NetQ} (hq : (net.query q).length + 1 ≤ B p w) :
      (encProd (encPPTParam n) encBits (baseParam p, net.query q)).length + 1 ≤ N p w := by
    rw [length_encProd]
    change 2 * _ + 1 + (net.query q).length + 1 ≤ _
    dsimp only [N]
    omega
  refine ⟨d, fun p w => cG * N p w ^ eG, fun p w => cS * N p w ^ eS, ?_, ?_,
    fun p L w q s hq => ⟨fun y hy => ?_, ?_⟩⟩
  · have hp := (ComputableInPolyTime.unary_pow eG).comp hN
    realize_ppt
  · have hp := (ComputableInPolyTime.unary_pow eS).comp hN
    realize_ppt
  · have hst := d.preserve ⟨p.secParam, L, p.corrupted⟩ ((), net.query q) s
      (net.reply y.1, (d.codec p.secParam p.corrupted).enc y.2) (by
        unfold wordHandle
        rw [WordCodec.decode_enc, show (WordInterface.net net).decodeQuery () (net.query q) = q from
          net.queryDecoder.decode_enc q]
        exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩)
    refine hst.trans (Nat.add_le_add_left ((hd (baseParam p) L _).trans
      ((hG (baseParam p, net.query q)).trans ?_)) _)
    exact (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (hsize p w hq) eG)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have hs := hsS (baseParam p) (net.query q) s
    rw [net.queryDecoder.decode_enc] at hs
    refine hs.mono ?_
    have hle := hcS (baseParam p, net.query q)
    rw [encUnary_apply, List.length_replicate] at hle
    exact hle.trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (hsize p w hq) eS))

/-- Composing two steady adversaries gives a steady adversary, provided every reply of the inner one
is at most `K` times longer than its request. -/
theorem compSim {n : ℕ} {NetQ NetR BackQ BackR AdvQ AdvR : Type} {net : WordPort NetQ NetR}
    {back : WordPort BackQ BackR} {control : WordPort AdvQ AdvR}
    {A : Adversary n AdvQ AdvR NetQ NetR} {S : Adversary n NetQ NetR BackQ BackR}
    (hA : SteadyAdversaryAdmissible net control A) (hS : SteadyAdversaryAdmissible back net S)
    (K : ℕ) (hreply : ∀ κ C q s, ∀ y ∈ OracleComp.support (((S κ C).handle q).run s),
      (net.reply y.1).length ≤ K * ((net.query q).length + 1)) :
    SteadyAdversaryAdmissible back control (UC.compSim S A) := by
  obtain ⟨⟨a, ha⟩, bA, hbA, hsA⟩ := hA
  let B (p : PPTParam n) (w : List Bool) : ℕ := bA (baseParam p) w
  have hB : ComputableInPolyTime (fun x : PPTParam n × List Bool => B x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary :=
    hbA.comp (g := fun x : PPTParam n × List Bool => (baseParam x.1, x.2)) (by realize_ppt)
  obtain ⟨d, G, H, hG, hH, hS⟩ := hS.exists_uniform_budget B hB
  have hrep (p : PPTParam n) (q : NetQ) (s : (S p.secParam p.corrupted).State) {y} (hy : y ∈
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net back) p.replyBound
        (((S p.secParam p.corrupted).handle q).run s))) :
      (net.reply y.1).length ≤ K * ((net.query q).length + 1) :=
    hreply _ _ q s y (ProbOracleComp.support_lowerWith_subset _ _ _ hy)
  obtain ⟨c, hc⟩ := a.exists_comp_of_steady_budget d ha B (fun p w => K + G p w) hB
    (by realize_ppt) (fun p req s => hsA (baseParam p) req.2 s) fun p w q s y hq hy =>
      ⟨(hrep p q s hy).trans ((Nat.mul_le_mul_right _ (Nat.le_add_right K _)).trans
        (Nat.le_add_left _ _)), ((hS p p.replyBound w q s hq).1 y hy).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left _ K)) _)⟩
  obtain ⟨codec, cinit, chandle, cnorm, _, _, _⟩ := c
  dsimp only at hc
  subst hc
  refine ⟨⟨⟨_, cinit, chandle, cnorm, fun p w => 2 * a.growth (baseParam p) w +
      G (baseParam p) w * B p w, ?_, fun p req st r hr => ?_⟩, fun _ _ _ => le_rfl⟩,
    fun p w => B p w * H p w, by realize_ppt,
    fun p w st => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (Machine.isCostBounded_runFrom (S p.secParam p.corrupted) (WordInterface.net net)
        (fun _ => rfl) (B₀ := B p w) (fun q s hq => (hS p 0 w q s hq).2) le_rfl
        (hsA (baseParam p) w st.1) st.2)⟩
  · have hbase : ComputableInPolyTime (fun x : PPTParam n × List Bool => (baseParam x.1, x.2))
        (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
    have hGB := (hG.polyBounded_length.mul hbA.polyBounded_length)
    simp only [encUnary_apply, List.length_replicate] at hGB
    exact (((PolyBounded.const 2).mul a.growth_poly).add hGB).comp hbase.polyBounded_length
  · obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
      ((congrArg (fun s => r ∈ OracleComp.support
        ((fun z : AdvR × ((A p.secParam p.corrupted).State × (S p.secParam p.corrupted).State) =>
          (control.reply z.1, (a.codec.comp d.codec p.secParam p.corrupted).enc z.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net back) p.replyBound
            (((UC.compSim S A p.secParam p.corrupted).handle
              (control.queryDecoder.decode req.2)).run s)))
        ((a.codec.comp d.codec p.secParam p.corrupted).decode_enc st)).mp hr)
    exact compSim_growth a ha (d.codec p.secParam p.corrupted) (hsA (baseParam p) req.2 st.1)
      (fun q s y hq hy => ⟨(hrep p q s hy).trans (Nat.mul_le_mul_left K hq),
        (hS (baseParam p) p.replyBound req.2 q s hq).1 y hy⟩) hz

end SteadyAdversaryAdmissible

end Cslib.Crypto.Protocols.UC
