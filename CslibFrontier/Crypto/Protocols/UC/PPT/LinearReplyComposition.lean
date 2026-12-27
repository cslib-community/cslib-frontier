/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT composition with linear-reply callees and request-cost closure

When a strict-PPT callee's encoded replies are bounded linearly in the encoded request length
(independently of the callee's stored state), any strict-PPT caller with a polynomially bounded
per-activation `WordInterface.requestCost` budget composes with it into a strict-PPT family, without
requiring the caller's additive state growth to ignore `PPTParam.replyBound`. A computable unary
polynomial majorizing the caller's request-cost budget caps every internal request length and
therefore yields a state-independent internal reply cap for `PPTCertificate.compOfReachable`.

This generalizes `Machine.IsPPTFamily.comp_of_replyBounded_cost` from parameter-only reply bounds
to request-linear reply bounds (such as stateful word-state simulators whose replies echo
query-derived payloads). It also records closure of `AdversaryRequestCostBounded` under `compSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.comp_of_linearReply_cost`: composes a strict-PPT
  caller carrying a `PolyBounded` per-activation request-cost budget with a strict-PPT callee whose
  replies have length at most `cR * |q| + dR`.
* `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded.isPPT_compSim_of_linearReply`: adversary
  specialization yielding `(compSim S A).IsPPT` without a steadiness assumption on `A`.
* `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded.compSim`: closure of
  `AdversaryRequestCostBounded` under `compSim`.

These are original library constructions for strict PPT in this library's pull-based word-port UC
model, not statements about interactive Turing machine UC. Removing the remaining request-cost
restriction on general adversaries is tracked in #5293.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

variable {n : ℕ}

section LinearReply

variable {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}

/-- Every reachable reply along a `requestCost`-bounded program fits `L` when every query of cost at
most `B₀` receives a reply of length at most `L`. -/
private theorem repliesFitOn_of_cost {α σ : Type} {m : Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {b L B₀ : ℕ}
    (hrep : ∀ q s (y : J q × m.State), (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ L)
    (o : iI.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : ProbOracleComp J α) {B : ℕ} (hB₀ : B ≤ B₀)
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B) (s : m.State) (t : σ) :
    RepliesFitOn m iI iJ b L o prog s t := by
  induction prog generalizing B s t with
  | pure a => exact .pure a s t
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hB
    cases op with
    | inl _ => exact .coin fun u => ih u hB₀ (hcont u) s t
    | inr q =>
      exact .query
        (fun x hx => hrep q s x.1 (hle.trans hB₀) (ProbOracleComp.mem_support_of_mem o hx))
        (fun x _ => ih x.1.1 ((Nat.sub_le _ _).trans hB₀) (hcont x.1.1) x.1.2 x.2)

/-- Running a `requestCost`-bounded caller program against a callee whose steps on queries of cost
at most `B₀` reply within `L` bits and grow `size` by at most `G` projects into the caller's
`L`-lowered support and grows `size` by at most `G * B`. -/
private theorem runFrom_cost_bounds {α : Type} {m : Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {b L B₀ G : ℕ} (size : m.State → ℕ)
    (hstep : ∀ q s (y : J q × m.State), (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ L ∧ size y.2 ≤ size s + G)
    (prog : ProbOracleComp J α) {B : ℕ} (hB₀ : B ≤ B₀)
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B) (s : m.State) (x : α × m.State)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L prog) ∧
      size x.2 ≤ size s + G * B := by
  induction prog generalizing B s x with
  | pure _ =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure (by exact hx)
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
      supp_cases hx with ⟨u, _, hu⟩
      obtain ⟨hout, hsz⟩ := ih u hB₀ (hcont u) s x hu
      refine ⟨?_, hsz⟩
      change x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨u, by simp [PMF.uniformOfFintype_apply], hout⟩
    | inr q =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (m.runFrom (ProbOracleComp.query q >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_query] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hx
      supp_cases hx with ⟨y, hy, hx'⟩
      obtain ⟨hr, hsy⟩ := hstep q s y (hle.trans hB₀) hy
      obtain ⟨hout, hsz⟩ := ih y.1 ((Nat.sub_le _ _).trans hB₀) (hcont y.1) y.2 x hx'
      refine ⟨?_, ?_⟩
      · change x.1 ∈ OracleComp.support
          (ProbOracleComp.lowerWith iJ L (ProbOracleComp.query q >>= cont))
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
        exact OracleComp.mem_supportWith_bind_iff.mpr
          ⟨y.1, WordInterface.mem_support_lowerWith_query iJ q y.1 L hr, hout⟩
      · change (iJ.request q).length + 1 ≤ B at hle
        have hmul : G * (1 + (B - ((iJ.request q).length + 1))) ≤ G * B :=
          Nat.mul_le_mul_left G (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        change size x.2 ≤ size y.2 + G * (B - ((iJ.request q).length + 1)) at hsz
        omega

/-- Single-activation paired-state growth bound for `comp_of_linearReply_cost`. -/
private theorem comp_linearReply_preserve
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    (a : PPTCertificate A iJ iE) (d : PPTCertificate D iI iJ)
    {cG dG cR dR B₀ : ℕ}
    (hG : ∀ x : PPTParam n × List Bool,
      d.growth x.1 x.2 ≤ cG * ((encProd (encPPTParam n) encBits x).length + 1) ^ dG)
    (hreply : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ cR * (iJ.request q).length + dR)
    (p : PPTParam n) (req : iE.Channel × List Bool)
    (st : (A p.secParam p.corrupted).State × (D p.secParam p.corrupted).State)
    (hsends : OracleComp.IsCostBounded iJ.requestCost
      (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run st.1) B₀)
    (r : List Bool × List Bool)
    (hr : r ∈ OracleComp.support
      (wordHandle (fun κ C => (A κ C).comp (D κ C)) iI iE (a.codec.comp d.codec) p req
        ((a.codec.comp d.codec p.secParam p.corrupted).enc st))) :
    let L := cR * B₀ + dR
    let G := cG * (2 * (encPPTParam n p).length + B₀ + 2) ^ dG
    r.2.length ≤ ((a.codec.comp d.codec p.secParam p.corrupted).enc st).length +
      (2 * a.growth ⟨p.secParam, L, p.corrupted⟩ req.2 + G * B₀) := by
  intro L G
  have hde : (a.codec.comp d.codec p.secParam p.corrupted).decode
      ((a.codec.comp d.codec p.secParam p.corrupted).enc st) = st :=
    (a.codec.comp d.codec p.secParam p.corrupted).decode_enc st
  dsimp only [wordHandle] at hr
  supp_cases hr with ⟨y, hy, rfl⟩
  rw [hde] at hy
  dsimp only [Machine.comp, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_map] at hy
  supp_cases hy with ⟨⟨⟨rv, sa'⟩, sd'⟩, hv, rfl⟩
  obtain ⟨hout, hcallee⟩ := runFrom_cost_bounds (L := L) (B₀ := B₀) (G := G)
    (fun s => ((d.codec p.secParam p.corrupted).enc s).length)
    (fun j s z hj hz => by
      refine ⟨(hreply p j s z hz).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left cR (by omega)) dR), ?_⟩
      have hst := d.preserve p (iJ.channel j, iJ.request j) s
        (iJ.reply j z.1, (d.codec p.secParam p.corrupted).enc z.2) (by
          dsimp only [wordHandle]
          rw [WordCodec.decode_enc, WordInterface.decodeQuery_request]
          exact OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)
      refine hst.trans (Nat.add_le_add_left ((hG (p, iJ.request j)).trans
        (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left ?_ dG))) _)
      enc_len)
    _ le_rfl hsends st.2 ((rv, sa'), sd') hv
  have hcaller : ((a.codec p.secParam p.corrupted).enc sa').length ≤
      ((a.codec p.secParam p.corrupted).enc st.1).length +
        a.growth ⟨p.secParam, L, p.corrupted⟩ req.2 :=
    a.preserve ⟨p.secParam, L, p.corrupted⟩ req st.1
      (iE.reply (iE.decodeQuery req.1 req.2) rv, (a.codec p.secParam p.corrupted).enc sa') (by
        dsimp only [wordHandle]
        rw [WordCodec.decode_enc]
        exact OracleComp.mem_supportWith_map_iff.mpr ⟨(rv, sa'), hout, rfl⟩)
  change (encProd (a.codec p.secParam p.corrupted).enc (d.codec p.secParam p.corrupted).enc
    (sa', sd')).length ≤ (encProd (a.codec p.secParam p.corrupted).enc
    (d.codec p.secParam p.corrupted).enc (st.1, st.2)).length +
    (2 * a.growth ⟨p.secParam, L, p.corrupted⟩ req.2 + G * B₀)
  dsimp only at hcallee
  generalize G * B₀ = gb at hcallee ⊢
  enc_len

/-- Unary polynomial-time computability of `x ↦ c * ((enc x).length + 1) ^ k`. -/
private theorem computable_unary_poly_len {α : Type} (enc : α ↪ List Bool) (c k : ℕ) :
    ComputableInPolyTime (fun x : α => c * ((enc x).length + 1) ^ k) enc encUnary := by
  polytime

/-- Affine unary-output closure `x ↦ c * f x + d`. -/
private theorem computable_unary_affine {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (c d : ℕ) :
    ComputableInPolyTime (fun x : α => c * f x + d) enc encUnary := by
  realize_ppt

/-- Polynomial-time computability of updating `PPTParam.replyBound` with `L`. -/
private theorem computable_inner_pair {L : PPTParam n × List Bool → ℕ}
    (hL : ComputableInPolyTime L (encProd (encPPTParam n) encBits) encUnary) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        ((⟨x.1.secParam, L x, x.1.corrupted⟩ : PPTParam n), x.2))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
  realize_ppt

/-- Polynomial bound on the paired-state additive growth of `comp_of_linearReply_cost`. -/
private theorem polyBounded_linear_growth {gA B L : PPTParam n → List Bool → ℕ}
    (hgA : PolyBounded (fun x : PPTParam n × List Bool =>
      (encProd (encPPTParam n) encBits x).length) (fun x => gA x.1 x.2))
    (hB : PolyBounded (fun x : PPTParam n × List Bool =>
      (encProd (encPPTParam n) encBits x).length) (fun x => B x.1 x.2))
    (hL : ComputableInPolyTime (fun x : PPTParam n × List Bool => L x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (cG dG : ℕ) :
    PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => 2 * gA ⟨x.1.secParam, L x.1 x.2, x.1.corrupted⟩ x.2 +
        cG * (2 * (encPPTParam n x.1).length + B x.1 x.2 + 2) ^ dG * B x.1 x.2) := by
  have haG := hgA.comp (computable_inner_pair hL).polyBounded_length
  have hpL := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  growth_poly [haG, hpL, hB]

/-- Compose a strict-PPT caller `A` with a strict-PPT callee `D` whose encoded replies are bounded
by `cR * |q| + dR` independently of `D`'s state, given a polynomially bounded per-activation
`WordInterface.requestCost` budget on `A`. Unlike `PPTCertificate.isPPT_comp_of_steady_cost`, `A`'s
additive state growth may depend on `PPTParam.replyBound`. -/
theorem Machine.IsPPTFamily.comp_of_linearReply_cost
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    (hA : Machine.IsPPTFamily A iJ iE) (hD : Machine.IsPPTFamily D iI iJ)
    (cR dR : ℕ)
    (hreply : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ cR * (iJ.request q).length + dR)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : PolyBounded (fun x : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits x).length)
      (fun x => budget x.1 x.2))
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  rcases hA, hD with ⟨⟨a⟩, ⟨d⟩⟩
  obtain ⟨cB, dB, hBmaj⟩ := hbudget.exists_le
  obtain ⟨cG, dG, hG⟩ := d.growth_poly.exists_le
  obtain ⟨B, hBpt, hB⟩ : ∃ B : PPTParam n → List Bool → ℕ,
      ComputableInPolyTime (fun x : PPTParam n × List Bool => B x.1 x.2)
        (encProd (encPPTParam n) encBits) encUnary ∧
      ∀ p w, budget p w ≤ B p w :=
    ⟨fun p w => cB * ((encProd (encPPTParam n) encBits (p, w)).length + 1) ^ dB,
      computable_unary_poly_len (encProd (encPPTParam n) encBits) cB dB,
      fun p w => hBmaj (p, w)⟩
  let L (p : PPTParam n) (w : List Bool) : ℕ := cR * B p w + dR
  have hLpt : ComputableInPolyTime (fun x : PPTParam n × List Bool => L x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary :=
    computable_unary_affine hBpt cR dR
  let growth (p : PPTParam n) (w : List Bool) : ℕ :=
    2 * a.growth ⟨p.secParam, L p w, p.corrupted⟩ w +
      cG * (2 * (encPPTParam n p).length + B p w + 2) ^ dG * B p w
  have hgrowth : PolyBounded (fun x : PPTParam n × List Bool =>
      (encProd (encPPTParam n) encBits x).length) (fun x => growth x.1 x.2) :=
    polyBounded_linear_growth a.growth_poly hBpt.polyBounded hLpt cG dG
  have hcap : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => L x.1 x.2.1.2)
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) encUnary :=
    hLpt.comp (g := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => (x.1, x.2.1.2)) (by
      unfold encHandlerCall
      realize_ppt)
  refine ⟨PPTCertificate.compOfReachable a d (fun x => L x.1 x.2.1.2) hcap ?_ growth hgrowth ?_⟩
  · rintro ⟨p, ⟨ch, w⟩, sw⟩ _ o t
    dsimp only
    exact repliesFitOn_of_cost (B₀ := B p w) (L := L p w)
      (fun q s y hq hy => (hreply p q s y hy).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left cR (Nat.le_of_succ_le hq)) dR))
      o _ (hB p w) (sends p (ch, w) _) _ t
  · intro p req st _ _ r hr
    exact comp_linearReply_preserve a d hG hreply p req st
      ((sends p req st.1).mono (hB p req.2)) r hr

end LinearReply

namespace AdversaryRequestCostBounded

/-- Composing a strict-PPT simulator `S` whose encoded replies have length at most `cR * |q| + dR`
(independently of state) with any strict-PPT, `AdversaryRequestCostBounded` adversary `A` yields a
strict-PPT adversary `compSim S A`, without requiring `A` to be `SteadyAdversaryAdmissible`. -/
theorem isPPT_compSim_of_linearReply {BackQ BackR NetQ NetR AdvQ AdvR : Type}
    {back : WordPort BackQ BackR} {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {S : Adversary n NetQ NetR BackQ BackR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hAcost : AdversaryRequestCostBounded net control A)
    (hA : A.IsPPT net control) (hS : S.IsPPT back net)
    (cR dR : ℕ)
    (hreply : ∀ (κ : ℕ) (C : Finset (Fin n)) (q : NetQ) (s : (S κ C).State)
      (y : NetR × (S κ C).State),
      y ∈ OracleComp.support (((S κ C).handle q).run s) →
      (net.reply y.1).length ≤ cR * (net.query q).length + dR) :
    (compSim S A).IsPPT back control :=
  let ⟨budget, hbudget, hsends⟩ := hAcost
  hA.comp_of_linearReply_cost hS cR dR
    (fun p q s y hy => hreply p.secParam p.corrupted q s y
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy))
    budget hbudget fun p req s => hsends p req.2 s

/-- Replace a positive per-query cost with a uniform cap `K` on all queries fitting inside `B₀`. -/
private theorem isCostBounded_uniform_of_le {Q R α : Type} (net : WordPort Q R)
    (f : Q → ℕ) {B₀ K b : ℕ} (hf : ∀ q, (net.query q).length + 1 ≤ B₀ → f q ≤ K)
    {prog : ProbOracleComp (netSpec Q R) α} (hb : b ≤ B₀)
    (h : OracleComp.IsCostBounded (WordInterface.net net).requestCost prog b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) f) prog (K * b) := by
  induction prog generalizing b with
  | pure a => exact .pure a _
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    rw [OracleComp.IsCostBounded.liftBind_iff]
    cases op with
    | inl _ =>
      exact ⟨Nat.zero_le _, fun u => ih u hb (hcont u)⟩
    | inr q =>
      change (net.query q).length + 1 ≤ b at hle
      have hq : f q ≤ K := hf q (hle.trans hb)
      have hmul : K * (1 + (b - ((net.query q).length + 1))) ≤ K * b :=
        Nat.mul_le_mul_left K (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      refine ⟨?_, fun r =>
        (ih r ((Nat.sub_le _ _).trans hb) (hcont r)).mono ?_⟩
      · dsimp only [Sum.elim_inr, WordInterface.requestCost, WordInterface.net]
        omega
      · dsimp only [Sum.elim_inr, WordInterface.requestCost, WordInterface.net]
        omega

/-- `AdversaryRequestCostBounded` is closed under simulator composition `compSim S A`. -/
theorem compSim {BackQ BackR NetQ NetR AdvQ AdvR : Type}
    {back : WordPort BackQ BackR} {net : WordPort NetQ NetR} {control : WordPort AdvQ AdvR}
    {S : Adversary n NetQ NetR BackQ BackR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hS : AdversaryRequestCostBounded back net S)
    (hA : AdversaryRequestCostBounded net control A) :
    AdversaryRequestCostBounded back control (UC.compSim S A) := by
  obtain ⟨bS, hbS, hsS⟩ := hS
  obtain ⟨bA, hbA, hsA⟩ := hA
  obtain ⟨cS, dS, hmaj⟩ := hbS.exists_le
  let K (p : PPTParam n) (w : List Bool) : ℕ :=
    cS * (2 * (encPPTParam n p).length + bA p w + 2) ^ dS
  refine ⟨fun p w => K p w * bA p w, ?_, fun p req ⟨sA, sS⟩ => ?_⟩
  · have hpL := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
    dsimp only [K]
    growth_poly [hpL, hbA]
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret
        (cost := fun q => bS p (net.query q))
        (fun q s => by
          have hq := hsS p (net.query q) s
          rw [net.queryDecoder.decode_enc] at hq
          exact hq)
        (isCostBounded_uniform_of_le net (fun q => bS p (net.query q))
          (fun q hq => (hmaj (p, net.query q)).trans
            (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by enc_len) dS)))
          le_rfl (hsA p req sA))
        sS)

end AdversaryRequestCostBounded

end Cslib.Crypto.Protocols.UC

end
