/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Anonymity.Model
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Anonymity.KeyFreeGame
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# VOLE-IHAT Malicious-Anchor Anonymity (Theorem 2)

Formalizes and proves Theorem 2 (Malicious-Anchor Anonymity, [Katz2026MOLE], Section 3.2;
background issuer-hiding anonymous credentials context in [FlaminiEtAl2026]) for `voleIhatScheme`
in the classical random-oracle model for `(Com, Tag, Derive)` and internal `Π_VitH` oracle `H`,
reusing `VoleVitH.SatisfiesPrefixUnpredictableZK` (Definition 6) directly:

* **Bit-guessing anonymity (`voleIhat_anonymity_le`):**
  `Experiment.advantage (Experiment.guessBit (romDef3WorldGame p maxCtr A)) (ProbComp.uniform Bool)
    ≤ ε_zk + qH' / |Prefix| + 2 * (1 + 2 * (qCom + qDerive)) / |Key|`
* **Two-world distinguishing anonymity (`voleIhat_anonymity_twoWorld_le`):**
  `Experiment.advantage (romDef3WorldGame p maxCtr A false) (romDef3WorldGame p maxCtr A true)
    ≤ 2 * (ε_zk + qH' / |Prefix| + 2 * (1 + 2 * (qCom + qDerive)) / |Key|)`
* **Concrete `2^κ` and `2^128` specialization (`voleIhat_anonymity_pow_two_le`):**
  when `|Key| = 2^κ` (`κ ≥ 1`) and `|Prefix| = 2^128`,
  `Experiment.advantage (Experiment.guessBit (romDef3WorldGame p maxCtr A)) (ProbComp.uniform Bool)
    ≤ ε_zk + qH' / 2^128 + (1 + 2 * (qCom + qDerive)) / 2^(κ - 1)`.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_anonymity_twoWorld_le`: two-world Definition 3
  malicious-anchor anonymity bound for VOLE-IHAT over arbitrary finite `Key` and `Prefix`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_anonymity_le`: bit-guessing Definition 3
  malicious-anchor anonymity bound (`|Pr[b' = b] - 1/2|`), matching [Katz2026MOLE] Theorem 2.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_anonymity_pow_two_le`: specialization to
  `|Key| = 2^κ` and `|Prefix| = 2^128`.

## Scope and model boundaries

* Proves concrete query-bounded anonymity in the classical random-oracle model for `(Com, Tag,
  Derive)` and internal `Π_VitH` oracle `H`, assuming `VoleVitH.SatisfiesPrefixUnpredictableZK`
  at query budgets `(qRedeem + 2, qH')` and balanced key-to-prefix fibers
  `card {k | prefixOfKey k = wHat} * |Prefix| ≤ |Key|`.
* Two-world `Experiment.advantage` equals `2` times the bit-guessing advantage
  `|Pr[b' = b] - 1/2|` (`Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit`), so
  `voleIhat_anonymity_twoWorld_le` carries the exact factor `2` while `voleIhat_anonymity_le`
  and `voleIhat_anonymity_pow_two_le` match [Katz2026MOLE]'s bit-guessing advantage verbatim.

## References

* [J. Katz, *Security Definitions and Proofs for MOLE*][Katz2026MOLE], Section 3.2, Theorem 2
  (IETF MOLE work with comments from Chris Patton).
* [A. Flamini et al., *Issuer-Hiding BBS-Based Anonymous Credentials without Policy
  Keys*][FlaminiEtAl2026], background issuer-hiding anonymous credentials context.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open scoped ENNReal NNReal

section Theorem2Proof

variable {PK SK Target Preimage Key Prefix ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut SimState : Type}

/-! ### Game `G_1` and Hop `G_0 → G_1` via `VoleVitH.SatisfiesPrefixUnpredictableZK` -/

private abbrev SetupTuple (Key ComDigest Salt Context Target Nullifier : Type) (maxCtr : ℕ) :=
  ((Key → ComDigest) × (ComDigest × Salt × Context → Target) ×
    (Key × Context × Fin maxCtr → Nullifier)) × Key × Key

private def setupTupleToTables {maxCtr : ℕ}
    (s : SetupTuple Key ComDigest Salt Context Target Nullifier maxCtr) :
    RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr :=
  ⟨s.1.1, s.1.2.1, s.1.2.2⟩

section G1Defs

variable [DecidableEq PK] [DecidableEq Context] [DecidableEq Target]
  [Fintype Key] [DecidableEq Key] [Nonempty Key]
  [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
  [Fintype Salt] [DecidableEq Salt] [Fintype Context]
  [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
  [Inhabited Nullifier]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof HQ HOut) (maxCtr : ℕ) (prefixOfKey : Key → Prefix)
  (Sim : VoleVitH.PrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ
    (fun _ => HOut) SimState)
  (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
    Proof HQ HOut) (b : Bool)
  (R : VoleOracles Key ComDigest Salt Context Target Nullifier →
    RedeemInstance PK Context Challenge Nullifier →
    Prefix × RedeemWitness Key Preimage ComDigest Salt → Bool)

private noncomputable def g1IdealFull :
    PMF (Bool × VoleVitH.IdealPVState SimState Prefix) := do
  let tbl ← ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier maxCtr)
  let key₀ ← PMF.uniformOfFintype Key
  let key₁ ← PMF.uniformOfFintype Key
  VoleVitH.idealPVFull (R tbl.toVoleOracles)
    Sim (romDef3ToPV p tbl.toVoleOracles prefixOfKey b key₀ key₁ A)

private noncomputable def g1WorldGame : Game :=
  (g1IdealFull p maxCtr prefixOfKey Sim A b R).map Prod.fst

private noncomputable def g1HitProb : ℝ :=
  ((g1IdealFull p maxCtr prefixOfKey Sim A b R).toOuterMeasure
    {r | VoleVitH.PrefixHit r.2.validPrefixes r.2.guesses}).toReal

private lemma advantage_romDef3_g1_le [DecidableEq HQ] [Fintype HOut] [Nonempty HOut]
    (hR : ∀ O x w, R O x w = true ↔ (p.vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key)
    {qRedeem qH' : ℕ} {ε_zk : ℝ}
    (hZK : ∀ O,
      VoleVitH.SatisfiesPrefixUnpredictableZK (R O)
        (fun x w hc =>
          ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
            ((p.vith O).prove x w.2) hc)
        (memoize fun _ => PMF.uniformOfFintype HOut) [] Sim (qRedeem + 2) qH' ε_zk)
    (hRedeem : IsCostBounded (Sum.elim (fun _ => 0) romDef3RedeemCost) A qRedeem)
    (hH : IsCostBounded (Sum.elim (fun _ => 0) romDef3HCost) A qH') :
    (Game.advantage (ProbComp.eval (romDef3WorldGame p maxCtr A b))
        (g1WorldGame p maxCtr prefixOfKey Sim A b R) : ℝ) ≤
      ε_zk + g1HitProb p maxCtr prefixOfKey Sim A b R := by
  let μ := PMF.uniformOfFintype (SetupTuple Key ComDigest Salt Context Target Nullifier maxCtr)
  have hsetup : ∀ {α : Type} (f : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier
      maxCtr → Key → Key → PMF α),
      ((ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier
        maxCtr)).bind fun tbl =>
          (PMF.uniformOfFintype Key).bind fun k0 => (PMF.uniformOfFintype Key).bind fun k1 =>
            f tbl k0 k1) =
        μ.bind fun s => f (setupTupleToTables s) s.2.1 s.2.2 := fun _ => by
    simp only [μ, sampleRomDef3Oracles, setupTupleToTables, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, ← PMF.uniformOfFintype_prod, pmf_norm]
  let realG (s : SetupTuple Key ComDigest Salt Context Target Nullifier maxCtr) : Game :=
    let O := (setupTupleToTables s).toVoleOracles
    VoleVitH.realPVGame (R O)
      (fun x w hc =>
        ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
          ((p.vith O).prove x w.2) hc)
      (memoize fun _ => PMF.uniformOfFintype HOut) []
      (romDef3ToPV p O prefixOfKey b s.2.1 s.2.2 A)
  let idealF (s : SetupTuple Key ComDigest Salt Context Target Nullifier maxCtr) :=
    let O := (setupTupleToTables s).toVoleOracles
    VoleVitH.idealPVFull (R O) Sim (romDef3ToPV p O prefixOfKey b s.2.1 s.2.2 A)
  have h0 : ProbComp.eval (romDef3WorldGame p maxCtr A b) = μ.bind realG :=
    (eval_romDef3WorldGame_eq_bind_realPVGame p maxCtr prefixOfKey A b R hR).trans (hsetup _)
  have h1 : g1WorldGame p maxCtr prefixOfKey Sim A b R =
      μ.bind fun s => (idealF s).map Prod.fst := by
    simpa only [g1WorldGame, g1IdealFull, PMF.monad_bind_eq_bind, PMF.map_bind] using hsetup _
  have htsum : (Game.advantage (μ.bind realG) (μ.bind fun s => (idealF s).map Prod.fst) : ℝ) ≤
      ∑ s, (μ s).toReal * (Game.advantage (realG s) ((idealF s).map Prod.fst) : ℝ) := by
    have h := Game.coe_advantage_bind_le_tsum μ realG (fun s => (idealF s).map Prod.fst)
    rw [tsum_fintype] at h
    ennreal_to_real using h
  have hhitEq : g1HitProb p maxCtr prefixOfKey Sim A b R =
      ∑ s, (μ s).toReal * ((idealF s).toOuterMeasure
        {r | VoleVitH.PrefixHit r.2.validPrefixes r.2.guesses}).toReal := by
    have hfull : g1IdealFull p maxCtr prefixOfKey Sim A b R = μ.bind idealF := by
      simpa only [g1IdealFull, PMF.monad_bind_eq_bind] using hsetup _
    unfold g1HitProb
    rw [hfull, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact Finset.sum_congr rfl fun s _ => ENNReal.toReal_mul
  have hsumμ : ∑ s, (μ s).toReal = 1 := by
    have hsum : ∑ s, μ s = 1 := by simpa [tsum_fintype] using μ.tsum_coe
    rw [← ENNReal.toReal_sum fun s _ => PMF.apply_ne_top _ _, hsum, ENNReal.toReal_one]
  rw [h0, h1, hhitEq]
  calc _ ≤ ∑ s, (μ s).toReal * (Game.advantage (realG s) ((idealF s).map Prod.fst) : ℝ) := htsum
    _ ≤ ∑ s, (μ s).toReal * (ε_zk + ((idealF s).toOuterMeasure
          {r | VoleVitH.PrefixHit r.2.validPrefixes r.2.guesses}).toReal) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (hZK (setupTupleToTables s).toVoleOracles _
            (isCostBounded_romDef3ToPV_prove p _ prefixOfKey b s.2.1 s.2.2 hRedeem)
            (isCostBounded_romDef3ToPV_ro p _ prefixOfKey b s.2.1 s.2.2 hH)) ENNReal.toReal_nonneg
    _ = ε_zk + ∑ s, (μ s).toReal * ((idealF s).toOuterMeasure
          {r | VoleVitH.PrefixHit r.2.validPrefixes r.2.guesses}).toReal := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsumμ, one_mul]

omit [Nonempty Key] in
private lemma g2Run_eq_bind_tH {key₀ key₁ : Key} (hne : key₀ ≠ key₁) :
    ((ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier maxCtr)).bind
      fun tA =>
        (ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier
          maxCtr)).bind fun tH =>
            ProbOracleComp.runWith
              (g2Handler p maxCtr Sim tA
                (fun h => tH.com (if h then key₁ else key₀))
                (fun (h, ctx, ctr) => tH.deriveFin (if h then key₁ else key₀, ctx, ctr)) b)
              A (G2State.init Sim.init)) =
      g2Run p maxCtr Sim A b := by
  let embK : Bool ↪ Key :=
    ⟨fun h => if h then key₁ else key₀, fun a b hab => by
      cases a <;> cases b <;> simp_all [hne.symm]⟩
  let embD : (Bool × Context × Fin maxCtr) ↪ (Key × Context × Fin maxCtr) :=
    ⟨fun x => (embK x.1, x.2), fun ⟨ha, ca, ra⟩ ⟨hb, cb, rb⟩ hab => by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (embK.injective hab.1) (Prod.ext hab.2.1 hab.2.2)⟩
  have hM1 := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := ComDigest) embK
  have hM2 := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Nullifier) embD
  unfold g2Run
  simp only [PMF.monad_bind_eq_bind]
  refine congrArg _ (funext fun tA => ?_)
  symm
  rw [← hM1, PMF.bind_map]
  simp only [sampleRomDef3Oracles, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    pmf_norm]
  refine congrArg _ (funext fun cH => ?_)
  rw [← hM2]
  pmf_swap
  rw [PMF.bind_const]
  rfl

end G1Defs

/-! ### Oracle table patching and `G_1 ↔ G_2` coupling -/

private def patchTables [DecidableEq Key] {maxCtr : ℕ} (key₀ key₁ : Key)
    (tA tH : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr) :
    RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr where
  com k := if k = key₀ ∨ k = key₁ then tH.com k else tA.com k
  tag := tA.tag
  deriveFin x := if x.1 = key₀ ∨ x.1 = key₁ then tH.deriveFin x else tA.deriveFin x

private lemma bind_uniform_swap_fst {α : Type*} [Fintype α] [Nonempty α]
    (swap : α × α → α × α) (hinv : Function.Involutive swap) :
    ((PMF.uniformOfFintype α).bind fun a =>
      (PMF.uniformOfFintype α).map fun b => (swap (a, b)).1) = PMF.uniformOfFintype α := by
  have h1 : ((PMF.uniformOfFintype α).bind fun a =>
      (PMF.uniformOfFintype α).map fun b => (swap (a, b)).1) =
      ((PMF.uniformOfFintype (α × α)).map (hinv.toPerm swap)).map Prod.fst := by
    simp only [← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  rw [h1, PMF.uniformOfFintype_map_equiv, Probability.PMF.uniformOfFintype_prod_map_fst]

private lemma eval_patchTables_eq [Fintype Key] [DecidableEq Key]
    [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Fintype Context] [DecidableEq Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    (key₀ key₁ : Key) (maxCtr : ℕ) :
    ((ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier maxCtr)).bind
      fun tA =>
        (ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier
          maxCtr)).map fun tH => patchTables key₀ key₁ tA tH) =
      ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier maxCtr) := by
  let swapCom (q : (Key → ComDigest) × (Key → ComDigest)) :=
    (fun k => if k = key₀ ∨ k = key₁ then q.2 k else q.1 k,
     fun k => if k = key₀ ∨ k = key₁ then q.1 k else q.2 k)
  let swapDer (q : (Key × Context × Fin maxCtr → Nullifier) ×
      (Key × Context × Fin maxCtr → Nullifier)) :=
    (fun x => if x.1 = key₀ ∨ x.1 = key₁ then q.2 x else q.1 x,
     fun x => if x.1 = key₀ ∨ x.1 = key₁ then q.1 x else q.2 x)
  have hCom := bind_uniform_swap_fst swapCom fun ⟨a, b⟩ => by
    ext k <;> simp [swapCom] <;> split_ifs <;> rfl
  have hDer := bind_uniform_swap_fst swapDer fun ⟨a, b⟩ => by
    ext x <;> simp [swapDer] <;> split_ifs <;> rfl
  simp only [sampleRomDef3Oracles, patchTables, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, pmf_norm]
  calc
    _ = ((PMF.uniformOfFintype (Key → ComDigest)).bind fun cA =>
          (PMF.uniformOfFintype (Key → ComDigest)).map fun cH => (swapCom (cA, cH)).1).bind
        fun c => (PMF.uniformOfFintype (ComDigest × Salt × Context → Target)).bind fun tA =>
          ((PMF.uniformOfFintype (Key × Context × Fin maxCtr → Nullifier)).bind fun dA =>
            (PMF.uniformOfFintype (Key × Context × Fin maxCtr → Nullifier)).map fun dH =>
              (swapDer (dA, dH)).1).bind fun d => PMF.pure ⟨c, tA, d⟩ := by
      simp only [pmf_norm]
      pmf_swap
    _ = _ := by rw [hCom, hDer]

/-- Lift one key-free `G2ClientState` back into `Def3ClientState`. -/
private def G2ClientState.toDef3
    (ctxIss? : Option Context) (cHon : Bool → ComDigest) (key₀ key₁ : Key) (h : Bool)
    (cs : G2ClientState PK Salt Preimage) :
    Def3ClientState
      (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof) :=
  let key := if h then key₁ else key₀
  { requested := match ctxIss?, cs.requested with
      | some ctx, some pk => some (pk, ⟨pk, ctx, key, cHon h⟩)
      | _, _ => none
    finalized := cs.finalized.map fun opt => opt.map fun (salt, s) => ⟨key, salt, s⟩ }

/-- Project a `G2State` back to `(Def3State, IdealPVState)` for fixed `(prefixOfKey, cHon, key₀,
key₁)`. -/
private def G2State.toDef3AndIdeal
    (prefixOfKey : Key → Prefix) (cHon : Bool → ComDigest) (key₀ key₁ : Key)
    (st : G2State SimState PK Context Salt Preimage Key Prefix) :
    Def3State (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof) ×
      VoleVitH.IdealPVState SimState Prefix :=
  ({ ctxIss := st.ctxIss
     c0 := st.c0.toDef3 st.ctxIss cHon key₀ key₁ false
     c1 := st.c1.toDef3 st.ctxIss cHon key₀ key₁ true
     redeemed := st.redeemed
     challenged := st.challenged },
   ⟨st.simState, st.provedOwners.map fun h => prefixOfKey (if h then key₁ else key₀), st.guesses⟩)

private lemma G2State.toDef3AndIdeal_client
    (prefixOfKey : Key → Prefix) (cHon : Bool → ComDigest) (key₀ key₁ : Key)
    (st : G2State SimState PK Context Salt Preimage Key Prefix) (h : Bool) :
    (st.toDef3AndIdeal (SK := SK) (Challenge := Challenge) (Nullifier := Nullifier) (Proof := Proof)
        prefixOfKey cHon key₀ key₁).1.client h =
      (st.client h).toDef3 st.ctxIss cHon key₀ key₁ h := by
  cases h <;> rfl

section G1Coupling

variable [DecidableEq PK] [DecidableEq Target] [DecidableEq Key] [Inhabited Nullifier]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof HQ HOut) (maxCtr : ℕ)
  (Sim : VoleVitH.PrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ
    (fun _ => HOut) SimState)
  (tA tH : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)

/-- `G_1` handler lifted onto `G2State`: identical to `g2Handler` except external `Com` and
`Derive` queries answer with patched tables `O = (patchTables key₀ key₁ tA tH).toVoleOracles`. -/
private noncomputable def g1OnG2Handler [DecidableEq Context] (b : Bool) (key₀ key₁ : Key)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ)
    (st : G2State SimState PK Context Salt Preimage Key Prefix) :
    PMF (romDef3Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ
        HOut q ×
      G2State SimState PK Context Salt Preimage Key Prefix) :=
  let O := (patchTables key₀ key₁ tA tH).toVoleOracles
  let cHon : Bool → ComDigest := fun h => tH.com (if h then key₁ else key₀)
  let nfHon : Bool × Context × Fin maxCtr → Nullifier :=
    fun (h, ctx, ctr) => tH.deriveFin (if h then key₁ else key₀, ctx, ctr)
  match q with
  | .inr (.inl (.com k)) =>
    PMF.pure (O.com k, { st with queriedKeys := k :: st.queriedKeys })
  | .inr (.inl (.derive k ctx ctr)) =>
    PMF.pure (O.derive (k, ctx, ctr), { st with queriedKeys := k :: st.queriedKeys })
  | q => g2Handler p maxCtr Sim tA cHon nfHon b q st

private lemma g1OnG2_redeem_step (prefixOfKey : Key → Prefix)
    (R : VoleOracles Key ComDigest Salt Context Target Nullifier →
      RedeemInstance PK Context Challenge Nullifier →
      Prefix × RedeemWitness Key Preimage ComDigest Salt → Bool)
    (hR : ∀ O x w, R O x w = true ↔ (p.vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key)
    (key₀ key₁ : Key) (h : Bool) (salt : Salt) (s : Preimage) (P : List PK)
    (ctxIss ctxRed : Context) (chal : Challenge) (B ctr : ℕ)
    (simSt : SimState) (owners : List ClientId) (guesses : List (ℕ × Prefix)) :
    let O := (patchTables key₀ key₁ tA tH).toVoleOracles
    let cHon : Bool → ComDigest := fun h' => tH.com (if h' then key₁ else key₀)
    let nfHon : Bool × Context × Fin maxCtr → Nullifier :=
      fun (h', ctx, r) => tH.deriveFin (if h' then key₁ else key₀, ctx, r)
    (g2RedeemStep p maxCtr Sim tA.tag cHon nfHon h salt s P ctxIss ctxRed chal B ctr simSt
        owners).map (fun (pf?, simSt', owners') =>
          (pf?, (⟨simSt', owners'.map fun h' => prefixOfKey (if h' then key₁ else key₀),
            guesses⟩ : VoleVitH.IdealPVState SimState Prefix))) =
      ProbOracleComp.runWith
        (VoleVitH.idealPVHandler (R O) Sim)
        (romDef3RedeemViaProve p O prefixOfKey ⟨if h then key₁ else key₀, salt, s⟩ P ctxIss ctxRed
          chal B ctr)
        ⟨simSt, owners.map fun h' => prefixOfKey (if h' then key₁ else key₀), guesses⟩ := by
  intro O cHon nfHon
  have hOcom : O.com (if h then key₁ else key₀) = cHon h := by
    cases h <;> simp [O, patchTables, RomDef3OracleTables.toVoleOracles, cHon]
  have hOtag : O.tag = tA.tag := rfl
  have hOder : O.derive (if h then key₁ else key₀, ctxRed, ctr) =
      if hlt : ctr < maxCtr then nfHon (h, ctxRed, ⟨ctr, hlt⟩) else default := by
    cases h <;> simp [O, patchTables, RomDef3OracleTables.toVoleOracles, nfHon]
  unfold g2RedeemStep romDef3RedeemViaProve
  by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P &&
      def3ValidBound p.maxShowsCap B && decide (ctr < B)) = true
  · simp only [hcond, ↓reduceIte, hOcom, hOtag]
    cases hfind : Cslib.ForMathlib.List.findLastMatchIdx?
        (fun pk => decide (p.sys.eval pk s = tA.tag (cHon h, salt, ctxIss))) P with
    | none => simp [runWith_norm, pmf_norm]
    | some i =>
      simp only [Bool.and_eq_true, def3ValidBound, decide_eq_true_eq] at hcond
      obtain ⟨⟨hP, hB1, hBcap⟩, hctr⟩ := hcond
      obtain ⟨hi_lt, hi_match, _⟩ := Cslib.ForMathlib.List.findLastMatchIdx?_eq_some_iff.mp hfind
      have hrel : (p.vith O).rel
          ⟨P, O.derive (if h then key₁ else key₀, ctxRed, ctr), ctxIss, ctxRed, chal, B⟩
          ⟨if h then key₁ else key₀, ctr, s, O.com (if h then key₁ else key₀), salt, i⟩ :=
        (p.vith_rel O _ _).mpr
          ⟨hP, ⟨hB1, fun cap hcap => by simpa [hcap] using hBcap⟩, hi_lt, hctr, rfl,
            hOcom.symm ▸ (of_decide_eq_true hi_match).symm, rfl⟩
      have hdec : R O
          ⟨P, O.derive (if h then key₁ else key₀, ctxRed, ctr), ctxIss, ctxRed, chal, B⟩
          (prefixOfKey (if h then key₁ else key₀),
            ⟨if h then key₁ else key₀, ctr, s, O.com (if h then key₁ else key₀), salt, i⟩) =
          true :=
        (hR O _ _).mpr ⟨hrel, rfl⟩
      rw [hOder] at hdec
      simp only [runWith_norm, VoleVitH.idealPVHandler, hOder, hdec, ↓reduceIte, PMF.map_comp,
        Function.comp_def, Prod.map, id_eq, List.map_append, List.map_singleton]
  · simp [hcond, runWith_norm, pmf_norm]

private lemma g1OnG2_step_eq [DecidableEq Context] (prefixOfKey : Key → Prefix)
    (R : VoleOracles Key ComDigest Salt Context Target Nullifier →
      RedeemInstance PK Context Challenge Nullifier →
      Prefix × RedeemWitness Key Preimage ComDigest Salt → Bool)
    (hR : ∀ O x w, R O x w = true ↔ (p.vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key)
    (b : Bool) (key₀ key₁ : Key)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ)
    (st : G2State SimState PK Context Salt Preimage Key Prefix) (hwf : st.WellFormed) :
    let O := (patchTables key₀ key₁ tA tH).toVoleOracles
    let cHon : Bool → ComDigest := fun h => tH.com (if h then key₁ else key₀)
    let idealH := VoleVitH.idealPVHandler (R O) Sim
    let toDI := G2State.toDef3AndIdeal (SK := SK) (Challenge := Challenge)
      (Nullifier := Nullifier) (Proof := Proof) prefixOfKey cHon key₀ key₁
    (g1OnG2Handler p maxCtr Sim tA tH b key₀ key₁ q st).map (fun (r, st') => (r, toDI st')) =
      (ProbOracleComp.runWith idealH
        (romDef3ChallengerHandler p O prefixOfKey b key₀ key₁ q (toDI st).1)
        (toDI st).2).map fun ((r, st'), ist') => (r, (st', ist')) := by
  intro O cHon idealH toDI
  dsimp only [toDI]
  have hOcom : ∀ h : Bool, O.com (if h then key₁ else key₀) = cHon h := fun h => by
    cases h <;> simp [O, patchTables, RomDef3OracleTables.toVoleOracles, cHon]
  rcases q with hq | eq | (ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c) <;>
    simp only [g1OnG2Handler, g2Handler, romDef3ChallengerHandler]
  · simp only [idealH, VoleVitH.idealPVHandler, G2State.toDef3AndIdeal, runWith_norm, pmf_norm]
    refine congrArg _ (funext fun ⟨⟨y, guess?⟩, simSt'⟩ => by cases guess? <;> rfl)
  · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;>
      simp [G2State.toDef3AndIdeal, O, patchTables, RomDef3OracleTables.toVoleOracles, runWith_norm,
        pmf_norm]
  · cases hctx : st.ctxIss
    · obtain ⟨hr0, hr1⟩ := hwf.1 hctx
      simp [G2State.toDef3AndIdeal, G2ClientState.toDef3, hctx, hr0, hr1, hwf.2.1 hr0,
        hwf.2.2 hr1, runWith_norm, pmf_norm]
    · simp [G2State.toDef3AndIdeal, hctx, runWith_norm, pmf_norm]
  · simp only [G2State.toDef3AndIdeal_client]
    split
    · rename_i ctxIss hctx hreq
      by_cases hpk : (!p.validPK pk) = true
      · simp [G2State.toDef3AndIdeal, G2ClientState.toDef3, hctx, hreq, hpk, runWith_norm, pmf_norm]
      · have hcom := hOcom h
        cases h <;> simp_all [G2State.toDef3AndIdeal, G2ClientState.toDef3, G2State.setClient,
          G2State.client, cHon, runWith_norm, pmf_norm]
    · cases hctx : st.ctxIss <;> cases hreq : (st.client h).requested <;>
        simp_all [G2State.toDef3AndIdeal, G2ClientState.toDef3, runWith_norm, pmf_norm]
  · simp only [G2State.toDef3AndIdeal_client]
    split
    · rename_i ctxIss pk hctx hreq hfin
      cases h <;>
        · simp only [G2State.client, Bool.false_eq_true, ↓reduceIte] at hreq hfin
          split_ifs <;>
            simp_all [cHon, O, patchTables, RomDef3OracleTables.toVoleOracles, G2State.setClient,
              G2State.client, G2State.toDef3AndIdeal, G2ClientState.toDef3, runWith_norm, pmf_norm]
    · cases hctx : st.ctxIss <;> cases hreq : (st.client h).requested <;>
        cases hfin : (st.client h).finalized <;>
        simp_all [G2State.toDef3AndIdeal, G2ClientState.toDef3, runWith_norm, pmf_norm]
  · simp only [G2State.toDef3AndIdeal_client]
    split
    · rename_i ctxIss salt s hctx hfin
      rw [show (G2State.toDef3AndIdeal prefixOfKey cHon key₀ key₁ st).1.conflictsWithChallenge h
            ctxRed ctr = st.conflictsWithChallenge h ctxRed ctr from by
        cases hch : st.challenged <;>
          simp [hch, G2State.toDef3AndIdeal, Def3State.conflictsWithChallenge,
            G2State.conflictsWithChallenge]]
      by_cases hg : (!(def3ValidBound p.maxShowsCap B && decide (ctr < B)) ||
          st.conflictsWithChallenge h ctxRed ctr) = true
      · simp only [G2State.toDef3AndIdeal, G2ClientState.toDef3, hctx, hfin, Option.map_some, hg,
          ↓reduceIte, runWith_norm, pmf_norm]
      · simp only [G2State.toDef3AndIdeal, G2ClientState.toDef3, hctx, hfin, Option.map_some, hg,
          Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm, idealH]
        rw [← g1OnG2_redeem_step p maxCtr Sim tA tH prefixOfKey R hR key₀ key₁ h salt s P ctxIss
          ctxRed chal B ctr st.simState st.provedOwners st.guesses]
        simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    · cases hctx : st.ctxIss <;> cases hfin : (st.client h).finalized <;>
        simp_all [G2State.toDef3AndIdeal, G2ClientState.toDef3, runWith_norm, pmf_norm]
  · split
    · rename_i ctxIss pk0 pk1 o0 o1 hctx hch hr0 hr1 hf0 hf1
      by_cases hadm : (!def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap
          pk0 pk1 st.redeemed c) = true
      · simp only [G2State.toDef3AndIdeal, G2ClientState.toDef3, hctx, hch, hr0, hr1, hf0, hf1,
          Option.map_some, hadm, ↓reduceIte, runWith_norm, pmf_norm]
      · simp only [G2State.toDef3AndIdeal, G2ClientState.toDef3, hctx, hch, hr0, hr1, hf0, hf1,
          Option.map_some, hadm, Bool.false_eq_true, ↓reduceIte, voleIhatTypes]
        rcases o0 with _ | ss0
        · simp [hr0, hr1, hf0, hf1, runWith_norm, pmf_norm]
        rcases o1 with _ | ss1
        · simp [hr0, hr1, hf0, hf1, runWith_norm, pmf_norm]
        let sOf (h : Bool) := if h then ss1 else ss0
        let cOf (h : Bool) := if h then c.ctr1 else c.ctr0
        have hb : (if b then (ss1.1, ss1.2, c.ctr1) else (ss0.1, ss0.2, c.ctr0)) =
              ((sOf b).1, (sOf b).2, cOf b) ∧
            (if b then (ss0.1, ss0.2, c.ctr0) else (ss1.1, ss1.2, c.ctr1)) =
              ((sOf (!b)).1, (sOf (!b)).2, cOf (!b)) ∧
            (if b then (⟨key₁, ss1.1, ss1.2⟩ : VoleMoleEndorsement Key Salt Preimage)
              else ⟨key₀, ss0.1, ss0.2⟩) = ⟨if b then key₁ else key₀, (sOf b).1, (sOf b).2⟩ ∧
            (if b then (⟨key₀, ss0.1, ss0.2⟩ : VoleMoleEndorsement Key Salt Preimage)
              else ⟨key₁, ss1.1, ss1.2⟩) =
              ⟨if !b then key₁ else key₀, (sOf (!b)).1, (sOf (!b)).2⟩ ∧
            (if b then c.ctr0 else c.ctr1) = cOf (!b) := by
          cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        simp only [Option.map_some, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, runWith_norm, pmf_norm,
          idealH]
        rw [← g1OnG2_redeem_step p maxCtr Sim tA tH prefixOfKey R hR key₀ key₁ b (sOf b).1
          (sOf b).2 c.policy ctxIss c.ctxRed c.chal c.bound (cOf b) st.simState st.provedOwners
          st.guesses, PMF.bind_map]
        refine congrArg _ (funext fun ⟨pf1, simSt1, owners1⟩ => ?_)
        dsimp only [Function.comp_def]
        rw [hb.2.2.2.2, ← g1OnG2_redeem_step p maxCtr Sim tA tH prefixOfKey R hR key₀ key₁ (!b)
          (sOf (!b)).1 (sOf (!b)).2 c.policy ctxIss c.ctxRed c.chal c.bound (cOf (!b)) simSt1
          owners1 st.guesses, PMF.bind_map]
        simp only [hr0, hr1, hf0, hf1, Option.map_some, PMF.map, Function.comp_def]
    · conv_rhs => simp only [G2State.toDef3AndIdeal, G2ClientState.toDef3]
      split
      · rename_i hctx hch hr0' hr1' hf0' hf1'
        rcases Option.map_eq_some_iff.mp hf0' with ⟨o0, hf0, _⟩
        rcases Option.map_eq_some_iff.mp hf1' with ⟨o1, hf1, _⟩
        cases hr0 : st.c0.requested <;> cases hr1 : st.c1.requested <;> simp_all
      · simp only [G2State.toDef3AndIdeal, G2ClientState.toDef3, runWith_norm, pmf_norm]

private lemma g1OnG2_map_idealPVFull [DecidableEq Context] (prefixOfKey : Key → Prefix)
    (R : VoleOracles Key ComDigest Salt Context Target Nullifier →
      RedeemInstance PK Context Challenge Nullifier →
      Prefix × RedeemWitness Key Preimage ComDigest Salt → Bool)
    (hR : ∀ O x w, R O x w = true ↔ (p.vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key)
    (b : Bool) (key₀ key₁ : Key)
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) :
    let O := (patchTables key₀ key₁ tA tH).toVoleOracles
    (ProbOracleComp.runWith (g1OnG2Handler p maxCtr Sim tA tH b key₀ key₁) A
        (G2State.init Sim.init)).map
          (fun (r, st) => (r, (⟨st.simState,
            st.provedOwners.map fun h => prefixOfKey (if h then key₁ else key₀),
            st.guesses⟩ : VoleVitH.IdealPVState SimState Prefix))) =
      VoleVitH.idealPVFull (R O)
        Sim (romDef3ToPV p O prefixOfKey b key₀ key₁ A) := by
  intro O
  let cHon : Bool → ComDigest := fun h => tH.com (if h then key₁ else key₀)
  let nfHon : Bool × Context × Fin maxCtr → Nullifier :=
    fun (h, ctx, r) => tH.deriveFin (if h then key₁ else key₀, ctx, r)
  let idealH := VoleVitH.idealPVHandler (R O) Sim
  let fusedH q (di : Def3State (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof) × VoleVitH.IdealPVState SimState Prefix) :=
    (ProbOracleComp.runWith idealH
      (romDef3ChallengerHandler p O prefixOfKey b key₀ key₁ q di.1) di.2).map
        fun ((r, st'), ist') => (r, (st', ist'))
  have hWF : ∀ q (st : G2State SimState PK Context Salt Preimage Key Prefix), st.WellFormed →
      ∀ r st', (r, st') ∈ (g1OnG2Handler p maxCtr Sim tA tH b key₀ key₁ q st).support →
        st'.WellFormed := fun q st hwf r st' hm => by
    rcases q with hq | (k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩) | dq
    all_goals try exact g2Handler_wellFormed p maxCtr Sim tA cHon nfHon b _ st hwf hm
    all_goals
      simp only [g1OnG2Handler, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact hm.2 ▸ hwf
  have hrun := ProbOracleComp.runWith_map_state_of_invariant
    (g1OnG2Handler p maxCtr Sim tA tH b key₀ key₁) fusedH
    (G2State.toDef3AndIdeal prefixOfKey cHon key₀ key₁) G2State.WellFormed hWF
    (fun q st hwf => g1OnG2_step_eq p maxCtr Sim tA tH prefixOfKey R hR b key₀ key₁ q st hwf)
    A (G2State.init Sim.init) ⟨fun _ => by simp [G2State.init], fun _ => rfl, fun _ => rfl⟩
  have hfuse := congrArg (PMF.map (Prod.map Prod.fst id))
    (ProbOracleComp.runWith_run_interpret
      (romDef3ChallengerHandler p O prefixOfKey b key₀ key₁) idealH A Def3State.init
      ⟨Sim.init, [], []⟩)
  simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] at hfuse
  have hproj := congrArg (PMF.map fun x => (x.1, x.2.2)) hrun
  simp only [G2State.toDef3AndIdeal, G2ClientState.toDef3, G2State.init, Option.map_none,
    List.map_nil, PMF.map_comp, Function.comp_def] at hproj
  simpa only [VoleVitH.idealPVFull, romDef3ToPV, idealH, fusedH, G2State.init,
    ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
    hproj.trans hfuse.symm

private lemma g2_closeTo_g1OnG2 [DecidableEq Context] (b : Bool) (key₀ key₁ : Key)
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) :
    CloseTo
      (ProbOracleComp.runWith
        (g2Handler p maxCtr Sim tA
          (fun h => tH.com (if h then key₁ else key₀))
          (fun (h, ctx, ctr) => tH.deriveFin (if h then key₁ else key₀, ctx, ctr)) b)
        A (G2State.init Sim.init))
      (ProbOracleComp.runWith (g1OnG2Handler p maxCtr Sim tA tH b key₀ key₁) A
        (G2State.init Sim.init))
      ((ProbOracleComp.runWith
        (g2Handler p maxCtr Sim tA
          (fun h => tH.com (if h then key₁ else key₀))
          (fun (h, ctx, ctr) => tH.deriveFin (if h then key₁ else key₀, ctx, ctr)) b)
        A (G2State.init Sim.init)).toOuterMeasure
        {y | key₀ ∈ y.2.queriedKeys ∨ key₁ ∈ y.2.queriedKeys}) := by
  refine ProbOracleComp.closeTo_runWith_of_untilBad_inv _ _ G2State.WellFormed
    (fun st => key₀ ∈ st.queriedKeys ∨ key₁ ∈ st.queriedKeys)
    (fun q st hwf _ _ _ hm _ => g2Handler_wellFormed p maxCtr Sim tA _ _ b q st hwf hm)
    (fun q st hbad x hx => hbad.imp
      (g2Handler_queriedKeys_mono p maxCtr Sim tA _ _ b q st hx)
      (g2Handler_queriedKeys_mono p maxCtr Sim tA _ _ b q st hx))
    (fun q st _ _ a st' hnb' => ?_) A
    ⟨fun _ => by simp [G2State.init], fun _ => rfl, fun _ => rfl⟩ (by simp [G2State.init])
  rcases q with hq | (eq | dq)
  · rfl
  · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩
    · by_cases hk : k = key₀ ∨ k = key₁
      · have hne : st' ≠ { st with queriedKeys := k :: st.queriedKeys } := fun h =>
          hnb' (by
            rw [h]
            rcases hk with rfl | rfl <;> simp)
        simp [g2Handler, g1OnG2Handler, hne]
      · simp [g2Handler, g1OnG2Handler, patchTables, RomDef3OracleTables.toVoleOracles, hk]
    · rfl
    · by_cases hk : k = key₀ ∨ k = key₁
      · have hne : st' ≠ { st with queriedKeys := k :: st.queriedKeys } := fun h =>
          hnb' (by
            rw [h]
            rcases hk with rfl | rfl <;> simp)
        simp [g2Handler, g1OnG2Handler, hne]
      · simp only [g2Handler, g1OnG2Handler, patchTables, RomDef3OracleTables.toVoleOracles, hk,
          ↓reduceIte]
  · rfl

end G1Coupling

/-! ### Key-guessing and prefix-hit union bounds over uniform `(key₀, key₁)` -/

private lemma toOuterMeasure_uniform_map_singleton {α β : Type*} [Fintype β] [Nonempty β]
    {μ : PMF α} {f : α → β} (hf : μ.map f = PMF.uniformOfFintype β) (k : β) :
    μ.toOuterMeasure {a | f a = k} ≤ (Fintype.card β : ℝ≥0∞)⁻¹ := by
  have h : (μ.map f).toOuterMeasure {k} = (Fintype.card β : ℝ≥0∞)⁻¹ := by
    rw [hf, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  rw [PMF.toOuterMeasure_map_apply] at h
  exact h.le

private lemma tsum_mul_toOuterMeasure_comm {α β : Type*} (μ : PMF α) (ν : PMF β)
    (P : α → β → Prop) :
    (∑' a, μ a * ν.toOuterMeasure {b | P a b}) = ∑' b, ν b * μ.toOuterMeasure {a | P a b} := by
  simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  by_cases h : P a b <;> simp [Set.indicator, h, mul_comm]

private lemma keys_bad_bound [Fintype Key] [Nonempty Key] (qCom qDerive : ℕ) (qs : List Key)
    (hqs : qs.length ≤ qCom + qDerive) :
    (PMF.uniformOfFintype (Key × Key)).toOuterMeasure
        {kk | kk.1 = kk.2 ∨ kk.1 ∈ qs ∨ kk.2 ∈ qs} ≤
      ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
  have hEq : (PMF.uniformOfFintype (Key × Key)).toOuterMeasure {kk | kk.1 = kk.2} ≤
      (Fintype.card Key : ℝ≥0∞)⁻¹ := by
    rw [← PMF.uniformOfFintype_prod, PMF.toOuterMeasure_bind_apply]
    refine le_of_eq ?_
    calc ∑' k0 : Key, PMF.uniformOfFintype Key k0 *
            ((PMF.uniformOfFintype Key).map fun k1 => (k0, k1)).toOuterMeasure {kk | kk.1 = kk.2}
        = ∑' k0 : Key, PMF.uniformOfFintype Key k0 * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
          refine tsum_congr fun k0 => congrArg _ ?_
          rw [PMF.toOuterMeasure_map_apply,
            show ((fun k1 : Key => (k0, k1)) ⁻¹' {kk | kk.1 = kk.2}) = {k0} from by
              ext k1
              simp [eq_comm],
            PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      _ = (Fintype.card Key : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hMem1 := Probability.PMF.toOuterMeasure_mem_list_le (PMF.uniformOfFintype (Key × Key))
    Prod.fst (toOuterMeasure_uniform_map_singleton
      (Probability.PMF.uniformOfFintype_prod_map_fst (α := Key) (β := Key))) qs
  have hMem2 := Probability.PMF.toOuterMeasure_mem_list_le (PMF.uniformOfFintype (Key × Key))
    Prod.snd (toOuterMeasure_uniform_map_singleton
      (Probability.PMF.uniformOfFintype_prod_map_snd (α := Key) (β := Key))) qs
  calc (PMF.uniformOfFintype (Key × Key)).toOuterMeasure
        ({kk | kk.1 = kk.2} ∪ ({kk | kk.1 ∈ qs} ∪ {kk | kk.2 ∈ qs}))
      ≤ (PMF.uniformOfFintype (Key × Key)).toOuterMeasure {kk | kk.1 = kk.2} +
          ((PMF.uniformOfFintype (Key × Key)).toOuterMeasure {kk | kk.1 ∈ qs} +
            (PMF.uniformOfFintype (Key × Key)).toOuterMeasure {kk | kk.2 ∈ qs}) :=
        (MeasureTheory.measure_union_le _ _).trans
          (add_le_add le_rfl (MeasureTheory.measure_union_le _ _))
    _ ≤ (Fintype.card Key : ℝ≥0∞)⁻¹ +
          ((qs.length : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ +
            (qs.length : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹) :=
        add_le_add hEq (add_le_add hMem1 hMem2)
    _ = ((1 + 2 * qs.length : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
        push_cast
        ring
    _ ≤ ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le

private lemma keys_hit_bound [Fintype Key] [Nonempty Key] [Fintype Prefix] [Nonempty Prefix]
    (prefixOfKey : Key → Prefix)
    (hPreBal : ∀ wHat : Prefix,
      Nat.card {k : Key // prefixOfKey k = wHat} * Fintype.card Prefix ≤ Fintype.card Key)
    (qH' : ℕ) (guesses : List (ℕ × Prefix)) (owners : List ClientId) (hlen : guesses.length ≤ qH') :
    (PMF.uniformOfFintype (Key × Key)).toOuterMeasure
        {kk | VoleVitH.PrefixHit (owners.map fun h => prefixOfKey (if h then kk.2 else kk.1))
          guesses} ≤
      (qH' : ℝ≥0∞) * (Fintype.card Prefix : ℝ≥0∞)⁻¹ := by
  classical
  have hPreENN : ∀ wHat : Prefix,
      (PMF.uniformOfFintype Key).toOuterMeasure {k | prefixOfKey k = wHat} ≤
        (Fintype.card Prefix : ℝ≥0∞)⁻¹ := fun wHat => by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hle : ((Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card : ℝ≥0∞) *
        (Fintype.card Prefix : ℝ≥0∞) ≤ (Fintype.card Key : ℝ≥0∞) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact_mod_cast hPreBal wHat
    calc _ = ((Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card : ℝ≥0∞) *
            (Fintype.card Prefix : ℝ≥0∞) * (Fintype.card Prefix : ℝ≥0∞)⁻¹ *
            (Fintype.card Key : ℝ≥0∞)⁻¹ := by
          rw [mul_assoc ((Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card : ℝ≥0∞),
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _), mul_one]
      _ ≤ (Fintype.card Key : ℝ≥0∞) * (Fintype.card Prefix : ℝ≥0∞)⁻¹ *
            (Fintype.card Key : ℝ≥0∞)⁻¹ := by gcongr
      _ = (Fintype.card Prefix : ℝ≥0∞)⁻¹ := by
          rw [mul_right_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), one_mul]
  rw [show {kk : Key × Key | VoleVitH.PrefixHit
        (owners.map fun h => prefixOfKey (if h then kk.2 else kk.1)) guesses} =
      {kk | guesses.any (fun g => decide ((owners.map fun h =>
        prefixOfKey (if h then kk.2 else kk.1))[g.1]? = some g.2)) = true} from by
      ext kk
      simp [VoleVitH.PrefixHit]]
  refine (Probability.PMF.toOuterMeasure_any_le (PMF.uniformOfFintype (Key × Key)) guesses _
    fun ⟨i, wHat⟩ _ => ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) zero_le)
  cases ho : owners[i]? with
  | none =>
    rw [show {kk : Key × Key | decide ((owners.map fun h =>
        prefixOfKey (if h then kk.2 else kk.1))[i]? = some wHat) = true} = ∅ from by
      ext kk
      simp [ho]]
    simp
  | some h =>
    rw [show {kk : Key × Key | decide ((owners.map fun h' =>
        prefixOfKey (if h' then kk.2 else kk.1))[i]? = some wHat) = true} =
        {kk | prefixOfKey (if h then kk.2 else kk.1) = wHat} from by
      ext kk
      simp [ho]]
    have hb := hPreENN wHat
    cases h
    · rwa [← Probability.PMF.uniformOfFintype_prod_map_fst (α := Key) (β := Key),
        PMF.toOuterMeasure_map_apply] at hb
    · rwa [← Probability.PMF.uniformOfFintype_prod_map_snd (α := Key) (β := Key),
        PMF.toOuterMeasure_map_apply] at hb

/-! ### Hop `G_1 → G_2` combining coupling and union bounds -/

section G1ToG2AndHeadline

variable [DecidableEq PK] [DecidableEq Context] [DecidableEq Target]
  [Fintype Key] [DecidableEq Key] [Nonempty Key]
  [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
  [Fintype Salt] [DecidableEq Salt] [Fintype Context]
  [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
  [Inhabited Nullifier] [Fintype Prefix] [Nonempty Prefix]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof HQ HOut) (maxCtr : ℕ)
  (Sim : VoleVitH.PrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ
    (fun _ => HOut) SimState)
  (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
    Proof HQ HOut)
  (prefixOfKey : Key → Prefix)
  (hPreBal : ∀ wHat : Prefix,
    Nat.card {k : Key // prefixOfKey k = wHat} * Fintype.card Prefix ≤ Fintype.card Key)
  {qH' qCom qDerive : ℕ}
  (hH : IsCostBounded (Sum.elim (fun _ => 0) romDef3HCost) A qH')
  (hCom : IsCostBounded (Sum.elim (fun _ => 0) romDef3ComCost) A qCom)
  (hDerive : IsCostBounded (Sum.elim (fun _ => 0) romDef3DeriveCost) A qDerive)
  (R : VoleOracles Key ComDigest Salt Context Target Nullifier →
    RedeemInstance PK Context Challenge Nullifier →
    Prefix × RedeemWitness Key Preimage ComDigest Salt → Bool)
  (hR : ∀ O x w, R O x w = true ↔ (p.vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key)

include hPreBal hH hCom hDerive hR

private lemma g1_to_g2_bounds (b : Bool) :
    (Game.advantage (g1WorldGame p maxCtr prefixOfKey Sim A b R)
        (g2Game p maxCtr Sim A b) : ℝ) ≤
        ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ) / (Fintype.card Key : ℝ) ∧
      g1HitProb p maxCtr prefixOfKey Sim A b R ≤
        (qH' : ℝ) / (Fintype.card Prefix : ℝ) +
          ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ) / (Fintype.card Key : ℝ) := by
  let badVal : ℝ≥0∞ := ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹
  let liftIdeal (kk : Key × Key) (y : Bool × G2State SimState PK Context Salt Preimage Key Prefix) :
      Bool × VoleVitH.IdealPVState SimState Prefix :=
    (y.1, ⟨y.2.simState, y.2.provedOwners.map fun h => prefixOfKey (if h then kk.2 else kk.1),
      y.2.guesses⟩)
  let g1Joint (kk : Key × Key) : PMF (Bool × VoleVitH.IdealPVState SimState Prefix) :=
    (ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier maxCtr)).bind
      fun tA => (ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier
        maxCtr)).bind fun tH => VoleVitH.idealPVFull (R (patchTables kk.1 kk.2 tA tH).toVoleOracles)
        Sim (romDef3ToPV p (patchTables kk.1 kk.2 tA tH).toVoleOracles prefixOfKey b kk.1 kk.2 A)
  have hG1Eq : g1IdealFull p maxCtr prefixOfKey Sim A b R =
      (PMF.uniformOfFintype (Key × Key)).bind g1Joint := by
    have hsw : g1IdealFull p maxCtr prefixOfKey Sim A b R =
        (PMF.uniformOfFintype Key).bind fun k0 => (PMF.uniformOfFintype Key).bind fun k1 =>
          (ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier
            maxCtr)).bind fun tbl => VoleVitH.idealPVFull (R tbl.toVoleOracles)
            Sim (romDef3ToPV p tbl.toVoleOracles prefixOfKey b k0 k1 A) := by
      unfold g1IdealFull
      pmf_swap
    rw [hsw]
    simp only [g1Joint, ← PMF.uniformOfFintype_prod, pmf_norm]
    refine congrArg _ (funext fun k0 => congrArg _ (funext fun k1 => ?_))
    conv_lhs => rw [← eval_patchTables_eq k0 k1 maxCtr]
    simp only [pmf_norm]
  have hAvg : ∀ (P : Key × Key → Bool × G2State SimState PK Context Salt Preimage Key Prefix → Prop)
      (B : ℝ≥0∞), (∀ y ∈ (g2Run p maxCtr Sim A b).support,
        (PMF.uniformOfFintype (Key × Key)).toOuterMeasure {kk | P kk y} ≤ B) →
      ∑' kk : Key × Key, PMF.uniformOfFintype (Key × Key) kk *
        (g2Run p maxCtr Sim A b).toOuterMeasure {y | P kk y} ≤ B := fun P B hB => by
    rw [tsum_mul_toOuterMeasure_comm (PMF.uniformOfFintype (Key × Key)) (g2Run p maxCtr Sim A b) P]
    refine (tsum_le_tsum fun y => ?_).trans_eq
      (by rw [ENNReal.tsum_mul_right, (g2Run p maxCtr Sim A b).tsum_coe, one_mul])
    by_cases hy : y ∈ (g2Run p maxCtr Sim A b).support
    · exact mul_le_mul_of_nonneg_left (hB y hy) zero_le
    · simp only [PMF.mem_support_iff, not_not] at hy
      simp [hy]
  have hCloseKK : ∀ kk : Key × Key,
      CloseTo ((g2Run p maxCtr Sim A b).map (liftIdeal kk)) (g1Joint kk)
        ((g2Run p maxCtr Sim A b).toOuterMeasure
          {y | kk.1 = kk.2 ∨ kk.1 ∈ y.2.queriedKeys ∨ kk.2 ∈ y.2.queriedKeys}) := fun kk => by
    by_cases hne : kk.1 = kk.2
    · rw [show {y : Bool × G2State SimState PK Context Salt Preimage Key Prefix |
          kk.1 = kk.2 ∨ kk.1 ∈ y.2.queriedKeys ∨ kk.2 ∈ y.2.queriedKeys} = Set.univ from by
            ext y
            simp [hne], PMF.toOuterMeasure_apply]
      intro E
      exact (Probability.PMF.toOuterMeasure_le_one _ E).trans (by simp [PMF.tsum_coe])
    · rw [← g2Run_eq_bind_tH p maxCtr Sim A b hne]
      simp only [g1Joint, PMF.map_bind, PMF.toOuterMeasure_bind_apply]
      refine CloseTo.bind_right_tsum _ fun tA _ => CloseTo.bind_right_tsum _ fun tH _ => ?_
      have hc := (g2_closeTo_g1OnG2 p maxCtr Sim tA tH b kk.1 kk.2 A).map (liftIdeal kk)
      rw [g1OnG2_map_idealPVFull p maxCtr Sim tA tH prefixOfKey R hR b kk.1 kk.2 A] at hc
      exact hc.mono (MeasureTheory.OuterMeasure.mono _ fun y hy => Or.inr hy)
  have hCloseFull : CloseTo ((PMF.uniformOfFintype (Key × Key)).bind fun kk =>
      (g2Run p maxCtr Sim A b).map (liftIdeal kk))
      (g1IdealFull p maxCtr prefixOfKey Sim A b R) badVal := by
    rw [hG1Eq]
    exact (CloseTo.bind_right_tsum _ fun kk _ => hCloseKK kk).mono
      (hAvg _ badVal fun y hy => keys_bad_bound qCom qDerive y.2.queriedKeys
        (g2Run_support_bounds p maxCtr Sim A b hH hCom hDerive hy).2)
  have hbadReal : badVal.toReal =
      ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ) / (Fintype.card Key : ℝ) := by
    dsimp only [badVal]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]
  constructor
  · have hCloseGame :
        CloseTo (g2Game p maxCtr Sim A b)
          (g1WorldGame p maxCtr prefixOfKey Sim A b R) badVal := by
      have hm := hCloseFull.map Prod.fst
      have hfst : ((PMF.uniformOfFintype (Key × Key)).bind fun kk =>
          (g2Run p maxCtr Sim A b).map (liftIdeal kk)).map Prod.fst = g2Game p maxCtr Sim A b := by
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, liftIdeal, PMF.bind_const, g2Game]
      rwa [hfst] at hm
    rw [← hbadReal]
    exact ENNReal.toReal_mono (by simp [badVal, ENNReal.mul_ne_top])
      (Game.closeTo_iff_coe_advantage_le.mp hCloseGame.symm)
  · have hHitENN : (g1IdealFull p maxCtr prefixOfKey Sim A b R).toOuterMeasure
        {r | VoleVitH.PrefixHit r.2.validPrefixes r.2.guesses} ≤
      (qH' : ℝ≥0∞) * (Fintype.card Prefix : ℝ≥0∞)⁻¹ + badVal := by
      refine (hCloseFull.symm {r | VoleVitH.PrefixHit r.2.validPrefixes r.2.guesses}).trans
        (add_le_add ?_ le_rfl)
      simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
        Set.preimage_ofPred_eq, liftIdeal]
      exact hAvg (fun kk y => VoleVitH.PrefixHit
          (y.2.provedOwners.map fun h => prefixOfKey (if h then kk.2 else kk.1)) y.2.guesses)
        ((qH' : ℝ≥0∞) * (Fintype.card Prefix : ℝ≥0∞)⁻¹) fun y hy =>
          keys_hit_bound prefixOfKey hPreBal qH' y.2.guesses y.2.provedOwners
            (g2Run_support_bounds p maxCtr Sim A b hH hCom hDerive hy).1
    have hHitReal : g1HitProb p maxCtr prefixOfKey Sim A b R ≤
        (qH' : ℝ) * (Fintype.card Prefix : ℝ)⁻¹ + badVal.toReal := by
      unfold g1HitProb
      ennreal_to_real using hHitENN
    rwa [hbadReal, ← div_eq_mul_inv] at hHitReal

/-! ### Headline Theorems (Theorem 2) -/

section HeadlineTheorems

variable [DecidableEq HQ] [Fintype HOut] [Nonempty HOut]
  (hCap : p.maxShowsCap = some maxCtr)
  {qRedeem : ℕ} {ε_zk : ℝ}
  (hZK : ∀ O,
    VoleVitH.SatisfiesPrefixUnpredictableZK (R O)
      (fun x w hc =>
        ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
          ((p.vith O).prove x w.2) hc)
      (memoize fun _ => PMF.uniformOfFintype HOut) [] Sim (qRedeem + 2) qH' ε_zk)
  (hRedeem : IsCostBounded (Sum.elim (fun _ => 0) romDef3RedeemCost) A qRedeem)

include Sim prefixOfKey hCap hZK hRedeem

/-- **Theorem 2 (two-world distinguishing form) for VOLE-IHAT Malicious-Anchor Anonymity
([Katz2026MOLE], Section 3.2):** in the classical random-oracle model for `(Com, Tag, Derive)` and
internal `Π_VitH` oracle `H`, any adversary `A` making at most `qRedeem` regular `redeem` calls,
`qH'` queries to `H`, `qCom` queries to `Com`, and `qDerive` queries to `Derive` has left-vs-right
distinguishing advantage at most
`2 * (ε_zk + qH' / |Prefix| + 2 * (1 + 2 * (qCom + qDerive)) / |Key|)`. -/
theorem voleIhat_anonymity_twoWorld_le :
    (Experiment.advantage (romDef3WorldGame p maxCtr A false)
        (romDef3WorldGame p maxCtr A true) : ℝ) ≤
      2 * (ε_zk + (qH' : ℝ) / (Fintype.card Prefix : ℝ) +
        2 * ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ) / (Fintype.card Key : ℝ)) := by
  have h01F := advantage_romDef3_g1_le p maxCtr prefixOfKey Sim A false R hR hZK hRedeem hH
  have h01T := advantage_romDef3_g1_le p maxCtr prefixOfKey Sim A true R hR hZK hRedeem hH
  have h12F := g1_to_g2_bounds p maxCtr Sim A prefixOfKey hPreBal hH hCom hDerive R hR false
  have h12T := g1_to_g2_bounds p maxCtr Sim A prefixOfKey hPreBal hH hCom hDerive R hR true
  have hsym := g2Game_false_eq_true p maxCtr hCap Sim A
  game_trans [g1WorldGame p maxCtr prefixOfKey Sim A false R, g2Game p maxCtr Sim A false,
    g2Game p maxCtr Sim A true, g1WorldGame p maxCtr prefixOfKey Sim A true R]
    using [h01F, h12F.1, hsym, h12T.1, h01T]
  have hHitF := h12F.2
  have hHitT := h12T.2
  have h2term : (2 : ℝ) * ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ) / (Fintype.card Key : ℝ) =
      ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ) / (Fintype.card Key : ℝ) +
        ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ) / (Fintype.card Key : ℝ) := by ring
  linarith

/-- **Theorem 2 (VOLE-IHAT Malicious-Anchor Anonymity, [Katz2026MOLE], Section 3.2):**
in the classical random-oracle model for `(Com, Tag, Derive)` and internal `Π_VitH` oracle `H`,
any adversary `A` making at most `qRedeem` regular `redeem` calls, `qH'` queries to `H`, `qCom`
queries to `Com`, and `qDerive` queries to `Derive` has bit-guessing Definition 3 anonymity
advantage `|Pr[b' = b] - 1/2|` at most
`ε_zk + qH' / |Prefix| + 2 * (1 + 2 * (qCom + qDerive)) / |Key|`. -/
theorem voleIhat_anonymity_le :
    (Experiment.advantage (Experiment.guessBit (romDef3WorldGame p maxCtr A))
        (ProbComp.uniform Bool) : ℝ) ≤
      ε_zk + (qH' : ℝ) / (Fintype.card Prefix : ℝ) +
        2 * ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ) / (Fintype.card Key : ℝ) := by
  have h2 := voleIhat_anonymity_twoWorld_le p maxCtr Sim A prefixOfKey hPreBal hH hCom hDerive
    R hR hCap hZK hRedeem
  have heq : (Experiment.advantage (romDef3WorldGame p maxCtr A false)
        (romDef3WorldGame p maxCtr A true) : ℝ) =
      2 * (Experiment.advantage (Experiment.guessBit (romDef3WorldGame p maxCtr A))
        (ProbComp.uniform Bool) : ℝ) := by
    have h := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
      (romDef3WorldGame p maxCtr A)
    simp only [Experiment.advantage, Game.guessingAdvantage, ProbComp.eval_uniform] at h ⊢
    exact_mod_cast h
  linarith

/-- **Concrete `2^κ` and `2^128` specialization of Theorem 2 ([Katz2026MOLE], Section 3.2):**
when `|Key| = 2^κ` (`κ ≥ 1`) and `|Prefix| = 2^128`, the bit-guessing Definition 3 anonymity
advantage is at most `ε_zk + qH' / 2^128 + (1 + 2 * (qCom + qDerive)) / 2^(κ - 1)`. -/
theorem voleIhat_anonymity_pow_two_le (κ : ℕ) (hκ : 1 ≤ κ)
    (hCardKey : Fintype.card Key = 2 ^ κ) (hCardPre : Fintype.card Prefix = 2 ^ 128) :
    (Experiment.advantage (Experiment.guessBit (romDef3WorldGame p maxCtr A))
        (ProbComp.uniform Bool) : ℝ) ≤
      ε_zk + (qH' : ℝ) / (2 : ℝ) ^ 128 +
        ((1 + 2 * (qCom + qDerive) : ℕ) : ℝ) / (2 : ℝ) ^ (κ - 1) := by
  refine (voleIhat_anonymity_le p maxCtr Sim A prefixOfKey hPreBal hH hCom hDerive R hR hCap hZK
    hRedeem).trans_eq ?_
  have hpow : (2 : ℝ) ^ κ = 2 * (2 : ℝ) ^ (κ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hκ, pow_succ, mul_comm]
  rw [hCardKey, hCardPre]
  push_cast
  rw [hpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

end HeadlineTheorems

end G1ToG2AndHeadline

end Theorem2Proof

/-! ### Concrete Non-Vacuity Witnesses -/

section NonvacuityWitnesses

/-- Concrete witness-independent `VoleIhatParams` and `PrefixSim` helper for non-vacuity examples
below (proofs return `some ()`, zero `H` queries, zero `PrefixHit` guesses). -/
private def toyAnonParams (Key : Type) :
    VoleIhatParams Unit Unit Unit Unit Key Unit Unit Unit Unit Unit Unit Unit Unit where
  sys := ⟨pure ((), ()), fun _ _ => (), fun _ _ => pure (some ()), fun _ => pure ()⟩
  validPK := fun _ => true
  keyGen_validPK := fun _ _ => rfl
  maxShowsCap := some 2
  maxAnchorsCap := none
  vith := fun O =>
    { rel := RedeemRel (fun _ => true) (some 2) none (fun _ _ => ()) O
      prove := fun _ _ => pure (some ())
      verify := fun _ _ => pure true }
  vith_rel := fun _ _ _ => Iff.rfl

private noncomputable def toyAnonSim (Prefix : Type) :
    VoleVitH.PrefixSim (RedeemInstance Unit Unit Unit Unit) Prefix Unit Unit (fun _ => Unit)
      (List (Unit × Unit)) where
  init := []
  simP := fun _ s => PMF.pure (some (), s)
  simH := fun q s => (memoize (fun _ => PMF.uniformOfFintype Unit) q s).map
    fun (y, s') => ((y, none), s')

private def toyRelBool {Key Prefix : Type} [DecidableEq Prefix] (prefixOfKey : Key → Prefix)
    (_ : VoleOracles Key Unit Unit Unit Unit Unit)
    (x : RedeemInstance Unit Unit Unit Unit)
    (w : Prefix × RedeemWitness Key Unit Unit Unit) : Bool :=
  validPolicyList (fun _ => true) none x.policy &&
    decide (1 ≤ x.bound) && decide (x.bound ≤ 2) &&
    decide (w.2.anchorIdx < x.policy.length) && decide (w.2.ctr < x.bound) &&
    decide (w.1 = prefixOfKey w.2.key)

private lemma toyRelBool_iff {Key Prefix : Type} [DecidableEq Prefix] (prefixOfKey : Key → Prefix)
    (O : VoleOracles Key Unit Unit Unit Unit Unit)
    (x : RedeemInstance Unit Unit Unit Unit)
    (w : Prefix × RedeemWitness Key Unit Unit Unit) :
    toyRelBool prefixOfKey O x w = true ↔
      ((toyAnonParams Key).vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key := by
  unfold toyRelBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, toyAnonParams]
  constructor
  · rintro ⟨⟨⟨⟨⟨hP, h1⟩, h2⟩, hidx⟩, hctr⟩, hpre⟩
    exact ⟨⟨hP, ⟨h1, fun cap hc => by cases hc; exact h2⟩, hidx, hctr, rfl, rfl, rfl⟩, hpre⟩
  · rintro ⟨⟨hP, ⟨h1, h2⟩, hidx, hctr, _, _, _⟩, hpre⟩
    exact ⟨⟨⟨⟨⟨hP, h1⟩, h2 2 rfl⟩, hidx⟩, hctr⟩, hpre⟩

private lemma toyAnon_satisfiesZK {Key Prefix : Type}
    (R : VoleOracles Key Unit Unit Unit Unit Unit →
      RedeemInstance Unit Unit Unit Unit →
      Prefix × RedeemWitness Key Unit Unit Unit → Bool)
    (O : VoleOracles Key Unit Unit Unit Unit Unit) (qP qH : ℕ) :
    VoleVitH.SatisfiesPrefixUnpredictableZK (R O)
      (fun x w hc =>
        ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Unit)
          (((toyAnonParams Key).vith O).prove x w.2) hc)
      (memoize fun _ => PMF.uniformOfFintype Unit) [] (toyAnonSim Prefix) qP qH 0 := by
  intro prog _ _
  have heq :
      VoleVitH.realPVGame (R O)
        (fun x w hc =>
          ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Unit)
            (((toyAnonParams Key).vith O).prove x w.2) hc)
        (memoize fun _ => PMF.uniformOfFintype Unit) [] prog =
      VoleVitH.idealPVGame (R O) (toyAnonSim Prefix) prog := by
    have hmap := congrArg (PMF.map Prod.fst)
      (ProbOracleComp.runWith_map_state
        (VoleVitH.idealPVHandler (R O) (toyAnonSim Prefix))
        (VoleVitH.realPVHandler (R O)
          (fun x w hc =>
            ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Unit)
              (((toyAnonParams Key).vith O).prove x w.2) hc)
          (memoize fun _ => PMF.uniformOfFintype Unit))
        VoleVitH.IdealPVState.sim
        (fun q st => by
          rcases q with ⟨x, w⟩ | hq
          · simp only [VoleVitH.idealPVHandler, VoleVitH.realPVHandler, toyAnonSim, toyAnonParams]
            split_ifs <;> simp [runWith_norm, pmf_norm]
          · simp only [VoleVitH.idealPVHandler, VoleVitH.realPVHandler, toyAnonSim, PMF.map_comp,
              Function.comp_def]
            exact PMF.map_id _)
        prog ⟨[], [], []⟩)
    simpa only [VoleVitH.realPVGame, VoleVitH.idealPVGame, VoleVitH.idealPVFull, toyAnonSim,
      PMF.map_comp, Function.comp_def] using hmap.symm
  rw [heq, Game.advantage_self, NNReal.coe_zero, zero_add]
  exact ENNReal.toReal_nonneg

private lemma toy_query_cost_zero {Key : Type}
    {cost : RomDef3Query Unit Unit Unit Key Unit Unit Unit Unit Unit Unit Unit → ℕ}
    {q : RomDef3Query Unit Unit Unit Key Unit Unit Unit Unit Unit Unit Unit} (hq : cost q = 0) :
    IsCostBounded (Sum.elim (fun _ => 0) cost)
      (ProbOracleComp.query
        (spec := romDef3Reply Unit Unit Unit Unit Key Unit Unit Unit Unit Unit Unit Unit Unit) q)
      0 :=
  (ProbOracleComp.isCostBounded_query cost q).mono (by simp [hq])

/-- Concrete non-vacuity witness instantiating `voleIhat_anonymity_le` and
`voleIhat_anonymity_twoWorld_le` over `Key = Fin 8`, `Prefix = Fin 4`, `maxCtr = 2` with a
challenge-issuing adversary and concrete anonymity bound `2 / 8 < 1`. -/
private example :
    ∃ (p : VoleIhatParams Unit Unit Unit Unit (Fin 8) Unit Unit Unit Unit Unit Unit Unit Unit)
      (A : RomDef3Adversary Unit Unit Unit Unit (Fin 8) Unit Unit Unit Unit Unit Unit Unit Unit),
      (Experiment.advantage (Experiment.guessBit (romDef3WorldGame p 2 A))
          (ProbComp.uniform Bool) : ℝ) ≤
        0 + (0 : ℝ) / (Fintype.card (Fin 4) : ℝ) +
          2 * ((1 + 2 * (0 + 0) : ℕ) : ℝ) / (Fintype.card (Fin 8) : ℝ) ∧
      (0 : ℝ) + (0 : ℝ) / (Fintype.card (Fin 4) : ℝ) +
          2 * ((1 + 2 * (0 + 0) : ℕ) : ℝ) / (Fintype.card (Fin 8) : ℝ) < 1 := by
  let A : ProbOracleComp
      (romDef3Reply Unit Unit Unit Unit (Fin 8) Unit Unit Unit Unit Unit Unit Unit Unit) Bool := do
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.setCtxIss ())))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.request false ())))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.request true ())))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.finalize false ((), ()))))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.finalize true ((), ()))))
    let res ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.challenge ⟨0, 1, [()], (), (), 2⟩)))
    return res.isSome
  let prefixOfKey : Fin 8 → Fin 4 := fun k => ⟨k.val / 2, by omega⟩
  have hPreBal : ∀ wHat : Fin 4,
      Nat.card {k : Fin 8 // prefixOfKey k = wHat} * Fintype.card (Fin 4) ≤
        Fintype.card (Fin 8) := fun wHat => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert wHat
    decide
  have hCostZero : ∀ (cost : RomDef3Query Unit Unit Unit (Fin 8) Unit Unit Unit Unit Unit Unit
        Unit → ℕ),
      cost (.inr (.inr (.setCtxIss ()))) = 0 → cost (.inr (.inr (.request false ()))) = 0 →
      cost (.inr (.inr (.request true ()))) = 0 →
      cost (.inr (.inr (.finalize false ((), ())))) = 0 →
      cost (.inr (.inr (.finalize true ((), ())))) = 0 →
      cost (.inr (.inr (.challenge ⟨0, 1, [()], (), (), 2⟩))) = 0 →
      IsCostBounded (Sum.elim (fun _ => 0) cost) A 0 :=
    fun _ h1 h2 h3 h4 h5 h6 =>
      (toy_query_cost_zero h1).bind fun _ => (toy_query_cost_zero h2).bind fun _ =>
        (toy_query_cost_zero h3).bind fun _ => (toy_query_cost_zero h4).bind fun _ =>
          (toy_query_cost_zero h5).bind fun _ => (toy_query_cost_zero h6).bind fun _ => .pure _ 0
  refine ⟨toyAnonParams (Fin 8), A, ?_, ?_⟩
  · simpa only [Nat.cast_zero] using
      voleIhat_anonymity_le (toyAnonParams (Fin 8)) 2 (toyAnonSim (Fin 4)) A prefixOfKey hPreBal
        (hCostZero romDef3HCost rfl rfl rfl rfl rfl rfl)
        (hCostZero romDef3ComCost rfl rfl rfl rfl rfl rfl)
        (hCostZero romDef3DeriveCost rfl rfl rfl rfl rfl rfl)
        (toyRelBool prefixOfKey) (toyRelBool_iff prefixOfKey)
        rfl (fun O => toyAnon_satisfiesZK (toyRelBool prefixOfKey) O 2 0)
        (hCostZero romDef3RedeemCost rfl rfl rfl rfl rfl rfl)
  · norm_num

/-- Concrete non-vacuity witness instantiating `voleIhat_anonymity_pow_two_le` at `κ = 130`,
`|Key| = 2^130`, `|Prefix| = 2^128` (`Key = Fin (2^128) × Fin 4`, `prefixOfKey = Prod.fst`),
achieving the concrete bound `1 / 2^129 < 1`. -/
private example :
    ∃ (p : VoleIhatParams Unit Unit Unit Unit (Fin (2 ^ 128) × Fin 4) Unit Unit Unit Unit Unit Unit
        Unit Unit)
      (A : RomDef3Adversary Unit Unit Unit Unit (Fin (2 ^ 128) × Fin 4) Unit Unit Unit Unit Unit
        Unit Unit Unit),
      (Experiment.advantage (Experiment.guessBit (romDef3WorldGame p 2 A))
          (ProbComp.uniform Bool) : ℝ) ≤
        0 + (0 : ℝ) / (2 : ℝ) ^ 128 + ((1 + 2 * (0 + 0) : ℕ) : ℝ) / (2 : ℝ) ^ (130 - 1) ∧
      (0 : ℝ) + (0 : ℝ) / (2 : ℝ) ^ 128 +
          ((1 + 2 * (0 + 0) : ℕ) : ℝ) / (2 : ℝ) ^ (130 - 1) < 1 := by
  let A : ProbOracleComp
      (romDef3Reply Unit Unit Unit Unit (Fin (2 ^ 128) × Fin 4) Unit Unit Unit Unit Unit Unit Unit
        Unit) Bool := do
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.setCtxIss ())))
    return true
  have hCardKey : Fintype.card (Fin (2 ^ 128) × Fin 4) = 2 ^ 130 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hCardPre : Fintype.card (Fin (2 ^ 128)) = 2 ^ 128 := Fintype.card_fin _
  have hPreBal : ∀ wHat : Fin (2 ^ 128),
      Nat.card {k : Fin (2 ^ 128) × Fin 4 // k.1 = wHat} *
        Fintype.card (Fin (2 ^ 128)) ≤ Fintype.card (Fin (2 ^ 128) × Fin 4) := fun wHat => by
    have heq : {k : Fin (2 ^ 128) × Fin 4 // k.1 = wHat} ≃ Fin 4 :=
      { toFun := fun k => k.val.2
        invFun := fun j => ⟨(wHat, j), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ => by
          cases h
          rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hCostZero : ∀ (cost : RomDef3Query Unit Unit Unit (Fin (2 ^ 128) × Fin 4) Unit Unit Unit Unit
        Unit Unit Unit → ℕ),
      cost (.inr (.inr (.setCtxIss ()))) = 0 →
      IsCostBounded (Sum.elim (fun _ => 0) cost) A 0 :=
    fun _ h0 => (toy_query_cost_zero h0).bind fun _ => .pure _ 0
  refine ⟨toyAnonParams (Fin (2 ^ 128) × Fin 4), A, ?_, ?_⟩
  · simpa only [Nat.cast_zero] using
      voleIhat_anonymity_pow_two_le (toyAnonParams (Fin (2 ^ 128) × Fin 4)) 2
        (toyAnonSim (Fin (2 ^ 128))) A Prod.fst hPreBal
        (hCostZero romDef3HCost rfl)
        (hCostZero romDef3ComCost rfl)
        (hCostZero romDef3DeriveCost rfl)
        (toyRelBool Prod.fst) (toyRelBool_iff Prod.fst)
        rfl (fun O => toyAnon_satisfiesZK (toyRelBool Prod.fst) O 2 0)
        (hCostZero romDef3RedeemCost rfl)
        130 (by norm_num) hCardKey hCardPre
  · norm_num

end NonvacuityWitnesses

end Cslib.Crypto.AnonymousToken.VoleIHAT
