/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# PVW08 Dual-Mode DDH UC Oblivious Transfer: Corrupted-Sender Simulation (`0 ∈ C`)

Proves statistical simulation (`advantage_pvwOT_corruptSender_le`) for the concrete
`PrimeOrderGroupFamily.sampleExp`-sampled protocol `pvwOTProtocol` (a shifted-key variant of the
dual-mode DDH cryptosystem of [PeikertVaikuntanathanWaters2008], Sections 3–5) against `fot Bool`
with unified simulator `pvwOTSim` and the dummy adversary whenever sender `0` is corrupted
(`0 ∈ C`, covering `C = {0}` and `C = {0, 1}`), in the single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293).

In Decryption Mode `(α • g, y • g, (α * y) • g)`, the ideal-sampling simulator posts
`(w • g, w • h)` for uniform `w ← ZMod q` and holds the dual decryption trapdoor `(w, w - y)`.
Since `r ↦ r + b * y` is a bijection on `ZMod q`, `(w • g, w • h)` matches `pvwChoosePK crs b r`,
and dual-trapdoor extraction recovers the exact bit an honest receiver with `r = w - b * y` outputs
on **any** adversarial ciphertext `ct : PVWSendMsg` (including non-canonical words). Replacing
`sampleExp` with exact uniform exponents on both sides yields exact `0` error for `C = {0, 1}` and
at most `2 / 2 ^ κ` for `C = {0}`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_pvwOT_corruptSender_le`: statistical simulation bound
  (`0` when `C = {0, 1}`, `2 / 2 ^ κ` when `C = {0}`) for every `C` with `0 ∈ C` and any (even
  unbounded) environment `Z`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (dual-mode cryptosystems, generic UC
  OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability PVWOTInternal
open scoped NNReal

/-- **Dual-trapdoor extraction (Decryption Mode):** for `w = if b then r + y else r` in `ZMod q`,
extracting branch `false` with `w.val` and branch `true` with `(w.val + q - y.val) % q` matches
decrypting branch `b` with `r.val` on **any** `ct : PVWSendMsg` (including non-canonical words). -/
private theorem pvw_dual_trapdoor_extract (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (y r : ZMod (F.order desc)) (b : Bool) (ct : PVWSendMsg) :
    let q := F.order desc
    let w : ZMod q := if b then r + y else r
    let msgs : OTMessages Bool :=
      { m₀ := pvwDecrypt F desc false w.val ct
        m₁ := pvwDecrypt F desc true ((w.val + q - y.val) % q) ct }
    msgs.select b = pvwDecrypt F desc b r.val ct := by
  cases b
  · rfl
  · simp only [OTMessages.select, ↓reduceIte]
    rw [← ZMod.val_sub_eq_mod (r + y) y, add_sub_cancel_right]

private def pvwExtractMsgs (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (y w : ZMod (F.order desc)) (ct : PVWSendMsg) : OTMessages Bool :=
  { m₀ := pvwDecrypt F desc false w.val ct
    m₁ := pvwDecrypt F desc true ((w.val + F.order desc - y.val) % F.order desc) ct }

private theorem pvwExtractMsgs_select (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (y w : ZMod (F.order desc)) (b : Bool) (ct : PVWSendMsg) :
    (pvwExtractMsgs F desc y w ct).select b =
      pvwDecrypt F desc b (if b then w - y else w).val ct := by
  have h := pvw_dual_trapdoor_extract F desc y (if b then w - y else w) b ct
  cases b <;>
    simp only [pvwExtractMsgs, Bool.false_eq_true, ↓reduceIte, sub_add_cancel] at h ⊢ <;>
    exact h

/-! ### Kernel intertwining for `0 ∈ C` -/

private def decPK (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α w : ZMod (F.order desc)) : PVWRecvMsg :=
  { a := F.encode desc (w • F.generator desc)
    b := F.encode desc ((α * w) • F.generator desc) }

private theorem decPK_eq_smul (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α w : ZMod (F.order desc)) :
    ({ a := F.smul (desc, w.val, F.encode desc (F.generator desc))
       b := F.smul (desc, (w.val * α.val) % F.order desc, F.encode desc (F.generator desc)) } :
      PVWRecvMsg) = decPK F desc α w := by
  simp only [decPK, F.smul_encode, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]

private theorem pvwClampRecvMsg_decPK (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α w : ZMod (F.order desc)) :
    pvwClampRecvMsg (F.elemLenBound desc) (decPK F desc α w) = decPK F desc α w := by
  simp only [pvwClampRecvMsg, decPK, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]

private def simInitDec (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) : PVWSimState :=
  { crs := pvwCRSOfExponents F desc α y (α * y), alpha := α.val, y := y.val }

private structure CSInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (C : Finset (Fin 2)) (s : PVWSimState × OTState Bool) : Prop where
  hcrs : s.1.crs = pvwCRSOfExponents F desc α y (α * y)
  halpha : s.1.alpha = α.val
  hy : s.1.y = y.val
  hct : s.1.simCT = none
  hdone : s.1.recDone = (s.2.delivered || s.2.aborted)
  hdel : s.2.delivered = true →
    s.2.senderMsgs.isSome ∧ s.2.receiverChoice.isSome ∧ s.2.aborted = false ∧ s.1.simPK.isSome
  hab : s.2.aborted = true → s.2.delivered = false
  hmsg : s.2.senderMsgs.isSome → s.2.delivered = true
  hpk : match s.1.simPK with
    | none => True
    | some sp =>
      sp.trap < F.order desc ∧ s.2.receiverChoice.isSome ∧
        sp.pk = decPK F desc α (sp.trap : ZMod (F.order desc))
  hcor1 : (1 : Fin 2) ∈ C → s.1.simPK = none ∧ s.1.recDone = false ∧ s.2 = {}

private theorem CSInv.init (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (C : Finset (Fin 2)) :
    CSInv F desc α y C (simInitDec F desc α y, {}) where
  hcrs := rfl; halpha := rfl; hy := rfl; hct := rfl; hdone := rfl
  hdel h := Bool.noConfusion h; hab h := Bool.noConfusion h; hmsg h := Bool.noConfusion h
  hpk := trivial; hcor1 _ := ⟨rfl, rfl, rfl⟩

private theorem CSInv.sanitize {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {C : Finset (Fin 2)} {stS : PVWSimState} {fSt : OTState Bool}
    (h : CSInv F desc α y C (stS, fSt)) :
    sanitizePVWSimState (F.elemLenBound desc) (F.order desc) stS = stS := by
  have hcrs := h.hcrs; have halpha := h.halpha; have hy := h.hy
  have hct := h.hct; have hpk := h.hpk
  rcases stS with ⟨crs, a, yv, _ | ⟨pk, tr⟩, _ | ct, rd⟩
  · dsimp only at hcrs halpha hy
    simp only [sanitizePVWSimState, hcrs, halpha, hy, pvwClampCRS_ofExponents,
      Nat.mod_eq_of_lt (ZMod.val_lt _), Option.map_none]
  · exact absurd hct (by simp)
  · dsimp only at hcrs halpha hy hpk
    simp only [sanitizePVWSimState, hcrs, halpha, hy, pvwClampCRS_ofExponents,
      Nat.mod_eq_of_lt (ZMod.val_lt _), Option.map_some, Option.map_none,
      hpk.2.2, pvwClampRecvMsg_decPK, Nat.mod_eq_of_lt hpk.1]
  · exact absurd hct (by simp)

private theorem CSInv.out_none {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {C : Finset (Fin 2)} {stS : PVWSimState} {fSt : OTState Bool}
    (h : CSInv F desc α y C (stS, fSt)) (hd : stS.recDone = false) :
    fSt.delivered = false ∧ fSt.aborted = false ∧ fSt.senderMsgs = none ∧
      fSt.receiverOutput = none := by
  obtain ⟨hdel, hab⟩ := Bool.or_eq_false_iff.mp (h.hdone.symm.trans hd)
  dsimp only at hdel hab
  have hmsg : fSt.senderMsgs = none := by
    cases hm : fSt.senderMsgs with
    | none => rfl
    | some _ => have := h.hmsg (by simp [hm]); rw [hdel] at this; cases this
  exact ⟨hdel, hab, hmsg, by simp [OTState.receiverOutput, hdel, hab]⟩

private theorem CSInv.out_some {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {C : Finset (Fin 2)} {stS : PVWSimState} {fSt : OTState Bool}
    (h : CSInv F desc α y C (stS, fSt)) (hd : stS.recDone = true) :
    ∃ o, fSt.receiverOutput = some o :=
  otState_receiverOutput_exists (h.hdone.symm.trans hd) fun hdel =>
    let ⟨hm, hc, hab, _⟩ := h.hdel hdel; ⟨hm, hc, hab⟩

private def realStateCS (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (b : Bool) (w : ZMod (F.order desc))
    (fSt : OTState Bool) : PVWState :=
  { recvChoice := some ⟨b, (if b then w - y else w).val, decPK F desc α w⟩
    recvOut := fSt.receiverOutput }

private noncomputable def csKernel (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) : PVWSimState × OTState Bool → PMF PVWState
  | (stS, fSt) =>
    match fSt.receiverChoice with
    | none => PMF.pure { recvOut := fSt.receiverOutput }
    | some b =>
      match stS.simPK with
      | some sp => PMF.pure (realStateCS F desc α y b (sp.trap : ZMod (F.order desc)) fSt)
      | none => (PMF.uniformOfFintype (ZMod (F.order desc))).map fun w =>
          realStateCS F desc α y b w fSt

private theorem csKernel_recvOut {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {stS : PVWSimState} {fSt : OTState Bool} {st : PVWState}
    (hst : st ∈ (csKernel F desc α y (stS, fSt)).support) :
    st.recvOut = fSt.receiverOutput := by
  dsimp only [csKernel] at hst
  cases hrc : fSt.receiverChoice <;> simp only [hrc] at hst
  · rw [PMF.mem_support_pure_iff] at hst; subst hst; rfl
  · cases hpk : stS.simPK <;> simp only [hpk] at hst
    · rw [PMF.mem_support_map_iff] at hst; rcases hst with ⟨_, _, rfl⟩; rfl
    · rw [PMF.mem_support_pure_iff] at hst; subst hst; rfl

private abbrev CSStepProp (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (α y : ZMod (F.order (d κ)))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState × OTState Bool) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  let crs := pvwCRSOfExponents Fp (d κ) α y (α * y)
  ((csKernel Fp (d κ) α y s).bind fun st => pvwFixedStep F (d κ) crs C q st) =
    (pvwIdealStep F d κ C q s).bind (fun z => (csKernel Fp (d κ) α y z.2).map (z.1, ·)) ∧
    ∀ z ∈ (pvwIdealStep F d κ C q s).support, CSInv Fp (d κ) α y C z.2

private theorem cs_noop {F : DecodablePrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {κ : ℕ} {C : Finset (Fin 2)} {α y : ZMod (F.order (d κ))}
    {q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (r : PVWExecSpec q) {s : PVWSimState × OTState Bool}
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C s)
    (h1 : ∀ st ∈ (csKernel F.toPrimeOrderGroupFamily (d κ) α y s).support,
      pvwFixedStep F (d κ) (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) C q st =
        PMF.pure (r, st))
    (h2 : pvwIdealStep F d κ C q s = PMF.pure (r, s)) :
    CSStepProp F d κ C α y q s := by
  refine ⟨?_, fun z hz => by rw [h2, PMF.mem_support_pure_iff] at hz; cases hz; exact hs⟩
  rw [h2, PMF.pure_bind, ← PMF.bind_pure_comp]
  exact Probability.PMF.bind_congr_on_support _ _ _ h1

private theorem cs_step_choose_none (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) (α y : ZMod (F.order (d κ)))
    (b : Bool) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt))
    (hrc : fSt.receiverChoice = none) :
    CSStepProp F d κ C α y (.inl (1, .choose b)) (stS, fSt) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hpkNone : stS.simPK = none := by
    cases hpk : stS.simPK with
    | none => rfl
    | some _ => have := hs.hpk; simp [hpk, hrc] at this
  have hdelF : fSt.delivered = false := by
    cases hd : fSt.delivered with
    | false => rfl
    | true => have := (hs.hdel hd).2.1; simp [hrc] at this
  have hs' : CSInv F.toPrimeOrderGroupFamily (d κ) α y C
      (stS, { fSt with receiverChoice := some b }) :=
    { hs with hdel := fun hd => by rw [hdelF] at hd; cases hd
              hpk := by rw [hpkNone]; trivial
              hcor1 := fun h => (h1 h).elim }
  have hideal : pvwIdealStep F d κ C (.inl (1, .choose b)) (stS, fSt) =
      PMF.pure (none, (stS, { fSt with receiverChoice := some b })) := by
    rw [pvwIdealStep_inl_of_notMem _ _ _ h1]
    simp only [fot, h10, ↓reduceIte, hrc, Option.isNone_none, ProbComp.eval_pure, PMF.pure_map]
  refine ⟨?_, fun z hz => by rw [hideal, PMF.mem_support_pure_iff] at hz; cases hz; exact hs'⟩
  rw [hideal, PMF.pure_bind]
  simp only [csKernel, pvwFixedStep, hrc, hpkNone, PMF.pure_bind, pvwFixedCRSMachineIdeal,
    pvwFixedCRSMachineWith, h1, h10, ↓reduceIte, StateT.run, pvwClampCRS_ofExponents,
    Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure, bind_eval_pvwUnifExp,
    PMF.bind_bind, Function.comp_def, ← PMF.bind_pure_comp, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  let e : ZMod (F.order (d κ)) ≃ ZMod (F.order (d κ)) :=
    if b then Equiv.addRight (-y) else Equiv.refl _
  rw [← PMF.uniformOfFintype_bind_equiv e]
  refine congrArg _ (funext fun w => ?_)
  have hpkEq := pvwChoosePK_decMode F.toPrimeOrderGroupFamily (d κ) α y (if b then w - y else w) b
  have houtEq : fSt.receiverOutput =
      ({ fSt with receiverChoice := some b } : OTState Bool).receiverOutput := by
    simp only [OTState.receiverOutput, hdelF, Bool.false_eq_true, ↓reduceIte]
  cases b <;>
    simp only [e, Equiv.coe_addRight, Equiv.refl_apply, realStateCS, decPK, ← sub_eq_add_neg,
      Bool.false_eq_true, ↓reduceIte, sub_add_cancel, houtEq] at hpkEq ⊢ <;>
    rw [hpkEq]

private theorem cs_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (α y : ZMod (F.order (d κ)))
    (i : Fin 2) (x : OTInput Bool) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt)) :
    CSStepProp F d κ C α y (.inl (i, x)) (stS, fSt) := by
  by_cases hi : i ∈ C
  · refine cs_noop none hs (fun _ _ => ?_) (pvwIdealStep_inl_of_mem _ _ _ hi _ _ _)
    simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, hi, ↓reduceIte,
      StateT.run, Machine.closeEval_pure]
  · have hi1 : i = 1 := by fin_cases i <;> [exact (hi h0).elim; rfl]
    subst hi1; have h10 : (1 : Fin 2) ≠ 0 := by decide
    cases x with
    | send _ =>
      refine cs_noop none hs (fun _ _ => by
        simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, hi, h10,
          ↓reduceIte, StateT.run, Machine.closeEval_pure]) (by
        rw [pvwIdealStep_inl_of_notMem _ _ _ hi]
        simp only [fot, h10, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map])
    | query =>
      refine cs_noop fSt.receiverOutput hs (fun st hst => by
        simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, hi, h10,
          ↓reduceIte, StateT.run, Machine.closeEval_pure, csKernel_recvOut hst]) (by
        rw [pvwIdealStep_inl_of_notMem _ _ _ hi]
        simp only [fot, h10, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map])
    | choose b =>
      cases hrc : fSt.receiverChoice with
      | none => exact cs_step_choose_none F d κ hi α y b stS fSt hs hrc
      | some _ =>
        refine cs_noop none hs (fun st hst => ?_) (by
          rw [pvwIdealStep_inl_of_notMem _ _ _ hi]
          simp only [fot, h10, ↓reduceIte, hrc, Option.isNone_some, Bool.false_eq_true,
            ProbComp.eval_pure, PMF.pure_map])
        have hsome : st.recvChoice.isSome = true := by
          dsimp only [csKernel] at hst; rw [hrc] at hst
          cases hpk : stS.simPK <;> simp only [hpk] at hst
          · rw [PMF.mem_support_map_iff] at hst; rcases hst with ⟨_, _, rfl⟩; rfl
          · rw [PMF.mem_support_pure_iff] at hst; subst hst; rfl
        cases hst_rc : st.recvChoice with
        | none => simp [hst_rc] at hsome
        | some _ => simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, hi,
            h10, ↓reduceIte, StateT.run, hst_rc, Machine.closeEval_pure]

private theorem cs_step_readPK_fresh (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (α y : ZMod (F.order (d κ))) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt))
    (hpk : stS.simPK = none) {b : Bool} (hrc : fSt.receiverChoice = some b) :
    CSStepProp F d κ C α y (.inr (.inr (.inl .readPK))) (stS, fSt) := by
  have hsan := hs.sanitize; have halpha : stS.alpha = α.val := hs.halpha
  have hinvNext : ∀ w : ZMod (F.order (d κ)), CSInv F.toPrimeOrderGroupFamily (d κ) α y C
      ({ stS with simPK := some ⟨decPK F.toPrimeOrderGroupFamily (d κ) α w, w.val⟩ }, fSt) :=
    fun w =>
      { hs with
        hdel := fun hd => by have h := hs.hdel hd; exact ⟨h.1, h.2.1, h.2.2.1, rfl⟩
        hpk := ⟨w.val_lt, by simp [hrc], by simp⟩
        hcor1 := fun h => (h1 h).elim }
  have hsanNext : ∀ w : ZMod (F.order (d κ)),
      sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ))
        { stS with
          alpha := α.val
          simPK := some ⟨decPK F.toPrimeOrderGroupFamily (d κ) α w, w.val⟩ } =
        { stS with
          alpha := α.val
          simPK := some ⟨decPK F.toPrimeOrderGroupFamily (d κ) α w, w.val⟩ } := fun w => by
    have h := (hinvNext w).sanitize; rw [halpha] at h; exact h
  have hideal : pvwIdealStep F d κ C (.inr (.inr (.inl .readPK))) (stS, fSt) =
      (PMF.uniformOfFintype (ZMod (F.order (d κ)))).map fun w =>
        (.inr (.inl (.pk (some (decPK F.toPrimeOrderGroupFamily (d κ) α w)))),
          ({ stS with simPK := some ⟨decPK F.toPrimeOrderGroupFamily (d κ) α w, w.val⟩ },
            fSt)) := by
    rw [pvwIdealStep_inr]
    simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, h1, h0, ↓reduceIte, hpk, halpha,
      evalFotSimProg_bind, evalFotSimProg_query_inr, fot, ProbComp.eval_pure, PMF.pure_bind,
      OTState.status, hrc, Option.isSome_some, evalFotSimProg_sample, evalFotSimProg_pure,
      bind_eval_pvwUnifExp, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def,
      Nat.mod_eq_of_lt (ZMod.val_lt _), decPK_eq_smul, hsanNext]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hideal, PMF.bind_map]
    simp only [csKernel, pvwFixedStep, hrc, hpk, PMF.bind_map, pvwFixedCRSMachineIdeal,
      pvwFixedCRSMachineWith, h1, ↓reduceIte, StateT.run, realStateCS, Option.map_some,
      pvwClampRecvMsg_decPK, Machine.closeEval_pure, Function.comp_def, PMF.pure_map,
      ZMod.natCast_zmod_val]
  · rw [hideal, PMF.mem_support_map_iff] at hz; rcases hz with ⟨w, _, rfl⟩; exact hinvNext w

private theorem cs_step_readPK (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (α y : ZMod (F.order (d κ)))
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt)) :
    CSStepProp F d κ C α y (.inr (.inr (.inl .readPK))) (stS, fSt) := by
  have hsan := hs.sanitize
  by_cases h1 : (1 : Fin 2) ∈ C
  · refine cs_noop (Sum.inr (.inl (.pk none))) hs (fun _ _ => by
      simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1, ↓reduceIte,
        StateT.run, Machine.closeEval_pure]) (by
      rw [pvwIdealStep_inr]; simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, h1,
        ↓reduceIte, evalFotSimProg_pure, PMF.pure_map])
  · cases hpk : stS.simPK with
    | some sp =>
      have hinfo := hs.hpk; dsimp only at hinfo; rw [hpk] at hinfo
      cases hrc : fSt.receiverChoice with
      | none => simp [hrc] at hinfo
      | some _ =>
        refine cs_noop (Sum.inr (.inl (.pk (some sp.pk)))) hs (fun st hst => by
          dsimp only [csKernel] at hst; rw [hrc, hpk, PMF.mem_support_pure_iff] at hst; subst hst
          simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1, ↓reduceIte,
            StateT.run, realStateCS, Option.map_some, pvwClampRecvMsg_decPK, hinfo.2.2,
            Machine.closeEval_pure]) (by
          rw [pvwIdealStep_inr]; simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, h1,
            ↓reduceIte, hpk, evalFotSimProg_pure, PMF.pure_map])
    | none =>
      cases hrc : fSt.receiverChoice with
      | none =>
        refine cs_noop (Sum.inr (.inl (.pk none))) hs (fun st hst => by
          dsimp only [csKernel] at hst; rw [hrc, PMF.mem_support_pure_iff] at hst; subst hst
          simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1, ↓reduceIte,
            StateT.run, Option.map_none, Machine.closeEval_pure]) (by
          rw [pvwIdealStep_inr]; simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, h1,
            ↓reduceIte, hpk, evalFotSimProg_bind, evalFotSimProg_query_inr, fot, ProbComp.eval_pure,
            PMF.pure_map, PMF.pure_bind, OTState.status, hrc, Option.isSome_none,
            Bool.false_eq_true, evalFotSimProg_pure])
      | some _ => exact cs_step_readPK_fresh F d κ h0 h1 α y stS fSt hs hpk hrc

private theorem cs_step_deliverCT_active_ideal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (α y : ZMod (F.order (d κ))) (ct : PVWSendMsg) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt))
    (hd : stS.recDone = false) {b : Bool} (hrc : fSt.receiverChoice = some b) :
    let Fp := F.toPrimeOrderGroupFamily
    let q := F.order (d κ)
    let wDist : PMF (ZMod q) := match stS.simPK with
      | none => PMF.uniformOfFintype (ZMod q) | some sp => PMF.pure (sp.trap : ZMod q)
    let nextS : ZMod q → PVWSimState × OTState Bool := fun w =>
      ({ stS with simPK := some ⟨decPK Fp (d κ) α w, w.val⟩, recDone := true },
       { fSt with senderMsgs := some (pvwExtractMsgs Fp (d κ) y w ct), delivered := true })
    pvwIdealStep F d κ C (.inr (.inr (.inl (.deliverCT ct)))) (stS, fSt) =
      wDist.map fun w => (.inr (.inl .ack), nextS w) := by
  intro Fp q wDist nextS
  obtain ⟨_, hab, hmsg, _⟩ := hs.out_none hd
  obtain ⟨hy, halpha⟩ : stS.y = y.val ∧ stS.alpha = α.val := ⟨hs.hy, hs.halpha⟩
  have hsan := hs.sanitize
  have hsanNext : ∀ w : ZMod q,
      sanitizePVWSimState (Fp.elemLenBound (d κ)) q (nextS w).1 = (nextS w).1 := fun w => by
    have hinv : CSInv Fp (d κ) α y C (nextS w) := by
      dsimp only [nextS]
      exact { hs with
        hdone := rfl, hdel := fun _ => ⟨rfl, by simp [hrc], hab, rfl⟩
        hab := fun h => by simp [hab] at h
        hmsg := fun _ => rfl, hpk := ⟨w.val_lt, by simp [hrc], by simp [q]⟩
        hcor1 := fun h => (h1 h).elim }
    exact hinv.sanitize
  rw [pvwIdealStep_inr]
  cases hpk : stS.simPK with
  | none =>
    simp only [wDist, nextS, pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, h1, hd, h0, hpk,
      hy, halpha, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_query_inl_of_mem h0,
      evalFotSimProg_sample, evalFotSimProg_pure, fot, ProbComp.eval_pure, PMF.pure_bind,
      OTState.status, hrc, hmsg, hab, Option.isNone_none, Option.isSome_some, Bool.not_false,
      Bool.and_self, bind_eval_pvwUnifExp, PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def,
      Nat.mod_eq_of_lt (ZMod.val_lt _), decPK_eq_smul, pure_bind, pvwExtractMsgs, q, Fp]
    refine congrArg _ (funext fun w => ?_)
    have hsw := hsanNext w
    dsimp only [nextS, Fp, q] at hsw
    rw [halpha, hy] at hsw
    rw [hsw]
  | some sp =>
    have hinfo := hs.hpk
    dsimp only at hinfo
    rw [hpk] at hinfo
    let w : ZMod q := (sp.trap : ZMod q)
    have hwv : w.val = sp.trap := ZMod.val_natCast_of_lt hinfo.1
    have hst : { stS with simPK := some ⟨decPK Fp (d κ) α w, w.val⟩, recDone := true } =
        { stS with recDone := true } := by
      have hsp : sp = ⟨decPK Fp (d κ) α w, w.val⟩ := by
        cases sp
        dsimp only at hwv hinfo
        rw [hinfo.2.2, hwv]
      rw [← hsp, ← hpk]
    dsimp only [wDist, nextS]
    rw [hpk, PMF.pure_map, hst]
    have hsanR : sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
        (F.order (d κ)) { stS with y := y.val, simPK := some sp, recDone := true } =
        { stS with y := y.val, simPK := some sp, recDone := true } := by
      have hsw := hsanNext w
      dsimp only [nextS] at hsw
      rw [hst] at hsw
      dsimp only [Fp, q] at hsw
      rw [hy, hpk] at hsw
      exact hsw
    simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, h1, hd, h0, hpk, hy, ← hwv,
      ZMod.natCast_zmod_val, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_query_inl_of_mem h0,
      evalFotSimProg_pure, fot, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, OTState.status,
      hrc, hmsg, hab, Option.isNone_none, Option.isSome_some, Bool.not_false, Bool.and_self,
      pure_bind, pvwExtractMsgs, hsanR, q, Fp]

private theorem cs_step_deliverCT_active (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (α y : ZMod (F.order (d κ))) (ct : PVWSendMsg) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt))
    (hd : stS.recDone = false) {b : Bool} (hrc : fSt.receiverChoice = some b) :
    CSStepProp F d κ C α y (.inr (.inr (.inl (.deliverCT ct)))) (stS, fSt) := by
  obtain ⟨hdel, hab, _, _⟩ := hs.out_none hd
  let Fp := F.toPrimeOrderGroupFamily; let q := F.order (d κ)
  let wDist : PMF (ZMod q) := match stS.simPK with
    | none => PMF.uniformOfFintype (ZMod q)
    | some sp => PMF.pure (sp.trap : ZMod q)
  let nextS : ZMod q → PVWSimState × OTState Bool := fun w =>
    ({ stS with simPK := some ⟨decPK Fp (d κ) α w, w.val⟩, recDone := true },
     { fSt with senderMsgs := some (pvwExtractMsgs Fp (d κ) y w ct), delivered := true })
  have hnextInv : ∀ w : ZMod q, CSInv Fp (d κ) α y C (nextS w) := fun w => by
    dsimp only [nextS]
    exact { hs with
      hdone := rfl, hdel := fun _ => ⟨rfl, by simp [hrc], hab, rfl⟩
      hab := fun h => by rw [hab] at h; cases h
      hmsg := fun _ => rfl, hpk := ⟨w.val_lt, by simp [hrc], by simp [q]⟩
      hcor1 := fun h => (h1 h).elim }
  have hker : csKernel Fp (d κ) α y (stS, fSt) =
      wDist.map fun w => realStateCS Fp (d κ) α y b w fSt := by
    cases hpk : stS.simPK <;> simp [csKernel, wDist, hrc, hpk, q, Fp]
  have hideal := cs_step_deliverCT_active_ideal F d κ h0 h1 α y ct stS fSt hs hd hrc
  refine ⟨?_, fun z hz => by
    rw [hideal, PMF.mem_support_map_iff] at hz; rcases hz with ⟨w, _, rfl⟩; exact hnextInv w⟩
  rw [hker, hideal, PMF.bind_map, PMF.bind_map]
  simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, csKernel, hrc,
    h1, h0, decide_true, Bool.true_or, ↓reduceIte, StateT.run, realStateCS, Machine.closeEval_pure,
    Function.comp_def, PMF.pure_map, ZMod.natCast_zmod_val, OTState.receiverOutput, hdel, hab,
    Bool.false_eq_true, pvwExtractMsgs_select, Fp]; rfl

private theorem cs_step_abort (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (α y : ZMod (F.order (d κ)))
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt)) :
    CSStepProp F d κ C α y (.inr (.inr (.inl .abort))) (stS, fSt) := by
  have hsan := hs.sanitize
  by_cases h1 : (1 : Fin 2) ∈ C
  · refine cs_noop (Sum.inr (.inl .ack)) hs
      (fun _ _ => by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1,
        StateT.run])
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, h1, StateT.run])
  · cases hd : stS.recDone with
    | true =>
      obtain ⟨o, ho⟩ := hs.out_some hd
      refine cs_noop (Sum.inr (.inl .ack)) hs (fun st hst => by
        simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1, ↓reduceIte,
          StateT.run, csKernel_recvOut hst, ho, Machine.closeEval_pure])
        (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, hd, StateT.run])
    | false =>
      obtain ⟨hdel, hab, _, _⟩ := hs.out_none hd
      have hs' : CSInv F.toPrimeOrderGroupFamily (d κ) α y C
          ({ stS with recDone := true }, { fSt with aborted := true }) :=
        { hs with
          hdone := by simp
          hdel := fun h => by rw [hdel] at h; cases h
          hab := fun _ => hdel
          hcor1 := fun h => (h1 h).elim }
      have hsan' := hs'.sanitize
      have hideal : pvwIdealStep F d κ C (.inr (.inr (.inl .abort))) (stS, fSt) =
          PMF.pure (.inr (.inl .ack), ({ stS with recDone := true },
            { fSt with aborted := true })) := by
        rw [pvwIdealStep_inr]
        simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, h1, hd, decide_false,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_bind,
          evalFotSimProg_query_inr, evalFotSimProg_pure, fot, hdel, Bool.not_false,
          ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, hsan']
      refine ⟨?_, fun z hz => by rw [hideal, PMF.mem_support_pure_iff] at hz; cases hz; exact hs'⟩
      rw [hideal, PMF.pure_bind]
      cases hrc : fSt.receiverChoice with
      | none =>
        simp [csKernel, pvwFixedStep, hrc, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1,
          StateT.run, hdel, hab, OTState.receiverOutput]
      | some _ =>
        cases hpk : stS.simPK <;>
          simp [csKernel, pvwFixedStep, hrc, hpk, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
            h1, StateT.run, realStateCS, hdel, hab, OTState.receiverOutput, ← PMF.bind_pure_comp,
            Function.comp_def]

private theorem cs_step_inr (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (α y : ZMod (F.order (d κ)))
    (qNet : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CSInv F.toPrimeOrderGroupFamily (d κ) α y C (stS, fSt)) :
    CSStepProp F d κ C α y (.inr qNet) (stS, fSt) := by
  have hcrs : stS.crs = pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  have hsan := hs.sanitize
  have hpure : ∀ (r : RoutedNetR (OTOutput Bool) PVWFullNetR),
      (((pvwOTSimAtIdeal F (d κ) C).handle qNet).run stS) = pure (r, stS) →
      pvwIdealStep F d κ C (.inr qNet) (stS, fSt) = PMF.pure (r, (stS, fSt)) := fun r h => by
    refine (pvwIdealStep_inr F d κ C qNet stS fSt).trans ?_
    exact (congrArg (PMF.map _) ((congrArg (evalFotSimProg C · fSt) h).trans
      (evalFotSimProg_pure ..))).trans (PMF.pure_map ..)
  rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · exact cs_noop (Sum.inl none) hs (fun _ _ => rfl)
      (hpure _ (by simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, StateT.run]))
  · exact cs_step_readPK F d κ h0 α y stS fSt hs
  · exact cs_noop (Sum.inr (.inl .ack)) hs
      (fun _ _ => by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h0,
        StateT.run])
      (hpure _ (by simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, h0, StateT.run]))
  · exact cs_noop (Sum.inr (.inl (.ct none))) hs
      (fun _ _ => by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h0,
        StateT.run])
      (hpure _ (by simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, h0, StateT.run]))
  · by_cases h1 : (1 : Fin 2) ∈ C
    · exact cs_noop (Sum.inr (.inl .ack)) hs
        (fun _ _ => by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1,
          StateT.run])
        (hpure _ (by simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, h1, StateT.run]))
    · cases hd : stS.recDone with
      | true =>
        obtain ⟨o, ho⟩ := hs.out_some hd
        exact cs_noop (Sum.inr (.inl .ack)) hs (fun st hst => by
          simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1, ↓reduceIte,
            StateT.run, csKernel_recvOut hst, ho, Machine.closeEval_pure])
          (hpure _ (by simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, hd, StateT.run]))
      | false =>
        cases hrc : fSt.receiverChoice with
        | none =>
          exact cs_noop (Sum.inr (.inl .ack)) hs (fun st hst => by
            dsimp only [csKernel] at hst; rw [hrc, PMF.mem_support_pure_iff] at hst; subst hst
            cases fSt.receiverOutput <;>
              simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1,
                ↓reduceIte, StateT.run, Machine.closeEval_pure]) (by
            rw [pvwIdealStep_inr]
            simp [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, h1, hd, h0,
              evalFotSimProg_bind, evalFotSimProg_query_inr, fot, OTState.status, hrc])
        | some _ => exact cs_step_deliverCT_active F d κ h0 h1 α y ct stS fSt hs hd hrc
  · exact cs_step_abort F d κ α y stS fSt hs
  · exact cs_noop (Sum.inr (.inr (.inl (if i ∈ C then
        some (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) else none)))) hs
      (fun _ _ => by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
        pvwClampCRS_ofExponents, StateT.run])
      (hpure _ (by simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, hcrs, StateT.run]))
  · exact cs_noop (Sum.inr (.inr (.inr
        (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y))))) hs
      (fun _ _ => by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
        pvwClampCRS_ofExponents, StateT.run])
      (hpure _ (by simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, hcrs, StateT.run]))

private theorem eval_run_pvwFixedIdeal_eq_idealFromInit (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (α y : ZMod (F.order (d κ))) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwFixedCRSMachineIdeal F (d κ)
        (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) C).run prog).eval =
      ((pvwIdealFromInit F d κ C
        (simInitDec F.toPrimeOrderGroupFamily (d κ) α y)).run prog).eval :=
  Machine.eval_run_eq_of_kernel
    (pvwFixedCRSMachineIdeal F (d κ)
      (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) C)
    (pvwIdealFromInit F d κ C (simInitDec F.toPrimeOrderGroupFamily (d κ) α y))
    (CSInv F.toPrimeOrderGroupFamily (d κ) α y C)
    (csKernel F.toPrimeOrderGroupFamily (d κ) α y)
    (fun q ⟨stS, fSt⟩ hs => by
      rcases q with ⟨i, x⟩ | qNet
      · exact (cs_step_inl F d κ h0 α y i x stS fSt hs).1
      · exact (cs_step_inr F d κ h0 α y qNet stS fSt hs).1)
    (fun q ⟨stS, fSt⟩ hs => by
      rcases q with ⟨i, x⟩ | qNet
      · exact (cs_step_inl F d κ h0 α y i x stS fSt hs).2
      · exact (cs_step_inr F d κ h0 α y qNet stS fSt hs).2)
    (by simp [pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, pvwIdealFromInit,
      pvwIdealFromInitWith, csKernel, OTState.receiverOutput])
    (fun s hs => by
      obtain rfl : s = (simInitDec F.toPrimeOrderGroupFamily (d κ) α y, {}) :=
        (PMF.mem_support_pure_iff _ _).mp hs
      exact CSInv.init _ _ _ _ _)
    prog

/-- Library construction (no cited result; approximate-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): statistical
simulation of `pvwOTProtocol` against `fot Bool` with simulator `pvwOTSim` for the dummy adversary
whenever sender `0` is corrupted (`0 ∈ C`), in the static-corruption, pull-based `fcrs`-hybrid port
model with `PrimeOrderGroupFamily.sampleExp`: exact `0` error when `C = {0, 1}` and at most
`2 / 2 ^ κ` when `C = {0}`. Holds for every environment `Z`, security parameter `κ`, and auxiliary
input `z`. -/
theorem advantage_pvwOT_corruptSender_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval ≤
      if (1 : Fin 2) ∈ C then 0 else 2 / 2 ^ κ := by
  let Fp := F.toPrimeOrderGroupFamily
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS, pvwRealCRS_eval, exec,
    eval_exec_pvwIdeal_eq_bind_init]
  simp only [pvwOTSimAtWith, h0, not_true_eq_false, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_sampleExp,
    PMF.bind_bind, PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm,
    Nat.mod_eq_of_lt (ZMod.val_lt _)]
  refine Game.advantage_bind_le_nnreal _ _ _ fun α =>
    Game.advantage_bind_le_nnreal _ _ _ fun y => ?_
  have hReal := advantage_pvwFixedCRSMachine_ideal_le F (d κ)
    (pvwCRSOfExponents Fp (d κ) α y (α * y)) κ C (Z κ z)
  have hMid := eval_run_pvwFixedIdeal_eq_idealFromInit F d κ h0 α y (Z κ z)
  have hSim := advantage_pvwIdealFromInit_ideal_le F d κ C (simInitDec Fp (d κ) α y) rfl rfl (Z κ z)
  have htri : Game.advantage
      ((pvwFixedCRSMachine F (d κ) (pvwCRSOfExponents Fp (d κ) α y (α * y)) κ C).run (Z κ z)).eval
      ((pvwIdealFromInitSampled F d κ C (simInitDec Fp (d κ) α y)).run (Z κ z)).eval ≤
      Game.advantage
        ((pvwFixedCRSMachine F (d κ) (pvwCRSOfExponents Fp (d κ) α y (α * y)) κ C).run (Z κ z)).eval
        ((pvwFixedCRSMachineIdeal F (d κ) (pvwCRSOfExponents Fp (d κ) α y (α * y)) C).run
          (Z κ z)).eval +
      Game.advantage
        ((pvwIdealFromInitSampled F d κ C (simInitDec Fp (d κ) α y)).run (Z κ z)).eval
        ((pvwIdealFromInit F d κ C (simInitDec Fp (d κ) α y)).run (Z κ z)).eval := by
    rw [Game.advantage_comm
      ((pvwIdealFromInitSampled F d κ C (simInitDec Fp (d κ) α y)).run (Z κ z)).eval, ← hMid]
    exact Game.advantage_triangle _ _ _
  refine htri.trans ((add_le_add hReal hSim).trans ?_)
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h0, h1]
  · simp only [h0, h1, ↓reduceIte, add_zero]
    rw [← add_div, one_add_one_eq_two]

end Cslib.Crypto.Protocols.UC
