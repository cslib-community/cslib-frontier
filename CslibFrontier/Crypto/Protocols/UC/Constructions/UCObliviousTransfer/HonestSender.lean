/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# PVW08 Dual-Mode DDH UC Oblivious Transfer: Honest-Sender DDH Reduction (`0 ∉ C`)

Proves the concrete DDH + `q⁻¹` + statistical distinguishing advantage bound
(`advantage_pvwOT_honestSender`) for `pvwOTProtocol` (a shifted-key variant of the dual-mode DDH
cryptosystem of [PeikertVaikuntanathanWaters2008], Sections 3–5, using
`PrimeOrderGroupFamily.sampleExp`) against `fot Bool` with unified simulator `pvwOTSim` and the
dummy adversary whenever sender `0` is honest (`0 ∉ C`, covering `C = {1}` and `C = ∅`), in the
single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293):

* **Corrupted receiver (`C = {1}`):** One DDH hop on `(h, u, v)` switches from Decryption Mode
  `(α • g, y • g, (α * y) • g)` to Messy Mode `(α • g, y • g, z • g)`, with statistical hops
  between `PrimeOrderGroupFamily.sampleExp` and internal exact uniform `pvwUnifExp`. Whenever
  `z ≠ α * y` (all but `1 / q` of choices), at most one branch of any canonical key `(A, B)`
  satisfies `B_j = α • A_j`, so `pvwExtractChoice` leaves the opposite branch messy and
  `pvwEncryptBranch_messy_eq` yields exact `0`-error kernel intertwining with `fot Bool` +
  `pvwOTSimAtIdeal`.
* **Both honest (`C = ∅`):** The CRS stays in Decryption Mode `(α • g, y • g, (α * y) • g)`. An
  exact `0`-error kernel shifts receiver `1`'s key to `(w • g, (α * w) • g)` (`w = r + b * y`) and
  delivers `msgs.select b` directly via `pvw_decrypt_correct`. One DDH hop on `(h, A, B)` (sampling
  `y` locally for `u = y • g, v = y • h` without knowing `α`) replaces it with `(w₁ • g, w₂ • g)`.
  Whenever `w₂ ≠ α * w₁` (all but `1 / q` of choices), both branches are simultaneously messy
  (`B₀ - α • A₀ = B₁ - α • A₁ ≠ 0`), so encrypting `⟨false, false⟩` matches encrypting `msgs`.

## Scope notes

`pvwDDHDistinguisher` runs an arbitrary environment `Z` (no call bound is assumed) with auxiliary
input sampled from `draw`. Its uniform strict-PPT certificate (`isPPT_pvwDDHDistinguisher`) and
the resulting asymptotic `UC.Computational.EmulatesOn` theorem are proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Realize.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PVWBothHonestState`,
  `Cslib.Crypto.Protocols.UC.pvwBothHonestMachineWith`,
  `Cslib.Crypto.Protocols.UC.pvwBothHonestMachine`: fixed-`(crs, pk)` execution machine for
  `C = ∅`.
* `Cslib.Crypto.Protocols.UC.pvwDDHDistinguisher`: unified explicit `DDHDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_pvwOT_honestSender`: concrete
  `DDHAdv + (F.order (d κ))⁻¹ + 25 / 2 ^ κ` bound for every `C` with `0 ∉ C`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (dual-mode cryptosystems, generic UC
  OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability PVWOTInternal
open scoped NNReal
open ProbOracleComp (writeOnceRelate writeOnceEager runWith_writeOnce_eq_bind writeOnce_fresh_const
  writeOnce_fresh_draw writeOnce_fresh_pure)

/-! ### Both-honest hybrid machine and unified DDH distinguisher -/

/-- State of `pvwBothHonestMachine` (no receiver discrete-log randomness stored). -/
structure PVWBothHonestState : Type where
  /-- Honest sender `0`'s message pair, write-once. -/
  senderMsgs : Option (OTMessages Bool) := none
  /-- Honest sender `0`'s ciphertext pair, write-once. -/
  senderCT : Option PVWSendMsg := none
  /-- Honest receiver `1`'s choice bit, write-once. -/
  recvBit : Option Bool := none
  /-- Honest receiver `1`'s delivered or aborted output, write-once. -/
  recvOut : Option (OTOutput Bool) := none
  deriving DecidableEq, Repr

/-- Parameterized closed execution machine for `C = ∅` with a fixed `crs`, pre-fixed receiver key
`pk₀`, and ciphertext exponent sampler `sampleCT`. When `dummy = false`, `deliverPK pk₀` encrypts
`msgs`; when `dummy = true`, it encrypts `⟨false, false⟩`. Outgoing words are clamped to
`F.elemLenBound desc`. -/
@[expose] noncomputable def pvwBothHonestMachineWith (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk₀ : PVWRecvMsg) (dummy : Bool) (sampleCT : ProbComp ℕ) :
    Machine OracleSpec.empty PVWExecSpec where
  State := PVWBothHonestState
  init := pure {}
  handle q st :=
    let B := F.elemLenBound desc
    let crs' := pvwClampCRS B crs
    let pk₀' := pvwClampRecvMsg B pk₀
    match q with
    | .inl (i, x) =>
      if i = 0 then
        match x, st.senderMsgs with
        | .send msgs, none => pure (none, { st with senderMsgs := some msgs })
        | _, _ => pure (none, st)
      else match x with
        | .choose b =>
          if st.recvBit.isNone then pure (none, { st with recvBit := some b }) else pure (none, st)
        | .query => pure (st.recvOut, st)
        | .send _ => pure (none, st)
    | .inr (.inl _) => pure (.inl none, st)
    | .inr (.inr (.inl .readPK)) =>
      pure (.inr (.inl (.pk (if st.recvBit.isSome then some pk₀' else none))), st)
    | .inr (.inr (.inl (.deliverPK pk))) =>
      match st.senderMsgs, st.senderCT with
      | some msgs, none =>
        if st.recvBit.isSome && (pk == pk₀') then do
          let payload : OTMessages Bool := if dummy then ⟨false, false⟩ else msgs
          let ct ← ProbOracleComp.sample (pvwSampleEncPairWith F desc crs' pk₀' payload sampleCT)
          pure (.inr (.inl .ack), { st with senderCT := some (pvwClampSendMsg B ct) })
        else pure (.inr (.inl .ack), st)
      | _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .readCT)) =>
      pure (.inr (.inl (.ct (st.senderCT.map (pvwClampSendMsg B)))), st)
    | .inr (.inr (.inl (.deliverCT ct))) =>
      match st.recvOut, st.senderMsgs, st.recvBit with
      | none, some msgs, some b =>
        if st.senderCT == some ct then
          pure (.inr (.inl .ack), { st with recvOut := some (.delivered (msgs.select b)) })
        else pure (.inr (.inl .ack), st)
      | _, _, _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inl .abort)) =>
      match st.recvOut with
      | none => pure (.inr (.inl .ack), { st with recvOut := some .aborted })
      | some _ => pure (.inr (.inl .ack), st)
    | .inr (.inr (.inr (.inl _))) => pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inr ()))) => pure (.inr (.inr (.inr crs')), st)

/-- Closed execution machine for `C = ∅` using `PrimeOrderGroupFamily.sampleExp`. -/
@[expose] noncomputable def pvwBothHonestMachine (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (crs : PVWCRS) (pk₀ : PVWRecvMsg) (dummy : Bool) :
    Machine OracleSpec.empty PVWExecSpec :=
  pvwBothHonestMachineWith F desc crs pk₀ dummy (F.sampleExp κ desc)

/-- Exact-uniform internal `pvwBothHonestMachine` for proof hops. -/
private noncomputable def pvwBothHonestMachineIdeal (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk₀ : PVWRecvMsg) (dummy : Bool) : Machine OracleSpec.empty PVWExecSpec :=
  pvwBothHonestMachineWith F desc crs pk₀ dummy (pvwUnifExp (F.order desc))

/-- Explicit DDH distinguisher for the honest-sender reduction (`0 ∉ C`): embeds `(h, u, v)` as
the CRS in `pvwFixedCRSMachine` when `1 ∈ C` (`C = {1}`), or draws fresh `y ← F.sampleExp κ desc`
for `crs = (h, y • g, y • h)` and embeds `(a, b)` as the receiver key in
`pvwBothHonestMachine ... false` when `1 ∉ C` (`C = ∅`). Certified uniform strict PPT by
`isPPT_pvwDDHDistinguisher` in `Realize.lean`. -/
@[expose] noncomputable def pvwDDHDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  if (1 : Fin 2) ∈ C then
    fun κ desc h u v => do
      let z ← draw κ
      let crs : PVWCRS := { h := F.encode desc h, u := F.encode desc u, v := F.encode desc v }
      (pvwFixedCRSMachine F desc crs κ C).run (Z κ z)
  else
    fun κ desc h a b => do
      let y ← F.sampleExp κ desc
      let z ← draw κ
      let wg := F.encode desc (F.generator desc)
      let wh := F.encode desc h
      let crs : PVWCRS := { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }
      let pk₀ : PVWRecvMsg := { a := F.encode desc a, b := F.encode desc b }
      (pvwBothHonestMachine F.toPrimeOrderGroupFamily desc κ crs pk₀ false).run (Z κ z)

namespace PVWOTInternal

/-- Single-step PMF handler for `pvwBothHonestMachineWith` parameterized by `dCT`. -/
@[expose] noncomputable def pvwBothHonestStepPMF (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk₀ : PVWRecvMsg) (dummy : Bool)
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc)))) :
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) →
      StateT PVWBothHonestState PMF (PVWExecSpec q) := fun q st =>
  let B := F.elemLenBound desc
  let crs' := pvwClampCRS B crs
  let pk₀' := pvwClampRecvMsg B pk₀
  match q with
  | .inl (i, x) =>
    if i = 0 then
      match x, st.senderMsgs with
      | .send msgs, none => PMF.pure (none, { st with senderMsgs := some msgs })
      | _, _ => PMF.pure (none, st)
    else match x with
      | .choose b =>
        if st.recvBit.isNone then PMF.pure (none, { st with recvBit := some b })
        else PMF.pure (none, st)
      | .query => PMF.pure (st.recvOut, st)
      | .send _ => PMF.pure (none, st)
  | .inr (.inl _) => PMF.pure (.inl none, st)
  | .inr (.inr (.inl .readPK)) =>
    PMF.pure (.inr (.inl (.pk (if st.recvBit.isSome then some pk₀' else none))), st)
  | .inr (.inr (.inl (.deliverPK pk))) =>
    match st.senderMsgs, st.senderCT with
    | some msgs, none =>
      if st.recvBit.isSome && (pk == pk₀') then
        let payload : OTMessages Bool := if dummy then ⟨false, false⟩ else msgs
        dCT.map fun ((s₀, t₀), (s₁, t₁)) =>
          let ct := pvwEncryptPair F desc crs' pk₀' s₀.val t₀.val s₁.val t₁.val payload
          (.inr (.inl .ack), { st with senderCT := some (pvwClampSendMsg B ct) })
      else PMF.pure (.inr (.inl .ack), st)
    | _, _ => PMF.pure (.inr (.inl .ack), st)
  | .inr (.inr (.inl .readCT)) =>
    PMF.pure (.inr (.inl (.ct (st.senderCT.map (pvwClampSendMsg B)))), st)
  | .inr (.inr (.inl (.deliverCT ct))) =>
    match st.recvOut, st.senderMsgs, st.recvBit with
    | none, some msgs, some b =>
      if st.senderCT == some ct then
        PMF.pure (.inr (.inl .ack), { st with recvOut := some (.delivered (msgs.select b)) })
      else PMF.pure (.inr (.inl .ack), st)
    | _, _, _ => PMF.pure (.inr (.inl .ack), st)
  | .inr (.inr (.inl .abort)) =>
    match st.recvOut with
    | none => PMF.pure (.inr (.inl .ack), { st with recvOut := some .aborted })
    | some _ => PMF.pure (.inr (.inl .ack), st)
  | .inr (.inr (.inr (.inl _))) => PMF.pure (.inr (.inr (.inl none)), st)
  | .inr (.inr (.inr (.inr ()))) => PMF.pure (.inr (.inr (.inr crs')), st)

/-- Closed step of `pvwBothHonestMachineWith` equals `pvwBothHonestStepPMF`. -/
theorem closeEval_pvwBothHonestMachineWith_eq (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk₀ : PVWRecvMsg) (dummy : Bool) (sampleCT : ProbComp ℕ)
    (dCT : PMF (ZMod (F.order desc))) (hCT : sampleCT.eval = dCT.map ZMod.val) (q)
    (st : PVWBothHonestState) :
    Machine.closeEval (((pvwBothHonestMachineWith F desc crs pk₀ dummy sampleCT).handle q).run st) =
      pvwBothHonestStepPMF F desc crs pk₀ dummy (pmfQuad dCT) q st := by
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwBothHonestMachineWith, pvwBothHonestStepPMF, StateT.run]
    by_cases h0 : i = 0
    · subst h0; cases x <;> cases st.senderMsgs <;> exact Machine.closeEval_pure _
    · simp only [h0, ↓reduceIte]; cases x <;> try exact Machine.closeEval_pure _
      split_ifs <;> exact Machine.closeEval_pure _
  · exact Machine.closeEval_pure _
  · exact Machine.closeEval_pure _
  · dsimp only [pvwBothHonestMachineWith, pvwBothHonestStepPMF, StateT.run]
    cases st.senderMsgs <;> cases st.senderCT <;> try exact Machine.closeEval_pure _
    by_cases hok :
        (st.recvBit.isSome && (pk == pvwClampRecvMsg (F.elemLenBound desc) pk₀)) = true
    · simp only [hok, ↓reduceIte, Machine.closeEval_bind, Machine.closeEval_sample,
        Machine.closeEval_pure, eval_pvwSampleEncPairWith F desc _ _ _ sampleCT dCT hCT,
        PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure]
  · exact Machine.closeEval_pure _
  · dsimp only [pvwBothHonestMachineWith, pvwBothHonestStepPMF, StateT.run]
    cases st.recvOut <;> cases st.senderMsgs <;> cases st.recvBit <;>
      try exact Machine.closeEval_pure _
    split_ifs <;> exact Machine.closeEval_pure _
  · dsimp only [pvwBothHonestMachineWith, pvwBothHonestStepPMF, StateT.run]
    cases st.recvOut <;> exact Machine.closeEval_pure _
  · exact Machine.closeEval_pure _
  · exact Machine.closeEval_pure _

end PVWOTInternal

private theorem pvwBothHonestStepPMF_ct_spent (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk₀ : PVWRecvMsg) (dummy : Bool)
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWBothHonestState) (hs : s.senderCT.isSome = true) :
    pvwBothHonestStepPMF F desc crs pk₀ dummy dCT q s =
        pvwBothHonestStepPMF F desc crs pk₀ dummy (PMF.pure ((0, 0), (0, 0))) q s ∧
      ∀ p ∈ (pvwBothHonestStepPMF F desc crs pk₀ dummy (PMF.pure ((0, 0), (0, 0))) q s).support,
        p.2.senderCT.isSome = true := by
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwBothHonestStepPMF]
    by_cases h0 : i = 0
    · subst h0; cases x <;> cases s.senderMsgs <;> simp [hs]
    · cases x <;> simp [h0, hs]; split_ifs <;> simp [hs]
  · simp [pvwBothHonestStepPMF, hs]
  · simp [pvwBothHonestStepPMF, hs]
  · dsimp only [pvwBothHonestStepPMF]; cases s.senderMsgs <;> cases hct : s.senderCT <;> simp_all
  · simp [pvwBothHonestStepPMF, hs]
  · dsimp only [pvwBothHonestStepPMF]
    cases s.recvOut <;> cases s.senderMsgs <;> cases s.recvBit <;> simp [hs]
    split_ifs <;> simp [hs]
  · dsimp only [pvwBothHonestStepPMF]; cases s.recvOut <;> simp [hs]
  · simp [pvwBothHonestStepPMF, hs]
  · simp [pvwBothHonestStepPMF, hs]

private theorem pvwBothHonestStepPMF_ct_fresh (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk₀ : PVWRecvMsg) (dummy : Bool)
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWBothHonestState) (hs : s.senderCT.isSome = false) :
    (pvwBothHonestStepPMF F desc crs pk₀ dummy dCT q s).bind
        (fun p => (writeOnceRelate (fun x : PVWBothHonestState => x.senderCT.isSome)
          dCT p.2).map (p.1, ·)) =
      dCT.bind fun r => (pvwBothHonestStepPMF F desc crs pk₀ dummy (PMF.pure r) q s).map
        fun p => (p.1, (p.2, if p.2.senderCT.isSome then none else some r)) := by
  let isCT : PVWBothHonestState → Bool := fun x => x.senderCT.isSome
  have hnone : s.senderCT = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hs)
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwBothHonestStepPMF]
    by_cases h0 : i = 0
    · subst h0; cases x <;> cases s.senderMsgs <;> exact writeOnce_fresh_pure isCT _ hs
    · simp only [h0, ↓reduceIte]; cases x <;> try exact writeOnce_fresh_pure isCT _ hs
      split_ifs <;> exact writeOnce_fresh_pure isCT _ hs
  · exact writeOnce_fresh_pure isCT _ hs
  · exact writeOnce_fresh_pure isCT _ hs
  · dsimp only [pvwBothHonestStepPMF]
    cases s.senderMsgs with
    | none => exact writeOnce_fresh_pure isCT _ hs
    | some msgs =>
      simp only [hnone]
      by_cases hok :
          (s.recvBit.isSome && (pk == pvwClampRecvMsg (F.elemLenBound desc) pk₀)) = true
      · simp only [hok, ↓reduceIte, ← PMF.bind_pure_comp, PMF.pure_bind]
        exact writeOnce_fresh_draw (fun r => PMF.pure _) (by simp)
      · simpa only [hok, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isCT _ hs
  · exact writeOnce_fresh_pure isCT _ hs
  · dsimp only [pvwBothHonestStepPMF]
    cases s.recvOut <;> cases s.senderMsgs <;> cases s.recvBit <;>
      try exact writeOnce_fresh_pure isCT _ hs
    split_ifs <;> exact writeOnce_fresh_pure isCT _ hs
  · dsimp only [pvwBothHonestStepPMF]
    cases s.recvOut <;> exact writeOnce_fresh_pure isCT _ hs
  · exact writeOnce_fresh_pure isCT _ hs
  · exact writeOnce_fresh_pure isCT _ hs

private theorem eval_pvwBothHonestMachineWith_eq_runWith (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk₀ : PVWRecvMsg) (dummy : Bool) (sampleCT : ProbComp ℕ)
    (dCT : PMF (ZMod (F.order desc))) (hCT : sampleCT.eval = dCT.map ZMod.val)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwBothHonestMachineWith F desc crs pk₀ dummy sampleCT).run prog).eval =
      (ProbOracleComp.runWith (pvwBothHonestStepPMF F desc crs pk₀ dummy (pmfQuad dCT)) prog
        {}).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith_of_pure_init _ ({} : PVWBothHonestState) (ProbComp.eval_pure _)]
  have hf : (fun q st => Machine.closeEval
      (((pvwBothHonestMachineWith F desc crs pk₀ dummy sampleCT).handle q).run st)) =
      pvwBothHonestStepPMF F desc crs pk₀ dummy (pmfQuad dCT) :=
    funext fun q => funext fun st =>
      closeEval_pvwBothHonestMachineWith_eq F desc crs pk₀ dummy sampleCT dCT hCT q st
  rw [hf]; rfl

private theorem advantage_pvwBothHonestMachine_ideal_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (crs : PVWCRS) (pk₀ : PVWRecvMsg) (dummy : Bool)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    Game.advantage ((pvwBothHonestMachine F desc κ crs pk₀ dummy).run prog).eval
      ((pvwBothHonestMachineIdeal F desc crs pk₀ dummy).run prog).eval ≤ 4 / 2 ^ κ := by
  let dS := sampleExpLaw F κ desc
  let dU := PMF.uniformOfFintype (ZMod (F.order desc))
  have hU : (pvwUnifExp (F.order desc)).eval = dU.map ZMod.val :=
    (PMF.bind_pure _).symm.trans
      ((bind_eval_pvwUnifExp (F.order desc) PMF.pure).trans (PMF.bind_pure_comp ZMod.val dU))
  rw [pvwBothHonestMachine, pvwBothHonestMachineIdeal,
    eval_pvwBothHonestMachineWith_eq_runWith F desc crs pk₀ dummy _ dS
      (eval_sampleExp_eq_map_val F κ desc),
    eval_pvwBothHonestMachineWith_eq_runWith F desc crs pk₀ dummy _ dU hU,
    runWith_writeOnce_eq_bind (fun d => pvwBothHonestStepPMF F desc crs pk₀ dummy d)
      (fun s => s.senderCT.isSome) ((0, 0), (0, 0)) (pmfQuad dS) {} rfl
      (pvwBothHonestStepPMF_ct_spent F desc crs pk₀ dummy _)
      (pvwBothHonestStepPMF_ct_fresh F desc crs pk₀ dummy _),
    runWith_writeOnce_eq_bind (fun d => pvwBothHonestStepPMF F desc crs pk₀ dummy d)
      (fun s => s.senderCT.isSome) ((0, 0), (0, 0)) (pmfQuad dU) {} rfl
      (pvwBothHonestStepPMF_ct_spent F desc crs pk₀ dummy _)
      (pvwBothHonestStepPMF_ct_fresh F desc crs pk₀ dummy _)]
  exact advantage_bind_pmfQuad_sampleExpLaw_le F κ desc _

/-! ### Shared PMF helper -/

private theorem map_eq_bind_pure_map {α β γ : Type} (p : PMF (α × β)) (f : β → γ) :
    p.map (fun x => (x.1, f x.2)) = p.bind fun x => (PMF.pure (f x.2)).map (x.1, ·) := by
  simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.pure_bind]

/-! ### Case 1: Corrupted receiver, honest sender (`C = {1}`) -/

private structure CRInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (s : PVWSimState × OTState Bool) : Prop where
  hcrs : s.1.crs = pvwCRSOfExponents F desc α y z
  halpha : s.1.alpha = α.val
  hy : s.1.y < F.order desc
  hpk : s.1.simPK = none
  hct : ∀ ct, s.1.simCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct
  hab : s.2.aborted = false
  hnone : s.1.simCT = none → s.2.receiverChoice = none ∧ s.2.delivered = false

private theorem CRInv.sanitize {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y z : ZMod (F.order desc)} {s : PVWSimState × OTState Bool}
    (hs : CRInv F desc α y z s) :
    sanitizePVWSimState (F.elemLenBound desc) (F.order desc) s.1 = s.1 := by
  have hcrs := hs.hcrs; have halpha := hs.halpha; have hy := hs.hy
  have hpk := hs.hpk; have hct := hs.hct
  obtain ⟨⟨crs, al, yv, spk, sct, rd⟩, fSt⟩ := s
  dsimp only at hcrs halpha hy hpk hct
  have h1 : pvwClampCRS (F.elemLenBound desc) crs = crs := by
    rw [hcrs]; exact pvwClampCRS_ofExponents F desc α y z
  have h2 : al % F.order desc = al := by rw [halpha]; exact Nat.mod_eq_of_lt α.val_lt
  have h3 : yv % F.order desc = yv := Nat.mod_eq_of_lt hy
  have h4 : spk = none := hpk
  have h5 : sct.map (pvwClampSendMsg (F.elemLenBound desc)) = sct := by
    cases sct with
    | none => rfl
    | some ct => exact congrArg some (hct ct rfl)
  simp only [sanitizePVWSimState, h1, h2, h3, h4, h5, Option.map_none]

private theorem CRInv.simCT_map_clamp {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y z : ZMod (F.order desc)} {s : PVWSimState × OTState Bool}
    (hs : CRInv F desc α y z s) :
    s.1.simCT.map (pvwClampSendMsg (F.elemLenBound desc)) = s.1.simCT := by
  cases h : s.1.simCT with
  | none => rfl
  | some ct => exact congrArg some (hs.hct ct h)

private def crRep (p : PVWSimState × OTState Bool) : PVWState :=
  { senderMsgs := p.2.senderMsgs, senderCT := p.1.simCT }

private abbrev CRStepProp (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y z : ZMod (F.order (d κ)))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState × OTState Bool) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  pvwFixedStep F (d κ) (pvwCRSOfExponents Fp (d κ) α y z) {1} q (crRep s) =
    (pvwIdealStep F d κ {1} q s).map (fun p => (p.1, crRep p.2)) ∧
    ∀ p ∈ (pvwIdealStep F d κ {1} q s).support, CRInv Fp (d κ) α y z p.2

private theorem eval_pvwSampleEncPair_messy_match (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (hz : z ≠ α * y) (A B : F.Carrier desc) (msgs : OTMessages Bool) :
    let crs := pvwCRSOfExponents F desc α y z
    let pk : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    let b := pvwExtractChoice F desc α.val pk
    let simMsgs : OTMessages Bool :=
      if b then ⟨false, msgs.select true⟩ else ⟨msgs.select false, false⟩
    (pvwSampleEncPairIdeal F desc crs pk msgs).eval =
      (pvwSampleEncPairIdeal F desc crs pk simMsgs).eval := by
  dsimp only; rw [eval_pvwSampleEncPairIdeal, eval_pvwSampleEncPairIdeal]
  by_cases hBA : B = α • A
  · have hb : pvwExtractChoice F desc α.val { a := F.encode desc A, b := F.encode desc B } =
        false := by simp [pvwExtractChoice, hBA, F.smul_encode]
    have hm1 : B - z • F.generator desc ≠ α • (A - y • F.generator desc) := by
      intro heq; apply hz
      have h0 : (z - α * y) • F.generator desc = 0 := by
        rw [sub_smul, mul_smul]; rw [smul_sub, ← hBA] at heq
        exact sub_eq_zero.mpr (sub_right_inj.mp heq)
      exact sub_eq_zero.mp (F.smul_generator_injective desc (by dsimp only; rw [h0, zero_smul]))
    simp only [hb, Bool.false_eq_true, ↓reduceIte, OTMessages.select]
    refine congrArg _ (funext fun _ => ?_)
    rw [pvwEncryptBranch_messy_eq F desc α y z true (by simpa only [↓reduceIte] using hm1) msgs.m₁]
  · have hb : pvwExtractChoice F desc α.val { a := F.encode desc A, b := F.encode desc B } =
        true := by
      simp only [pvwExtractChoice, F.smul_encode, ZMod.natCast_zmod_val, Bool.not_eq_true',
        beq_eq_false_iff_ne]
      exact fun heq => hBA (F.encode_injective desc heq)
    simp only [hb, ↓reduceIte, OTMessages.select]
    rw [pvwEncryptBranch_messy_eq F desc α y z false
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hBA) msgs.m₀]

private theorem cr_step_deliverPK_active_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (α y z : ZMod (F.order (d κ))) (pk : PVWRecvMsg)
    (stS : PVWSimState) (fSt : OTState Bool) (msgs : OTMessages Bool)
    (hs : CRInv F.toPrimeOrderGroupFamily (d κ) α y z (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs)
    (hvalid : (F.isElem (d κ, pk.a) && F.isElem (d κ, pk.b)) = true) :
    let bnd := F.toPrimeOrderGroupFamily.elemLenBound (d κ)
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y z
    let b := pvwExtractChoice F.toPrimeOrderGroupFamily (d κ) α.val pk
    let simMsgs : OTMessages Bool :=
      if b then ⟨false, msgs.select true⟩ else ⟨msgs.select false, false⟩
    let fSt' : OTState Bool := { fSt with receiverChoice := some b, delivered := true }
    pvwIdealStep F d κ {1} (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) =
      (pvwSampleEncPairIdeal F.toPrimeOrderGroupFamily (d κ) crs pk simMsgs).eval.map fun ct =>
        (.inr (.inl .ack),
          (sanitizePVWSimState bnd (F.order (d κ)) { stS with simCT := some ct }, fSt')) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨hrc, _⟩ := hs.hnone hct
  have hsan := hs.sanitize
  have halpha := hs.halpha
  have hcrs := hs.hcrs
  have hab := hs.hab
  dsimp only at hrc hsan halpha hcrs hab
  rw [pvwIdealStep_inr]
  simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, h0, h1, hct, hvalid, ↓reduceIte,
    evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_query_inl_of_mem h1,
    evalFotSimProg_sample, evalFotSimProg_pure, fot, h10, OTState.status, hsm, hrc, hab,
    halpha, hcrs, OTState.receiverOutput, Option.isSome_some, Option.isNone_none,
    Bool.not_false, Bool.false_eq_true, Bool.and_self, ProbComp.eval_pure, PMF.pure_map,
    PMF.pure_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, pvwSampleEncPairIdeal]
  cases hb' : pvwExtractChoice F.toPrimeOrderGroupFamily (d κ) α.val pk <;>
    simp [PMF.map, Function.comp_def]

private theorem cr_step_deliverPK_active (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y z : ZMod (F.order (d κ))) (hz : z ≠ α * y) (pk : PVWRecvMsg)
    (stS : PVWSimState) (fSt : OTState Bool) (msgs : OTMessages Bool)
    (hs : CRInv F.toPrimeOrderGroupFamily (d κ) α y z (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs)
    (hvalid : (F.isElem (d κ, pk.a) && F.isElem (d κ, pk.b)) = true) :
    CRStepProp F d κ α y z (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hvalid
  obtain ⟨A, _, hA⟩ := F.exists_decode_eq_some_of_isElem ha
  obtain ⟨B, _, hB⟩ := F.exists_decode_eq_some_of_isElem hb
  have hpkEq : pk = { a := F.encode (d κ) A, b := F.encode (d κ) B } := by
    cases pk
    simp only [PVWRecvMsg.mk.injEq]
    exact ⟨hA.symm, hB.symm⟩
  have hcrs := hs.hcrs
  have halpha := hs.halpha
  have hpk := hs.hpk
  have hab := hs.hab
  dsimp only at hcrs halpha hpk hab
  have hclCrs := pvwClampCRS_ofExponents F.toPrimeOrderGroupFamily (d κ) α y z
  let bnd := F.toPrimeOrderGroupFamily.elemLenBound (d κ)
  let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y z
  let b := pvwExtractChoice F.toPrimeOrderGroupFamily (d κ) α.val pk
  let simMsgs : OTMessages Bool :=
    if b then ⟨false, msgs.select true⟩ else ⟨msgs.select false, false⟩
  let fSt' : OTState Bool := { fSt with receiverChoice := some b, delivered := true }
  have hR := cr_step_deliverPK_active_ideal F d κ α y z pk stS fSt msgs hs hct hsm hvalid
  refine ⟨?_, fun p hp => by
    rw [hR, PMF.mem_support_map_iff] at hp
    rcases hp with ⟨ct, _, rfl⟩
    have hq := (F.prime_order (d κ)).pos
    exact ⟨by simp [sanitizePVWSimState, hcrs, hclCrs],
      by simp [sanitizePVWSimState, halpha, Nat.mod_eq_of_lt α.val_lt],
      by simp [sanitizePVWSimState, Nat.mod_lt _ hq],
      by simp [sanitizePVWSimState, hpk],
      fun _ hc => by
        simp only [sanitizePVWSimState, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact pvwClampSendMsg_idem _ _,
      hab, fun h => by simp [sanitizePVWSimState] at h⟩⟩
  rw [hR, PMF.map_comp]
  simp only [pvwFixedStep, crRep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run,
    h0, h1, hsm, hct, hvalid, hclCrs, ↓reduceIte, Machine.closeEval_bind, Machine.closeEval_sample,
    Machine.closeEval_pure, Function.comp_def, PMF.map, sanitizePVWSimState, Option.map_some]
  subst hpkEq
  change (pvwSampleEncPairIdeal F.toPrimeOrderGroupFamily (d κ) crs _ msgs).eval.bind _ =
    (pvwSampleEncPairIdeal F.toPrimeOrderGroupFamily (d κ) crs _ simMsgs).eval.bind _
  rw [eval_pvwSampleEncPair_messy_match F.toPrimeOrderGroupFamily (d κ) α y z hz A B msgs]

private theorem cr_step_deliverPK (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y z : ZMod (F.order (d κ))) (hz : z ≠ α * y) (pk : PVWRecvMsg)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : CRInv F.toPrimeOrderGroupFamily (d κ) α y z (stS, fSt)) :
    CRStepProp F d κ α y z (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hsan := hs.sanitize; dsimp only at hsan
  cases hct : stS.simCT with
  | some _ =>
    rw [CRStepProp, pvwIdealStep_inr]
    cases hsm : fSt.senderMsgs <;>
      simp [pvwFixedStep, crRep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, pvwOTSimAtIdeal,
        pvwOTSimAtWith, hsan, h0, hct, hsm, StateT.run, hs]
  | none =>
    by_cases hvalid : (F.isElem (d κ, pk.a) && F.isElem (d κ, pk.b)) = true
    · cases hsm : fSt.senderMsgs with
      | none =>
        rw [CRStepProp, pvwIdealStep_inr]
        simp [pvwFixedStep, crRep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
          pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, h0, h1, hct, hsm, hvalid, StateT.run,
          evalFotSimProg_bind, evalFotSimProg_query_inr, fot, OTState.status, hs]
      | some msgs => exact cr_step_deliverPK_active F d κ α y z hz pk stS fSt msgs hs hct hsm hvalid
    · have hvF := Bool.eq_false_iff.mpr hvalid
      rw [CRStepProp, pvwIdealStep_inr]
      cases hsm : fSt.senderMsgs <;>
        simp [pvwFixedStep, crRep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
          pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, h0, h1, hct, hsm, hvF, StateT.run, hs]

private theorem eval_fixedCRS_eq_ideal_corruptReceiver_of_ne (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (α y z : ZMod (F.order (d κ))) (hz : z ≠ α * y)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y z
    ((pvwFixedCRSMachineIdeal F (d κ) crs {1}).run prog).eval =
      ((pvwIdealFromInit F d κ {1} { crs := crs, alpha := α.val, y := y.val }).run prog).eval := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y z
  have hclCrs := pvwClampCRS_ofExponents F.toPrimeOrderGroupFamily (d κ) α y z
  have hstep : ∀ q s, CRInv F.toPrimeOrderGroupFamily (d κ) α y z s →
      CRStepProp F d κ α y z q s := by
    intro q ⟨stS, fSt⟩ hs
    have hcrs : stS.crs = crs := hs.hcrs
    have hsan := hs.sanitize; have hctMap := hs.simCT_map_clamp; dsimp only at hsan hctMap
    rcases q with ⟨i, x⟩ | qNet
    · fin_cases i
      · change CRStepProp F d κ α y z (.inl (0, x)) (stS, fSt)
        rw [CRStepProp, pvwIdealStep_inl_of_notMem _ _ _ h0]
        cases x with
        | send msgs =>
          cases hsm : fSt.senderMsgs with
          | none =>
            refine ⟨by simp [pvwFixedStep, crRep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
                h0, fot, hsm, StateT.run],
              fun p hp => by
                simp only [fot, ↓reduceIte, hsm, Option.isNone_none, ProbComp.eval_pure,
                  PMF.pure_map, PMF.mem_support_pure_iff] at hp
                cases hp; exact ⟨hs.hcrs, hs.halpha, hs.hy, hs.hpk, hs.hct, hs.hab, hs.hnone⟩⟩
          | some _ =>
            simp [pvwFixedStep, crRep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h0, fot,
              hsm, StateT.run, hs]
        | choose _ | query =>
          simp [pvwFixedStep, crRep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h0, fot,
            StateT.run, hs]
      · change CRStepProp F d κ α y z (.inl (1, x)) (stS, fSt)
        rw [CRStepProp, pvwIdealStep_inl_of_mem _ _ _ h1]
        simp [pvwFixedStep, crRep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, h1, StateT.run,
          hs]
    · rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
      case inr.inl.deliverPK => exact cr_step_deliverPK F d κ α y z hz pk stS fSt hs
      all_goals
        rw [CRStepProp, pvwIdealStep_inr]
        simp [pvwFixedStep, crRep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
          pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, hctMap, hclCrs, h0, h1, hcrs, crs, StateT.run, hs]
  refine Machine.eval_run_eq_of_kernel
    (pvwFixedCRSMachineIdeal F (d κ) crs {1})
    (pvwIdealFromInit F d κ {1} { crs := crs, alpha := α.val, y := y.val })
    (CRInv F.toPrimeOrderGroupFamily (d κ) α y z) (fun s => PMF.pure (crRep s))
    (fun q s hs =>
      (PMF.pure_bind _ _).trans ((hstep q s hs).1.trans (map_eq_bind_pure_map _ crRep)))
    (fun q s hs => (hstep q s hs).2)
    (by simp [pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, pvwIdealFromInit,
      pvwIdealFromInitWith, crRep])
    (fun s hs => by
      obtain rfl : s = ({ crs := crs, alpha := α.val, y := y.val }, {}) :=
        (PMF.mem_support_pure_iff _ _).mp hs
      exact ⟨rfl, rfl, y.val_lt, rfl, (fun _ h => by cases h), rfl, fun _ => ⟨rfl, rfl⟩⟩) prog

private theorem cr_real_ddhReal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) {1} Z κ z).eval)
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F {1} Z draw) κ) ≤ 2 / 2 ^ κ := by
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
  let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
  have hL : ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) {1} Z κ z).eval) =
      (F.sampleExp κ desc).eval.bind fun α =>
        (F.sampleExp κ desc).eval.bind fun y => (draw κ).eval.bind fun w =>
          ((pvwFixedCRSMachine F desc (pvwCRSOfExponents Fp desc
            (α : ZMod (F.order desc)) (y : ZMod (F.order desc))
            ((α : ZMod (F.order desc)) * (y : ZMod (F.order desc)))) κ {1}).run (Z κ w)).eval := by
    simp only [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS, pvwRealCRS_eval,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, desc, Fp]
    rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
  have hR : Fp.ddhRealGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F {1} Z draw) κ =
      uQ.bind fun α => uQ.bind fun y => (draw κ).eval.bind fun w =>
        ((pvwFixedCRSMachine F desc (pvwCRSOfExponents Fp desc α y (α * y)) κ {1}).run
          (Z κ w)).eval := by
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup_pure, eval_ddhRealExperiment,
      pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind, pvwCRSOfExponents, uQ, desc, Fp]
  rw [hL, hR]
  exact Fp.advantage_bind_sampleExp_pair_le κ desc fun α y => (draw κ).eval.bind fun w =>
    ((pvwFixedCRSMachine F desc (pvwCRSOfExponents Fp desc α y (α * y)) κ {1}).run (Z κ w)).eval

private theorem cr_midSamp_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    Game.advantage
      (uQ.bind fun α => uQ.bind fun y => uQ.bind fun z => (draw κ).eval.bind fun w =>
        ((pvwIdealFromInitSampled F d κ {1}
          { crs := pvwCRSOfExponents Fp desc α y z, alpha := α.val, y := y.val }).run (Z κ w)).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) {1} Z κ z).eval) ≤ 3 / 2 ^ κ := by
  intro Fp desc uQ
  have hcond : (decide ((0 : Fin 2) ∉ ({1} : Finset (Fin 2))) &&
      decide ((1 : Fin 2) ∈ ({1} : Finset (Fin 2)))) = true := by decide
  have hI : ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) {1} Z κ z).eval) =
      (F.sampleExp κ desc).eval.bind fun α =>
        (F.sampleExp κ desc).eval.bind fun y => (F.sampleExp κ desc).eval.bind fun z =>
          (draw κ).eval.bind fun w => ((pvwIdealFromInitSampled F d κ {1}
            { crs := pvwCRSOfExponents Fp desc (α : ZMod (F.order desc)) (y : ZMod (F.order desc))
                (z : ZMod (F.order desc)),
              alpha := (α : ZMod (F.order desc)).val,
              y := (y : ZMod (F.order desc)).val }).run (Z κ w)).eval := by
    simp_rw [exec, eval_exec_pvwIdeal_eq_bind_init]
    simp only [pvwOTSimAtWith, hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, F.smul_encode, ZMod.val_natCast, pvwCRSOfExponents, desc, Fp]
    rw [PMF.bind_comm]; refine congrArg _ (funext fun _ => ?_)
    rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
  rw [hI, Game.advantage_comm]
  exact Fp.advantage_bind_sampleExp_triple_le κ desc fun α y z => (draw κ).eval.bind fun w =>
    ((pvwIdealFromInitSampled F d κ {1}
      { crs := pvwCRSOfExponents Fp desc α y z, alpha := α.val, y := y.val }).run (Z κ w)).eval

private theorem cr_ddhRand_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F {1} Z draw) κ)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) {1} Z κ z).eval) ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 11 / 2 ^ κ := by
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
  let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
  let gDDHRand := Fp.ddhRandomGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F {1} Z draw) κ
  let gMidFixed := uQ.bind fun α => uQ.bind fun y => uQ.bind fun z => (draw κ).eval.bind fun w =>
    ((pvwFixedCRSMachineIdeal F desc (pvwCRSOfExponents Fp desc α y z) {1}).run (Z κ w)).eval
  let gMidIdeal := uQ.bind fun α => uQ.bind fun y => uQ.bind fun z => (draw κ).eval.bind fun w =>
    ((pvwIdealFromInit F d κ {1}
      { crs := pvwCRSOfExponents Fp desc α y z, alpha := α.val, y := y.val }).run (Z κ w)).eval
  let gMidSamp := uQ.bind fun α => uQ.bind fun y => uQ.bind fun z => (draw κ).eval.bind fun w =>
    ((pvwIdealFromInitSampled F d κ {1}
      { crs := pvwCRSOfExponents Fp desc α y z, alpha := α.val, y := y.val }).run (Z κ w)).eval
  let gIdeal := (draw κ).eval.bind fun z =>
    (exec (fot Bool).toProtocol (pvwOTSim F d) {1} Z κ z).eval
  have h2le : Game.advantage gDDHRand gMidFixed ≤ 4 / 2 ^ κ := by
    have hR : gDDHRand = uQ.bind fun α => uQ.bind fun y => uQ.bind fun z =>
        (draw κ).eval.bind fun w =>
          ((pvwFixedCRSMachine F desc (pvwCRSOfExponents Fp desc α y z) κ {1}).run
            (Z κ w)).eval := by
      simp only [gDDHRand, PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup_pure,
        eval_ddhRandomExperiment, pvwDDHDistinguisher, h1, ↓reduceIte, ProbComp.eval_bind,
        pvwCRSOfExponents, uQ, desc, Fp]
    rw [hR]
    refine Game.advantage_bind_le_nnreal uQ _ _ fun α =>
      Game.advantage_bind_le_nnreal uQ _ _ fun y => Game.advantage_bind_le_nnreal uQ _ _ fun z =>
        Game.advantage_bind_le_nnreal (draw κ).eval _ _ (fun w => by
          simpa only [h0, h1, ↓reduceIte, zero_add] using
            advantage_pvwFixedCRSMachine_ideal_le F desc (pvwCRSOfExponents Fp desc α y z) κ {1}
              (Z κ w))
  have h3le : Game.advantage gMidFixed gMidIdeal ≤ (F.order desc : ℝ≥0)⁻¹ :=
    Game.advantage_bind_le_nnreal uQ _ _ fun α => Game.advantage_bind_le_nnreal uQ _ _ fun y =>
      (Game.advantage_uniform_bind_of_eq_of_ne (α * y) _ _ fun z hz => congrArg _ (funext fun w =>
        eval_fixedCRS_eq_ideal_corruptReceiver_of_ne F d κ α y z hz (Z κ w))).trans_eq (one_div _)
  have h4le : Game.advantage gMidIdeal gMidSamp ≤ 4 / 2 ^ κ :=
    Game.advantage_bind_le_nnreal uQ _ _ fun α => Game.advantage_bind_le_nnreal uQ _ _ fun y =>
      Game.advantage_bind_le_nnreal uQ _ _ fun z =>
        Game.advantage_bind_le_nnreal (draw κ).eval _ _ (fun w => by
          rw [Game.advantage_comm]
          simpa only [h0, h1, ↓reduceIte, zero_add] using advantage_pvwIdealFromInit_ideal_le F d κ
            {1} { crs := pvwCRSOfExponents Fp desc α y z, alpha := α.val, y := y.val } rfl rfl
            (Z κ w))
  have h5le : Game.advantage gMidSamp gIdeal ≤ 3 / 2 ^ κ := cr_midSamp_ideal_le F d Z draw κ
  have hsum : (4 / 2 ^ κ : ℝ≥0) + 4 / 2 ^ κ + 3 / 2 ^ κ = 11 / 2 ^ κ := by
    simp only [← add_div]; norm_num
  calc Game.advantage gDDHRand gIdeal
      ≤ Game.advantage gDDHRand gMidFixed + Game.advantage gMidFixed gIdeal :=
        Game.advantage_triangle _ _ _
    _ ≤ 4 / 2 ^ κ + (Game.advantage gMidFixed gMidIdeal + Game.advantage gMidIdeal gIdeal) :=
        add_le_add h2le (Game.advantage_triangle _ _ _)
    _ ≤ 4 / 2 ^ κ + ((F.order desc : ℝ≥0)⁻¹ +
          (Game.advantage gMidIdeal gMidSamp + Game.advantage gMidSamp gIdeal)) :=
        add_le_add le_rfl (add_le_add h3le (Game.advantage_triangle _ _ _))
    _ ≤ 4 / 2 ^ κ + ((F.order desc : ℝ≥0)⁻¹ + (4 / 2 ^ κ + 3 / 2 ^ κ)) :=
        add_le_add le_rfl (add_le_add le_rfl (add_le_add h4le h5le))
    _ = (F.order desc : ℝ≥0)⁻¹ + 11 / 2 ^ κ := by rw [← hsum]; ring

private theorem advantage_pvwOT_corruptReceiver_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) {1} Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) {1} Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F {1} Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F {1} Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ + 13 / 2 ^ κ := by
  let Fp := F.toPrimeOrderGroupFamily
  have hsum : (2 / 2 ^ κ : ℝ≥0) + 11 / 2 ^ κ = 13 / 2 ^ κ := by simp only [← add_div]; norm_num
  calc Game.advantage _ _
      ≤ Game.advantage _ (Fp.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F {1} Z draw) κ) +
          Game.advantage (Fp.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F {1} Z draw) κ) _ := Game.advantage_triangle _ _ _
    _ ≤ 2 / 2 ^ κ + (Game.advantage (Fp.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F {1} Z draw) κ)
          (Fp.ddhRandomGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F {1} Z draw) κ) +
        Game.advantage (Fp.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F {1} Z draw) κ) _) :=
        add_le_add (cr_real_ddhReal_le F d Z draw κ) (Game.advantage_triangle _ _ _)
    _ ≤ 2 / 2 ^ κ + (Game.advantage _ _ + ((F.order (d κ) : ℝ≥0)⁻¹ + 11 / 2 ^ κ)) :=
        add_le_add le_rfl (add_le_add le_rfl (cr_ddhRand_ideal_le F d Z draw κ))
    _ = Game.advantage _ _ + (F.order (d κ) : ℝ≥0)⁻¹ + 13 / 2 ^ κ := by rw [← hsum]; ring

/-! ### Case 2: Both parties honest (`C = ∅`) -/

private noncomputable abbrev bhEagerPKMachine (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (samplePK : ProbComp PVWRecvMsg) (dummy : Bool) :
    Machine OracleSpec.empty PVWExecSpec :=
  paramInitMachine samplePK ({} : PVWBothHonestState)
    fun pk => (pvwBothHonestMachineIdeal F desc crs pk dummy).handle

private noncomputable def bhEagerStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : PVWCRS)
    (dummy : Bool) (q) (p : PVWBothHonestState × PVWRecvMsg) :
    PMF (PVWExecSpec q × (PVWBothHonestState × PVWRecvMsg)) :=
  (Machine.closeEval (((pvwBothHonestMachineIdeal F desc crs p.2 dummy).handle q).run p.1)).map
    fun x => (x.1, (x.2, p.2))

private def sampleDecPK (F : PrimeOrderGroupFamily) (desc : F.Desc) (α : ZMod (F.order desc)) :
    ProbComp PVWRecvMsg := do
  let w ← pvwUnifExp (F.order desc); let g := F.generator desc
  return { a := F.encode desc ((w : ZMod (F.order desc)) • g)
           b := F.encode desc ((α * (w : ZMod (F.order desc))) • g) }

private def sampleRandPK (F : PrimeOrderGroupFamily) (desc : F.Desc) : ProbComp PVWRecvMsg := do
  let w₁ ← pvwUnifExp (F.order desc); let w₂ ← pvwUnifExp (F.order desc)
  let q := F.order desc; let wg := F.encode desc (F.generator desc)
  return { a := F.smul (desc, w₁ % q, wg), b := F.smul (desc, w₂ % q, wg) }

private noncomputable def bhLazyKernel {S : Type} (base : S → PVWBothHonestState)
    (pkOf : S → Option PVWRecvMsg) (samplePK : ProbComp PVWRecvMsg) (s : S) :
    PMF (PVWBothHonestState × PVWRecvMsg) :=
  match pkOf s with
  | some pk => PMF.pure (base s, pk)
  | none => samplePK.eval.map (base s, ·)

private theorem bhLazy_det {S : Type} {F : PrimeOrderGroupFamily} {desc : F.Desc} {crs : PVWCRS}
    {dummy : Bool} {base : S → PVWBothHonestState} {pkOf : S → Option PVWRecvMsg}
    {samplePK : ProbComp PVWRecvMsg} {Inv : S → Prop}
    {stepS : (q : _) → S → PMF (PVWExecSpec q × S)} {q} {s s' : S} (r : PVWExecSpec q)
    (hpk : pkOf s' = pkOf s) (hinv : Inv s')
    (h1 : ∀ pk, ((pvwBothHonestMachineIdeal F desc crs pk dummy).handle q).run (base s) =
      pure (r, base s'))
    (h2 : stepS q s = PMF.pure (r, s')) :
    ((bhLazyKernel base pkOf samplePK s).bind fun p => bhEagerStep F desc crs dummy q p) =
      (stepS q s).bind (fun z => (bhLazyKernel base pkOf samplePK z.2).map (z.1, ·)) ∧
      ∀ z ∈ (stepS q s).support, Inv z.2 := by
  have h1' : ∀ pk, bhEagerStep F desc crs dummy q (base s, pk) = PMF.pure (r, (base s', pk)) :=
    fun pk => by
      dsimp only [bhEagerStep]; rw [h1 pk]
      exact (congrArg (PMF.map _) (Machine.closeEval_pure _)).trans (PMF.pure_map _ _)
  refine ⟨?_, fun z hz => by rw [h2, PMF.mem_support_pure_iff] at hz; cases hz; exact hinv⟩
  rw [h2, PMF.pure_bind]; dsimp only [bhLazyKernel]; rw [hpk]
  cases pkOf s with
  | some pk => rw [PMF.pure_bind, h1' pk, PMF.pure_map]
  | none =>
    rw [PMF.bind_map, PMF.map_comp]; simp only [Function.comp_def, h1', ← PMF.bind_pure_comp]

private structure BHRealInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (st : PVWState) : Prop where
  hrc : ∀ rc, st.recvChoice = some rc →
    rc.rand < F.order desc ∧
      rc.pk = pvwChoosePK F desc (pvwCRSOfExponents F desc α y (α * y)) rc.bit rc.rand
  hct : ∀ ct, st.senderCT = some ct →
    ∃ msgs rc, st.senderMsgs = some msgs ∧ st.recvChoice = some rc ∧
      pvwDecrypt F desc rc.bit rc.rand ct = msgs.select rc.bit ∧
      pvwClampSendMsg (F.elemLenBound desc) ct = ct

private theorem BHRealInv.rc_clamp {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {st : PVWState} (hs : BHRealInv F desc α y st)
    {rc : PVWRecvChoice} (hrc : st.recvChoice = some rc) :
    pvwClampRecvMsg (F.elemLenBound desc) rc.pk = rc.pk := by
  rw [(hs.hrc rc hrc).2]
  have h := pvwChoosePK_decMode F desc α y (rc.rand : ZMod (F.order desc)) rc.bit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hs.hrc rc hrc).1] at h
  rw [h]
  simp only [pvwClampRecvMsg, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]

private theorem BHRealInv.ct_map_clamp {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {st : PVWState} (hs : BHRealInv F desc α y st) :
    st.senderCT.map (pvwClampSendMsg (F.elemLenBound desc)) = st.senderCT := by
  cases h : st.senderCT with
  | none => rfl
  | some ct => exact congrArg some (hs.hct ct h).choose_spec.choose_spec.2.2.2

private def bhRealBase (st : PVWState) : PVWBothHonestState :=
  { senderMsgs := st.senderMsgs, senderCT := st.senderCT,
    recvBit := st.recvChoice.map (·.bit), recvOut := st.recvOut }

private abbrev BHRealStepProp (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (st : PVWState) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  let crs := pvwCRSOfExponents Fp desc α y (α * y)
  let ker := bhLazyKernel bhRealBase (fun s => s.recvChoice.map (·.pk)) (sampleDecPK Fp desc α)
  ((ker st).bind fun p => bhEagerStep Fp desc crs false q p) =
    (pvwFixedStep F desc crs ∅ q st).bind (fun z => (ker z.2).map (z.1, ·)) ∧
    ∀ z ∈ (pvwFixedStep F desc crs ∅ q st).support, BHRealInv Fp desc α y z.2

private theorem bhReal_step_choose_none (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (b : Bool) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) (hrc : st.recvChoice = none) :
    BHRealStepProp F desc α y (.inl (1, .choose b)) st := by
  have hclCrs := pvwClampCRS_ofExponents F.toPrimeOrderGroupFamily desc α y (α * y)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [bhLazyKernel, bhRealBase, hrc, bhEagerStep, pvwBothHonestMachineIdeal,
      pvwBothHonestMachineWith, pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
      Finset.notMem_empty, h10, hclCrs, ↓reduceIte, StateT.run, Option.map_none, Option.isNone_none,
      sampleDecPK, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
      ZMod.natCast_zmod_val, Nat.mod_eq_of_lt (ZMod.val_lt _), Machine.closeEval_pure,
      Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind, Option.map_some]
    let e : ZMod (F.order desc) ≃ ZMod (F.order desc) :=
      if b then Equiv.addRight y else Equiv.refl _
    rw [← PMF.uniformOfFintype_bind_equiv e]
    refine congrArg _ (funext fun r => ?_)
    have hpk := pvwChoosePK_decMode F.toPrimeOrderGroupFamily desc α y r b
    cases b <;> simp only [e, Equiv.coe_addRight, Equiv.refl_apply, Bool.false_eq_true,
      ↓reduceIte] at hpk ⊢ <;> rw [hpk]
  · simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, Finset.notMem_empty,
      h10, hclCrs, ↓reduceIte, StateT.run, hrc, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_pure, bind_eval_pvwUnifExp, Nat.mod_eq_of_lt (ZMod.val_lt _),
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    rcases hz with ⟨r, _, rfl⟩
    exact ⟨fun _ h => by cases h; exact ⟨r.val_lt, rfl⟩,
      fun ct h => by rcases hs.hct ct h with ⟨_, _, _, hc, _⟩; simp [hrc] at hc⟩

private theorem bhReal_step_inl (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (i : Fin 2) (x : OTInput Bool) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inl (i, x)) st := by
  fin_cases i
  · change BHRealStepProp F desc α y (.inl (0, x)) st
    cases x <;> cases hsm : st.senderMsgs <;>
      try (refine bhLazy_det none rfl hs ?_ ?_ <;>
        [(intro _; simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
            StateT.run, *]);
         simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, *]] <;>
        done)
    rename_i msgs
    refine bhLazy_det (s' := { st with senderMsgs := some msgs }) none rfl
      ⟨hs.hrc, fun ct h => by rcases hs.hct ct h with ⟨_, _, hm, _⟩; simp [hsm] at hm⟩
      (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
        StateT.run, hsm])
      (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, hsm])
  · change BHRealStepProp F desc α y (.inl (1, x)) st
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    cases x with
    | choose b =>
      cases hrc : st.recvChoice with
      | some _ =>
        exact bhLazy_det none rfl hs
          (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
            StateT.run, h10, hrc])
          (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
            StateT.run, h10, hrc])
      | none => exact bhReal_step_choose_none F desc α y b st hs hrc
    | query =>
      exact bhLazy_det st.recvOut rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, h10])
        (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, h10])
    | send _ =>
      exact bhLazy_det none rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, h10])
        (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, h10])

private theorem bhReal_step_deliverPK (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (pk : PVWRecvMsg) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inr (.inr (.inl (.deliverPK pk)))) st := by
  have hclCrs := pvwClampCRS_ofExponents F.toPrimeOrderGroupFamily desc α y (α * y)
  cases hsm : st.senderMsgs <;> cases hct : st.senderCT <;> cases hrc : st.recvChoice <;>
    try (refine bhLazy_det (Sum.inr (.inl .ack)) rfl hs ?_ ?_ <;>
      [(intro _; simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, *]);
       simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, *]] <;>
      done)
  rename_i msgs rc
  have hclPK := hs.rc_clamp hrc
  by_cases hpk : pk = rc.pk
  · subst hpk; refine ⟨?_, fun z hz => ?_⟩
    · simp only [bhLazyKernel, bhRealBase, bhEagerStep, pvwBothHonestMachineIdeal,
        pvwBothHonestMachineWith, pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
        Finset.notMem_empty, hclCrs, hclPK, ↓reduceIte, StateT.run, hsm, hct, hrc,
        Option.isSome_some, Option.map_some, beq_self_eq_true, Bool.and_self,
        Bool.false_eq_true, Machine.closeEval_bind, Machine.closeEval_sample,
        Machine.closeEval_pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_bind]
    · simp only [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
        pvwSampleEncPairWith, Finset.notMem_empty, hclCrs, ↓reduceIte, StateT.run, hsm, hct, hrc,
        Option.map_some, beq_self_eq_true, Machine.closeEval_bind, Machine.closeEval_sample,
        Machine.closeEval_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
      rcases hz with ⟨s₀, _, t₀, _, s₁, _, t₁, _, rfl⟩
      refine ⟨fun rc' h => hs.hrc rc' (hrc.trans h), fun _ h => ?_⟩
      cases h; refine ⟨msgs, rc, rfl, rfl, ?_, pvwClampSendMsg_idem _ _⟩
      have hrcEq := (hs.hrc rc hrc).2
      have hdec := pvwChoosePK_decMode F.toPrimeOrderGroupFamily desc α y
        (rc.rand : ZMod (F.order desc)) rc.bit
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hs.hrc rc hrc).1] at hdec
      have hcl : pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
          (pvwEncryptPair F.toPrimeOrderGroupFamily desc
            (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)) rc.pk
            s₀ t₀ s₁ t₁ msgs) =
          pvwEncryptPair F.toPrimeOrderGroupFamily desc
            (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)) rc.pk
            s₀ t₀ s₁ t₁ msgs := by
        rw [hrcEq, hdec]
        exact pvwClampSendMsg_encryptPair_encode F.toPrimeOrderGroupFamily desc α y (α * y)
          _ _ s₀ t₀ s₁ t₁ msgs
      rw [hcl, hrcEq]
      exact pvw_decrypt_correct F.toPrimeOrderGroupFamily desc α y (α * y) rc.bit rc.rand
        s₀ t₀ s₁ t₁ msgs
  · have hne1 : (some rc.pk == some pk) = false :=
      beq_false_of_ne fun h => hpk (Option.some.inj h).symm
    simp [BHRealStepProp, bhLazyKernel, bhRealBase, bhEagerStep, pvwBothHonestMachineIdeal,
      pvwBothHonestMachineWith, pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
      StateT.run, hsm, hct, hrc, hclPK, hpk, hne1, hs]

private theorem bhReal_step_deliverCT (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (ct : PVWSendMsg) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inr (.inr (.inl (.deliverCT ct)))) st := by
  cases ho : st.recvOut <;> cases hrc : st.recvChoice <;>
    try (refine bhLazy_det (Sum.inr (.inl .ack)) rfl hs ?_ ?_ <;>
      [(intro _; simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, *]);
       simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, *]] <;>
      done)
  rename_i rc
  by_cases hmatch : st.senderCT = some ct
  · obtain ⟨msgs, rc', hsm, hrc', hdec, _⟩ := hs.hct ct hmatch
    rw [hrc] at hrc'; cases hrc'
    exact bhLazy_det (s' := { st with recvOut := some (.delivered (msgs.select rc.bit)) })
      (Sum.inr (.inl .ack)) rfl ⟨hs.hrc, hs.hct⟩
      (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
        StateT.run, ho, hrc, hsm, hmatch])
      (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run,
        ho, hrc, hmatch, hdec])
  · have hne : (st.senderCT == some ct) = false := beq_false_of_ne hmatch
    cases hsm : st.senderMsgs <;>
      exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, ho, hrc, hsm, hne])
        (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run,
          ho, hrc, hne])

private theorem bhReal_step_inr (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (qNet : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (st : PVWState)
    (hs : BHRealInv F.toPrimeOrderGroupFamily desc α y st) :
    BHRealStepProp F desc α y (.inr qNet) st := by
  let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
  have hclCrs := pvwClampCRS_ofExponents F.toPrimeOrderGroupFamily desc α y (α * y)
  have hctMap := hs.ct_map_clamp
  rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · exact bhLazy_det (Sum.inl none) rfl hs (fun _ => rfl) rfl
  · cases hrc : st.recvChoice with
    | none =>
      exact bhLazy_det (Sum.inr (.inl (.pk none))) rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, hrc])
        (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, hrc])
    | some rc =>
      have hclPK := hs.rc_clamp hrc
      simp [BHRealStepProp, bhLazyKernel, bhRealBase, bhEagerStep, pvwBothHonestMachineIdeal,
        pvwBothHonestMachineWith, pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
        StateT.run, hrc, hclPK, hs]
  · exact bhReal_step_deliverPK F desc α y pk st hs
  · exact bhLazy_det (Sum.inr (.inl (.ct st.senderCT))) rfl hs
      (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
        StateT.run, hctMap])
      (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, hctMap])
  · exact bhReal_step_deliverCT F desc α y ct st hs
  · cases ho : st.recvOut with
    | some _ =>
      exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
        (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, ho])
        (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, ho])
    | none =>
      exact bhLazy_det (s' := { st with recvOut := some .aborted }) (Sum.inr (.inl .ack)) rfl
        ⟨hs.hrc, hs.hct⟩
        (fun _ => by simp [bhRealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, ho])
        (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run, ho])
  · exact bhLazy_det (Sum.inr (.inr (.inl none))) rfl hs (fun _ => rfl)
      (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run])
  · exact bhLazy_det (Sum.inr (.inr (.inr crs))) rfl hs
      (fun _ => by simp [pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run,
        hclCrs, crs])
      (by simp [pvwFixedStep, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith, StateT.run,
        hclCrs, crs])

private theorem eval_bothHonest_false_eq_true_of_ne (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y w₁ w₂ : ZMod (F.order desc)) (hw : w₂ ≠ α * w₁)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let crs := pvwCRSOfExponents F desc α y (α * y)
    let pk₀ : PVWRecvMsg :=
      { a := F.encode desc (w₁ • F.generator desc), b := F.encode desc (w₂ • F.generator desc) }
    ((pvwBothHonestMachineIdeal F desc crs pk₀ false).run prog).eval =
      ((pvwBothHonestMachineIdeal F desc crs pk₀ true).run prog).eval := by
  let g := F.generator desc; let crs := pvwCRSOfExponents F desc α y (α * y)
  let pk₀ : PVWRecvMsg := { a := F.encode desc (w₁ • g), b := F.encode desc (w₂ • g) }
  have hclCrs := pvwClampCRS_ofExponents F desc α y (α * y)
  have hclPK : pvwClampRecvMsg (F.elemLenBound desc) pk₀ = pk₀ := by
    simp only [pk₀, pvwClampRecvMsg, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]
  have hm0 : w₂ • g ≠ α • (w₁ • g) := fun h => hw (by
    rw [smul_smul] at h; exact F.smul_generator_injective desc h)
  have hm1 : w₂ • g - (α * y) • g ≠ α • (w₁ • g - y • g) := fun h => hw (by
    rw [← sub_smul, ← sub_smul, smul_smul] at h
    linear_combination F.smul_generator_injective desc h)
  have hst : ∀ q (st : PVWBothHonestState),
      Machine.closeEval (((pvwBothHonestMachineIdeal F desc crs pk₀ false).handle q).run st) =
        Machine.closeEval (((pvwBothHonestMachineIdeal F desc crs pk₀ true).handle q).run st) := by
    intro q st
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩) <;> try rfl
    dsimp only [pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run]
    cases st.senderMsgs with
    | none => rfl
    | some msgs =>
      cases st.senderCT with
      | some _ => rfl
      | none =>
        by_cases hcond : (st.recvBit.isSome && (pk == pk₀)) = true
        · simp only [hclPK, hcond, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_bind,
            Machine.closeEval_sample, Machine.closeEval_pure]
          rw [show pvwClampCRS (F.elemLenBound desc) crs = crs from hclCrs]
          have henc : (pvwSampleEncPairIdeal F desc crs pk₀ msgs).eval =
              (pvwSampleEncPairIdeal F desc crs pk₀ ⟨false, false⟩).eval := by
            rw [eval_pvwSampleEncPairIdeal, eval_pvwSampleEncPairIdeal,
              pvwEncryptBranch_messy_eq F desc α y (α * y) false
                (by simpa only [Bool.false_eq_true, ↓reduceIte] using hm0) msgs.m₀]
            refine congrArg _ (funext fun _ => ?_)
            rw [pvwEncryptBranch_messy_eq F desc α y (α * y) true
              (by simpa only [↓reduceIte] using hm1) msgs.m₁]
          change (pvwSampleEncPairIdeal F desc crs pk₀ msgs).eval.bind _ =
            (pvwSampleEncPairIdeal F desc crs pk₀ ⟨false, false⟩).eval.bind _
          rw [henc]
        · simp only [hclPK, hcond, Bool.false_eq_true, ↓reduceIte]
  exact Machine.eval_run_eq_of_kernel (pvwBothHonestMachineIdeal F desc crs pk₀ false)
    (pvwBothHonestMachineIdeal F desc crs pk₀ true) (fun _ => True) PMF.pure
    (fun q st _ => (PMF.pure_bind _ _).trans ((hst q st).trans (by
      let p := Machine.closeEval (((pvwBothHonestMachineIdeal F desc crs pk₀ true).handle q).run st)
      exact (PMF.map_id p).symm.trans (map_eq_bind_pure_map p id))))
    (fun _ _ _ _ _ => trivial) (PMF.bind_pure _).symm (fun _ _ => trivial) prog

private structure BHIdealInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (s : PVWSimState × OTState Bool) : Prop where
  hcrs : s.1.crs = pvwCRSOfExponents F desc α y (α * y)
  halpha : s.1.alpha < F.order desc
  hy : s.1.y < F.order desc
  hpkClamp : ∀ sp, s.1.simPK = some sp →
    pvwClampRecvMsg (F.elemLenBound desc) sp.pk = sp.pk ∧ sp.trap < F.order desc
  hctClamp : ∀ ct, s.1.simCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct
  hdone : s.1.recDone = (s.2.delivered || s.2.aborted)
  hpk : s.1.simPK.isSome → s.2.receiverChoice.isSome
  hct : s.1.simCT.isSome → s.2.senderMsgs.isSome ∧ s.2.receiverChoice.isSome ∧ s.1.simPK.isSome
  hdel : s.2.delivered = true →
    s.2.senderMsgs.isSome ∧ s.2.receiverChoice.isSome ∧ s.2.aborted = false ∧ s.1.simCT.isSome
  hab : s.2.aborted = true → s.2.delivered = false

private theorem BHIdealInv.sanitize {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {s : PVWSimState × OTState Bool}
    (hs : BHIdealInv F desc α y s) :
    sanitizePVWSimState (F.elemLenBound desc) (F.order desc) s.1 = s.1 := by
  have hcrs := hs.hcrs; have halpha := hs.halpha; have hy := hs.hy
  have hpkCl := hs.hpkClamp; have hctCl := hs.hctClamp
  obtain ⟨⟨crs, al, yv, spk, sct, rd⟩, fSt⟩ := s
  dsimp only at hcrs halpha hy hpkCl hctCl
  have h1 : pvwClampCRS (F.elemLenBound desc) crs = crs := by
    rw [hcrs]; exact pvwClampCRS_ofExponents F desc α y (α * y)
  have h2 : al % F.order desc = al := Nat.mod_eq_of_lt halpha
  have h3 : yv % F.order desc = yv := Nat.mod_eq_of_lt hy
  have h4 : spk.map (fun sp : PVWSimPK =>
      PVWSimPK.mk (pvwClampRecvMsg (F.elemLenBound desc) sp.pk)
        (sp.trap % F.order desc)) = spk := by
    cases spk with
    | none => rfl
    | some sp =>
      obtain ⟨hpk, htr⟩ := hpkCl sp rfl
      simp only [Option.map_some, hpk, Nat.mod_eq_of_lt htr]
  have h5 : sct.map (pvwClampSendMsg (F.elemLenBound desc)) = sct := by
    cases sct with
    | none => rfl
    | some ct => exact congrArg some (hctCl ct rfl)
  simp only [sanitizePVWSimState, h1, h2, h3, h4, h5]

private theorem BHIdealInv.sanitize_recDone {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {stS : PVWSimState} {fSt : OTState Bool}
    (hs : BHIdealInv F desc α y (stS, fSt)) :
    sanitizePVWSimState (F.elemLenBound desc) (F.order desc) { stS with recDone := true } =
      { stS with recDone := true } := by
  have hsan := hs.sanitize; dsimp only at hsan
  have h1 := congrArg PVWSimState.crs hsan; have h2 := congrArg PVWSimState.alpha hsan
  have h3 := congrArg PVWSimState.y hsan; have h4 := congrArg PVWSimState.simPK hsan
  have h5 := congrArg PVWSimState.simCT hsan
  simp only [sanitizePVWSimState] at h1 h2 h3 h4 h5 ⊢; simp only [h1, h2, h3, h4, h5]

private theorem BHIdealInv.ct_map_clamp {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {s : PVWSimState × OTState Bool}
    (hs : BHIdealInv F desc α y s) :
    s.1.simCT.map (pvwClampSendMsg (F.elemLenBound desc)) = s.1.simCT := by
  cases h : s.1.simCT with
  | none => rfl
  | some ct => exact congrArg some (hs.hctClamp ct h)

private theorem BHIdealInv.out_some {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {stS : PVWSimState} {fSt : OTState Bool}
    (hs : BHIdealInv F desc α y (stS, fSt)) (hd : stS.recDone = true) :
    ∃ o, fSt.receiverOutput = some o :=
  otState_receiverOutput_exists (hs.hdone.symm.trans hd) fun hdel =>
    let ⟨hm, hr, hab, _⟩ := hs.hdel hdel; ⟨hm, hr, hab⟩

private theorem BHIdealInv.withSimCT {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {α y : ZMod (F.order desc)} {stS stS' : PVWSimState} {fSt : OTState Bool}
    {msgs : OTMessages Bool} {b : Bool} (hs : BHIdealInv F desc α y (stS, fSt))
    (hsm : fSt.senderMsgs = some msgs) (hrc : fSt.receiverChoice = some b)
    (hcrs : stS'.crs = stS.crs) (halpha : stS'.alpha < F.order desc)
    (hy : stS'.y < F.order desc)
    (hpkCl : ∀ sp, stS'.simPK = some sp →
      pvwClampRecvMsg (F.elemLenBound desc) sp.pk = sp.pk ∧ sp.trap < F.order desc)
    (hctCl : ∀ ct, stS'.simCT = some ct → pvwClampSendMsg (F.elemLenBound desc) ct = ct)
    (hdone : stS'.recDone = stS.recDone)
    (hpk' : stS'.simPK.isSome = true) (hct' : stS'.simCT.isSome = true) :
    BHIdealInv F desc α y (stS', fSt) :=
  ⟨hcrs.trans hs.hcrs, halpha, hy, hpkCl, hctCl, hdone.trans hs.hdone, (fun _ => by simp [hrc]),
    (fun _ => ⟨by simp [hsm], by simp [hrc], hpk'⟩),
    (fun hd => by have h := hs.hdel hd; exact ⟨h.1, h.2.1, h.2.2.1, hct'⟩), hs.hab⟩

private def bhIdealBase (s : PVWSimState × OTState Bool) : PVWBothHonestState :=
  { senderMsgs := s.2.senderMsgs, senderCT := s.1.simCT,
    recvBit := s.2.receiverChoice, recvOut := s.2.receiverOutput }

private abbrev BHIdealStepProp (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ)))
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (s : PVWSimState × OTState Bool) : Prop :=
  let Fp := F.toPrimeOrderGroupFamily
  let crs := pvwCRSOfExponents Fp (d κ) α y (α * y)
  let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
  ((ker s).bind fun p => bhEagerStep Fp (d κ) crs true q p) =
    (pvwIdealStep F d κ ∅ q s).bind (fun z => (ker z.2).map (z.1, ·)) ∧
    ∀ z ∈ (pvwIdealStep F d κ ∅ q s).support, BHIdealInv Fp (d κ) α y z.2

private theorem bhIdeal_step_recDone (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) {nq : PVWNetQ} (stS : PVWSimState)
    (fSt : OTState Bool) (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hd : stS.recDone = true) (hnq : (∃ ct, nq = .deliverCT ct) ∨ nq = .abort) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl nq))) (stS, fSt) := by
  obtain ⟨o, ho⟩ := hs.out_some hd
  have hsan := hs.sanitize; dsimp only at hsan
  rcases hnq with ⟨ct, rfl⟩ | rfl <;>
    exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
      (fun _ => by simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
        StateT.run, ho])
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, StateT.run, hd])

private noncomputable def bhIdealDeliverPKCont (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk pk₀ : PVWRecvMsg) (st1 : PVWSimState) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply))
      (RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState) :=
  let B := F.elemLenBound desc; let q := F.order desc
  if pk = pk₀ then do
    let ct ← ProbOracleComp.sample (pvwSampleEncPairIdeal F desc crs pk₀ ⟨false, false⟩)
    pure (.inr (.inl .ack), sanitizePVWSimState B q { st1 with simCT := some ct })
  else pure (.inr (.inl .ack), sanitizePVWSimState B q st1)

private theorem bhIdeal_deliverPK_cont (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (pk pk₀ : PVWRecvMsg) (stS st1 : PVWSimState)
    (fSt : OTState Bool) (msgs : OTMessages Bool) (b : Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs) (hrc : fSt.receiverChoice = some b)
    (hcrs1 : st1.crs = stS.crs) (hdone1 : st1.recDone = stS.recDone) (hct1 : st1.simCT = none)
    (hpk1 : st1.simPK.map (·.pk) = some pk₀)
    (hpkCl : pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) pk₀ = pk₀)
    (hpkSan : sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st1 = st1) :
    let Fp := F.toPrimeOrderGroupFamily
    let crs := pvwCRSOfExponents Fp (d κ) α y (α * y)
    let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
    let step := (evalFotSimProg ∅ (bhIdealDeliverPKCont Fp (d κ) stS.crs pk pk₀ st1) fSt).map
      fun ((r, st'), fs') => (r, (st', fs'))
    bhEagerStep Fp (d κ) crs true (.inr (.inr (.inl (.deliverPK pk))))
        (bhIdealBase (stS, fSt), pk₀) =
      step.bind (fun z => (ker z.2).map (z.1, ·)) ∧
    ∀ z ∈ step.support, BHIdealInv Fp (d κ) α y z.2 := by
  have hcrs : stS.crs = pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  have hclCrs := pvwClampCRS_ofExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)
  have hq := (F.prime_order (d κ)).pos
  have hpk1Some : st1.simPK.isSome = true := by
    cases hp : st1.simPK <;> simp [hp] at hpk1 ⊢
  have hpk1Cl : ∀ sp, st1.simPK = some sp →
      pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) sp.pk = sp.pk ∧
      sp.trap < F.order (d κ) := by
    intro sp hsp
    have hsanSP : (sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
        (F.order (d κ)) st1).simPK = some sp := by rw [hpkSan, hsp]
    simp only [sanitizePVWSimState, hsp, Option.map_some, Option.some.injEq] at hsanSP
    rw [← hsanSP]
    exact ⟨pvwClampRecvMsg_idem _ _, Nat.mod_lt _ hq⟩
  have hspMap : Option.map (fun sp : PVWSimPK =>
      PVWSimPK.mk (pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) sp.pk)
        (sp.trap % F.order (d κ))) st1.simPK = st1.simPK :=
    congrArg PVWSimState.simPK hpkSan
  by_cases heq : pk = pk₀
  · refine ⟨?_, fun z hz => ?_⟩
    · simp only [bhIdealDeliverPKCont, heq, ↓reduceIte, bhEagerStep, bhIdealBase, bhLazyKernel,
        pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, pvwSampleEncPairIdeal, StateT.run,
        hsm, hct, hrc, hcrs, hclCrs, hpkCl, Option.isSome_some, beq_self_eq_true, Bool.and_self,
        evalFotSimProg_bind, evalFotSimProg_sample, evalFotSimProg_pure, Machine.closeEval_bind,
        Machine.closeEval_sample, Machine.closeEval_pure, PMF.bind_map, PMF.map_bind,
        PMF.pure_bind, PMF.pure_map, PMF.bind_bind, Function.comp_def, sanitizePVWSimState,
        hspMap, hpk1, Option.map_some]
    · simp only [bhIdealDeliverPKCont, heq, ↓reduceIte, evalFotSimProg_bind,
        evalFotSimProg_sample, evalFotSimProg_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Function.comp_def] at hz
      rcases hz with ⟨ct, _, hz⟩
      cases hz
      have hspEq : (sanitizePVWSimState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
          (F.order (d κ)) { st1 with simCT := some ct }).simPK = st1.simPK := hspMap
      exact hs.withSimCT hsm hrc
        (by simp [sanitizePVWSimState, hcrs1, hcrs, hclCrs])
        (by simp [sanitizePVWSimState, Nat.mod_lt _ hq])
        (by simp [sanitizePVWSimState, Nat.mod_lt _ hq])
        (fun sp hsp => hpk1Cl sp (hspEq.symm.trans hsp))
        (fun c hc => by
          simp only [sanitizePVWSimState, Option.map_some, Option.some.injEq] at hc
          subst hc
          exact pvwClampSendMsg_idem _ _)
        (by simp [sanitizePVWSimState, hdone1])
        (by simpa only [hspEq] using hpk1Some) (by simp [sanitizePVWSimState])
  · have hne : (pk == pk₀) = false := beq_false_of_ne heq
    refine ⟨?_, fun z hz => ?_⟩
    · simp only [bhIdealDeliverPKCont, heq, hne, ↓reduceIte, bhEagerStep, bhIdealBase,
        bhLazyKernel, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run, hsm, hct,
        hct1, hrc, hpkCl, hpkSan, hpk1, Option.isSome_some, Bool.and_false, Bool.false_eq_true,
        evalFotSimProg_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind]
    · simp only [bhIdealDeliverPKCont, heq, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map,
        PMF.mem_support_pure_iff, hpkSan] at hz
      cases hz
      have hα1 : st1.alpha < F.order (d κ) :=
        congrArg PVWSimState.alpha hpkSan ▸ Nat.mod_lt _ hq
      have hy1 : st1.y < F.order (d κ) := congrArg PVWSimState.y hpkSan ▸ Nat.mod_lt _ hq
      exact ⟨hcrs1.trans hs.hcrs, hα1, hy1, hpk1Cl, (fun _ h => by simp [hct1] at h),
        hdone1.trans hs.hdone, (fun _ => by simp [hrc]), (fun h => by simp [hct1] at h),
        (fun hd => by simpa [hct] using hs.hdel hd), hs.hab⟩

private theorem bhIdeal_step_deliverPK_ready_none (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (α y : ZMod (F.order (d κ))) (pk : PVWRecvMsg) (stS : PVWSimState)
    (fSt : OTState Bool) (msgs : OTMessages Bool) (b : Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hct : stS.simCT = none) (hpk : stS.simPK = none)
    (hsm : fSt.senderMsgs = some msgs) (hrc : fSt.receiverChoice = some b) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  let Fp := F.toPrimeOrderGroupFamily
  let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
  have hsan := hs.sanitize; dsimp only at hsan
  rw [BHIdealStepProp]
  have hsim : pvwIdealStep F d κ ∅ (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) =
      (sampleRandPK Fp (d κ)).eval.bind fun p =>
        (evalFotSimProg ∅
          (bhIdealDeliverPKCont Fp (d κ) stS.crs pk p { stS with simPK := some ⟨p, 0⟩ }) fSt).map
          (fun ((r, st'), fs') => (r, (st', fs'))) := by
    rw [pvwIdealStep_inr]
    simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, Finset.notMem_empty, ↓reduceIte, StateT.run,
      hct, hpk, evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_sample, fot,
      OTState.status, hsm, hrc, Option.isSome_some, Bool.and_self, ProbComp.eval_pure,
      ProbComp.eval_bind, sampleRandPK, PMF.pure_map, PMF.pure_bind, PMF.bind_map, PMF.map_bind,
      PMF.bind_bind, pure_bind, Function.comp_def, bhIdealDeliverPKCont, pvwSampleEncPairIdeal, Fp]
  have hker : ker (stS, fSt) = (sampleRandPK Fp (d κ)).eval.map (bhIdealBase (stS, fSt), ·) := by
    simp [ker, bhLazyKernel, hpk]
  have hsupp : ∀ p ∈ (sampleRandPK Fp (d κ)).eval.support,
      pvwClampRecvMsg (Fp.elemLenBound (d κ)) p = p := by
    intro p hp
    simp only [sampleRandPK, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hp
    rcases hp with ⟨w₁, _, w₂, _, rfl⟩
    simp only [pvwClampRecvMsg, Fp.smul_encode,
      clampWord_of_le (Fp.length_encode_le_elemLenBound (d κ) _)]
  have hsan1 : ∀ p, pvwClampRecvMsg (Fp.elemLenBound (d κ)) p = p →
      sanitizePVWSimState (Fp.elemLenBound (d κ)) (F.order (d κ))
        { stS with simPK := some ⟨p, 0⟩ } = { stS with simPK := some ⟨p, 0⟩ } := fun p hp => by
    have h1 := congrArg PVWSimState.crs hsan; have h2 := congrArg PVWSimState.alpha hsan
    have h3 := congrArg PVWSimState.y hsan; have h4 := congrArg PVWSimState.simCT hsan
    simp only [sanitizePVWSimState] at h1 h2 h3 h4 ⊢
    simp only [h1, h2, h3, h4, hp, Option.map_some, Nat.zero_mod, Fp]
  rw [hsim]; refine ⟨?_, fun z hz => ?_⟩
  · change ((ker (stS, fSt)).bind _) = _
    rw [hker, PMF.bind_map, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun p hp =>
      (bhIdeal_deliverPK_cont F d κ α y pk p stS { stS with simPK := some ⟨p, 0⟩ } fSt msgs b hs
        hct hsm hrc rfl rfl hct rfl (hsupp p hp) (hsan1 p (hsupp p hp))).1
  · rw [PMF.mem_support_bind_iff] at hz; rcases hz with ⟨p, hp, hz⟩
    exact (bhIdeal_deliverPK_cont F d κ α y pk p stS { stS with simPK := some ⟨p, 0⟩ } fSt msgs b
      hs hct hsm hrc rfl rfl hct rfl (hsupp p hp) (hsan1 p (hsupp p hp))).2 z hz

private theorem bhIdeal_step_deliverPK_ready (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (pk : PVWRecvMsg) (stS : PVWSimState)
    (fSt : OTState Bool) (msgs : OTMessages Bool) (b : Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hct : stS.simCT = none) (hsm : fSt.senderMsgs = some msgs)
    (hrc : fSt.receiverChoice = some b) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  let Fp := F.toPrimeOrderGroupFamily
  let ker := bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ))
  have hsan := hs.sanitize; dsimp only at hsan
  cases hpk : stS.simPK with
  | none => exact bhIdeal_step_deliverPK_ready_none F d κ α y pk stS fSt msgs b hs hct hpk hsm hrc
  | some sp =>
    rw [BHIdealStepProp]
    have hsim : pvwIdealStep F d κ ∅ (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) =
        (evalFotSimProg ∅ (bhIdealDeliverPKCont Fp (d κ) stS.crs pk sp.pk stS) fSt).map
          (fun ((r, st'), fs') => (r, (st', fs'))) := by
      rw [pvwIdealStep_inr]
      simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, Finset.notMem_empty, ↓reduceIte,
        StateT.run, hct, hpk, evalFotSimProg_bind, evalFotSimProg_query_inr, fot, OTState.status,
        hsm, hrc, Option.isSome_some, Bool.and_self, ProbComp.eval_pure, PMF.pure_map,
        PMF.pure_bind, pure_bind, bhIdealDeliverPKCont, pvwSampleEncPairIdeal, Fp]
    have hker : ker (stS, fSt) = PMF.pure (bhIdealBase (stS, fSt), sp.pk) := by
      simp [ker, bhLazyKernel, hpk]
    rw [hsim]; change ((ker (stS, fSt)).bind _) = _ ∧ _; rw [hker, PMF.pure_bind]
    exact bhIdeal_deliverPK_cont F d κ α y pk sp.pk stS stS fSt msgs b hs hct hsm hrc rfl rfl hct
      (by simp [hpk]) (hs.hpkClamp sp hpk).1 hsan

private theorem bhIdeal_step_inl_zero (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hnoDel : fSt.senderMsgs = none ∨ fSt.receiverChoice = none → fSt.delivered = false) :
    BHIdealStepProp F d κ α y (.inl (0, x)) (stS, fSt) := by
  cases x with
  | send msgs =>
    cases hsm : fSt.senderMsgs with
    | none =>
      have hdF := hnoDel (Or.inl hsm)
      refine bhLazy_det (s' := (stS, { fSt with senderMsgs := some msgs })) none rfl
        ⟨hs.hcrs, hs.halpha, hs.hy, hs.hpkClamp, hs.hctClamp, hs.hdone, hs.hpk,
          (fun h => by have := hs.hct h; simp [hsm] at this),
          (fun hd => by simp [hdF] at hd), hs.hab⟩
        (fun _ => by
          simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run, hsm,
            OTState.receiverOutput, hdF])
        (by
          rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 0)]
          simp [fot, hsm])
    | some _ =>
      exact bhLazy_det none rfl hs
        (fun _ => by
          simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run, hsm])
        (by
          rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 0)]
          simp [fot, hsm])
  | choose _ | query =>
    exact bhLazy_det none rfl hs
      (fun _ => by
        simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run])
      (by
        rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 0)]
        simp [fot])

private theorem bhIdeal_step_inl_one (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    (hnoDel : fSt.senderMsgs = none ∨ fSt.receiverChoice = none → fSt.delivered = false) :
    BHIdealStepProp F d κ α y (.inl (1, x)) (stS, fSt) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases x with
  | choose b =>
    cases hrc : fSt.receiverChoice with
    | none =>
      have hdF := hnoDel (Or.inr hrc)
      refine bhLazy_det (s' := (stS, { fSt with receiverChoice := some b })) none rfl
        ⟨hs.hcrs, hs.halpha, hs.hy, hs.hpkClamp, hs.hctClamp, hs.hdone, (fun _ => rfl),
          (fun h => by have := hs.hct h; simp [hrc] at this),
          (fun hd => by simp [hdF] at hd), hs.hab⟩
        (fun _ => by
          simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run,
            h10, hrc, OTState.receiverOutput, hdF])
        (by
          rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 1)]
          simp [fot, h10, hrc])
    | some _ =>
      exact bhLazy_det none rfl hs
        (fun _ => by
          simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
            StateT.run, h10, hrc])
        (by
          rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 1)]
          simp [fot, h10, hrc])
  | query =>
    exact bhLazy_det fSt.receiverOutput rfl hs
      (fun _ => by
        simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run, h10])
      (by
        rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 1)]
        simp [fot, h10])
  | send _ =>
    exact bhLazy_det none rfl hs
      (fun _ => by
        simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run, h10])
      (by
        rw [pvwIdealStep_inl_of_notMem _ _ _ (Finset.notMem_empty 1)]
        simp [fot, h10])

private theorem bhIdeal_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (i : Fin 2) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inl (i, x)) (stS, fSt) := by
  have hnoDel : fSt.senderMsgs = none ∨ fSt.receiverChoice = none → fSt.delivered = false := by
    intro h
    cases hd : fSt.delivered with
    | false => rfl
    | true =>
      have h' := hs.hdel hd
      dsimp only at h'
      rcases h with hm | hr <;> simp_all
  fin_cases i
  · exact bhIdeal_step_inl_zero F d κ α y x stS fSt hs hnoDel
  · exact bhIdeal_step_inl_one F d κ α y x stS fSt hs hnoDel

private theorem bhIdeal_step_readPK_none (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt))
    {b : Bool} (hrc : fSt.receiverChoice = some b) (hpk : stS.simPK = none) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl .readPK))) (stS, fSt) := by
  have hcrs : stS.crs = pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  have hclCrs := pvwClampCRS_ofExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)
  have hsan := hs.sanitize; have hctMap := hs.ct_map_clamp; dsimp only at hsan hctMap
  have hq := (F.prime_order (d κ)).pos
  have hsmulCl : ∀ w₁ w₂ : ℕ,
      pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
        { a := F.smul (d κ, w₁ % F.order (d κ), F.encode (d κ) (F.generator (d κ))),
          b := F.smul (d κ, w₂ % F.order (d κ), F.encode (d κ) (F.generator (d κ))) } =
        { a := F.smul (d κ, w₁ % F.order (d κ), F.encode (d κ) (F.generator (d κ))),
          b := F.smul (d κ, w₂ % F.order (d κ), F.encode (d κ) (F.generator (d κ))) } :=
    fun w₁ w₂ => by
      simp only [pvwClampRecvMsg, F.smul_encode,
        clampWord_of_le (F.toPrimeOrderGroupFamily.length_encode_le_elemLenBound (d κ) _)]
  rw [BHIdealStepProp, pvwIdealStep_inr]
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [bhLazyKernel, bhIdealBase, bhEagerStep, pvwBothHonestMachineIdeal,
      pvwBothHonestMachineWith, pvwOTSimAtIdeal, pvwOTSimAtWith, sampleRandPK,
      Finset.notMem_empty, ↓reduceIte, StateT.run, hpk, hrc, Option.map_none, Option.map_some,
      Option.isSome_some, evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_sample,
      evalFotSimProg_pure, fot, OTState.status, ProbComp.eval_bind, ProbComp.eval_pure,
      Machine.closeEval_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
      PMF.bind_bind, Function.comp_def, sanitizePVWSimState, hsmulCl, hctMap]
  · simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, Finset.notMem_empty, ↓reduceIte,
      StateT.run, hpk, evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_sample,
      evalFotSimProg_pure, fot, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
      OTState.status, hrc, Option.isSome_some, PMF.bind_map, PMF.map_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Function.comp_def] at hz
    rcases hz with ⟨w₁, _, w₂, _, hz⟩; cases hz
    refine ⟨by simp [sanitizePVWSimState, hcrs, hclCrs],
      by simp [sanitizePVWSimState, Nat.mod_lt _ hq],
      by simp [sanitizePVWSimState, Nat.mod_lt _ hq], fun sp hsp => ?_, fun ct hct => ?_,
      hs.hdone, (fun _ => by simp [hrc]),
      (fun h => ⟨(hs.hct (by simpa [sanitizePVWSimState] using h)).1, by simp [hrc],
        by simp [sanitizePVWSimState]⟩),
      (fun hd => by
        have h := hs.hdel hd
        exact ⟨h.1, h.2.1, h.2.2.1, by simpa [sanitizePVWSimState] using h.2.2.2⟩), hs.hab⟩
    · simp only [sanitizePVWSimState, Option.map_some, Option.some.injEq] at hsp
      subst hsp; exact ⟨pvwClampRecvMsg_idem _ _, Nat.mod_lt _ hq⟩
    · cases hsc : stS.simCT with
      | none => simp [sanitizePVWSimState, hsc] at hct
      | some _ =>
        simp only [sanitizePVWSimState, hsc, Option.map_some, Option.some.injEq] at hct
        subst hct; exact pvwClampSendMsg_idem _ _

private theorem bhIdeal_step_readPK (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl .readPK))) (stS, fSt) := by
  have hsan := hs.sanitize; dsimp only at hsan
  cases hrc : fSt.receiverChoice with
  | none =>
    have hpkN : stS.simPK = none := by
      cases hp : stS.simPK with
      | none => rfl
      | some _ => have := hs.hpk (by simp [hp]); simp [hrc] at this
    exact bhLazy_det (Sum.inr (.inl (.pk none))) rfl hs
      (fun _ => by simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
        StateT.run, hrc])
      (by rw [pvwIdealStep_inr]
          simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, StateT.run, hpkN, hrc, evalFotSimProg_bind,
            evalFotSimProg_query_inr, fot, OTState.status])
  | some _ =>
    cases hpk : stS.simPK with
    | none => exact bhIdeal_step_readPK_none F d κ α y stS fSt hs hrc hpk
    | some sp =>
      rw [BHIdealStepProp, pvwIdealStep_inr]
      have hclPK := (hs.hpkClamp sp hpk).1
      simp [bhLazyKernel, bhIdealBase, bhEagerStep, pvwBothHonestMachineIdeal,
        pvwBothHonestMachineWith, pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, hclPK, StateT.run, hpk,
        hrc, hs]

private theorem bhIdeal_step_deliverCT (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (ct : PVWSendMsg) (stS : PVWSimState)
    (fSt : OTState Bool) (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl (.deliverCT ct)))) (stS, fSt) := by
  have hcrs : stS.crs = pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y) := hs.hcrs
  have hsan := hs.sanitize; dsimp only at hsan
  have hsanRD := hs.sanitize_recDone
  cases hd : stS.recDone with
  | true => exact bhIdeal_step_recDone F d κ α y stS fSt hs hd (.inl ⟨ct, rfl⟩)
  | false =>
    obtain ⟨hdel, hab⟩ := Bool.or_eq_false_iff.mp (hs.hdone.symm.trans hd)
    dsimp only at hdel hab
    have ho : fSt.receiverOutput = none := by simp [OTState.receiverOutput, hdel, hab]
    by_cases hmatch : stS.simCT = some ct
    · obtain ⟨hm, hr, _⟩ := hs.hct (by simp [hmatch])
      cases hsm : fSt.senderMsgs <;> [simp [hsm] at hm; skip]
      cases hrc : fSt.receiverChoice <;> [simp [hrc] at hr; skip]
      refine bhLazy_det (s' := ({ stS with recDone := true }, { fSt with delivered := true }))
        (Sum.inr (.inl .ack)) rfl
        ⟨hcrs, hs.halpha, hs.hy, hs.hpkClamp, hs.hctClamp, rfl, hs.hpk, hs.hct,
          (fun _ => ⟨by simp [hsm], by simp [hrc], hab, by simp [hmatch]⟩),
          (fun h => by rw [hab] at h; cases h)⟩
        (fun _ => by simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, hmatch, hsm, hrc, hdel, hab, OTState.receiverOutput])
        (by rw [hmatch] at hsanRD
            rw [pvwIdealStep_inr]
            simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, hsanRD, Finset.notMem_empty,
              decide_false, hd, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hmatch,
              beq_self_eq_true, StateT.run, evalFotSimProg_bind, evalFotSimProg_query_inr,
              evalFotSimProg_pure, fot, hsm, hrc, hab, Option.isSome_some, Bool.not_false,
              Bool.and_self, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind])
    · have hne : (stS.simCT == some ct) = false := beq_false_of_ne hmatch
      exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
        (fun _ => by cases hsm : fSt.senderMsgs <;> cases hrc : fSt.receiverChoice <;>
          simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run,
            ho, hne, hsm, hrc])
        (by rw [pvwIdealStep_inr]
            simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, StateT.run, hd, hne])

private theorem bhIdeal_step_deliverPK (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (pk : PVWRecvMsg)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  have hsan := hs.sanitize
  dsimp only at hsan
  cases hct : stS.simCT with
  | some _ =>
    exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
      (fun _ => by
        simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run, hct])
      (by
        rw [pvwIdealStep_inr]
        simp [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, hct])
  | none =>
    cases hsm : fSt.senderMsgs with
    | none =>
      exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
        (fun _ => by
          simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run, hct,
            hsm])
        (by
          rw [pvwIdealStep_inr]
          simp [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, hct, evalFotSimProg_bind,
            evalFotSimProg_query_inr, fot, OTState.status, hsm])
    | some msgs =>
      cases hrc : fSt.receiverChoice with
      | none =>
        exact bhLazy_det (Sum.inr (.inl .ack)) rfl hs
          (fun _ => by
            simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run, hct,
              hsm, hrc])
          (by
            rw [pvwIdealStep_inr]
            simp [pvwOTSimAtIdeal, pvwOTSimAtWith, StateT.run, hsan, hct, evalFotSimProg_bind,
              evalFotSimProg_query_inr, fot, OTState.status, hsm, hrc])
      | some b =>
        exact bhIdeal_step_deliverPK_ready F d κ α y pk stS fSt msgs b hs hct hsm hrc

private theorem bhIdeal_step_abort (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ)))
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr (.inr (.inl .abort))) (stS, fSt) := by
  have hsan := hs.sanitize
  have hsanRD := hs.sanitize_recDone
  dsimp only at hsan
  cases hd : stS.recDone with
  | true => exact bhIdeal_step_recDone F d κ α y stS fSt hs hd (.inr rfl)
  | false =>
    obtain ⟨hdel, hab⟩ := Bool.or_eq_false_iff.mp (hs.hdone.symm.trans hd)
    dsimp only at hdel hab
    exact bhLazy_det (s' := ({ stS with recDone := true }, { fSt with aborted := true }))
      (Sum.inr (.inl .ack)) rfl
      ⟨hs.hcrs, hs.halpha, hs.hy, hs.hpkClamp, hs.hctClamp, by simp, hs.hpk, hs.hct,
        (fun h => by rw [hdel] at h; cases h), (fun _ => hdel)⟩
      (fun _ => by
        simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, hdel, hab, OTState.receiverOutput])
      (by
        rw [pvwIdealStep_inr]
        simp only [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, hsanRD, Finset.notMem_empty,
          decide_false, hd, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run,
          evalFotSimProg_bind, evalFotSimProg_query_inr, evalFotSimProg_pure, fot, hdel,
          Bool.not_false, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind])

private theorem bhIdeal_step_inr (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (α y : ZMod (F.order (d κ))) (qNet : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (stS : PVWSimState) (fSt : OTState Bool)
    (hs : BHIdealInv F.toPrimeOrderGroupFamily (d κ) α y (stS, fSt)) :
    BHIdealStepProp F d κ α y (.inr qNet) (stS, fSt) := by
  let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)
  have hcrs : stS.crs = crs := hs.hcrs
  have hclCrs := pvwClampCRS_ofExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)
  have hsan := hs.sanitize
  have hctMap := hs.ct_map_clamp
  dsimp only at hsan hctMap
  rcases qNet with ⟨i, x⟩ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · exact bhLazy_det (Sum.inl none) rfl hs (fun _ => rfl)
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, StateT.run])
  · exact bhIdeal_step_readPK F d κ α y stS fSt hs
  · exact bhIdeal_step_deliverPK F d κ α y pk stS fSt hs
  · exact bhLazy_det (Sum.inr (.inl (.ct stS.simCT))) rfl hs
      (fun _ => by
        simp [bhIdealBase, pvwBothHonestMachineIdeal, pvwBothHonestMachineWith,
          StateT.run, hctMap])
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, StateT.run])
  · exact bhIdeal_step_deliverCT F d κ α y ct stS fSt hs
  · exact bhIdeal_step_abort F d κ α y stS fSt hs
  · exact bhLazy_det (Sum.inr (.inr (.inl none))) rfl hs (fun _ => rfl)
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, StateT.run])
  · exact bhLazy_det (Sum.inr (.inr (.inr crs))) rfl hs
      (fun _ => by
        simp [pvwBothHonestMachineIdeal, pvwBothHonestMachineWith, StateT.run, hclCrs, crs])
      (by rw [pvwIdealStep_inr]; simp [pvwOTSimAtIdeal, pvwOTSimAtWith, hsan, hcrs, StateT.run])

private theorem bhReal_pt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwFixedCRSMachineIdeal F desc (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y))
        ∅).run prog).eval =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r =>
        ((pvwBothHonestMachineIdeal F.toPrimeOrderGroupFamily desc
          (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y (α * y))
          { a := F.encode desc (r • F.generator desc),
            b := F.encode desc ((α * r) • F.generator desc) } false).run prog).eval := by
  let Fp := F.toPrimeOrderGroupFamily; let crs := pvwCRSOfExponents Fp desc α y (α * y)
  have heq : ∀ q (p : PVWBothHonestState × PVWRecvMsg),
      Machine.closeEval (((bhEagerPKMachine Fp desc crs (sampleDecPK Fp desc α) false).handle
        q).run p) = bhEagerStep Fp desc crs false q p := fun _ _ => Machine.closeEval_map _ _
  have hk := (Machine.eval_run_eq_of_kernel
    (bhEagerPKMachine Fp desc crs (sampleDecPK Fp desc α) false)
    (pvwFixedCRSMachineIdeal F desc crs ∅) (BHRealInv Fp desc α y)
    (bhLazyKernel bhRealBase (fun s => s.recvChoice.map (·.pk)) (sampleDecPK Fp desc α))
    (fun q st hs => (congrArg _ (funext (heq q))).trans (by cases q with
      | inl p => exact (bhReal_step_inl F desc α y p.1 p.2 st hs).1
      | inr qn => exact (bhReal_step_inr F desc α y qn st hs).1))
    (fun q st hs => by cases q with
      | inl p => exact (bhReal_step_inl F desc α y p.1 p.2 st hs).2
      | inr qn => exact (bhReal_step_inr F desc α y qn st hs).2)
    (by simp [bhEagerPKMachine, paramInitMachine, pvwFixedCRSMachineIdeal, pvwFixedCRSMachineWith,
      bhLazyKernel, bhRealBase])
    (fun s hs => by
      obtain rfl : s = {} := (PMF.mem_support_pure_iff _ _).mp hs
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩) prog).symm
  refine hk.trans ((eval_run_paramInitMachine (sampleDecPK Fp desc α) ({} : PVWBothHonestState)
    (fun pk => (pvwBothHonestMachineIdeal Fp desc crs pk false).handle) prog).trans ?_)
  simp only [sampleDecPK, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    PMF.bind_bind, PMF.pure_bind, ZMod.natCast_zmod_val, crs, Fp]; rfl

private theorem bhIdeal_pt (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (α y : ZMod (F.order (d κ))) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwIdealFromInit F d κ ∅
        { crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y),
          alpha := α.val, y := y.val }).run prog).eval =
      (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₁ =>
        (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₂ =>
          ((pvwBothHonestMachineIdeal F.toPrimeOrderGroupFamily (d κ)
            (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y))
            { a := F.encode (d κ) (w₁ • F.generator (d κ)),
              b := F.encode (d κ) (w₂ • F.generator (d κ)) } true).run prog).eval := by
  let Fp := F.toPrimeOrderGroupFamily; let crs := pvwCRSOfExponents Fp (d κ) α y (α * y)
  have heq : ∀ q (p : PVWBothHonestState × PVWRecvMsg),
      Machine.closeEval (((bhEagerPKMachine Fp (d κ) crs (sampleRandPK Fp (d κ)) true).handle
        q).run p) = bhEagerStep Fp (d κ) crs true q p := fun _ _ => Machine.closeEval_map _ _
  have hk := (Machine.eval_run_eq_of_kernel
    (bhEagerPKMachine Fp (d κ) crs (sampleRandPK Fp (d κ)) true)
    (pvwIdealFromInit F d κ ∅ { crs := crs, alpha := α.val, y := y.val })
    (BHIdealInv Fp (d κ) α y)
    (bhLazyKernel bhIdealBase (fun t => t.1.simPK.map (·.pk)) (sampleRandPK Fp (d κ)))
    (fun q s hs => (congrArg _ (funext (heq q))).trans (by cases q with
      | inl p => exact (bhIdeal_step_inl F d κ α y p.1 p.2 s.1 s.2 hs).1
      | inr qn => exact (bhIdeal_step_inr F d κ α y qn s.1 s.2 hs).1))
    (fun q s hs => by cases q with
      | inl p => exact (bhIdeal_step_inl F d κ α y p.1 p.2 s.1 s.2 hs).2
      | inr qn => exact (bhIdeal_step_inr F d κ α y qn s.1 s.2 hs).2)
    (by simp [bhEagerPKMachine, paramInitMachine, pvwIdealFromInit, pvwIdealFromInitWith,
      bhLazyKernel, bhIdealBase, OTState.receiverOutput])
    (fun s hs => by
      obtain rfl : s = ({ crs := crs, alpha := α.val, y := y.val }, {}) :=
        (PMF.mem_support_pure_iff _ _).mp hs
      exact ⟨rfl, α.val_lt, y.val_lt, (fun _ h => by cases h), (fun _ h => by cases h), rfl,
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h)⟩)
    prog).symm
  refine hk.trans ((eval_run_paramInitMachine (sampleRandPK Fp (d κ)) ({} : PVWBothHonestState)
    (fun pk => (pvwBothHonestMachineIdeal Fp (d κ) crs pk true).handle) prog).trans ?_)
  simp only [sampleRandPK, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    PMF.bind_bind, PMF.pure_bind, Nat.mod_eq_of_lt (ZMod.val_lt _), F.smul_encode,
    ZMod.natCast_zmod_val, crs, Fp]; rfl

private theorem bh_real_to_realIdeal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ Z κ z).eval)
      (uQ.bind fun α => uQ.bind fun y => (draw κ).eval.bind fun w =>
        ((pvwFixedCRSMachineIdeal F desc (pvwCRSOfExponents Fp desc α y (α * y)) ∅).run
          (Z κ w)).eval) ≤ 7 / 2 ^ κ := by
  intro Fp desc uQ
  let gReal := (draw κ).eval.bind fun z =>
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ Z κ z).eval
  let gRealU := uQ.bind fun α => uQ.bind fun y => (draw κ).eval.bind fun w =>
    ((pvwFixedCRSMachine F desc (pvwCRSOfExponents Fp desc α y (α * y)) κ ∅).run (Z κ w)).eval
  have h1le : Game.advantage gReal gRealU ≤ 2 / 2 ^ κ := by
    have hL : gReal = (F.sampleExp κ desc).eval.bind fun α =>
        (F.sampleExp κ desc).eval.bind fun y => (draw κ).eval.bind fun w =>
          ((pvwFixedCRSMachine F desc (pvwCRSOfExponents Fp desc (α : ZMod (F.order desc))
            (y : ZMod (F.order desc)) ((α : ZMod (F.order desc)) * (y : ZMod (F.order desc))))
            κ ∅).run (Z κ w)).eval := by
      simp only [gReal, exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS, pvwRealCRS_eval,
        PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, desc, Fp]
      rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
    rw [hL]
    exact Fp.advantage_bind_sampleExp_pair_le κ desc fun α y => (draw κ).eval.bind fun w =>
      ((pvwFixedCRSMachine F desc (pvwCRSOfExponents Fp desc α y (α * y)) κ ∅).run (Z κ w)).eval
  have h2le : Game.advantage gRealU (uQ.bind fun α => uQ.bind fun y => (draw κ).eval.bind fun w =>
      ((pvwFixedCRSMachineIdeal F desc (pvwCRSOfExponents Fp desc α y (α * y)) ∅).run
        (Z κ w)).eval) ≤ 5 / 2 ^ κ :=
    Game.advantage_bind_le_nnreal uQ _ _ fun α => Game.advantage_bind_le_nnreal uQ _ _ fun y =>
      Game.advantage_bind_le_nnreal (draw κ).eval _ _ (fun w => by
        have h := advantage_pvwFixedCRSMachine_ideal_le F desc
          (pvwCRSOfExponents Fp desc α y (α * y)) κ ∅ (Z κ w)
        simp only [Finset.notMem_empty, ↓reduceIte] at h
        exact h.trans_eq (by simp only [← add_div]; norm_num))
  have hsum : (2 / 2 ^ κ : ℝ≥0) + 5 / 2 ^ κ = 7 / 2 ^ κ := by simp only [← add_div]; norm_num
  exact (Game.advantage_triangle _ gRealU _).trans ((add_le_add h1le h2le).trans_eq hsum)

private theorem bh_real_to_ddhReal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ Z κ z).eval)
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
        (pvwDDHDistinguisher F ∅ Z draw) κ) ≤ 12 / 2 ^ κ := by
  let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
  let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
  let pkOf (w₁ w₂ : ZMod (F.order desc)) : PVWRecvMsg :=
    { a := F.encode desc (w₁ • F.generator desc), b := F.encode desc (w₂ • F.generator desc) }
  let gReal := (draw κ).eval.bind fun z =>
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ Z κ z).eval
  let gRealIdeal := uQ.bind fun α => uQ.bind fun y => (draw κ).eval.bind fun w =>
    ((pvwFixedCRSMachineIdeal F desc (pvwCRSOfExponents Fp desc α y (α * y)) ∅).run (Z κ w)).eval
  let gDDHRealU := uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun y => (draw κ).eval.bind fun w =>
    ((pvwBothHonestMachine Fp desc κ (pvwCRSOfExponents Fp desc α y (α * y))
      (pkOf w₁ (α * w₁)) false).run (Z κ w)).eval
  let gDDHReal := Fp.ddhRealGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F ∅ Z draw) κ
  have h12le : Game.advantage gReal gRealIdeal ≤ 7 / 2 ^ κ := bh_real_to_realIdeal_le F d Z draw κ
  have h3le : Game.advantage gRealIdeal gDDHRealU ≤ 4 / 2 ^ κ := by
    have hEq : gRealIdeal = uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun y =>
        (draw κ).eval.bind fun w =>
          ((pvwBothHonestMachineIdeal Fp desc (pvwCRSOfExponents Fp desc α y (α * y))
            (pkOf w₁ (α * w₁)) false).run (Z κ w)).eval := by
      simp only [gRealIdeal, bhReal_pt, pkOf, Fp, desc]
      refine congrArg uQ.bind (funext fun α => ?_)
      exact (congrArg uQ.bind (funext fun y => PMF.bind_comm (draw κ).eval uQ _)).trans
        (PMF.bind_comm uQ uQ _)
    rw [hEq]
    refine Game.advantage_bind_le_nnreal uQ _ _ fun α =>
      Game.advantage_bind_le_nnreal uQ _ _ fun w₁ => Game.advantage_bind_le_nnreal uQ _ _ fun y =>
        Game.advantage_bind_le_nnreal (draw κ).eval _ _ (fun w => by
          rw [Game.advantage_comm]
          exact advantage_pvwBothHonestMachine_ideal_le Fp desc κ
            (pvwCRSOfExponents Fp desc α y (α * y)) (pkOf w₁ (α * w₁)) false (Z κ w))
  have h4le : Game.advantage gDDHRealU gDDHReal ≤ 1 / 2 ^ κ := by
    have hR : gDDHReal = uQ.bind fun α => uQ.bind fun w₁ => (F.sampleExp κ desc).eval.bind fun y =>
        (draw κ).eval.bind fun w =>
          ((pvwBothHonestMachine Fp desc κ (pvwCRSOfExponents Fp desc α (y : ZMod (F.order desc))
            (α * (y : ZMod (F.order desc)))) (pkOf w₁ (α * w₁)) false).run (Z κ w)).eval := by
      simp only [gDDHReal, PrimeOrderGroupFamily.ddhRealGame, Game.withSetup_pure,
        eval_ddhRealExperiment, pvwDDHDistinguisher, Finset.notMem_empty, ↓reduceIte,
        ProbComp.eval_bind, F.smul_encode, smul_smul, pvwCRSOfExponents, pkOf, uQ, desc, Fp]
      refine congrArg uQ.bind (funext fun α => congrArg uQ.bind (funext fun w₁ =>
        congrArg (F.sampleExp κ desc).eval.bind (funext fun y => ?_)))
      rw [mul_comm (y : ZMod (F.order desc)) α]
    rw [hR]
    refine Game.advantage_bind_le_nnreal uQ _ _ fun α =>
      Game.advantage_bind_le_nnreal uQ _ _ (fun w₁ => by
        rw [Game.advantage_comm]
        exact Fp.advantage_bind_sampleExp_le κ desc fun y =>
          (draw κ).eval.bind fun w => ((pvwBothHonestMachine Fp desc κ
            (pvwCRSOfExponents Fp desc α y (α * y)) (pkOf w₁ (α * w₁)) false).run (Z κ w)).eval)
  have hsum : (7 / 2 ^ κ : ℝ≥0) + 4 / 2 ^ κ + 1 / 2 ^ κ = 12 / 2 ^ κ := by
    simp only [← add_div]; norm_num
  calc Game.advantage gReal gDDHReal
      ≤ Game.advantage gReal gRealIdeal + Game.advantage gRealIdeal gDDHReal :=
        Game.advantage_triangle _ _ _
    _ ≤ 7 / 2 ^ κ + (Game.advantage gRealIdeal gDDHRealU + Game.advantage gDDHRealU gDDHReal) :=
        add_le_add h12le (Game.advantage_triangle _ _ _)
    _ ≤ 7 / 2 ^ κ + (4 / 2 ^ κ + 1 / 2 ^ κ) := add_le_add le_rfl (add_le_add h3le h4le)
    _ = 12 / 2 ^ κ := by rw [← hsum]; ring

private theorem bh_ddhRand_to_bhTrue_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    Game.advantage
      (Fp.ddhRandomGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F ∅ Z draw) κ)
      (uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
        (draw κ).eval.bind fun w =>
          ((pvwBothHonestMachineIdeal Fp desc (pvwCRSOfExponents Fp desc α y (α * y))
            { a := F.encode desc (w₁ • F.generator desc),
              b := F.encode desc (w₂ • F.generator desc) } true).run (Z κ w)).eval) ≤
      (F.order desc : ℝ≥0)⁻¹ + 5 / 2 ^ κ := by
  intro Fp desc uQ
  let pkOf (w₁ w₂ : ZMod (F.order desc)) : PVWRecvMsg :=
    { a := F.encode desc (w₁ • F.generator desc), b := F.encode desc (w₂ • F.generator desc) }
  let gDDHRand := Fp.ddhRandomGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F ∅ Z draw) κ
  let gDDHRandU := uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
    (draw κ).eval.bind fun w =>
      ((pvwBothHonestMachine Fp desc κ (pvwCRSOfExponents Fp desc α y (α * y))
        (pkOf w₁ w₂) false).run (Z κ w)).eval
  let gBHFalse := uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
    (draw κ).eval.bind fun w =>
      ((pvwBothHonestMachineIdeal Fp desc (pvwCRSOfExponents Fp desc α y (α * y))
        (pkOf w₁ w₂) false).run (Z κ w)).eval
  let gBHTrue := uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
    (draw κ).eval.bind fun w =>
      ((pvwBothHonestMachineIdeal Fp desc (pvwCRSOfExponents Fp desc α y (α * y))
        (pkOf w₁ w₂) true).run (Z κ w)).eval
  have h5le : Game.advantage gDDHRand gDDHRandU ≤ 1 / 2 ^ κ := by
    have hL : gDDHRand = uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ =>
        (F.sampleExp κ desc).eval.bind fun y => (draw κ).eval.bind fun w =>
          ((pvwBothHonestMachine Fp desc κ (pvwCRSOfExponents Fp desc α (y : ZMod (F.order desc))
            (α * (y : ZMod (F.order desc)))) (pkOf w₁ w₂) false).run (Z κ w)).eval := by
      simp only [gDDHRand, PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup_pure,
        eval_ddhRandomExperiment, pvwDDHDistinguisher, Finset.notMem_empty, ↓reduceIte,
        ProbComp.eval_bind, F.smul_encode, smul_smul, pvwCRSOfExponents, pkOf, uQ, desc, Fp]
      refine congrArg uQ.bind (funext fun α => congrArg uQ.bind (funext fun w₁ =>
        congrArg uQ.bind (funext fun w₂ =>
          congrArg (F.sampleExp κ desc).eval.bind (funext fun y => ?_))))
      rw [mul_comm (y : ZMod (F.order desc)) α]
    rw [hL]
    refine Game.advantage_bind_le_nnreal uQ _ _ fun α =>
      Game.advantage_bind_le_nnreal uQ _ _ fun w₁ => Game.advantage_bind_le_nnreal uQ _ _ fun w₂ =>
        Fp.advantage_bind_sampleExp_le κ desc fun y => (draw κ).eval.bind fun w =>
          ((pvwBothHonestMachine Fp desc κ
            (pvwCRSOfExponents Fp desc α y (α * y)) (pkOf w₁ w₂) false).run (Z κ w)).eval
  have h6le : Game.advantage gDDHRandU gBHFalse ≤ 4 / 2 ^ κ :=
    Game.advantage_bind_le_nnreal uQ _ _ fun α => Game.advantage_bind_le_nnreal uQ _ _ fun w₁ =>
      Game.advantage_bind_le_nnreal uQ _ _ fun w₂ => Game.advantage_bind_le_nnreal uQ _ _ fun y =>
        Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun w =>
          advantage_pvwBothHonestMachine_ideal_le Fp desc κ
            (pvwCRSOfExponents Fp desc α y (α * y)) (pkOf w₁ w₂) false (Z κ w)
  have h7le : Game.advantage gBHFalse gBHTrue ≤ (F.order desc : ℝ≥0)⁻¹ :=
    Game.advantage_bind_le_nnreal uQ _ _ fun α => Game.advantage_bind_le_nnreal uQ _ _ fun w₁ =>
      (Game.advantage_uniform_bind_of_eq_of_ne (α * w₁) _ _ fun w₂ hw =>
        congrArg _ (funext fun y => congrArg _ (funext fun w =>
          eval_bothHonest_false_eq_true_of_ne Fp desc α y w₁ w₂ hw (Z κ w)))).trans_eq (one_div _)
  have hsum : (1 / 2 ^ κ : ℝ≥0) + 4 / 2 ^ κ = 5 / 2 ^ κ := by simp only [← add_div]; norm_num
  calc Game.advantage gDDHRand gBHTrue
      ≤ Game.advantage gDDHRand gDDHRandU + Game.advantage gDDHRandU gBHTrue :=
        Game.advantage_triangle _ _ _
    _ ≤ 1 / 2 ^ κ + (Game.advantage gDDHRandU gBHFalse + Game.advantage gBHFalse gBHTrue) :=
        add_le_add h5le (Game.advantage_triangle _ _ _)
    _ ≤ 1 / 2 ^ κ + (4 / 2 ^ κ + (F.order desc : ℝ≥0)⁻¹) :=
        add_le_add le_rfl (add_le_add h6le h7le)
    _ = (F.order desc : ℝ≥0)⁻¹ + 5 / 2 ^ κ := by rw [← hsum]; ring

private theorem bh_idealSampU_to_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    Game.advantage
      (uQ.bind fun α => uQ.bind fun y => (draw κ).eval.bind fun w =>
        ((pvwIdealFromInitSampled F d κ ∅
          { crs := pvwCRSOfExponents Fp desc α y (α * y), alpha := α.val, y := y.val }).run
            (Z κ w)).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) ∅ Z κ z).eval) ≤ 2 / 2 ^ κ := by
  intro Fp desc uQ
  have hcond : (decide ((0 : Fin 2) ∉ (∅ : Finset (Fin 2))) &&
      decide ((1 : Fin 2) ∈ (∅ : Finset (Fin 2)))) = false := by decide
  have hI : ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) ∅ Z κ z).eval) =
      (F.sampleExp κ desc).eval.bind fun α =>
        (F.sampleExp κ desc).eval.bind fun y => (draw κ).eval.bind fun w =>
          ((pvwIdealFromInitSampled F d κ ∅
            { crs := pvwCRSOfExponents Fp desc (α : ZMod (F.order desc)) (y : ZMod (F.order desc))
                ((α : ZMod (F.order desc)) * (y : ZMod (F.order desc))),
              alpha := (α : ZMod (F.order desc)).val,
              y := (y : ZMod (F.order desc)).val }).run (Z κ w)).eval := by
    simp_rw [exec, eval_exec_pvwIdeal_eq_bind_init]
    simp only [pvwOTSimAtWith, hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, F.smul_encode, ZMod.val_natCast,
      smul_smul, pvwCRSOfExponents, desc, Fp]
    rw [PMF.bind_comm]; refine congrArg _ (funext fun α => ?_)
    rw [PMF.bind_comm]; refine congrArg _ (funext fun y => congrArg _ (funext fun w => ?_))
    rw [mul_comm (y : ZMod (F.order desc)) (α : ZMod (F.order desc))]
  rw [hI, Game.advantage_comm]
  exact Fp.advantage_bind_sampleExp_pair_le κ desc fun α y => (draw κ).eval.bind fun w =>
    ((pvwIdealFromInitSampled F d κ ∅
      { crs := pvwCRSOfExponents Fp desc α y (α * y), alpha := α.val, y := y.val }).run
        (Z κ w)).eval

private theorem bh_bhTrue_to_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
    let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
    Game.advantage
      (uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
        (draw κ).eval.bind fun w =>
          ((pvwBothHonestMachineIdeal Fp desc (pvwCRSOfExponents Fp desc α y (α * y))
            { a := F.encode desc (w₁ • F.generator desc),
              b := F.encode desc (w₂ • F.generator desc) } true).run (Z κ w)).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) ∅ Z κ z).eval) ≤ 8 / 2 ^ κ := by
  intro Fp desc uQ
  let gBHTrue := uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
    (draw κ).eval.bind fun w =>
      ((pvwBothHonestMachineIdeal Fp desc (pvwCRSOfExponents Fp desc α y (α * y))
        { a := F.encode desc (w₁ • F.generator desc),
          b := F.encode desc (w₂ • F.generator desc) } true).run (Z κ w)).eval
  let gIdealSampU := uQ.bind fun α => uQ.bind fun y => (draw κ).eval.bind fun w =>
    ((pvwIdealFromInitSampled F d κ ∅
      { crs := pvwCRSOfExponents Fp desc α y (α * y), alpha := α.val, y := y.val }).run
        (Z κ w)).eval
  have h8le : Game.advantage gBHTrue gIdealSampU ≤ 6 / 2 ^ κ := by
    have hEq : gBHTrue = uQ.bind fun α => uQ.bind fun y => (draw κ).eval.bind fun w =>
        ((pvwIdealFromInit F d κ ∅
          { crs := pvwCRSOfExponents Fp desc α y (α * y), alpha := α.val, y := y.val }).run
            (Z κ w)).eval := by
      dsimp only [gBHTrue, uQ, Fp, desc]; simp_rw [bhIdeal_pt]
      refine congrArg (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind (funext fun α => ?_)
      have hcomm : ∀ y : ZMod (F.order (d κ)),
          ((draw κ).eval.bind fun w => (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₁ =>
            (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₂ =>
              ((pvwBothHonestMachineIdeal F.toPrimeOrderGroupFamily (d κ)
                (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y))
                { a := F.encode (d κ) (w₁ • F.generator (d κ)),
                  b := F.encode (d κ) (w₂ • F.generator (d κ)) } true).run (Z κ w)).eval) =
          (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₁ =>
            (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun w₂ =>
              (draw κ).eval.bind fun w =>
                ((pvwBothHonestMachineIdeal F.toPrimeOrderGroupFamily (d κ)
                  (pvwCRSOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y))
                  { a := F.encode (d κ) (w₁ • F.generator (d κ)),
                    b := F.encode (d κ) (w₂ • F.generator (d κ)) } true).run (Z κ w)).eval :=
        fun y => (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun _ => PMF.bind_comm _ _ _))
      simp_rw [hcomm]
      exact (congrArg _ (funext fun _ => PMF.bind_comm _ _ _)).trans (PMF.bind_comm _ _ _)
    rw [hEq]
    refine Game.advantage_bind_le_nnreal uQ _ _ fun α =>
      Game.advantage_bind_le_nnreal uQ _ _ fun y =>
        Game.advantage_bind_le_nnreal (draw κ).eval _ _ (fun w => by
          rw [Game.advantage_comm]
          have h := advantage_pvwIdealFromInit_ideal_le F d κ ∅
            { crs := pvwCRSOfExponents Fp desc α y (α * y), alpha := α.val, y := y.val } rfl rfl
            (Z κ w)
          simp only [Finset.notMem_empty, ↓reduceIte] at h
          exact h.trans_eq (by simp only [← add_div]; norm_num))
  have h9le := bh_idealSampU_to_ideal_le F d Z draw κ
  have hsum : (6 / 2 ^ κ : ℝ≥0) + 2 / 2 ^ κ = 8 / 2 ^ κ := by simp only [← add_div]; norm_num
  exact (Game.advantage_triangle gBHTrue gIdealSampU _).trans
    ((add_le_add h8le h9le).trans_eq hsum)

private theorem advantage_pvwOT_bothHonest_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) ∅ Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F ∅ Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F ∅ Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ + 25 / 2 ^ κ := by
  let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
  let uQ := PMF.uniformOfFintype (ZMod (F.order desc))
  let gDDHReal := Fp.ddhRealGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F ∅ Z draw) κ
  let gDDHRand := Fp.ddhRandomGame (fun n => PMF.pure (d n)) (pvwDDHDistinguisher F ∅ Z draw) κ
  let gBHTrue := uQ.bind fun α => uQ.bind fun w₁ => uQ.bind fun w₂ => uQ.bind fun y =>
    (draw κ).eval.bind fun w =>
      ((pvwBothHonestMachineIdeal Fp desc (pvwCRSOfExponents Fp desc α y (α * y))
        { a := F.encode desc (w₁ • F.generator desc),
          b := F.encode desc (w₂ • F.generator desc) } true).run (Z κ w)).eval
  have hsum : (12 / 2 ^ κ : ℝ≥0) + 5 / 2 ^ κ + 8 / 2 ^ κ = 25 / 2 ^ κ := by
    simp only [← add_div]; norm_num
  calc Game.advantage _ _
      ≤ Game.advantage _ gDDHReal + Game.advantage gDDHReal _ := Game.advantage_triangle _ _ _
    _ ≤ 12 / 2 ^ κ + (Game.advantage gDDHReal gDDHRand + Game.advantage gDDHRand _) :=
        add_le_add (bh_real_to_ddhReal_le F d Z draw κ) (Game.advantage_triangle _ _ _)
    _ ≤ 12 / 2 ^ κ + (Game.advantage gDDHReal gDDHRand +
          (Game.advantage gDDHRand gBHTrue + Game.advantage gBHTrue _)) :=
        add_le_add le_rfl (add_le_add le_rfl (Game.advantage_triangle _ _ _))
    _ ≤ 12 / 2 ^ κ + (Game.advantage gDDHReal gDDHRand +
          (((F.order desc : ℝ≥0)⁻¹ + 5 / 2 ^ κ) + 8 / 2 ^ κ)) :=
        add_le_add le_rfl (add_le_add le_rfl (add_le_add (bh_ddhRand_to_bhTrue_le F d Z draw κ)
          (bh_bhTrue_to_ideal_le F d Z draw κ)))
    _ = Game.advantage gDDHReal gDDHRand + (F.order desc : ℝ≥0)⁻¹ + 25 / 2 ^ κ := by
        rw [← hsum]; ring

/-- Library construction (no cited result; concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): concrete
honest-sender DDH advantage reduction for `pvwOTProtocol` against `fot Bool` with simulator
`pvwOTSim` for the dummy adversary whenever `0 ∉ C` (`C = ∅` or `C = {1}`), in the
static-corruption, pull-based `fcrs`-hybrid port model with approximate fair-coin exponent sampling
(`PrimeOrderGroupFamily.sampleExp`), for every environment `Z` (no call bound is assumed). Under
any auxiliary-input sampler `draw`, the distinguishing advantage is at most the DDH advantage of
`pvwDDHDistinguisher F C Z draw` plus `(F.order (d κ))⁻¹ + 25 / 2 ^ κ`. The uniform strict-PPT
certificate of `pvwDDHDistinguisher` is proved in `Realize.lean` (`isPPT_pvwDDHDistinguisher`). -/
theorem advantage_pvwOT_honestSender (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F C Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (pvwDDHDistinguisher F C Z draw) κ) +
      (F.order (d κ) : ℝ≥0)⁻¹ + 25 / 2 ^ κ := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · have hC : C = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hC
    refine (advantage_pvwOT_corruptReceiver_le F d Z draw κ).trans (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · have hC : C = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
    subst hC; exact advantage_pvwOT_bothHonest_le F d Z draw κ

end Cslib.Crypto.Protocols.UC
