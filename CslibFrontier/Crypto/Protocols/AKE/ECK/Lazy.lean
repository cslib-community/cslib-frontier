/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.ECK.Defs
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3State
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Presampled eCK challenger and lazy DDH simulator

Provides the presampled `splitDH` eCK challenger `eckPreChallenger` and lazy DDH simulator handler
`eckSimLazyHandler`, together with their equivalence and uniform-shift lemmas used by
`CslibFrontier.Crypto.Protocols.AKE.ECK` to prove `eckAdvantage_splitDH_le`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Presampled challenger and lazy DDH simulator -/

/-- Eight raw exponents `(a₁, a₂, b₁, b₂, x₁, x₂, y₁, y₂)` for a single `splitDH` run. -/
structure ECKExps where
  /-- Alice's first static secret exponent. -/
  a₁ : ℕ
  /-- Alice's second static secret exponent. -/
  a₂ : ℕ
  /-- Bob's first static secret exponent. -/
  b₁ : ℕ
  /-- Bob's second static secret exponent. -/
  b₂ : ℕ
  /-- Alice's first ephemeral secret exponent. -/
  x₁ : ℕ
  /-- Alice's second ephemeral secret exponent. -/
  x₂ : ℕ
  /-- Bob's first ephemeral secret exponent. -/
  y₁ : ℕ
  /-- Bob's second ephemeral secret exponent. -/
  y₂ : ℕ

/-- Map `(slot, u, v, e0..e5)` to the 8 `splitDH` exponents with `(u, v)` in `slot`'s DDH pair. -/
@[expose] def eckSlotExps (slot : Fin 4) (u v e0 e1 e2 e3 e4 e5 : ℕ) : ECKExps :=
  match slot with
  | ⟨0, _⟩ => ⟨u, e0, v, e1, e2, e3, e4, e5⟩
  | ⟨1, _⟩ => ⟨e0, e1, e2, v, u, e3, e4, e5⟩
  | ⟨2, _⟩ => ⟨e0, u, e1, e2, e3, e4, v, e5⟩
  | ⟨3, _⟩ => ⟨e0, e1, e2, e3, e4, u, e5, v⟩

/-- Presampled eCK challenger parameterized by static exponents `(a₁, a₂, b₁, b₂)`, ephemeral
exponent-pair laws `(dx, dy)`, ideal key exponent law `dKey`, and `ideal` flag. -/
@[expose] noncomputable def eckPreChallenger (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a₁ a₂ b₁ b₂ : ℕ) (dx dy : PMF (ℕ × ℕ)) (dKey : PMF (ZMod (F.order d))) (ideal : Bool) :
    ECKOp × List Bool → StateT ECKState PMF (List Bool) :=
  fun (op, req) s =>
    let Fp := F.toPrimeOrderGroupFamily
    let g := F.encode d (F.generator d)
    let pkA := encECKSharePair ⟨F.smul (d, a₁, g), F.smul (d, a₂, g)⟩
    let pkB := encECKSharePair ⟨F.smul (d, b₁, g), F.smul (d, b₂, g)⟩
    match op with
    | .getParams => PMF.pure (encECKPublic Fp ⟨d, pkA, pkB⟩, s)
    | .sendInit =>
      if s.aliceInit then PMF.pure ([], s)
      else
        dx.map fun (x₁, x₂) =>
          let shA := encECKSharePair ⟨F.smul (d, x₁, g), F.smul (d, x₂, g)⟩
          (shA, { s with aliceInit := true, aliceEph := encECKExpPair ⟨x₁, x₂⟩, aliceShare := shA })
    | .sendRespond =>
      if s.bobResponded then PMF.pure (encECKRespondReply ⟨[], false⟩, s)
      else
        let shA := decECKSharePair.decode req
        if encECKSharePair shA == req && F.isElem (d, shA.fst) && F.isElem (d, shA.snd) then
          dy.map fun (y₁, y₂) =>
            let shB := encECKSharePair ⟨F.smul (d, y₁, g), F.smul (d, y₂, g)⟩
            let keyB := combineFour Fp d
              (F.smul (d, b₁, F.smul (d, a₁, g))) (F.smul (d, b₂, shA.fst))
              (F.smul (d, y₁, F.smul (d, a₂, g))) (F.smul (d, y₂, shA.snd))
            (encECKRespondReply ⟨shB, true⟩,
              { s with
                bobResponded := true
                bobEph := encECKExpPair ⟨y₁, y₂⟩
                bobPeerShare := req
                bobShare := shB
                bobKey := keyB })
        else PMF.pure (encECKRespondReply ⟨[], false⟩, s)
    | .sendFinish =>
      if !s.aliceInit || s.aliceFinished then PMF.pure (encBool false, s)
      else
        let shB := decECKSharePair.decode req
        if encECKSharePair shB == req && F.isElem (d, shB.fst) && F.isElem (d, shB.snd) then
          let ephAp := decECKExpPair.decode s.aliceEph
          let keyA := combineFour Fp d
            (F.smul (d, a₁, F.smul (d, b₁, g))) (F.smul (d, ephAp.exp1, F.smul (d, b₂, g)))
            (F.smul (d, a₂, shB.fst)) (F.smul (d, ephAp.exp2, shB.snd))
          PMF.pure (encBool true,
            { s with aliceFinished := true, alicePeerShare := req, aliceKey := keyA })
        else PMF.pure (encBool false, s)
    | .corrupt =>
      match decRole.decode req with
      | .left => PMF.pure (encECKExpPair ⟨a₁, a₂⟩, { s with corruptA := true })
      | .right => PMF.pure (encECKExpPair ⟨b₁, b₂⟩, { s with corruptB := true })
    | .ephemeralReveal =>
      match decRole.decode req with
      | .left =>
        if s.aliceInit then PMF.pure (s.aliceEph, { s with ephRevealA := true })
        else PMF.pure ([], s)
      | .right =>
        if s.bobResponded then PMF.pure (s.bobEph, { s with ephRevealB := true })
        else PMF.pure ([], s)
    | .test =>
      if s.tested then PMF.pure ([], s)
      else
        match decRole.decode req with
        | .left =>
          if s.aliceFinished then
            let s' := { s with tested := true, testRole := .left }
            if ideal then dKey.map fun γ =>
              (encSilentOption encBits (some (F.encode d (γ • F.generator d))), s')
            else PMF.pure (encSilentOption encBits (some s.aliceKey), s')
          else PMF.pure ([], s)
        | .right =>
          if s.bobResponded then
            let s' := { s with tested := true, testRole := .right }
            if ideal then dKey.map fun γ =>
              (encSilentOption encBits (some (F.encode d (γ • F.generator d))), s')
            else PMF.pure (encSilentOption encBits (some s.bobKey), s')
          else PMF.pure ([], s)

/-- Lazy variant of `eckSimStep` that defers reading the DDH challenge exponent `w ← dW` until
the single `test` query, leaving `aliceKey` and `bobKey` empty until then. -/
@[expose] noncomputable def eckSimLazyHandler (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (slot : Fin 4) (uWord vWord : List Bool) (e0 e1 e2 e3 e4 e5 : ℕ)
    (dW : PMF (ZMod (F.order d))) : ECKOp × List Bool → StateT ECKSimState PMF (List Bool) :=
  fun (op, req) ds =>
    if ds.aborted then PMF.pure ([], ds)
    else
      let Fp := F.toPrimeOrderGroupFamily
      let mkCtx (wWord : List Bool) : ECKSimCtx Fp :=
        ⟨n, d, slot, uWord, vWord, wWord, e0, e1, e2, e3, e4, e5⟩
      let c0 := mkCtx []
      match op with
      | .getParams => PMF.pure (encECKPublic Fp ⟨d, eckCtxPkA Fp c0, eckCtxPkB Fp c0⟩, ds)
      | .sendInit =>
        if ds.st.aliceInit then PMF.pure ([], ds)
        else
          let shA := eckCtxShareA Fp c0
          let ephA :=
            if slot == 0 then encECKExpPair ⟨e2, e3⟩
            else if slot == 2 then encECKExpPair ⟨e3, e4⟩
            else []
          PMF.pure (shA,
            { ds with st :=
              { ds.st with aliceInit := true, aliceEph := ephA, aliceShare := shA } })
      | .sendRespond =>
        if ds.st.bobResponded then PMF.pure (encECKRespondReply ⟨[], false⟩, ds)
        else
          let shA := decECKSharePair.decode req
          if encECKSharePair shA == req && F.isElem (d, shA.fst) && F.isElem (d, shA.snd) then
            let shB := eckCtxShareB Fp c0
            let ephB :=
              if slot == 0 || slot == 1 then encECKExpPair ⟨e4, e5⟩ else []
            PMF.pure (encECKRespondReply ⟨shB, true⟩,
              { ds with
                st :=
                  { ds.st with
                    bobResponded := true
                    bobEph := ephB
                    bobPeerShare := req
                    bobShare := shB
                    bobKey := [] } })
          else PMF.pure (encECKRespondReply ⟨[], false⟩, ds)
      | .sendFinish =>
        if !ds.st.aliceInit || ds.st.aliceFinished then PMF.pure (encBool false, ds)
        else
          let shB := decECKSharePair.decode req
          if encECKSharePair shB == req && F.isElem (d, shB.fst) && F.isElem (d, shB.snd) then
            PMF.pure (encBool true,
              { ds with
                st :=
                  { ds.st with aliceFinished := true, alicePeerShare := req, aliceKey := [] } })
          else PMF.pure (encBool false, ds)
      | .corrupt =>
        match decRole.decode req with
        | .left =>
          match slot with
          | ⟨1, _⟩ =>
            PMF.pure (encECKExpPair ⟨e0, e1⟩, { ds with st := { ds.st with corruptA := true } })
          | ⟨3, _⟩ =>
            PMF.pure (encECKExpPair ⟨e0, e1⟩, { ds with st := { ds.st with corruptA := true } })
          | _ => PMF.pure ([], { ds with aborted := true })
        | .right =>
          match slot with
          | ⟨2, _⟩ =>
            PMF.pure (encECKExpPair ⟨e1, e2⟩, { ds with st := { ds.st with corruptB := true } })
          | ⟨3, _⟩ =>
            PMF.pure (encECKExpPair ⟨e2, e3⟩, { ds with st := { ds.st with corruptB := true } })
          | _ => PMF.pure ([], { ds with aborted := true })
      | .ephemeralReveal =>
        match decRole.decode req with
        | .left =>
          if ds.st.aliceInit then
            match slot with
            | ⟨0, _⟩ =>
              PMF.pure (ds.st.aliceEph, { ds with st := { ds.st with ephRevealA := true } })
            | ⟨2, _⟩ =>
              PMF.pure (ds.st.aliceEph, { ds with st := { ds.st with ephRevealA := true } })
            | _ => PMF.pure ([], { ds with aborted := true })
          else PMF.pure ([], ds)
        | .right =>
          if ds.st.bobResponded then
            match slot with
            | ⟨0, _⟩ =>
              PMF.pure (ds.st.bobEph, { ds with st := { ds.st with ephRevealB := true } })
            | ⟨1, _⟩ =>
              PMF.pure (ds.st.bobEph, { ds with st := { ds.st with ephRevealB := true } })
            | _ => PMF.pure ([], { ds with aborted := true })
          else PMF.pure ([], ds)
      | .test =>
        if ds.st.tested then PMF.pure ([], ds)
        else
          match decRole.decode req with
          | .left =>
            if ds.st.aliceFinished then
              let needMatch := slot == 2 || slot == 3
              if needMatch && ds.st.alicePeerShare != eckCtxShareB Fp c0 then
                PMF.pure ([], { ds with aborted := true })
              else
                dW.map fun wExp =>
                  let k := eckCtxAliceKey Fp (mkCtx (F.encode d (wExp • F.generator d)))
                    (decECKSharePair.decode ds.st.alicePeerShare)
                  (encSilentOption encBits (some k),
                    { ds with st := { ds.st with tested := true, testRole := .left } })
            else PMF.pure ([], ds)
          | .right =>
            if ds.st.bobResponded then
              let needMatch := slot == 1 || slot == 3
              if needMatch && ds.st.bobPeerShare != eckCtxShareA Fp c0 then
                PMF.pure ([], { ds with aborted := true })
              else
                dW.map fun wExp =>
                  let k := eckCtxBobKey Fp (mkCtx (F.encode d (wExp • F.generator d)))
                    (decECKSharePair.decode ds.st.bobPeerShare)
                  (encSilentOption encBits (some k),
                    { ds with st := { ds.st with tested := true, testRole := .right } })
            else PMF.pure ([], ds)

theorem eckPreChallenger_eq_eckChallenger (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (a₁ a₂ b₁ b₂ : ℕ) (ideal : Bool) :
    let Fp := F.toPrimeOrderGroupFamily
    let g := F.encode d (F.generator d)
    let pkA := encECKSharePair ⟨F.smul (d, a₁, g), F.smul (d, a₂, g)⟩
    let skA := encECKExpPair ⟨a₁, a₂⟩
    let pkB := encECKSharePair ⟨F.smul (d, b₁, g), F.smul (d, b₂, g)⟩
    let skB := encECKExpPair ⟨b₁, b₂⟩
    let dPair : PMF (ℕ × ℕ) :=
      (ProbComp.eval (Fp.sampleExp n d)).bind fun e1 =>
        (ProbComp.eval (Fp.sampleExp n d)).map fun e2 => (e1, e2)
    eckChallenger Fp (splitDH F) n d pkA skA pkB skB ideal =
      eckPreChallenger F d a₁ a₂ b₁ b₂ dPair dPair
        (PMF.uniformOfFintype (ZMod (F.order d))) ideal := by
  intro Fp g pkA skA pkB skB dPair
  funext ⟨op, req⟩ s
  cases op with
  | getParams | corrupt | ephemeralReveal => rfl
  | sendInit =>
    by_cases hi : s.aliceInit = true
    · simp only [eckChallenger, eckPreChallenger, hi, ↓reduceIte]
    · simp only [eckChallenger, eckPreChallenger, ite_eq_right hi, splitDH, dPair, Fp,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
  | sendRespond =>
    by_cases hb : s.bobResponded = true
    · simp only [eckChallenger, eckPreChallenger, hb, ↓reduceIte]
    · simp only [eckChallenger, eckPreChallenger, ite_eq_right hb, splitDH, dPair, Fp]
      by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
          F.isElem (d, (decECKSharePair.decode req).fst) &&
          F.isElem (d, (decECKSharePair.decode req).snd)) = true
      · simp only [hv, ↓reduceIte, pkA, skB, g, decECKSharePair.decode_enc,
          decECKExpPair.decode_enc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
          PMF.pure_bind, Function.comp_def]
      · simp only [ite_eq_right hv, ProbComp.eval_pure, PMF.pure_map, Bool.false_eq_true,
          ↓reduceIte]
  | sendFinish =>
    by_cases hg : (!s.aliceInit || s.aliceFinished) = true
    · simp only [eckChallenger, eckPreChallenger, hg, ↓reduceIte]
    · simp only [eckChallenger, eckPreChallenger, ite_eq_right hg, splitDH, Fp]
      by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
          F.isElem (d, (decECKSharePair.decode req).fst) &&
          F.isElem (d, (decECKSharePair.decode req).snd)) = true
      · simp only [hv, ↓reduceIte, pkB, skA, g, decECKSharePair.decode_enc,
          decECKExpPair.decode_enc, ProbComp.eval_pure, PMF.pure_map]
      · simp only [ite_eq_right hv, ProbComp.eval_pure, PMF.pure_map, Bool.false_eq_true,
          ↓reduceIte]
  | test =>
    by_cases ht : s.tested = true
    · simp only [eckChallenger, eckPreChallenger, ht, ↓reduceIte]
    · simp only [eckChallenger, eckPreChallenger, ite_eq_right ht, splitDH, Fp]
      cases decRole.decode req <;>
        (dsimp only; split_ifs <;> try rfl
         simp only [PMF.map_comp, Function.comp_def])

theorem eckPreChallenger_presample_xy (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a₁ a₂ b₁ b₂ : ℕ) (dx dy : PMF (ℕ × ℕ)) (dKey : PMF (ZMod (F.order d))) (ideal : Bool)
    (prog : ProbOracleComp (fun _ : ECKOp × List Bool => List Bool) Bool) :
    ProbOracleComp.runWith (eckPreChallenger F d a₁ a₂ b₁ b₂ dx dy dKey ideal) prog {} =
      dx.bind fun xy₁ => dy.bind fun xy₂ =>
        ProbOracleComp.runWith
          (eckPreChallenger F d a₁ a₂ b₁ b₂ (PMF.pure xy₁) (PMF.pure xy₂) dKey ideal) prog {} := by
  have hPres (dx' dy' : PMF (ℕ × ℕ)) (op : ECKOp) (req : List Bool) (s : ECKState)
      (a : List Bool) (s' : ECKState)
      (hm : (a, s') ∈ (eckPreChallenger F d a₁ a₂ b₁ b₂ dx' dy' dKey ideal (op, req) s).support) :
      (op ≠ .sendInit → s'.aliceInit = s.aliceInit) ∧
      (op ≠ .sendRespond → s'.bobResponded = s.bobResponded) := by
    have hPure {a' : List Bool} {s'' : ECKState}
        (h : (a, s') ∈ (PMF.pure (a', s'')).support) (hA : s''.aliceInit = s.aliceInit)
        (hB : s''.bobResponded = s.bobResponded) :
        (op ≠ .sendInit → s'.aliceInit = s.aliceInit) ∧
        (op ≠ .sendRespond → s'.bobResponded = s.bobResponded) := by
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at h
      rw [h.2]; exact ⟨fun _ => hA, fun _ => hB⟩
    cases op <;> simp only [eckPreChallenger] at hm
    · exact hPure hm rfl rfl
    · split_ifs at hm
      · exact hPure hm rfl rfl
      · rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
        exact ⟨fun h => (h rfl).elim, fun _ => rfl⟩
    · split_ifs at hm
      · exact hPure hm rfl rfl
      · rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
        exact ⟨fun _ => rfl, fun h => (h rfl).elim⟩
      · exact hPure hm rfl rfl
    · split_ifs at hm <;> exact hPure hm rfl rfl
    · cases hro : decRole.decode req <;> (simp only [hro] at hm; exact hPure hm rfl rfl)
    · cases hro : decRole.decode req <;>
        (simp only [hro] at hm; split_ifs at hm <;> exact hPure hm rfl rfl)
    · by_cases ht : s.tested = true
      · simp only [ht, ↓reduceIte] at hm; exact hPure hm rfl rfl
      · simp only [ite_eq_right ht] at hm
        cases hro : decRole.decode req <;>
          (simp only [hro] at hm; split_ifs at hm
           all_goals first
             | exact hPure hm rfl rfl
             | (rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
                exact ⟨fun _ => rfl, fun _ => rfl⟩))
  have hPresA (dx' dy' : PMF (ℕ × ℕ)) (op : ECKOp) (req : List Bool) (s : ECKState)
      (a : List Bool) (s' : ECKState) (hne : op ≠ .sendInit)
      (hm : (a, s') ∈ (eckPreChallenger F d a₁ a₂ b₁ b₂ dx' dy' dKey ideal (op, req) s).support) :=
    (hPres dx' dy' op req s a s' hm).1 hne
  have hPresB (dx' dy' : PMF (ℕ × ℕ)) (op : ECKOp) (req : List Bool) (s : ECKState)
      (a : List Bool) (s' : ECKState) (hne : op ≠ .sendRespond)
      (hm : (a, s') ∈ (eckPreChallenger F d a₁ a₂ b₁ b₂ dx' dy' dKey ideal (op, req) s).support) :=
    (hPres dx' dy' op req s a s' hm).2 hne
  have hX : ProbOracleComp.runWith (eckPreChallenger F d a₁ a₂ b₁ b₂ dx dy dKey ideal) prog {} =
      dx.bind fun xy₁ =>
        ProbOracleComp.runWith
          (eckPreChallenger F d a₁ a₂ b₁ b₂ (PMF.pure xy₁) dy dKey ideal) prog {} :=
    runWith_presample_once (fun dx' => eckPreChallenger F d a₁ a₂ b₁ b₂ dx' dy dKey ideal)
      dx (fun s => s.aliceInit = true)
      (fun _ _ ⟨op, _⟩ s h => by cases op <;> simp [eckPreChallenger, h])
      (fun dx' ⟨op, req⟩ s h a s' hm => by
        by_cases hop : op = .sendInit
        · subst hop
          simp only [eckPreChallenger, h, ↓reduceIte, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hm
          rw [hm.2]; exact h
        · rw [hPresA dx' dy op req s a s' hop hm]; exact h)
      (fun ⟨op, req⟩ s hnd => by
        by_cases hop : op = .sendInit
        · subst hop
          right
          refine ⟨by
            simp only [eckPreChallenger, ite_eq_right hnd, PMF.map, PMF.pure_bind],
            fun xy a s' hm => ?_⟩
          simp only [eckPreChallenger, ite_eq_right hnd, PMF.pure_map, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hm
          rw [hm.2]
        · left
          refine ⟨fun _ _ => by cases op <;> first | exact (hop rfl).elim | rfl, fun a s' hm => ?_⟩
          rw [hPresA dx dy op req s a s' hop hm]; exact hnd)
      prog {} (by simp)
  rw [hX]
  refine congrArg (PMF.bind dx) (funext fun xy₁ => ?_)
  exact runWith_presample_once
    (fun dy' => eckPreChallenger F d a₁ a₂ b₁ b₂ (PMF.pure xy₁) dy' dKey ideal)
    dy (fun s => s.bobResponded = true)
    (fun _ _ ⟨op, _⟩ s h => by cases op <;> simp [eckPreChallenger, h])
    (fun dy' ⟨op, req⟩ s h a s' hm => by
      by_cases hop : op = .sendRespond
      · subst hop
        simp only [eckPreChallenger, h, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rw [hm.2]; exact h
      · rw [hPresB (PMF.pure xy₁) dy' op req s a s' hop hm]; exact h)
    (fun ⟨op, req⟩ s hnd => by
      by_cases hop : op = .sendRespond
      · subst hop
        simp only [eckPreChallenger, ite_eq_right hnd]
        by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
            F.isElem (d, (decECKSharePair.decode req).fst) &&
            F.isElem (d, (decECKSharePair.decode req).snd)) = true
        · right
          refine ⟨by
            rw [ite_eq_left hv]
            simp only [ite_eq_left hv, PMF.map, PMF.pure_bind],
            fun xy a s' hm => ?_⟩
          simp only [hv, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rw [hm.2]
        · left
          refine ⟨fun _ _ => by rw [ite_eq_right hv, ite_eq_right hv], fun a s' hm => ?_⟩
          rw [ite_eq_right hv] at hm
          simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]; exact hnd
      · left
        refine ⟨fun _ _ => by cases op <;> first | exact (hop rfl).elim | rfl, fun a s' hm => ?_⟩
        rw [hPresB (PMF.pure xy₁) dy op req s a s' hop hm]; exact hnd)
    prog {} (by simp)

/-- Deterministic coupling step helper for `runWith_map_eq_of_rel_dead`: two pure transitions
producing the same answer `a` and `rel`-related next states couple via `PMF.pure (a, s₁', s₂')`. -/
theorem eckStep_det {α σ₁ σ₂ : Type} {rel : σ₁ → σ₂ → Prop}
    {d₁ : σ₁ → Prop} {d₂ : σ₂ → Prop} {μ₁ : PMF (α × σ₁)} {μ₂ : PMF (α × σ₂)}
    (a : α) (s₁' : σ₁) (s₂' : σ₂)
    (h1e : μ₁ = PMF.pure (a, s₁')) (h2e : μ₂ = PMF.pure (a, s₂')) (hr' : rel s₁' s₂') :
    (∃ μ : PMF (α × σ₁ × σ₂),
      μ.map (fun (a', x, _) => (a', x)) = μ₁ ∧
      μ.map (fun (a', _, y) => (a', y)) = μ₂ ∧
      ∀ a' x y, (a', x, y) ∈ μ.support → rel x y ∨ (d₁ x ∧ d₂ y)) ∨
    ((∀ a' x, (a', x) ∈ μ₁.support → d₁ x) ∧ (∀ a' y, (a', y) ∈ μ₂.support → d₂ y)) := by
  left
  refine ⟨PMF.pure (a, s₁', s₂'), by simp [h1e], by simp [h2e], fun a' x y hm => ?_⟩
  simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨_, rfl, rfl⟩
  exact Or.inl hr'

/-- Dead-branch coupling step helper for `runWith_map_eq_of_rel_dead`: two pure transitions landing
in dead states `d₁ s₁'` and `d₂ s₂'` satisfy the unconditional dead-branch disjunct. -/
theorem eckStep_dead {α σ₁ σ₂ : Type} {rel : σ₁ → σ₂ → Prop}
    {d₁ : σ₁ → Prop} {d₂ : σ₂ → Prop} {μ₁ : PMF (α × σ₁)} {μ₂ : PMF (α × σ₂)}
    {a₁ a₂ : α} {s₁' : σ₁} {s₂' : σ₂}
    (h1e : μ₁ = PMF.pure (a₁, s₁')) (h2e : μ₂ = PMF.pure (a₂, s₂'))
    (hd1 : d₁ s₁') (hd2 : d₂ s₂') :
    (∃ μ : PMF (α × σ₁ × σ₂),
      μ.map (fun (a', x, _) => (a', x)) = μ₁ ∧
      μ.map (fun (a', _, y) => (a', y)) = μ₂ ∧
      ∀ a' x y, (a', x, y) ∈ μ.support → rel x y ∨ (d₁ x ∧ d₂ y)) ∨
    ((∀ a' x, (a', x) ∈ μ₁.support → d₁ x) ∧ (∀ a' y, (a', y) ∈ μ₂.support → d₂ y)) := by
  right
  refine ⟨fun a' x hm => ?_, fun a' y hm => ?_⟩
  · rw [h1e] at hm; simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rw [hm.2]; exact hd1
  · rw [h2e] at hm; simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rw [hm.2]; exact hd2

/-- Equivalence between eager `eckSimStep` and lazy `eckSimLazyHandler` before `wExp` is used. -/
theorem eckSimStep_eq_lazy (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (slot : Fin 4) (uWord vWord : List Bool) (e0 e1 e2 e3 e4 e5 : ℕ) (wExp : ZMod (F.order d))
    (prog : ProbOracleComp (fun _ : ECKOp × List Bool => List Bool) Bool) :
    let Fp := F.toPrimeOrderGroupFamily
    let ctx : ECKSimCtx Fp :=
      ⟨n, d, slot, uWord, vWord, F.encode d (wExp • F.generator d), e0, e1, e2, e3, e4, e5⟩
    (ProbOracleComp.runWith (fun q ds => PMF.pure (eckSimStep F ctx q ds)) prog {}).map
        (fun out => out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
          (eckSlot out.2.st == slot)) =
    (ProbOracleComp.runWith
      (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 (PMF.pure wExp)) prog {}).map
        (fun out => out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
          (eckSlot out.2.st == slot)) := by
  intro Fp ctx
  let c0 : ECKSimCtx Fp := ⟨n, d, slot, uWord, vWord, [], e0, e1, e2, e3, e4, e5⟩
  let post (out : Bool × ECKSimState) : Bool :=
    out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
      (eckSlot out.2.st == slot)
  let rel (ds1 ds2 : ECKSimState) : Prop :=
    ds1.aborted = ds2.aborted ∧
    ds1.st.aliceInit = ds2.st.aliceInit ∧ ds1.st.aliceFinished = ds2.st.aliceFinished ∧
    ds1.st.aliceEph = ds2.st.aliceEph ∧ ds1.st.aliceShare = ds2.st.aliceShare ∧
    ds1.st.alicePeerShare = ds2.st.alicePeerShare ∧
    ds1.st.bobResponded = ds2.st.bobResponded ∧ ds1.st.bobEph = ds2.st.bobEph ∧
    ds1.st.bobPeerShare = ds2.st.bobPeerShare ∧ ds1.st.bobShare = ds2.st.bobShare ∧
    ds1.st.corruptA = ds2.st.corruptA ∧ ds1.st.corruptB = ds2.st.corruptB ∧
    ds1.st.ephRevealA = ds2.st.ephRevealA ∧ ds1.st.ephRevealB = ds2.st.ephRevealB ∧
    ds1.st.tested = ds2.st.tested ∧ ds1.st.testRole = ds2.st.testRole ∧
    (ds1.st.aliceFinished = true →
      ds1.st.aliceKey = eckCtxAliceKey Fp ctx (decECKSharePair.decode ds1.st.alicePeerShare)) ∧
    (ds1.st.bobResponded = true →
      ds1.st.bobKey = eckCtxBobKey Fp ctx (decECKSharePair.decode ds1.st.bobPeerShare))
  refine runWith_map_eq_of_rel_dead
    (fun q ds => PMF.pure (eckSimStep F ctx q ds))
    (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 (PMF.pure wExp))
    rel (fun _ => False) (fun _ => False) post post
    (fun b ds1 ds2 hr => by
      obtain ⟨h0, h1, h2, _, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, h14, h15, _, _⟩ := hr
      simp only [post, eckFreshBool, eckSlot, h0, h1, h2, h4, h5, h6, h8, h9, h10, h11, h12,
        h13, h14, h15])
    (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    (fun ⟨op, req⟩ ds1 ds2 hr => by
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hKA, hKB⟩ := hr
      have hSame : rel ds1 ds2 :=
        ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hKA, hKB⟩
      let hDet := @eckStep_det (List Bool) ECKSimState ECKSimState rel (fun _ => False)
        (fun _ => False) (PMF.pure (eckSimStep F ctx (op, req) ds1))
        (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 (PMF.pure wExp) (op, req) ds2)
      have hPkA : eckCtxPkA Fp ctx = eckCtxPkA Fp c0 := by
        fin_cases slot <;> simp [eckCtxPkA, ctx, c0]
      have hPkB : eckCtxPkB Fp ctx = eckCtxPkB Fp c0 := by
        fin_cases slot <;> simp [eckCtxPkB, ctx, c0]
      have hShA : eckCtxShareA Fp ctx = eckCtxShareA Fp c0 := by
        fin_cases slot <;> simp [eckCtxShareA, ctx, c0]
      have hShB : eckCtxShareB Fp ctx = eckCtxShareB Fp c0 := by
        fin_cases slot <;> simp [eckCtxShareB, ctx, c0]
      have hcd : ctx.d = d := rfl
      have hcsl : ctx.slot = slot := rfl
      have hce2 : ctx.e2 = e2 := rfl
      have hce3 : ctx.e3 = e3 := rfl
      have hce4 : ctx.e4 = e4 := rfl
      have hce5 : ctx.e5 = e5 := rfl
      have hopEq : ∀ a b : ECKOp, a ≠ b → (a == b) = false := fun _ _ h => beq_false_of_ne h
      by_cases hab : ds1.aborted = true
      · exact hDet [] ds1 ds2 (by simp only [eckSimStep, hab, ↓reduceIte])
          (by simp only [eckSimLazyHandler, h0 ▸ hab, ↓reduceIte]) hSame
      · have hab2 : ¬ ds2.aborted = true := h0 ▸ hab
        cases op with
        | getParams =>
          exact hDet (encECKPublic Fp ⟨d, eckCtxPkA Fp c0, eckCtxPkB Fp c0⟩) ds1 ds2
            (by simp only [eckSimStep, ite_eq_right hab, beq_self_eq_true, ↓reduceIte, hcd]
                rw [hPkA, hPkB])
            (by simp only [eckSimLazyHandler, ite_eq_right hab2]; rfl) hSame
        | sendInit =>
          by_cases hi : ds1.st.aliceInit = true
          · exact hDet [] ds1 ds2
              (by simp only [eckSimStep, ite_eq_right hab, beq_iff_eq, reduceCtorEq,
                ↓reduceIte, hi])
              (by simp only [eckSimLazyHandler, ite_eq_right hab2, h1 ▸ hi, ↓reduceIte]) hSame
          · refine hDet (eckCtxShareA Fp c0) _ _
              (by simp only [eckSimStep, ite_eq_right hab, beq_iff_eq, reduceCtorEq, ↓reduceIte,
                    ite_eq_right hi, hcsl, hce2, hce3, hce4]; rw [hShA])
              (by simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h1 ▸ hi)]; rfl) ?_
            exact ⟨h0, rfl, h2, by simp [beq_iff_eq], rfl, h5, h6, h7, h8, h9, h10, h11, h12, h13,
              h14, h15, hKA, hKB⟩
        | sendRespond =>
          by_cases hb : ds1.st.bobResponded = true
          · exact hDet (encECKRespondReply ⟨[], false⟩) ds1 ds2
              (by simp only [eckSimStep, ite_eq_right hab, beq_iff_eq, reduceCtorEq,
                ↓reduceIte, hb])
              (by simp only [eckSimLazyHandler, ite_eq_right hab2, h6 ▸ hb, ↓reduceIte]) hSame
          · by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
                F.isElem (d, (decECKSharePair.decode req).fst) &&
                F.isElem (d, (decECKSharePair.decode req).snd)) = true
            · refine hDet (encECKRespondReply ⟨eckCtxShareB Fp c0, true⟩) _ _
                (by simp only [eckSimStep, ite_eq_right hab, beq_iff_eq, reduceCtorEq, ↓reduceIte,
                      ite_eq_right hb, hcd, hv, hcsl, hce4, hce5]; rw [hShB])
                (by simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h6 ▸ hb), hv,
                      ↓reduceIte]; rfl) ?_
              exact ⟨h0, h1, h2, h3, h4, h5, rfl, by simp [beq_iff_eq], rfl, rfl, h10, h11, h12,
                h13, h14, h15, hKA, fun _ => rfl⟩
            · exact hDet (encECKRespondReply ⟨[], false⟩) ds1 ds2
                (by simp only [eckSimStep, ite_eq_right hab, beq_iff_eq, reduceCtorEq, ↓reduceIte,
                      ite_eq_right hb, hcd, ite_eq_right hv])
                (by simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h6 ▸ hb),
                      ite_eq_right hv]) hSame
        | sendFinish =>
          by_cases hg : (!ds1.st.aliceInit || ds1.st.aliceFinished) = true
          · exact hDet (encBool false) ds1 ds2
              (by simp only [eckSimStep, ite_eq_right hab, beq_iff_eq, reduceCtorEq,
                ↓reduceIte, hg])
              (by simp only [eckSimLazyHandler, ite_eq_right hab2, h1 ▸ h2 ▸ hg, ↓reduceIte]) hSame
          · by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
                F.isElem (d, (decECKSharePair.decode req).fst) &&
                F.isElem (d, (decECKSharePair.decode req).snd)) = true
            · refine hDet (encBool true) _ _
                (by simp only [eckSimStep, ite_eq_right hab, beq_iff_eq, reduceCtorEq, ↓reduceIte,
                      ite_eq_right hg, hcd, hv]; rfl)
                (by simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h1 ▸ h2 ▸ hg),
                      hv, ↓reduceIte]; rfl) ?_
              exact ⟨h0, h1, rfl, h3, h4, rfl, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
                fun _ => rfl, hKB⟩
            · exact hDet (encBool false) ds1 ds2
                (by simp only [eckSimStep, ite_eq_right hab, beq_iff_eq, reduceCtorEq, ↓reduceIte,
                      ite_eq_right hg, hcd, ite_eq_right hv])
                (by simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h1 ▸ h2 ▸ hg),
                      ite_eq_right hv]) hSame
        | corrupt =>
          have hStep : eckSimStep F ctx (.corrupt, req) ds1 =
              if decRole.decode req == .left then
                if slot == 1 || slot == 3 then
                  (encECKExpPair ⟨e0, e1⟩, { ds1 with st := { ds1.st with corruptA := true } })
                else ([], { ds1 with aborted := true })
              else if slot == 2 then
                (encECKExpPair ⟨e1, e2⟩, { ds1 with st := { ds1.st with corruptB := true } })
              else if slot == 3 then
                (encECKExpPair ⟨e2, e3⟩, { ds1 with st := { ds1.st with corruptB := true } })
              else ([], { ds1 with aborted := true }) := by
            simp only [eckSimStep, ite_eq_right hab,
              hopEq .corrupt .getParams (by rintro ⟨⟩),
              hopEq .corrupt .sendInit (by rintro ⟨⟩),
              hopEq .corrupt .sendRespond (by rintro ⟨⟩),
              hopEq .corrupt .sendFinish (by rintro ⟨⟩),
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
          have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
          cases hro : decRole.decode req <;> rcases hsl with rfl | rfl | rfl | rfl
          all_goals
            refine hDet _ _ _
              (by rw [hStep, hro])
              (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro]; rfl) ?_
            exact ⟨by first | rfl | exact h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
              by first | rfl | exact h10, by first | rfl | exact h11, h12, h13, h14, h15,
              hKA, hKB⟩
        | ephemeralReveal =>
          have hStep : eckSimStep F ctx (.ephemeralReveal, req) ds1 =
              if decRole.decode req == .left then
                if ds1.st.aliceInit then
                  if slot == 0 || slot == 2 then
                    (ds1.st.aliceEph, { ds1 with st := { ds1.st with ephRevealA := true } })
                  else ([], { ds1 with aborted := true })
                else ([], ds1)
              else if ds1.st.bobResponded then
                if slot == 0 || slot == 1 then
                  (ds1.st.bobEph, { ds1 with st := { ds1.st with ephRevealB := true } })
                else ([], { ds1 with aborted := true })
              else ([], ds1) := by
            simp only [eckSimStep, ite_eq_right hab,
              hopEq .ephemeralReveal .getParams (by rintro ⟨⟩),
              hopEq .ephemeralReveal .sendInit (by rintro ⟨⟩),
              hopEq .ephemeralReveal .sendRespond (by rintro ⟨⟩),
              hopEq .ephemeralReveal .sendFinish (by rintro ⟨⟩),
              hopEq .ephemeralReveal .corrupt (by rintro ⟨⟩),
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
          cases hro : decRole.decode req with
          | left =>
            by_cases hi : ds1.st.aliceInit = true
            · have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
              rcases hsl with rfl | rfl | rfl | rfl
              · refine hDet ds1.st.aliceEph { ds1 with st := { ds1.st with ephRevealA := true } }
                  { ds2 with st := { ds2.st with ephRevealA := true } }
                  (by rw [hStep, hro, ite_eq_left (by rfl : (Role.left == .left) = true),
                    ite_eq_left hi, ite_eq_left (by decide)])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                    ite_eq_left (h1 ▸ hi)]; exact congrArg PMF.pure (Prod.ext h3.symm rfl))
                  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, h13, h14, h15, hKA, hKB⟩
              · refine hDet [] { ds1 with aborted := true } { ds2 with aborted := true }
                  (by rw [hStep, hro, ite_eq_left (by rfl : (Role.left == .left) = true),
                    ite_eq_left hi, ite_eq_right (by decide)])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                    ite_eq_left (h1 ▸ hi)])
                  ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hKA, hKB⟩
              · refine hDet ds1.st.aliceEph { ds1 with st := { ds1.st with ephRevealA := true } }
                  { ds2 with st := { ds2.st with ephRevealA := true } }
                  (by rw [hStep, hro, ite_eq_left (by rfl : (Role.left == .left) = true),
                    ite_eq_left hi, ite_eq_left (by decide)])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                    ite_eq_left (h1 ▸ hi)]; exact congrArg PMF.pure (Prod.ext h3.symm rfl))
                  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, rfl, h13, h14, h15, hKA, hKB⟩
              · refine hDet [] { ds1 with aborted := true } { ds2 with aborted := true }
                  (by rw [hStep, hro, ite_eq_left (by rfl : (Role.left == .left) = true),
                    ite_eq_left hi, ite_eq_right (by decide)])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                    ite_eq_left (h1 ▸ hi)])
                  ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hKA, hKB⟩
            · exact hDet [] ds1 ds2
                (by rw [hStep, hro, ite_eq_left (by rfl : (Role.left == .left) = true),
                  ite_eq_right hi])
                (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                  ite_eq_right (h1 ▸ hi)]) hSame
          | right =>
            by_cases hb : ds1.st.bobResponded = true
            · have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
              rcases hsl with rfl | rfl | rfl | rfl
              · refine hDet ds1.st.bobEph { ds1 with st := { ds1.st with ephRevealB := true } }
                  { ds2 with st := { ds2.st with ephRevealB := true } }
                  (by rw [hStep, hro, ite_eq_right (by decide : ¬ (Role.right == .left) = true),
                    ite_eq_left hb, ite_eq_left (by decide)])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                    ite_eq_left (h6 ▸ hb)]; exact congrArg PMF.pure (Prod.ext h7.symm rfl))
                  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, h14, h15, hKA, hKB⟩
              · refine hDet ds1.st.bobEph { ds1 with st := { ds1.st with ephRevealB := true } }
                  { ds2 with st := { ds2.st with ephRevealB := true } }
                  (by rw [hStep, hro, ite_eq_right (by decide : ¬ (Role.right == .left) = true),
                    ite_eq_left hb, ite_eq_left (by decide)])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                    ite_eq_left (h6 ▸ hb)]; exact congrArg PMF.pure (Prod.ext h7.symm rfl))
                  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, h14, h15, hKA, hKB⟩
              · refine hDet [] { ds1 with aborted := true } { ds2 with aborted := true }
                  (by rw [hStep, hro, ite_eq_right (by decide : ¬ (Role.right == .left) = true),
                    ite_eq_left hb, ite_eq_right (by decide)])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                    ite_eq_left (h6 ▸ hb)])
                  ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hKA, hKB⟩
              · refine hDet [] { ds1 with aborted := true } { ds2 with aborted := true }
                  (by rw [hStep, hro, ite_eq_right (by decide : ¬ (Role.right == .left) = true),
                    ite_eq_left hb, ite_eq_right (by decide)])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                    ite_eq_left (h6 ▸ hb)])
                  ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hKA, hKB⟩
            · exact hDet [] ds1 ds2
                (by rw [hStep, hro, ite_eq_right (by decide : ¬ (Role.right == .left) = true),
                  ite_eq_right hb])
                (by simp only [eckSimLazyHandler, ite_eq_right hab2, hro,
                  ite_eq_right (h6 ▸ hb)]) hSame
        | test =>
          have hStep : eckSimStep F ctx (.test, req) ds1 =
              if ds1.st.tested then ([], ds1)
              else if decRole.decode req == .left then
                if ds1.st.aliceFinished then
                  let needMatch := slot == 2 || slot == 3
                  if needMatch && ds1.st.alicePeerShare != eckCtxShareB Fp c0 then
                    ([], { ds1 with aborted := true })
                  else
                    (encSilentOption encBits (some ds1.st.aliceKey),
                      { ds1 with st := { ds1.st with tested := true, testRole := .left } })
                else ([], ds1)
              else if ds1.st.bobResponded then
                let needMatch := slot == 1 || slot == 3
                if needMatch && ds1.st.bobPeerShare != eckCtxShareA Fp c0 then
                  ([], { ds1 with aborted := true })
                else
                  (encSilentOption encBits (some ds1.st.bobKey),
                    { ds1 with st := { ds1.st with tested := true, testRole := .right } })
              else ([], ds1) := by
            simp only [eckSimStep, ite_eq_right hab,
              hopEq .test .getParams (by rintro ⟨⟩),
              hopEq .test .sendInit (by rintro ⟨⟩),
              hopEq .test .sendRespond (by rintro ⟨⟩),
              hopEq .test .sendFinish (by rintro ⟨⟩),
              hopEq .test .corrupt (by rintro ⟨⟩),
              hopEq .test .ephemeralReveal (by rintro ⟨⟩),
              Bool.false_eq_true, ↓reduceIte, hcsl]
            rw [hShA, hShB]
          by_cases ht : ds1.st.tested = true
          · exact hDet [] ds1 ds2
              (by rw [hStep, ite_eq_left ht])
              (by simp only [eckSimLazyHandler, ite_eq_right hab2, h14 ▸ ht, ↓reduceIte]) hSame
          · cases hro : decRole.decode req with
            | left =>
              by_cases hf : ds1.st.aliceFinished = true
              · by_cases hm : ((slot == 2 || slot == 3) &&
                    ds1.st.alicePeerShare != eckCtxShareB Fp c0) = true
                · refine hDet [] _ _
                    (by rw [hStep, ite_eq_right ht, hro,
                      ite_eq_left (by rfl : (Role.left == .left) = true),
                      ite_eq_left hf, ite_eq_left hm])
                    (by
                      simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h14 ▸ ht),
                        hro, ite_eq_left (h2 ▸ hf), ← h5]
                      rw [ite_eq_left hm]) ?_
                  exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
                    hKA, hKB⟩
                · have hm2 : ¬ ((slot == 2 || slot == 3) &&
                      ds2.st.alicePeerShare != eckCtxShareB Fp c0) = true := h5 ▸ hm
                  refine hDet (encSilentOption encBits (some ds1.st.aliceKey)) _ _
                    (by rw [hStep, ite_eq_right ht, hro,
                      ite_eq_left (by rfl : (Role.left == .left) = true),
                      ite_eq_left hf, ite_eq_right hm])
                    (by
                      simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h14 ▸ ht),
                        hro, ite_eq_left (h2 ▸ hf)]
                      rw [ite_eq_right hm2, PMF.pure_map]
                      refine congrArg PMF.pure (Prod.ext ?_ rfl)
                      rw [← h5, ← hKA hf]) ?_
                  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, rfl,
                    hKA, hKB⟩
              · exact hDet [] ds1 ds2
                  (by rw [hStep, ite_eq_right ht, hro,
                    ite_eq_left (by rfl : (Role.left == .left) = true), ite_eq_right hf])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h14 ▸ ht),
                    hro, ite_eq_right (h2 ▸ hf)]) hSame
            | right =>
              by_cases hb : ds1.st.bobResponded = true
              · by_cases hm : ((slot == 1 || slot == 3) &&
                    ds1.st.bobPeerShare != eckCtxShareA Fp c0) = true
                · refine hDet [] _ _
                    (by rw [hStep, ite_eq_right ht, hro,
                      ite_eq_right (by decide : ¬ (Role.right == .left) = true),
                      ite_eq_left hb, ite_eq_left hm])
                    (by
                      simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h14 ▸ ht),
                        hro, ite_eq_left (h6 ▸ hb), ← h8]
                      rw [ite_eq_left hm]) ?_
                  exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
                    hKA, hKB⟩
                · have hm2 : ¬ ((slot == 1 || slot == 3) &&
                      ds2.st.bobPeerShare != eckCtxShareA Fp c0) = true := h8 ▸ hm
                  refine hDet (encSilentOption encBits (some ds1.st.bobKey)) _ _
                    (by rw [hStep, ite_eq_right ht, hro,
                      ite_eq_right (by decide : ¬ (Role.right == .left) = true),
                      ite_eq_left hb, ite_eq_right hm])
                    (by
                      simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h14 ▸ ht),
                        hro, ite_eq_left (h6 ▸ hb)]
                      rw [ite_eq_right hm2, PMF.pure_map]
                      refine congrArg PMF.pure (Prod.ext ?_ rfl)
                      rw [← h8, ← hKB hb]) ?_
                  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl, rfl,
                    hKA, hKB⟩
              · exact hDet [] ds1 ds2
                  (by rw [hStep, ite_eq_right ht, hro,
                    ite_eq_right (by decide : ¬ (Role.right == .left) = true), ite_eq_right hb])
                  (by simp only [eckSimLazyHandler, ite_eq_right hab2, ite_eq_right (h14 ▸ ht),
                    hro, ite_eq_right (h6 ▸ hb)]) hSame)
    prog {} {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp, by simp⟩

theorem eckSimLazy_presample_w (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (slot : Fin 4) (uWord vWord : List Bool) (e0 e1 e2 e3 e4 e5 : ℕ)
    (dW : PMF (ZMod (F.order d)))
    (prog : ProbOracleComp (fun _ : ECKOp × List Bool => List Bool) Bool) :
    ProbOracleComp.runWith
      (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 dW) prog {} =
    dW.bind fun wExp =>
      ProbOracleComp.runWith
        (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 (PMF.pure wExp)) prog {} := by
  have hPresTested (dW' : PMF (ZMod (F.order d))) (op : ECKOp) (req : List Bool)
      (ds : ECKSimState) (a : List Bool) (ds' : ECKSimState) (hne : op ≠ .test)
      (hm : (a, ds') ∈
        (eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 dW' (op, req) ds).support) :
      ds'.st.tested = ds.st.tested := by
    by_cases hab : ds.aborted = true
    · simp only [eckSimLazyHandler, hab, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rw [hm.2]
    · simp only [eckSimLazyHandler, ite_eq_right hab] at hm
      cases op with
      | test => exact (hne rfl).elim
      | getParams =>
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
      | sendInit =>
        by_cases hi : ds.st.aliceInit = true
        · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
        · simp only [ite_eq_right hi, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
      | sendRespond =>
        by_cases hb : ds.st.bobResponded = true
        · simp only [hb, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
        · simp only [ite_eq_right hb] at hm
          by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
              F.isElem (d, (decECKSharePair.decode req).fst) &&
              F.isElem (d, (decECKSharePair.decode req).snd)) = true
          · simp only [hv, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
          · simp only [ite_eq_right hv, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
      | sendFinish =>
        by_cases hg : (!ds.st.aliceInit || ds.st.aliceFinished) = true
        · simp only [hg, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
        · simp only [ite_eq_right hg] at hm
          split_ifs at hm <;>
            (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2])
      | corrupt =>
        cases hro : decRole.decode req <;>
          (simp only [hro] at hm; rcases slot with ⟨_ | _ | _ | _ | k, hk⟩ <;> try omega
           all_goals (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]))
      | ephemeralReveal =>
        cases hro : decRole.decode req with
        | left =>
          simp only [hro] at hm
          by_cases hi : ds.st.aliceInit = true
          · simp only [hi, ↓reduceIte] at hm
            rcases slot with ⟨_ | _ | _ | _ | k, hk⟩ <;> try omega
            all_goals (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2])
          · simp only [ite_eq_right hi, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
        | right =>
          simp only [hro] at hm
          by_cases hb : ds.st.bobResponded = true
          · simp only [hb, ↓reduceIte] at hm
            rcases slot with ⟨_ | _ | _ | _ | k, hk⟩ <;> try omega
            all_goals (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2])
          · simp only [ite_eq_right hb, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
  refine runWith_presample_once
    (fun dW' => eckSimLazyHandler F n d slot uWord vWord e0 e1 e2 e3 e4 e5 dW')
    dW (fun ds => ds.st.tested = true)
    (fun _ _ ⟨op, _⟩ ds ht => by
      by_cases hab : ds.aborted = true
      · simp [eckSimLazyHandler, hab]
      · cases op <;> simp [eckSimLazyHandler, ite_eq_right hab, ht])
    (fun dW' ⟨op, req⟩ ds ht a ds' hm => by
      by_cases hop : op = .test
      · subst hop
        by_cases hab : ds.aborted = true
        · simp only [eckSimLazyHandler, hab, ↓reduceIte, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hm
          rw [hm.2]; exact ht
        · simp only [eckSimLazyHandler, ite_eq_right hab, ht, ↓reduceIte,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rw [hm.2]; exact ht
      · rw [hPresTested dW' op req ds a ds' hop hm]; exact ht)
    (fun ⟨op, req⟩ ds hnt => by
      by_cases hab : ds.aborted = true
      · left
        refine ⟨fun _ _ => by simp [eckSimLazyHandler, hab], fun a ds' hm => ?_⟩
        simp only [eckSimLazyHandler, hab, ↓reduceIte, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hm
        rw [hm.2]; exact hnt
      · by_cases hop : op = .test
        · subst hop
          simp only [eckSimLazyHandler, ite_eq_right hab, ite_eq_right hnt]
          cases hro : decRole.decode req with
          | left =>
            by_cases hf : ds.st.aliceFinished = true
            · by_cases hm : ((slot == 2 || slot == 3) &&
                  ds.st.alicePeerShare !=
                    eckCtxShareB F.toPrimeOrderGroupFamily
                      ⟨n, d, slot, uWord, vWord, [], e0, e1, e2, e3, e4, e5⟩) = true
              · left
                refine ⟨fun _ _ => by simp only [ite_eq_left hf, ite_eq_left hm],
                  fun a ds' hmem => ?_⟩
                simp only [ite_eq_left hf, ite_eq_left hm, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hmem
                rw [hmem.2]; exact hnt
              · right
                refine ⟨by
                    simp only [ite_eq_left hf, ite_eq_right hm, PMF.map, PMF.pure_bind],
                  fun wExp a ds' hmem => ?_⟩
                simp only [ite_eq_left hf, ite_eq_right hm, PMF.pure_map,
                  PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
                rw [hmem.2]
            · left
              refine ⟨fun _ _ => by simp only [ite_eq_right hf], fun a ds' hmem => ?_⟩
              simp only [ite_eq_right hf, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rw [hmem.2]; exact hnt
          | right =>
            by_cases hb : ds.st.bobResponded = true
            · by_cases hm : ((slot == 1 || slot == 3) &&
                  ds.st.bobPeerShare !=
                    eckCtxShareA F.toPrimeOrderGroupFamily
                      ⟨n, d, slot, uWord, vWord, [], e0, e1, e2, e3, e4, e5⟩) = true
              · left
                refine ⟨fun _ _ => by simp only [ite_eq_left hb, ite_eq_left hm],
                  fun a ds' hmem => ?_⟩
                simp only [ite_eq_left hb, ite_eq_left hm, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hmem
                rw [hmem.2]; exact hnt
              · right
                refine ⟨by
                    simp only [ite_eq_left hb, ite_eq_right hm, PMF.map, PMF.pure_bind],
                  fun wExp a ds' hmem => ?_⟩
                simp only [ite_eq_left hb, ite_eq_right hm, PMF.pure_map,
                  PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
                rw [hmem.2]
            · left
              refine ⟨fun _ _ => by simp only [ite_eq_right hb], fun a ds' hmem => ?_⟩
              simp only [ite_eq_right hb, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
              rw [hmem.2]; exact hnt
        · left
          refine ⟨fun _ _ => by cases op <;> first | exact (hop rfl).elim | simp [eckSimLazyHandler,
              ite_eq_right hab], fun a ds' hm => ?_⟩
          rw [hPresTested dW op req ds a ds' hop hm]; exact hnt)
    prog {} (by simp)

theorem map_eckCtxKey_uniform (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (slot : Fin 4) (uWord vWord : List Bool) (e0 e1 e2 e3 e4 e5 : ℕ) (sh : ECKSharePair)
    (h1 : F.isElem (d, sh.fst) = true) (h2 : F.isElem (d, sh.snd) = true) :
    let Fp := F.toPrimeOrderGroupFamily
    let dU := PMF.uniformOfFintype (ZMod (F.order d))
    (dU.map fun γ => eckCtxAliceKey Fp
      ⟨n, d, slot, uWord, vWord, F.encode d (γ • F.generator d), e0, e1, e2, e3, e4, e5⟩ sh) =
      (dU.map fun γ => F.encode d (γ • F.generator d)) ∧
    (dU.map fun γ => eckCtxBobKey Fp
      ⟨n, d, slot, uWord, vWord, F.encode d (γ • F.generator d), e0, e1, e2, e3, e4, e5⟩ sh) =
      (dU.map fun γ => F.encode d (γ • F.generator d)) := by
  intro Fp dU
  obtain ⟨p1, _, hp1⟩ := F.exists_decode_eq_some_of_isElem h1
  obtain ⟨p2, _, hp2⟩ := F.exists_decode_eq_some_of_isElem h2
  have hShift (m : F.Carrier d) :
      (dU.map fun γ => F.encode d (γ • F.generator d + m)) =
      (dU.map fun γ => F.encode d (γ • F.generator d)) :=
    Fp.uniform_smul_generator_add d m (fun x => PMF.pure (F.encode d x))
  have hS1 (b c e : F.Carrier d) :
      (dU.map fun γ => F.encode d (γ • F.generator d + b + (c + e))) =
      (dU.map fun γ => F.encode d (γ • F.generator d)) := by
    rw [show (fun γ : ZMod (F.order d) => F.encode d (γ • F.generator d + b + (c + e))) =
      fun γ => F.encode d (γ • F.generator d + (b + (c + e))) from
      funext fun γ => by congr 1; abel]
    exact hShift _
  have hS2 (a c e : F.Carrier d) :
      (dU.map fun γ => F.encode d (a + γ • F.generator d + (c + e))) =
      (dU.map fun γ => F.encode d (γ • F.generator d)) := by
    rw [show (fun γ : ZMod (F.order d) => F.encode d (a + γ • F.generator d + (c + e))) =
      fun γ => F.encode d (γ • F.generator d + (a + (c + e))) from
      funext fun γ => by congr 1; abel]
    exact hShift _
  have hS3 (a b e : F.Carrier d) :
      (dU.map fun γ => F.encode d (a + b + (γ • F.generator d + e))) =
      (dU.map fun γ => F.encode d (γ • F.generator d)) := by
    rw [show (fun γ : ZMod (F.order d) => F.encode d (a + b + (γ • F.generator d + e))) =
      fun γ => F.encode d (γ • F.generator d + (a + b + e)) from
      funext fun γ => by congr 1; abel]
    exact hShift _
  have hS4 (a b c : F.Carrier d) :
      (dU.map fun γ => F.encode d (a + b + (c + γ • F.generator d))) =
      (dU.map fun γ => F.encode d (γ • F.generator d)) := by
    rw [show (fun γ : ZMod (F.order d) => F.encode d (a + b + (c + γ • F.generator d))) =
      fun γ => F.encode d (γ • F.generator d + (a + b + c)) from
      funext fun γ => by congr 1; abel]
    exact hShift _
  have hFin4 : ((0 : Fin 4) == 0) = true ∧ ((1 : Fin 4) == 0) = false ∧ ((1 : Fin 4) == 1) = true ∧
      ((2 : Fin 4) == 0) = false ∧ ((2 : Fin 4) == 1) = false ∧ ((2 : Fin 4) == 2) = true ∧
      ((3 : Fin 4) == 0) = false ∧ ((3 : Fin 4) == 1) = false ∧ ((3 : Fin 4) == 2) = false := by
    decide
  have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
  constructor
  · rcases hsl with rfl | rfl | rfl | rfl
    · simp only [Fp, eckCtxAliceKey, hFin4, ↓reduceIte, combineFour, ← hp1, ← hp2,
        F.smul_encode, F.add_encode]
      exact hS1 _ _ _
    · simp only [Fp, eckCtxAliceKey, hFin4, Bool.false_eq_true, ↓reduceIte, combineFour,
        ← hp1, ← hp2, F.smul_encode, F.add_encode]
      exact hS2 _ _ _
    · simp only [Fp, eckCtxAliceKey, hFin4, Bool.false_eq_true, ↓reduceIte, combineFour,
        ← hp2, F.smul_encode, F.add_encode]
      exact hS3 _ _ _
    · simp only [Fp, eckCtxAliceKey, hFin4, Bool.false_eq_true, ↓reduceIte, combineFour,
        ← hp1, F.smul_encode, F.add_encode]
      exact hS4 _ _ _
  · rcases hsl with rfl | rfl | rfl | rfl
    · simp only [Fp, eckCtxBobKey, hFin4, ↓reduceIte, combineFour, ← hp1, ← hp2,
        F.smul_encode, F.add_encode]
      exact hS1 _ _ _
    · simp only [Fp, eckCtxBobKey, hFin4, Bool.false_eq_true, ↓reduceIte, combineFour,
        ← hp2, F.smul_encode, F.add_encode]
      exact hS2 _ _ _
    · simp only [Fp, eckCtxBobKey, hFin4, Bool.false_eq_true, ↓reduceIte, combineFour,
        ← hp1, ← hp2, F.smul_encode, F.add_encode]
      exact hS3 _ _ _
    · simp only [Fp, eckCtxBobKey, hFin4, Bool.false_eq_true, ↓reduceIte, combineFour,
        ← hp1, F.smul_encode, F.add_encode]
      exact hS4 _ _ _


end Cslib.Crypto.Protocols.AKE
