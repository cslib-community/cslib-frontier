/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Steady-Adversary Closure for Pairwise Dummy-Simulator Lifting

Proves that lifting a two-party dummy-adversary simulator onto any two distinct parties
`p0, p1 : Fin n` via `embedDummySim` preserves `SteadyAdversaryAdmissible` over
`WordPort.party inPort` for every fixed `n ≥ 1` (#1212, #5293). The lifted certificate reuses the
two-party state codec at the restricted corruption set `pairCorrupt p0 p1 hne C`, forwards outgoing
routed network queries through a `WordInterface.PortMap` implementing `embedRoutedNetQ`, and
answers routed party queries outside `{p0, p1}` with the silent encoded `.inl none` while keeping
the state unchanged.

## Main results

* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.embedDummySim`: `embedDummySim` preserves
  `SteadyAdversaryAdmissible` for every fixed `n ≥ 1` and distinct `p0, p1 : Fin n`.

## Scope

Original library infrastructure (no cited theorem) in this library's fixed-party, static-corruption,
pull-based word-port UC model. No equivalence with interactive Turing machine UC [Canetti2020] is
claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

section EmbedDummySim

variable {n : ℕ} [NeZero n] {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}

private def embedPartyWord (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (w : List Bool) : List Bool :=
  let q := (WordPort.party (n := 2) inPort).queryDecoder.decode w
  (WordPort.party (n := n) inPort).query (pairEmb p0 p1 hne q.1, q.2)

private theorem computable_embedPartyWord (inPort : WordPort In Out) (p0 p1 : Fin n)
    (hne : p0 ≠ p1) :
    ComputableInPolyTime (embedPartyWord inPort p0 p1 hne) encBits encBits := by
  have hdec := (WordPort.party (n := 2) inPort).queryDecoder.computableInPolyTime
  have hemb : ComputableInPolyTime (pairEmb p0 p1 hne)
      (encFinEnum (Fin 2)) (encFinEnum (Fin n)) := .of_finite _
  exact (show ComputableInPolyTime
      (fun w => (pairEmb p0 p1 hne ((WordPort.party (n := 2) inPort).queryDecoder.decode w).1,
        ((WordPort.party (n := 2) inPort).queryDecoder.decode w).2))
      encBits (encProd (encFinEnum (Fin n)) inPort.query) by realize_ppt).encoding_comp

private def embedRoutedWord (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (w : List Bool) : List Bool :=
  if w.headD false then w else false :: embedPartyWord inPort p0 p1 hne w.tail

private def restrictRoutedWord (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (w : List Bool) : List Bool :=
  if w.headD false then w else false :: remapPartyWord inPort p0 p1 hne w.tail

private theorem computable_restrictRoutedWord (inPort : WordPort In Out) (p0 p1 : Fin n)
    (hne : p0 ≠ p1) :
    ComputableInPolyTime (restrictRoutedWord inPort p0 p1 hne) encBits encBits := by
  have := computable_remapPartyWord inPort p0 p1 hne
  realize_ppt [restrictRoutedWord]

private def embedNetPortMap (inPort : WordPort In Out) (netOut : WordPort NQ₂ NR₂)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    (WordInterface.net ((WordPort.party (n := 2) inPort).sum netOut)).PortMap
      (WordInterface.net ((WordPort.party (n := n) inPort).sum netOut)) where
  queryMap := embedRoutedNetQ p0 p1 hne
  replyBack _ r := r
  channelMap _ := ()
  wordMap _ := embedRoutedWord inPort p0 p1 hne
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request q := by
    rcases q with ⟨j, x⟩ | _
    · change false :: embedPartyWord inPort p0 p1 hne
          ((WordPort.party (n := 2) inPort).query (j, x)) =
        false :: (WordPort.party (n := n) inPort).query (pairEmb p0 p1 hne j, x)
      dsimp only [embedPartyWord]
      rw [(WordPort.party (n := 2) inPort).queryDecoder.decode_enc]
    · rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by
    have := computable_embedPartyWord inPort p0 p1 hne
    realize_ppt [embedRoutedWord]
  replyMap_poly := .snd (encFinite Unit) encBits

private theorem adapt_embedNetPortMap {α : Type} (inPort : WordPort In Out)
    (netOut : WordPort NQ₂ NR₂) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) α) :
    (embedNetPortMap inPort netOut p0 p1 hne).adapt prog =
      liftRoutedProgram p0 p1 hne prog := by
  rw [WordInterface.PortMap.adapt, liftRoutedProgram, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog)
    (funext fun | .inl _ => rfl | .inr _ => id_map _)

private def isEmbedActive (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (w : List Bool) : Bool :=
  w.headD false ||
    (pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail).1).isSome

private theorem computable_isEmbedActive (inPort : WordPort In Out) (p0 p1 : Fin n)
    (hne : p0 ≠ p1) :
    ComputableInPolyTime (isEmbedActive inPort p0 p1 hne) encBits encBool := by
  have hdec := (WordPort.party (n := n) inPort).queryDecoder.computableInPolyTime
  have hmem : ComputableInPolyTime (fun i : Fin n => (pairIndex p0 p1 hne i).isSome)
      (encFinEnum (Fin n)) encBool := .of_finite _
  have hidx : ComputableInPolyTime
      (fun w : List Bool =>
        (pairIndex p0 p1 hne
          ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail).1).isSome)
      encBits encBool :=
    hmem.comp (((ComputableInPolyTime.fst _ _).comp hdec).comp .bitsTail)
  realize_ppt [isEmbedActive]

private theorem embedDummySim_wordHandle_eq (inPort : WordPort In Out)
    (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S₀ : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (codec : StateCodec S₀) (p : PPTParam n) (w sw : List Bool) :
    let pN := WordPort.party (n := n) inPort
    let p2 := WordPort.party (n := 2) inPort
    let iK := WordInterface.net (pN.sum netOut)
    let iE := WordInterface.net (pN.sum netIn)
    let iE2 := WordInterface.net (p2.sum netIn)
    let q := pairParam p0 p1 hne p
    let c := codec q.secParam q.corrupted
    wordHandle (embedDummySim p0 p1 hne S₀) iK iE
        (fun κ C => codec κ (pairCorrupt p0 p1 hne C)) p ((), w) sw =
      if isEmbedActive inPort p0 p1 hne w then
        (fun res => (iE2.reply (iE2.decodeQuery () (restrictRoutedWord inPort p0 p1 hne w)) res.1,
            c.enc res.2)) <$>
          ProbOracleComp.lowerWith iK q.replyBound
            ((embedNetPortMap inPort netOut p0 p1 hne).adapt
              (((S₀ q.secParam q.corrupted).handle
                (iE2.decodeQuery () (restrictRoutedWord inPort p0 p1 hne w))).run (c.decode sw)))
      else pure (false :: pN.reply none, c.enc (c.decode sw)) := by
  intro pN p2 iK iE iE2 q c
  have hcongr (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂))
      (RoutedNetR Out NR₁ × (S₀ q.secParam q.corrupted).State)) :
      (fun res => ((p2.sum netIn).reply res.1, c.enc res.2)) <$>
          ProbOracleComp.lowerWith iK p.replyBound (liftRoutedProgram p0 p1 hne prog) =
        (fun res => ((p2.sum netIn).reply res.1, c.enc res.2)) <$>
          ProbOracleComp.lowerWith iK p.replyBound
            ((embedNetPortMap inPort netOut p0 p1 hne).adapt prog) :=
    congrArg (fun m => (fun res => ((p2.sum netIn).reply res.1, c.enc res.2)) <$>
      ProbOracleComp.lowerWith iK p.replyBound m)
      (adapt_embedNetPortMap inPort netOut p0 p1 hne prog).symm
  cases hw : w.headD false
  · have hqN : (pN.sum netIn).queryDecoder.decode w = .inl (pN.queryDecoder.decode w.tail) := by
      simp only [WordPort.sum, Decoder.sum, hw, Bool.false_eq_true, ↓reduceIte]
    have hq2 : (p2.sum netIn).queryDecoder.decode (restrictRoutedWord inPort p0 p1 hne w) =
        .inl (p2.queryDecoder.decode (remapPartyWord inPort p0 p1 hne w.tail)) := by
      simp only [restrictRoutedWord, WordPort.sum, Decoder.sum, hw, Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, List.tail_cons]
    dsimp only [wordHandle, iE, iE2, WordInterface.net]
    rw [hqN, hq2]
    dsimp only [embedDummySim, q, pairParam, StateT.run]
    cases hr : pairIndex p0 p1 hne (pN.queryDecoder.decode w.tail).1 with
    | none =>
      simp only [isEmbedActive, hw, Bool.false_or, pN, hr, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.lowerWith_pure, map_pure]
      rfl
    | some role =>
      simp only [isEmbedActive, hw, Bool.false_or, pN, hr, Option.isSome_some, ↓reduceIte]
      rw [decode_remap_party inPort hr]
      exact hcongr _
  · have hqN : (pN.sum netIn).queryDecoder.decode w = .inr (netIn.queryDecoder.decode w.tail) := by
      simp only [WordPort.sum, Decoder.sum, hw, ↓reduceIte]
    have hq2 : (p2.sum netIn).queryDecoder.decode (restrictRoutedWord inPort p0 p1 hne w) =
        .inr (netIn.queryDecoder.decode w.tail) := by
      simp only [restrictRoutedWord, WordPort.sum, Decoder.sum, hw, ↓reduceIte]
    dsimp only [wordHandle, iE, iE2, WordInterface.net]
    rw [hqN, hq2]
    simp only [isEmbedActive, hw, Bool.true_or, ↓reduceIte]
    exact hcongr _

private noncomputable def embedDummySimCert (inPort : WordPort In Out)
    (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S₀ : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (cert₀ : PPTCertificate S₀ (WordInterface.net ((WordPort.party inPort).sum netOut))
      (WordInterface.net ((WordPort.party inPort).sum netIn))) :
    PPTCertificate (embedDummySim p0 p1 hne S₀)
      (WordInterface.net ((WordPort.party (n := n) inPort).sum netOut))
      (WordInterface.net ((WordPort.party (n := n) inPort).sum netIn)) :=
  let iK := WordInterface.net ((WordPort.party (n := n) inPort).sum netOut)
  let rwMap := restrictRoutedWord inPort p0 p1 hne
  let g2 (p : PPTParam 2) (w : List Bool) : ℕ := cert₀.growth p (rwMap w)
  have hpp := computable_pairParam p0 p1 hne
  have hrw := computable_restrictRoutedWord inPort p0 p1 hne
  have had : CertifiedStep cert₀ iK (chOut := Unit) g2 _ :=
    CertifiedStep.adapt (chOut := Unit) cert₀ (embedNetPortMap inPort netOut p0 p1 hne)
      _root_.id .id' (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ => List.length_take_le _ _) () rwMap hrw fun _ _ => le_rfl
  have hsilent : CertifiedStep cert₀ iK (chOut := Unit) g2
      (fun p _ _ sw => pure (false :: (WordPort.party (n := n) inPort).reply none,
        (cert₀.codec p.secParam p.corrupted).enc
          ((cert₀.codec p.secParam p.corrupted).decode sw))) :=
    { ppt := by
        have hnorm := cert₀.normalize
        have hparam := WordCodec.call_param_pt (n := 2) (ch := Unit)
        have hsw := WordCodec.call_sw_pt (n := 2) (ch := Unit)
        exact ((ComputableInPolyTime.const _).prod
          (hnorm.comp (hparam.prod hsw))).isOraclePPTOn.preprocess (WordCodec.callEnc_of_handler 2)
      preserve := fun p _ _ s res hres => by
        rw [(cert₀.codec p.secParam p.corrupted).decode_enc] at hres
        rw [OracleComp.eq_of_mem_supportWith_pure hres]
        exact Nat.le_add_right _ _ }
  have hstep := CertifiedStep.cond (fun _ w => isEmbedActive inPort p0 p1 hne w)
    ((computable_isEmbedActive inPort p0 p1 hne).comp (.snd _ _)) had hsilent
  { codec := fun κ C => cert₀.codec κ (pairCorrupt p0 p1 hne C)
    init := cert₀.init.preprocess hpp
    handle := by
      have hmap : ComputableInPolyTime
          (fun x : PPTParam n × (Unit × List Bool) × List Bool => (pairParam p0 p1 hne x.1, x.2))
          (encHandlerCall (encPPTParam n) (encFinite Unit) encBits)
          (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) :=
        (hpp.comp (.fst _ _)).prod (.snd _ _)
      refine (hstep.ppt.preprocess hmap).congr fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ _ _ _ =>
        congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
      exact (embedDummySim_wordHandle_eq inPort netOut netIn p0 p1 hne cert₀.codec p w sw).symm
    normalize := cert₀.normalize.comp ((hpp.comp (.fst _ _)).prod (.snd _ _))
    growth := fun p w => cert₀.growth (pairParam p0 p1 hne p) (rwMap w)
    growth_poly := cert₀.growth_poly.comp
      ((hpp.comp (.fst (encPPTParam n) encBits)).prod
        (hrw.comp (.snd (encPPTParam n) encBits))).polyBounded_length
    preserve := fun p ⟨⟨⟩, w⟩ s res hres => by
      refine hstep.preserve (pairParam p0 p1 hne p) () w s res ?_
      rwa [← embedDummySim_wordHandle_eq inPort netOut netIn p0 p1 hne cert₀.codec p w] }

private theorem isCostBounded_liftRoutedProgram {α : Type} (inPort : WordPort In Out)
    (netOut : WordPort NQ₂ NR₂) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) α} {B : ℕ}
    (h : OracleComp.IsCostBounded
      (WordInterface.net ((WordPort.party (n := 2) inPort).sum netOut)).requestCost prog B) :
    OracleComp.IsCostBounded
      (WordInterface.net ((WordPort.party (n := n) inPort).sum netOut)).requestCost
      (liftRoutedProgram p0 p1 hne prog) (B * (2 * n + 1)) := by
  let netN := (WordPort.party (n := n) inPort).sum netOut
  refine (h.mul_of_le (c := 2 * n + 1)
    (cost' := Sum.elim (fun _ => 0) fun q => (netN.query (embedRoutedNetQ p0 p1 hne q)).length + 1)
    fun q => ?_).interpret fun | .inl _ => .query _ | .inr _ => .query _
  rcases q with _ | (⟨j, x⟩ | nq)
  · exact Nat.zero_le _
  · have hi : (pairEmb p0 p1 hne j).val < n := (pairEmb p0 p1 hne j).isLt
    have hlen : (false :: encProd (encFinEnum (Fin n)) inPort.query
        (pairEmb p0 p1 hne j, x)).length ≤
        (false :: encProd (encFinEnum (Fin 2)) inPort.query (j, x)).length + 2 * n := by
      enc_len [encFinEnum_fin_apply]
    change (false :: encProd (encFinEnum (Fin n)) inPort.query
        (pairEmb p0 p1 hne j, x)).length + 1 ≤
      ((false :: encProd (encFinEnum (Fin 2)) inPort.query (j, x)).length + 1) * (2 * n + 1)
    nlinarith only [hlen]
  · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- Lifting a two-party dummy-adversary simulator onto distinct parties `p0, p1 : Fin n` via
`embedDummySim` preserves `SteadyAdversaryAdmissible` over `WordPort.party inPort`. Outgoing
request cost scales by at most `2 * n + 1` to cover the embedded `Fin n` party tag. -/
theorem SteadyAdversaryAdmissible.embedDummySim (inPort : WordPort In Out)
    {netOut : WordPort NQ₂ NR₂} {netIn : WordPort NQ₁ NR₁}
    {S₀ : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (hS₀ : SteadyAdversaryAdmissible
      ((WordPort.party (n := 2) inPort).sum netOut)
      ((WordPort.party (n := 2) inPort).sum netIn) S₀) :
    SteadyAdversaryAdmissible
      ((WordPort.party (n := n) inPort).sum netOut)
      ((WordPort.party (n := n) inPort).sum netIn)
      (UC.embedDummySim p0 p1 hne S₀) := by
  obtain ⟨⟨cert₀, hsteady⟩, budget, hbudget, hsends⟩ := hS₀
  let rwMap := restrictRoutedWord inPort p0 p1 hne
  have hb : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => budget (pairParam p0 p1 hne x.1) (rwMap x.2))
      (encProd (encPPTParam n) encBits) encUnary :=
    hbudget.comp (((computable_pairParam p0 p1 hne).comp (.fst _ _)).prod
      ((computable_restrictRoutedWord inPort p0 p1 hne).comp (.snd _ _)))
  refine ⟨⟨embedDummySimCert inPort netOut netIn p0 p1 hne cert₀,
      fun p b w => hsteady (pairParam p0 p1 hne p) b (rwMap w)⟩,
    fun p w => budget (pairParam p0 p1 hne p) (rwMap w) * (2 * n + 1),
    by realize_ppt, fun p w s => ?_⟩
  have hrun := hsends (pairParam p0 p1 hne p) (rwMap w) s
  cases hw : w.headD false
  · have hqN : ((WordPort.party (n := n) inPort).sum netIn).queryDecoder.decode w =
        .inl ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail) := by
      simp only [WordPort.sum, Decoder.sum, hw, Bool.false_eq_true, ↓reduceIte]
    have hq2 : ((WordPort.party (n := 2) inPort).sum netIn).queryDecoder.decode (rwMap w) =
        .inl ((WordPort.party (n := 2) inPort).queryDecoder.decode
          (remapPartyWord inPort p0 p1 hne w.tail)) := by
      simp only [rwMap, restrictRoutedWord, WordPort.sum, Decoder.sum, hw, Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, List.tail_cons]
    rw [hqN]
    rw [hq2] at hrun
    dsimp only [UC.embedDummySim, pairParam, StateT.run] at hrun ⊢
    cases hr : pairIndex p0 p1 hne
        ((WordPort.party (n := n) inPort).queryDecoder.decode w.tail).1 with
    | none => exact .pure _ _
    | some role =>
      rw [decode_remap_party inPort hr] at hrun
      exact isCostBounded_liftRoutedProgram inPort netOut p0 p1 hne hrun
  · have hqN : ((WordPort.party (n := n) inPort).sum netIn).queryDecoder.decode w =
        .inr (netIn.queryDecoder.decode w.tail) := by
      simp only [WordPort.sum, Decoder.sum, hw, ↓reduceIte]
    have hq2 : ((WordPort.party (n := 2) inPort).sum netIn).queryDecoder.decode (rwMap w) =
        .inr (netIn.queryDecoder.decode w.tail) := by
      simp only [rwMap, restrictRoutedWord, WordPort.sum, Decoder.sum, hw, ↓reduceIte]
    rw [hqN]
    rw [hq2] at hrun
    exact isCostBounded_liftRoutedProgram inPort netOut p0 p1 hne hrun

end EmbedDummySim

end Cslib.Crypto.Protocols.UC

end
