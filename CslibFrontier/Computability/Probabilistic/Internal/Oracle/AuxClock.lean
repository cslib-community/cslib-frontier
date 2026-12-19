/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.PPT.AuxClock.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-! # Internal primary-input clock and auxiliary-prefix machines

Primary-input-only budget construction, prefix truncation and exact joint-state proofs backing
`PPT.AuxClock.Basic`.
-/

public section

namespace Cslib.Probability

open _root_.Turing.MultiTapePTM.Internal.Oracle
open _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapePTM

variable {Operation α β : Type} [DecidableEq Operation]
  {input : α ↪ List Bool} {output : β ↪ List Bool}

/-- Every `IsOraclePPTWithAux` program is a standard `IsOraclePPTOn` program on
`encProd input encBits`: the machine recovers `(input a).length` by unframing `delimit (input a)`
without reading `z`. -/
theorem IsOraclePPTWithAux.isOraclePPTOn {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTWithAux input output program) :
    IsOraclePPTOn (encProd input encBits) output (fun (a, z) => program a z) := by
  obtain ⟨hops, k, Control, hfinite, machine, c, d, h⟩ := h
  have hclock : ComputableInPolyTime (fun w : List Bool => c * ((undelimit w).length + 1) ^ d)
      encBits encUnary := by fun_prop
  have htidy : IsTidyOraclePPTOn (encProd input encBits) encBits
      (fun (a, z) => output <$> program a z) :=
    ((IsTidyOraclePPTOn.runOracle_of_clock machine hclock).preprocess
      (ComputableInPolyTime.of_eq (encOut := encBits) (f := encProd input encBits)
        fun _ => rfl)).congr fun (a, z) State oracle s => by
      have hu : undelimit (encProd input encBits (a, z)) = input a := by
        simp only [encProd_apply, coe_encBits, id_eq, undelimit_delimit_append]
      rw [hu, ← h a z State oracle s]
  exact IsOraclePPTOn.iff_encoded.mpr htidy.isOraclePPTOn

/-- Closed `IsPPTWithAux` programs lift to `IsOraclePPTWithAux` with no external operations. -/
theorem IsPPTWithAux.isOraclePPTWithAux {program : α → List Bool → ProbComp β}
    [Finite Operation] (h : IsPPTWithAux input output program) :
    IsOraclePPTWithAux (Operation := Operation) input output
      (fun a z => ProbOracleComp.sample (program a z)) := by
  obtain ⟨k, State, hfinite, machine, c, d, h⟩ := h
  exact ⟨inferInstance, k, State, hfinite, MultiTapePTM.ofClosed machine, c, d,
    fun a z _ oracle s => by
      rw [MultiTapePTM.run_interpret_runOracle_ofClosed, ← h a z, ← ProbOracleComp.sample_map,
        ProbOracleComp.runWith_sample, ProbComp.eval_map]⟩

/-- Every `IsPPTWithAux` program is a standard `IsPPTOn` program on `encProd input encBits`. -/
theorem IsPPTWithAux.isPPTOn {program : α → List Bool → ProbComp β}
    (h : IsPPTWithAux input output program) :
    IsPPTOn (encProd input encBits) output (fun (a, z) => program a z) :=
  (h.isOraclePPTWithAux (Operation := Empty)).isOraclePPTOn.isPPTOn

/-- Truncating `z` to a polynomial in `(input a).length` is computable in plain polynomial time on
`encProd input encBits`. -/
theorem computableInPolyTime_take_aux (input : α ↪ List Bool) (c d : ℕ) :
    ComputableInPolyTime
      (fun p : α × List Bool => (p.1, p.2.take (c * ((input p.1).length + 1) ^ d)))
      (encProd input encBits) (encProd input encBits) := by
  have _ : ComputableInPolyTime (fun p : α × List Bool => (input p.1).length)
      (encProd input encBits) encUnary :=
    (ComputableInPolyTime.encoding_length input).comp (.fst input encBits)
  fun_prop

/-- Truncating the auxiliary input of a standard `IsPPTOn` program to a polynomial in
`(input a).length` preserves `IsPPTOn`. -/
theorem IsPPTOn.take_aux {program : α → List Bool → ProbComp β}
    (h : IsPPTOn (encProd input encBits) output (fun (a, z) => program a z)) (c d : ℕ) :
    IsPPTOn (encProd input encBits) output
      (fun (a, z) => program a (z.take (c * ((input a).length + 1) ^ d))) :=
  h.preprocess (computableInPolyTime_take_aux input c d)

/-- Truncating the auxiliary input of a standard `IsOraclePPTOn` program to a polynomial in
`(input a).length` preserves `IsOraclePPTOn`. -/
theorem IsOraclePPTOn.take_aux {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTOn (encProd input encBits) output (fun (a, z) => program a z)) (c d : ℕ) :
    IsOraclePPTOn (encProd input encBits) output
      (fun (a, z) => program a (z.take (c * ((input a).length + 1) ^ d))) :=
  h.preprocess (computableInPolyTime_take_aux input c d)

/-! ### Upgrading prefix-truncated `IsOraclePPTOn` / `IsPPTOn` programs -/

private theorem length_pre_delimit_suf (pre rem suf : List Bool) :
    (pre ++ delimit rem ++ suf).length = pre.length + (2 * rem.length + 1) + suf.length := by
  rw [List.length_append, List.length_append, length_delimit]

private theorem len_le_pre_delimit {x pre rem suf : List Bool}
    (h : x = pre ++ delimit rem ++ suf) : pre.length + 2 * rem.length < x.length := by
  have := length_pre_delimit_suf pre rem suf
  subst h
  omega

private theorem RunsWords.of_runFrom {k : ℕ} {State : Type} {tm : MultiTapeTM k Bool State}
    {x : List Bool} {ws₀ ws₁ : Fin k → List Bool} {out₀ emitted : List Bool} {time : ℕ}
    (hrun : tm.runFrom (wordsCfg x (some tm.q₀) ws₀ out₀) time =
      wordsCfg x none ws₁ (out₀ ++ emitted)) :
    (ofDeterministic tm : MultiTapePTM k Bool State Operation).RunsWords
      x ws₀ out₀ time (pure emitted) (fun _ => ws₁) id := by
  intro _ oracle s cfg htapes hbuf
  have htapes' : cfg.tapes = wordsCfg x (some tm.q₀) ws₀ out₀ := htapes
  dsimp only
  rw [run_interpret_runOracleConfigFrom_ofDeterministic, htapes', hrun]
  simp only [ProbOracleComp.runWith_pure, PMF.pure_map, id_eq, PMF.support_pure,
    Set.mem_singleton_iff, forall_eq, true_and]
  exact hbuf

private def undelimitPrefixCore : MultiTapeTM 0 Bool Bool :=
  ofTr false fun state inp _ =>
    match state, inp with
    | false, some true => ⟨1, Fin.elim0, none, some true⟩
    | true, some b => ⟨1, Fin.elim0, some b, some false⟩
    | _, _ => ⟨0, Fin.elim0, none, none⟩

private noncomputable def undelimitPrefixTM : MultiTapeTM 0 Bool (Bool ⊕ RewindState) :=
  undelimitPrefixCore.seq (MultiTapeTM.rewindInput Bool)

private def undelimitPrefixCfg (x : List Bool) (state : Option Bool) (idx : ℕ)
    (hidx : idx ≤ x.length) (out : List Bool) : Cfg 0 Bool Bool x :=
  ⟨state, ⟨idx + 1, by lia⟩, Fin.elim0, Fin.elim0, out⟩

private theorem moveInputPos_succ_idx {n idx : ℕ} (h : idx < n) :
    moveInputPos (⟨idx + 1, by omega⟩ : Fin (n + 2)) 1 = ⟨idx + 2, by omega⟩ :=
  moveInputPos_pos_of_ne_right _ (by
    dsimp only
    omega)

private theorem undelimitPrefixCore_step_pair {x pre rem suf out : List Bool} {b : Bool}
    (h : x = pre ++ delimit (b :: rem) ++ suf)
    (h₁ : pre.length ≤ x.length) (h₂ : (pre ++ [true, b]).length ≤ x.length) :
    undelimitPrefixCore.runFrom (undelimitPrefixCfg x (some false) pre.length h₁ out) 2 =
      undelimitPrefixCfg x (some false) (pre ++ [true, b]).length h₂ (out ++ [b]) := by
  have hlt := len_le_pre_delimit h
  have hlt₁ : pre.length < x.length := by
    simp only [List.length_cons] at hlt
    omega
  have hlt₂ : pre.length + 1 < x.length := by
    simp only [List.length_cons] at hlt
    omega
  have hsym₁ : (undelimitPrefixCfg x (some false) pre.length h₁ out).inputSymbol = some true := by
    rw [inputSymbolInner pre.length (Nat.add_comm _ 1) hlt₁]
    subst h
    simp only [delimit_cons, List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self,
      List.cons_append, List.getElem_cons_zero]
  have hsym₂ : (undelimitPrefixCfg x (some true) (pre.length + 1) hlt₂.le out).inputSymbol =
      some b := by
    rw [inputSymbolInner (pre.length + 1) (Nat.add_comm _ 1) hlt₂]
    subst h
    simp only [delimit_cons, List.append_assoc, List.getElem_append_right (Nat.le_succ _),
      show pre.length + 1 - pre.length = 1 by omega, List.cons_append, List.getElem_cons_succ,
      List.getElem_cons_zero]
  have hstep₁ : undelimitPrefixCore.step (undelimitPrefixCfg x (some false) pre.length h₁ out) =
      undelimitPrefixCfg x (some true) (pre.length + 1) hlt₂.le out := by
    rw [step_of_state rfl]
    simp only [undelimitPrefixCore, tr_ofTr, hsym₁]
    exact Cfg.ext_zero_tapes rfl
      (by simp only [tm_step_simps, undelimitPrefixCfg, moveInputPos_succ_idx hlt₁])
      (by simp only [tm_step_simps, undelimitPrefixCfg])
  rw [runFrom_succ_eq_step, hstep₁, runFrom_one, step_of_state rfl]
  simp only [undelimitPrefixCore, tr_ofTr, hsym₂]
  refine Cfg.ext_zero_tapes rfl (Fin.ext ?_) (by simp only [tm_step_simps, undelimitPrefixCfg])
  simp only [tm_step_simps, undelimitPrefixCfg, moveInputPos_succ_idx hlt₂,
    List.length_append, List.length_cons, List.length_nil]

private theorem runFrom_undelimitPrefixCore (x rem : List Bool) :
    ∀ (pre suf : List Bool) (h : x = pre ++ delimit rem ++ suf) (out : List Bool),
      undelimitPrefixCore.runFrom
        (undelimitPrefixCfg x (some false) pre.length
          ((Nat.le_add_right ..).trans (len_le_pre_delimit h).le) out) (2 * rem.length + 1) =
      undelimitPrefixCfg x none (pre.length + 2 * rem.length)
        (len_le_pre_delimit h).le (out ++ rem) := by
  induction rem with
  | nil =>
    intro pre suf h out
    have hlt : pre.length < x.length := by
      simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using len_le_pre_delimit h
    have hsym : (undelimitPrefixCfg x (some false) pre.length hlt.le out).inputSymbol =
        some false := by
      rw [inputSymbolInner pre.length (Nat.add_comm _ 1) hlt]
      subst h
      simp only [delimit_nil, List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self,
        List.cons_append, List.getElem_cons_zero]
    change undelimitPrefixCore.runFrom _ 1 = _
    rw [runFrom_one, step_of_state rfl]
    simp only [undelimitPrefixCore, tr_ofTr, hsym]
    exact Cfg.ext_zero_tapes rfl
      (by
        simp only [tm_step_simps, undelimitPrefixCfg, List.length_nil, Nat.mul_zero, Nat.add_zero])
      (by simp only [tm_step_simps, undelimitPrefixCfg])
  | cons b rem ih =>
    intro pre suf h out
    have hlt := len_le_pre_delimit h
    have hlen₃ : (pre ++ [true, b]).length ≤ x.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlt ⊢
      omega
    have hsteps : 2 * (b :: rem).length + 1 = 2 + (2 * rem.length + 1) := by
      simp only [List.length_cons]
      omega
    rw [congrArg (undelimitPrefixCore.runFrom _) hsteps, runFrom_add,
      undelimitPrefixCore_step_pair h ((Nat.le_add_right ..).trans hlt.le) hlen₃,
      ih (pre ++ [true, b]) suf (by
        rw [h]
        simp only [delimit_cons, List.append_assoc, List.cons_append, List.nil_append])
        (out ++ [b])]
    refine Cfg.ext_zero_tapes rfl (Fin.ext ?_)
      (by simp only [undelimitPrefixCfg, List.append_assoc, List.cons_append, List.nil_append])
    simp only [undelimitPrefixCfg, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem computesTidily_undelimitPrefixTM (u z : List Bool) :
    (ofDeterministic undelimitPrefixTM :
      MultiTapePTM 0 Bool (Bool ⊕ RewindState) Operation).ComputesTidily
      (delimit u ++ z) (4 * u.length + 3) (pure u) := by
  intro out₀
  apply RunsWords.of_runFrom
  have hlen : (delimit u ++ z).length = 2 * u.length + 1 + z.length := by
    rw [List.length_append, length_delimit]
  have hcore := runFrom_undelimitPrefixCore (delimit u ++ z) u [] z (by simp only [List.nil_append])
    out₀
  simp only [List.length_nil, Nat.zero_add] at hcore
  have hrew : (MultiTapeTM.rewindInput Bool).runFrom
      ((undelimitPrefixCfg (delimit u ++ z) none (2 * u.length) (by omega) (out₀ ++ u)).withState
        (some (MultiTapeTM.rewindInput Bool).q₀)) (2 * u.length + 2) =
      wordsCfg (delimit u ++ z) none (fun _ => []) (out₀ ++ u) :=
    (MultiTapeTM.runFrom_rewindInput (input := delimit u ++ z)
      ⟨2 * u.length + 1, by omega⟩ Fin.elim0 Fin.elim0 (out₀ ++ u)).trans
      (Cfg.ext_zero_tapes rfl rfl rfl)
  have hseq := runFrom_seq hcore rfl hrew rfl
  rw [show 4 * u.length + 3 = (2 * u.length + 1) + (2 * u.length + 2) by omega]
  have hinit : wordsCfg (delimit u ++ z) (some undelimitPrefixTM.q₀) (fun _ => []) out₀ =
      Cfg.mapState (handOver (MultiTapeTM.rewindInput Bool).q₀)
        (undelimitPrefixCfg (delimit u ++ z) (some false) 0 (Nat.zero_le _) out₀) :=
    Cfg.ext_zero_tapes rfl rfl rfl
  exact (congrArg (undelimitPrefixTM.runFrom · _) hinit).trans
    (hseq.trans (Cfg.ext_zero_tapes rfl rfl rfl))

private def takeFromWorkCore : MultiTapeTM 1 Bool Unit :=
  ofTr () fun _ inp work =>
    match work 0 with
    | some _ =>
      match inp with
      | some b => ⟨1, fun _ => (none, 1), some b, some ()⟩
      | none => ⟨0, fun _ => (none, 1), none, some ()⟩
    | none => ⟨0, fun _ => (none, 0), none, none⟩

private noncomputable def takeFromWorkTM :
    MultiTapeTM 1 Bool ((Unit ⊕ RewindWorkState) ⊕ RewindState) :=
  (takeFromWorkCore.seq (MultiTapeTM.rewindWork Bool)).seq
    ((MultiTapeTM.rewindInput Bool).extendTapes (noTapes 1))

private def takeFromWorkCfg (x : List Bool) (K : ℕ) (state : Option Unit) (idx : ℕ)
    (hidx : idx ≤ x.length) (pos : ℕ) (out : List Bool) : Cfg 1 Bool Unit x :=
  ⟨state, ⟨idx + 1, by lia⟩, fun _ => tapeOfList (List.replicate K true), fun _ => (pos : ℤ), out⟩

private theorem takeFromWorkCfg_ext {x : List Bool} {K : ℕ} {s₁ s₂ : Option Unit}
    {i₁ i₂ : ℕ} {hi₁ : i₁ ≤ x.length} {hi₂ : i₂ ≤ x.length} {p₁ p₂ : ℕ} {o₁ o₂ : List Bool}
    (hs : s₁ = s₂) (hi : i₁ = i₂) (hp : p₁ = p₂) (ho : o₁ = o₂) :
    takeFromWorkCfg x K s₁ i₁ hi₁ p₁ o₁ = takeFromWorkCfg x K s₂ i₂ hi₂ p₂ o₂ :=
  Cfg.ext hs (Fin.ext (by simp only [takeFromWorkCfg, hi])) rfl
    (funext fun _ => by simp only [takeFromWorkCfg, hp]) ho

private theorem runFrom_takeFromWorkCore (x : List Bool) (K rem : ℕ) :
    ∀ (pos : ℕ) (_hpos : pos + rem = K) (idx : ℕ) (hidx : idx ≤ x.length) (out : List Bool),
      takeFromWorkCore.runFrom (takeFromWorkCfg x K (some ()) idx hidx pos out) (rem + 1) =
        takeFromWorkCfg x K none (min (idx + rem) x.length) (Nat.min_le_right _ _)
          (pos + rem) (out ++ (x.drop idx).take rem) := by
  induction rem with
  | zero =>
    intro pos hpos idx hidx out
    obtain rfl : pos = K := by omega
    have hwork : (takeFromWorkCfg x pos (some ()) idx hidx pos out).workTapeSymbols 0 = none := by
      simp only [takeFromWorkCfg, Cfg.workTapeSymbols, tapeOfList]
      rw [List.getElem?_eq_none]
      simp only [List.length_replicate, le_refl]
    rw [runFrom_one, step_of_state rfl]
    simp only [takeFromWorkCore, tr_ofTr, hwork]
    exact Cfg.ext rfl
      (by simp only [tm_step_simps, takeFromWorkCfg, Nat.add_zero, Nat.min_eq_left hidx])
      (funext fun _ => rfl)
      (funext fun _ => by simp only [tm_step_simps, takeFromWorkCfg, Nat.add_zero])
      (by simp only [tm_step_simps, takeFromWorkCfg, List.take_zero])
  | succ rem ih =>
    intro pos hpos idx hidx out
    have hwork : (takeFromWorkCfg x K (some ()) idx hidx pos out).workTapeSymbols 0 =
        some true := by
      simp only [takeFromWorkCfg, Cfg.workTapeSymbols, tapeOfList, List.getElem?_replicate,
        show pos < K by omega, ↓reduceIte]
    by_cases hlt : idx < x.length
    · have hsym : (takeFromWorkCfg x K (some ()) idx hidx pos out).inputSymbol =
          some (x[idx]'hlt) := inputSymbolInner idx (Nat.add_comm _ 1) hlt
      have hstep : takeFromWorkCore.step (takeFromWorkCfg x K (some ()) idx hidx pos out) =
          takeFromWorkCfg x K (some ()) (idx + 1) hlt (pos + 1) (out ++ [x[idx]'hlt]) := by
        rw [step_of_state rfl]
        simp only [takeFromWorkCore, tr_ofTr, hwork, hsym]
        exact Cfg.ext rfl
          (by simp only [tm_step_simps, takeFromWorkCfg, moveInputPos_succ_idx hlt])
          (funext fun _ => rfl)
          (funext fun _ => by
            simp only [tm_step_simps, takeFromWorkCfg, Nat.cast_add, Nat.cast_one])
          (by simp only [tm_step_simps, takeFromWorkCfg])
      have hdrop : x[idx]'hlt :: (x.drop (idx + 1)).take rem = (x.drop idx).take (rem + 1) := by
        rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
      rw [runFrom_succ_eq_step, hstep, ih (pos + 1) (by omega) (idx + 1) hlt (out ++ [x[idx]'hlt])]
      exact takeFromWorkCfg_ext rfl (by omega) (by omega)
        (by simp only [List.append_assoc, List.cons_append, List.nil_append, hdrop])
    · obtain rfl : idx = x.length := by omega
      have hsym : (takeFromWorkCfg x K (some ()) x.length hidx pos out).inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inr rfl)
      have hstep : takeFromWorkCore.step (takeFromWorkCfg x K (some ()) x.length hidx pos out) =
          takeFromWorkCfg x K (some ()) x.length le_rfl (pos + 1) out := by
        rw [step_of_state rfl]
        simp only [takeFromWorkCore, tr_ofTr, hwork, hsym]
        exact Cfg.ext rfl (by simp only [tm_step_simps, takeFromWorkCfg]) (funext fun _ => rfl)
          (funext fun _ => by
            simp only [tm_step_simps, takeFromWorkCfg, Nat.cast_add, Nat.cast_one])
          (by simp only [tm_step_simps, takeFromWorkCfg])
      rw [runFrom_succ_eq_step, hstep, ih (pos + 1) (by omega) x.length le_rfl out]
      exact takeFromWorkCfg_ext rfl (by omega) (by omega)
        (by simp only [List.drop_length, List.take_nil])

private theorem runFrom_takeFromWorkTM (x : List Bool) (K : ℕ) (out₀ : List Bool) :
    takeFromWorkTM.runFrom
      (wordsCfg x (some takeFromWorkTM.q₀) (fun _ => List.replicate K true) out₀) (3 * K + 5) =
      wordsCfg x none (fun _ => List.replicate K true) (out₀ ++ x.take K) := by
  let w := List.replicate K true
  let p : Fin (x.length + 2) := ⟨min K x.length + 1, by omega⟩
  have hcore := runFrom_takeFromWorkCore x K K 0 (by omega) 0 (Nat.zero_le _) out₀
  simp only [Nat.zero_add, List.drop_zero] at hcore
  have hrewW : (MultiTapeTM.rewindWork Bool).runFrom
      ⟨some (MultiTapeTM.rewindWork Bool).q₀, p, fun _ => tapeOfList w, fun _ => (K : ℤ),
        out₀ ++ x.take K⟩ (K + 2) =
      ⟨none, p, fun _ => tapeOfList w, fun _ => 0, out₀ ++ x.take K⟩ := by
    simpa only [w, List.length_replicate] using
      MultiTapeTM.runFrom_rewindWork_none (input := x) p (tapeOfList w) (out₀ ++ x.take K) rfl
        le_rfl
  let rewI : MultiTapeTM 1 Bool RewindState :=
    (MultiTapeTM.rewindInput Bool).extendTapes (noTapes 1)
  have hrewI_early : rewI.runFrom
      ⟨some rewI.q₀, p, fun _ => tapeOfList w, fun _ => 0, out₀ ++ x.take K⟩
      (min K x.length + 2) = wordsCfg x none (fun _ => w) (out₀ ++ x.take K) := by
    rw [runFrom_noTapes, show noTapesCfg (⟨some rewI.q₀, p, fun _ => tapeOfList w, fun _ => 0,
        out₀ ++ x.take K⟩ : Cfg 1 Bool RewindState x) =
        ⟨some (MultiTapeTM.rewindInput Bool).q₀, p, Fin.elim0, Fin.elim0, out₀ ++ x.take K⟩ from
          Cfg.ext_zero_tapes rfl rfl rfl,
      show min K x.length + 2 = p.val - 1 + 2 by simp only [p, Nat.add_sub_cancel],
      MultiTapeTM.runFrom_rewindInput]
    exact Cfg.ext rfl rfl rfl rfl rfl
  have hrewI : rewI.runFrom
      ⟨some rewI.q₀, p, fun _ => tapeOfList w, fun _ => 0, out₀ ++ x.take K⟩ (K + 2) =
      wordsCfg x none (fun _ => w) (out₀ ++ x.take K) := by
    rw [runFrom_eq_of_halt rewI _ (by omega : min K x.length + 2 ≤ K + 2)
      (congrArg Cfg.state hrewI_early), hrewI_early]
  have hseq := runFrom_seq (runFrom_seq hcore rfl hrewW rfl) rfl hrewI rfl
  rw [show 3 * K + 5 = ((K + 1) + (K + 2)) + (K + 2) by omega]
  exact (congrArg (takeFromWorkTM.runFrom · _)
      (Cfg.ext rfl rfl rfl (funext fun _ => rfl) rfl)).trans
    (hseq.trans (Cfg.ext rfl rfl rfl rfl rfl))

private noncomputable def takePrefixPTM {k : ℕ} {State : Type}
    (budget : MultiTapePTM k Bool State Operation) :
    MultiTapePTM (k + 1) Bool
      ((State ⊕ RewindWorkState) ⊕
        (((Unit ⊕ RewindWorkState) ⊕ RewindState) ⊕ Unit ⊕ RewindWorkState)) Operation :=
  budget.outputToWord.seq
    (((ofDeterministic takeFromWorkTM).extendTapes (tapeEmb (Fin.last k))).seq
      (ofDeterministic ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb (Fin.last k)))))

private theorem RunsWords.to_unit {k : ℕ} {State : Type} {m : MultiTapePTM k Bool State Operation}
    {x out₀ emitted : List Bool} {ws₀ : Fin k → List Bool} {ws₁ : List Bool → Fin k → List Bool}
    {t : ℕ} {out : List Bool → List Bool}
    (h : m.RunsWords x ws₀ out₀ t (pure emitted) ws₁ out) :
    m.RunsWords x ws₀ out₀ t (pure ()) (fun _ => ws₁ emitted) (fun _ => out emitted) := by
  rw [← map_pure (fun _ : Unit => emitted) ()] at h
  exact h.of_mapped_program (fun _ : Unit => emitted)

private theorem computesTidily_takePrefixPTM {k : ℕ} {State : Type}
    {budget : MultiTapePTM k Bool State Operation} {x : List Bool} {t K : ℕ}
    (hbudget : budget.ComputesTidily x t (pure (List.replicate K true))) :
    (takePrefixPTM budget).ComputesTidily x (t + 7 * K + 10) (pure (x.take K)) := by
  dsimp only [takePrefixPTM]
  rw [computesTidily_iff_nil_output]
  let w := List.replicate K true
  let ws : Fin (k + 1) → List Bool := Function.update (fun _ => []) (Fin.last k) w
  have hp₁ : budget.outputToWord.RunsWords x (fun _ => []) [] (t + (K + 2)) (pure ())
      (fun _ => ws) (fun _ => []) :=
    RunsWords.to_unit (hbudget.outputToWord_of_le (l := K) (fun _ _ _ _ _ hw' => by
      supp_cases hw' [ProbOracleComp.runWith_pure] with ⟨rfl, rfl⟩
      simp only [List.length_replicate, le_refl]) [])
  have hp₂ : ((ofDeterministic takeFromWorkTM : MultiTapePTM 1 Bool _ Operation).extendTapes
      (tapeEmb (Fin.last k))).RunsWords x ws [] (3 * K + 5) (pure ())
      (fun _ => ws) (fun _ => x.take K) := by
    have h1 : (ofDeterministic takeFromWorkTM : MultiTapePTM 1 Bool _ Operation).RunsWords
        x (fun j => ws (tapeEmb (Fin.last k) j)) [] (3 * K + 5) (pure ())
        (fun _ _ => w) (fun _ => x.take K) := by
      rw [show (fun j : Fin 1 => ws (tapeEmb (Fin.last k) j)) = fun _ => w from
        funext fun _ => by simp only [ws, tapeEmb_apply, Function.update_self]]
      exact RunsWords.to_unit
        (RunsWords.of_runFrom (Operation := Operation) (runFrom_takeFromWorkTM x K []))
    simpa only [show (fun (_ : Unit) (l : Fin (k + 1)) =>
        (MultiTapeTM.partialInv (tapeEmb (Fin.last k)) l).elim (ws l) (fun _ => w)) =
        fun _ => ws from funext fun _ => funext fun l => by
          by_cases h : l = Fin.last k
          · subst h
            simp only [partialInv_tapeEmb, ↓reduceIte, Option.elim_some, ws, Function.update_self]
          · simp only [partialInv_tapeEmb, h, ↓reduceIte, Option.elim_none]]
      using h1.extendTapes (tapeEmb (Fin.last k))
  have hp₃ : (ofDeterministic (Oracle := Operation)
      ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb (Fin.last k)))).RunsWords
      x ws ([] ++ x.take K) (3 * (K + 1)) (pure ()) (fun _ _ => []) (fun _ => []) := by
    simpa only [w, ws, List.length_replicate] using RunsWords.of_transformsTapes
      (Operation := Operation) (x := x) (out₀ := [] ++ x.take K)
      (transformsTapes_clearWork_only (Fin.last k) w) rfl (fun _ _ hQ => hQ)
  have hseq := hp₁.seq_pure_left (hp₂.seq_pure_left hp₃)
  simp only [List.nil_append, List.append_nil] at hseq
  rw [show t + 7 * K + 10 = (t + (K + 2)) + ((3 * K + 5) + 3 * (K + 1)) by omega]
  simpa only [map_pure] using hseq.of_map (fun _ => x.take K) (fun _ _ => []) id

private theorem computesTidily_takePrefix_of_limit {kL : ℕ} {ControlL : Type}
    (tmLimit : MultiTapePTM kL Bool ControlL Operation) (c d cL dL : ℕ)
    (htmLimit : ∀ u : List Bool,
      tmLimit.ComputesTidily u (cL * (u.length + 1) ^ dL)
        (encBits <$> pure (encUnary (2 * u.length + 1 + c * (u.length + 1) ^ d))))
    (a : α) (z : List Bool) :
    let n := (input a).length
    let K := 2 * n + 1 + c * (n + 1) ^ d
    (takePrefixPTM (tmLimit.tidyComp
        (ofDeterministic undelimitPrefixTM : MultiTapePTM 0 Bool _ Operation) true)).ComputesTidily
      (encProd input encBits (a, z))
      ((4 * n + 3) + cL * (n + 1) ^ dL + 4 * n + 9 + 7 * K + 10)
      (pure (encProd input encBits (a, z.take (c * (n + 1) ^ d)))) := by
  intro n K
  have hbudget : (tmLimit.tidyComp
      (ofDeterministic undelimitPrefixTM : MultiTapePTM 0 Bool _ Operation) true).ComputesTidily
      (encProd input encBits (a, z)) ((4 * n + 3) + cL * (n + 1) ^ dL + 4 * n + 9)
      (pure (List.replicate K true)) := by
    have hcomp := (computesTidily_undelimitPrefixTM (Operation := Operation) (input a) z).comp_of_le
      (prog₂ := fun w => pure (encUnary (2 * w.length + 1 + c * (w.length + 1) ^ d)))
      (t₂ := cL * (n + 1) ^ dL) (l := n) true
      (fun _ _ _ _ _ hw => by
        supp_cases hw [ProbOracleComp.runWith_pure]
        exact le_rfl)
      (fun _ _ _ _ _ hw => by
        supp_cases hw [ProbOracleComp.runWith_pure]
        simpa only [map_pure, encBits_apply] using htmLimit (input a))
    simpa only [pure_bind, encUnary_apply, encProd_apply, encBits_apply, K, n] using hcomp
  have htake : (encProd input encBits (a, z)).take K =
      encProd input encBits (a, z.take (c * (n + 1) ^ d)) := by
    simp only [K, n, encProd_apply, encBits_apply, List.take_append, length_delimit,
      Nat.add_sub_cancel_left]
    rw [List.take_of_length_le (length_delimit (input a) ▸ Nat.le_add_right _ _)]
  simpa only [htake] using computesTidily_takePrefixPTM hbudget

/-- **Upgrading prefix-truncated `IsOraclePPTOn` to `IsOraclePPTWithAux`.** -/
theorem IsOraclePPTOn.isOraclePPTWithAux_take
    {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTOn (encProd input encBits) output (fun (a, z) => program a z)) (c d : ℕ) :
    IsOraclePPTWithAux input output
      (fun a z => program a (z.take (c * ((input a).length + 1) ^ d))) := by
  have hops := h.finite_operations
  have hlimit : ComputableInPolyTime
      (fun u : List Bool => 2 * u.length + 1 + c * (u.length + 1) ^ d)
      encBits encUnary := by fun_prop
  obtain ⟨_, kL, ControlL, _, tmLimit, cL, dL, htmLimit⟩ :=
    IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Operation) hlimit
  obtain ⟨_, kP, ControlP, _, tmProg, cP, dP, htmProg⟩ := h.oraclePhase
  let tmTrunc := takePrefixPTM (tmLimit.tidyComp
    (ofDeterministic undelimitPrefixTM : MultiTapePTM 0 Bool _ Operation) true)
  let K n := 2 * n + 1 + c * (n + 1) ^ d
  let tTrunc n := (4 * n + 3) + cL * (n + 1) ^ dL + 4 * n + 9 + 7 * K n + 10
  let tFull n := tTrunc n + cP * (K n + 1) ^ dP + 4 * K n + 9
  have hpoly : Cslib.PolynomiallyBounded tFull := by
    dsimp only [tFull, tTrunc, K]
    fun_prop
  obtain ⟨cF, dF, hleF⟩ :=
    (PolyBounded.of_polynomiallyBounded (fun a : α => (input a).length) hpoly).exists_le
  refine ⟨hops, _, _, inferInstance, tmProg.tidyComp tmTrunc true, cF, dF,
    fun a z State oracle s => ?_⟩
  let n := (input a).length
  have hwTrunc_len : (encProd input encBits (a, z.take (c * (n + 1) ^ d))).length ≤ K n := by
    have hlen : (encProd input encBits (a, z.take (c * (n + 1) ^ d))).length =
        2 * n + 1 + (z.take (c * (n + 1) ^ d)).length := by
      rw [encProd_apply, List.length_append, length_delimit, encBits_apply]
    have := List.length_take_le (c * (n + 1) ^ d) z
    dsimp only [K, n] at hlen this ⊢
    omega
  have hcomp := (computesTidily_takePrefix_of_limit tmLimit c d cL dL htmLimit a z).comp_of_le
    (prog₂ := fun _ => output <$> program a (z.take (c * (n + 1) ^ d)))
    (t₂ := cP * (K n + 1) ^ dP) (l := K n) true
    (fun _ _ _ _ _ hw => by
      supp_cases hw [ProbOracleComp.runWith_pure]
      exact hwTrunc_len)
    (fun _ _ _ _ _ hw => by
      supp_cases hw [ProbOracleComp.runWith_pure]
      exact (htmProg (a, z.take (c * (n + 1) ^ d))).mono
        (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (Nat.add_le_add_right hwTrunc_len 1) dP)))
  rw [pure_bind] at hcomp
  exact ((hcomp.mono (hleF a)).runOracle oracle s).symm

/-- **Upgrading prefix-truncated `IsPPTOn` to `IsPPTWithAux`.** -/
theorem IsPPTOn.isPPTWithAux_take {program : α → List Bool → ProbComp β}
    (h : IsPPTOn (encProd input encBits) output (fun (a, z) => program a z)) (c d : ℕ) :
    IsPPTWithAux input output
      (fun a z => program a (z.take (c * ((input a).length + 1) ^ d))) := by
  obtain ⟨_, k, Control, hfinite, machine, c', d', hmachine⟩ :=
    IsOraclePPTOn.isOraclePPTWithAux_take (Operation := Empty)
      (program := fun a z => ProbOracleComp.sample (program a z))
      (h.isOraclePPTOn (Operation := Empty)) c d
  refine ⟨k, Control, hfinite, machine, c', d', fun a z => ?_⟩
  have hrun := congrArg (PMF.map Prod.fst) (hmachine a z Unit (fun q => q.1.elim) ())
  rw [← ProbOracleComp.sample_map, runOracle_eq_sample_runClosed] at hrun
  simpa only [runWith_norm, pmf_norm, PMF.map_id] using hrun

/-- Every supported encoded output of an `IsPPTWithAux` program has length bounded by a polynomial
in `(input a).length`, uniformly over `z`. -/
theorem IsPPTWithAux.length_le {program : α → List Bool → ProbComp β}
    (h : IsPPTWithAux input output program) :
    ∃ c d : ℕ, ∀ (a : α) (z : List Bool) (result : β),
      result ∈ (ProbComp.eval (program a z)).support →
      (output result).length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨k, State, _, machine, c, d, h⟩ := h
  refine ⟨c, d, fun a z result hresult => ?_⟩
  have hmap := (PMF.mem_support_map_iff output (ProbComp.eval (program a z))
    (output result)).mpr ⟨result, hresult, rfl⟩
  rw [h a z] at hmap
  exact machine.length_output_eval_runClosed_le _ _ _ hmap

/-- Every supported encoded output of an `IsOraclePPTWithAux` program has length bounded by a
polynomial in `(input a).length`, uniformly over `z` and oracle replies. -/
theorem IsOraclePPTWithAux.length_le {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTWithAux input output program) :
    ∃ c d : ℕ, ∀ (a : α) (z : List Bool) (State : Type)
      (oracle : Operation × List Bool → StateT State PMF (List Bool)) (s s' : State) (result : β),
      (result, s') ∈ (ProbOracleComp.runWith oracle (program a z) s).support →
      (output result).length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨_, k, Control, _, machine, c, d, h⟩ := h
  refine ⟨c, d, fun a z State oracle s s' result hresult =>
    machine.length_output_runOracle_le oracle _ (encProd input encBits (a, z)) _ s s' ?_⟩
  rw [← h a z State oracle s, ProbOracleComp.runWith_map]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(result, s'), hresult, rfl⟩

/-- **Prefix truncation for `IsPPTWithAux`.** -/
theorem IsPPTWithAux.exists_eval_take {program : α → List Bool → ProbComp β}
    (h : IsPPTWithAux input output program) :
    ∃ c d : ℕ, ∀ (a : α) (z : List Bool) {m : ℕ},
      c * ((input a).length + 1) ^ d ≤ m →
      ProbComp.eval (program a (z.take m)) = ProbComp.eval (program a z) := by
  obtain ⟨k, State, _, machine, c, d, h⟩ := h
  refine ⟨c, d, fun a z {m} hm => PMF.map_injective output.injective ?_⟩
  rw [h a (z.take m), h a z]
  simp only [encProd_apply, coe_encBits, id]
  rw [machine.runClosed_append_take_of_le hm]

/-- **Prefix truncation for `IsOraclePPTWithAux`.** -/
theorem IsOraclePPTWithAux.exists_run_interpret_take
    {program : α → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPTWithAux input output program) :
    ∃ c d : ℕ, ∀ (a : α) (z : List Bool) {m : ℕ},
      c * ((input a).length + 1) ^ d ≤ m →
      ∀ (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) (s : State),
        ProbOracleComp.runWith oracle (program a (z.take m)) s =
        ProbOracleComp.runWith oracle (program a z) s := by
  obtain ⟨_, k, Control, _, machine, c, d, h⟩ := h
  refine ⟨c, d, fun a z {m} hm State oracle s =>
    PMF.map_injective (output.injective.prodMap (Function.injective_id (α := State))) ?_⟩
  have h₁ := h a (z.take m) State oracle s
  have h₂ := h a z State oracle s
  simp only [ProbOracleComp.runWith_map] at h₁ h₂
  rw [h₁, h₂]
  simp only [encProd_apply, coe_encBits, id]
  rw [machine.runOracle_append_take_of_le hm]

private theorem exists_poly_trunc_bound {middle : β ↪ List Bool} {prepare : α → β}
    (hprepare : ComputableInPolyTime prepare input middle) (c d : ℕ) :
    ∃ C D : ℕ, ∀ a, c * ((middle (prepare a)).length + 1) ^ d ≤ C * ((input a).length + 1) ^ D := by
  have hbound : ComputableInPolyTime
      (fun a : α => c * ((middle (prepare a)).length + 1) ^ d) input encUnary := by fun_prop
  exact hbound.polyBounded.exists_le

/-- Polynomial-time deterministic preprocessing of the primary input preserves `IsPPTWithAux`. -/
theorem IsPPTWithAux.preprocess {γ : Type} {middle : β ↪ List Bool} {out : γ ↪ List Bool}
    {program : β → List Bool → ProbComp γ} {prepare : α → β}
    (h : IsPPTWithAux middle out program)
    (hprepare : ComputableInPolyTime prepare input middle) :
    IsPPTWithAux input out (fun a z => program (prepare a) z) := by
  obtain ⟨c, d, htake⟩ := h.exists_eval_take
  obtain ⟨C, D, hle⟩ := exists_poly_trunc_bound hprepare c d
  exact ((h.isPPTOn.preprocess (prepare := fun (a, z) => (prepare a, z))
    (by fun_prop)).isPPTWithAux_take C D).congr fun a z => htake (prepare a) z (hle a)

/-- Polynomial-time deterministic preprocessing of the primary input preserves
`IsOraclePPTWithAux`. -/
theorem IsOraclePPTWithAux.preprocess {γ : Type} {middle : β ↪ List Bool} {out : γ ↪ List Bool}
    {program : β → List Bool → FunctionOracleComp Operation γ} {prepare : α → β}
    (h : IsOraclePPTWithAux middle out program)
    (hprepare : ComputableInPolyTime prepare input middle) :
    IsOraclePPTWithAux input out (fun a z => program (prepare a) z) := by
  obtain ⟨c, d, htake⟩ := h.exists_run_interpret_take
  obtain ⟨C, D, hle⟩ := exists_poly_trunc_bound hprepare c d
  exact ((h.isOraclePPTOn.preprocess (prepare := fun (a, z) => (prepare a, z))
    (by fun_prop)).isOraclePPTWithAux_take C D).congr fun a z State oracle s =>
      htake (prepare a) z (hle a) State oracle s

end Cslib.Probability
