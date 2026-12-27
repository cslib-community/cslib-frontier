/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupNeed

/-!
# The final rank procedure

The padded rank of the final clamped row (`finalRankRead`) is the maximum (`finalRankExpr`) of
the default after the last group and the zero-padded rank, with index `concreteParams.K`, of the
first signals of the final positions (`RetentionInputDigits.finalRankDigits`). The first signal
at the final ordinal `i` is the updated entry of the last group at `i`
(`firstRankOperand_eq_updatedEntry`).

The procedure sets, by primitives of the budget, the group register to the last group, the signal
to `0` and the two registers of the rank to `concreteParams.K` and the capacity
`compatibleCapacity concreteParams.K 1 0` (`withPrimsBody`). It then asks the compiled maximum
over the default procedure `X.df` and the rank procedure (`rankBody`) over the updated entry
procedure `X.ue`. With the constants of the group induction (`GroupNeed`), it meets
`FinalRankProc`.

## Main definitions

* `FinalRankProcs`, `FinalRankProcs.Wired`: the procedures of the final rank and their bodies and
  primitives.
* `finalRankConst`: the need of the final rank beyond the need of the last group.

## Main results

* `finalRankProc_of_inputs`: the final rank procedure meets `FinalRankProc` from the procedure
  inputs of every group.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- **The procedures of the final rank**: the final rank procedure, the compiled maximum, the
rank procedure with its comparison, swap and positive part, and the primitives of the frame. -/
structure FinalRankProcs where
  /-- The final rank procedure. -/
  dr : ℕ
  /-- The nodes of the compiled maximum. -/
  ix : List ℕ → ℕ
  /-- Its leaves: the default (`false`) and the rank (`true`). -/
  lf : Bool → ℕ
  /-- The rank procedure. -/
  rp : ℕ
  /-- The comparison of the rank. -/
  cm : ℕ
  /-- The swap of the rank. -/
  sw : ℕ
  /-- The positive part of the rank. -/
  ps : ℕ
  /-- The primitive of the last group. -/
  kg : ℕ
  /-- The primitive of the signal `0`. -/
  kz : ℕ
  /-- The primitive of the rank index. -/
  kk : ℕ
  /-- The primitive of the number of positions. -/
  kc : ℕ

/-- **The bodies and primitives of the final rank** in the program `Q`, over the default and the
updated entry procedures of the layout `X`. -/
structure FinalRankProcs.Wired (R : FinalRankProcs) (X : GroupProcs) (Q : WithCalls) (pl : ℕ)
    (A : RowArgIdx) (E : GroupArgIdx) : Prop where
  dr : Q.body R.dr = withPrimsBody [(E.group, R.kg), (E.signal, R.kz), (X.rk, R.kk), (X.rn, R.kc)]
    A.budget E.group (R.ix [])
  max : Compiled Q pl R.ix R.lf [] finalRankExpr
  dflt : R.lf false = X.df
  rank : R.lf true = R.rp
  rp : Q.body R.rp = rankBody pl E.index X.ib X.rk X.rn R.cm R.ps
  cm : Q.body R.cm = cmpBody pl X.ue R.sw
  sw : Q.body R.sw = swapBody E.index X.ib X.ue
  ps : Q.body R.ps = posBody pl X.ue
  kg : PrimComputes Q R.kg fun M _ => groups M - 1
  kz : PrimComputes Q R.kz fun _ _ => 0
  kk : PrimComputes Q R.kk fun _ _ => concreteParams.K
  kc : PrimComputes Q R.kc fun _ _ => compatibleCapacity concreteParams.K 1 0

/-- The need of the final rank beyond the need of the last group: the rank, the maximum and the
frame. -/
@[expose] def finalRankConst (D s : ℕ) : ℕ :=
  5 * D + 19 * (2 * s + 1) + 49 + exprCost D finalRankExpr + 7 * (2 * s + 1) + 1

/-- The first signal of the updated entry of the last group at the ordinal `i`, read on the row
call of the registers `g`. -/
private noncomputable def lastEntryRead (P : ℕ) [Fact P.Prime]
    (read : DescriptorRead concreteParams.m) (p : EstimatorParams) (N ζBits ηBits c margin : ℕ)
    (Y : RowCallIdx) (A : RowArgIdx) (M : ℕ) (g : List ℕ) (i : ℕ) : ℕ → Dig :=
  RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
    encodedUpdatedEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) (groups M - 1)
      i 0) fun _ => zeroDig

/-- The inputs of the maximum: the default after the last group and the rank of the first
signals of its updated entries, read on the row call of the registers `g`. -/
private noncomputable def finalRankInputs (P : ℕ) [Fact P.Prime]
    (read : DescriptorRead concreteParams.m) (p : EstimatorParams) (N ζBits ηBits c margin : ℕ)
    (Y : RowCallIdx) (A : RowArgIdx) (M : ℕ) (g : List ℕ) : Bool → ℕ → Dig
  | true => rankDigits concreteParams.K (compatibleCapacity concreteParams.K 1 0)
      (lastEntryRead P read p N ζBits ηBits c margin Y A M g)
  | false => RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedDefault read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) (groups M - 1))
      fun _ => zeroDig

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin M : ℕ} {Q : WithCalls} {w : List Bool} {W G pl : ℕ}
  {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {E : GroupArgIdx} {J D : ℕ}

/-- The first signals of the updated entries of the last group are in `[-1, 1]`. -/
private theorem abs_streamVal_lastEntryRead_le (g : List ℕ) (i : ℕ) :
    |streamVal fun t => (lastEntryRead P read p N ζBits ηBits c margin Y A M g i t).val| ≤ 1 :=
  abs_streamVal_taskRead_le fun _ _ _ =>
    abs_streamVal_elim_le fun y => (ClampedRowDigits.abs_streamVal_iterate_le _ _ _ _ _ _ _ y 0).2

/-- The inputs of the maximum are in `[-1, 1]`. -/
private theorem abs_streamVal_finalRankInputs_le (g : List ℕ) (b : Bool) :
    |streamVal fun t => (finalRankInputs P read p N ζBits ηBits c margin Y A M g b t).val| ≤ 1 := by
  have he := abs_streamVal_lastEntryRead_le (P := P) (read := read) (p := p) (N := N)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (Y := Y) (A := A) (M := M) g
  cases b
  · refine abs_streamVal_taskRead_le fun _ _ _ => ?_
    rw [encodedDefault_eq]
    exact (ClampedRowDigits.abs_streamVal_iterate_le _ _ _ _ _ _ _ 0 0).1
  · rw [finalRankInputs, streamVal_rankDigits _ _ _ fun a _ => (le_abs_self _).trans (he a),
      abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le zero_le_one fun a _ => (le_abs_self _).trans (he a)

/-- The updated entries of the last group do not read a register outside the row call and the
cursor. -/
private theorem lastEntryRead_write {r v : ℕ} {g : List ℕ} (hr : r ∉ Y.cur :: A.regs Y) :
    lastEntryRead P read p N ζBits ηBits c margin Y A M (write g r v) =
      lastEntryRead P read p N ζBits ηBits c margin Y A M g := by
  funext i
  simp only [lastEntryRead, (call_write hr).1, (call_write hr).2]

/-- The inputs of the maximum do not read a register outside the row call and the cursor. -/
private theorem finalRankInputs_write {r v : ℕ} {g : List ℕ} (hr : r ∉ Y.cur :: A.regs Y) :
    finalRankInputs P read p N ζBits ηBits c margin Y A M (write g r v) =
      finalRankInputs P read p N ζBits ηBits c margin Y A M g := by
  funext b
  cases b
  · simp only [finalRankInputs, (call_write hr).1, (call_write hr).2]
  · simp only [finalRankInputs, lastEntryRead_write hr]

/-- **The final rank as the maximum of its inputs** on a row call that stores a valid frame. -/
private theorem finalRankRead_eq {g : List ℕ} (hM : g.getD A.budget 0 = M)
    (hv : (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t) :
    finalRankRead P read p N ζBits ηBits c margin (A.call concreteParams.m Y g) (Y.curAt g) =
      finalRankExpr.digits (finalRankInputs P read p N ζBits ηBits c margin Y A M g) := by
  have hclock : (A.call concreteParams.m Y g).clock = M := hM
  funext t
  simp only [finalRankRead, RowCallData.taskRead, dite_eq_left hv, hclock,
    RetentionInputDigits.finalRankDigits]
  refine congrArg (fun f => NumExpr.digits f finalRankExpr t) (funext fun b => ?_)
  cases b
  · simp only [finalRankInputs, RowCallData.taskRead, dite_eq_left hv, hclock, encodedDefault_eq,
      ← groups_eq_succ, encodedStreams, encodedRowDigits, Bool.false_eq_true, ↓reduceIte]
  · simp only [finalRankInputs, ↓reduceIte]
    refine congrArg (rankDigits _ _) (funext fun i => ?_)
    simp only [lastEntryRead, RowCallData.taskRead, dite_eq_left hv, hclock,
      firstRankOperand_eq_updatedEntry]

/-- **The rank of the last group** as a digit procedure: the rank procedure over the updated
entry procedure, at the requests of the last group with the signal `0` and the rank registers set
to `concreteParams.K` and `compatibleCapacity concreteParams.K 1 0`. -/
private theorem finalRank_rank {R : FinalRankProcs} {X : GroupProcs} {L s J₁ J' α β c₀ : ℕ}
    (hR : R.Wired X Q pl A E)
    (hue : UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ue Ok Y A E J₁ D α β c₀
      (groups M - 1))
    (hreg : X.Regs Ok Y A E pl L s M (groups M - 1)) (hib : X.ib ≠ E.signal)
    (hn : compatibleCapacity concreteParams.K 1 0 < 2 ^ s) (hD : 2 ≤ D) (hs : J₁ + 1024 ≤ 2 ^ s)
    (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) (hJ : J' + 5 ≤ J₁) :
    DigitProc Q w W G pl R.rp (fun g => (E.At A Ok M (groups M - 1) g ∧ g.getD E.signal 0 = 0) ∧
        g.getD X.rk 0 = concreteParams.K ∧
        g.getD X.rn 0 = compatibleCapacity concreteParams.K 1 0)
      (fun g t => (finalRankInputs P read p N ζBits ηBits c margin Y A M g true t).val) J' D
      (groupNeed α β c₀ M (groups M - 1) + 5 * D + 19 * (2 * s + 1) + 49) := by
  have hix := hreg.scratch E.index (by simp)
  have hibs := hreg.scratch X.ib (by simp)
  have hvx := abs_streamVal_lastEntryRead_le (P := P) (read := read) (p := p) (N := N)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (Y := Y) (A := A) (M := M)
  have hop : DigitProc Q w W G pl X.ue
      (fun g => E.At A Ok M (groups M - 1) g ∧ g.getD E.signal 0 = 0)
      (fun g t => (lastEntryRead P read p N ζBits ηBits c margin Y A M g (g.getD E.index 0)
        t).val) J₁ D (groupNeed α β c₀ M (groups M - 1)) :=
    (hue.of_imp fun g h => h.1).congr fun g h => by
      simp only [GroupArgIdx.signalAt, h.2, ↓reduceIte, lastEntryRead]
  refine (rankBody_digitProc (x := fun g a t =>
      (lastEntryRead P read p N ζBits ηBits c margin Y A M g a t).val) hR.cm hR.sw hop
    (fun g h a ha a' ha' => ⟨⟨hibs.at_write hreg.ibGr (hix.at_write hreg.ixGr h.1.1 (by omega))
      (by omega), (getD_write_ne hib.symm).trans ((getD_write_ne hreg.sgIx).trans h.1.2)⟩, ?_⟩)
    (fun _ _ _ _ => isSignedStream_val _)
    (fun g h => ⟨hreg.len g h.1.1 E.index (by simp), hreg.len g h.1.1 X.ib (by simp),
      hreg.small g h.1.1.1⟩) hreg.ixPl hreg.ibPl hreg.ixIb hreg.pl hD hs hW hG hR.ps hR.rp
    (fun g h => by rw [h.2.1]; exact NormalizedRow.rank_pos concreteParams)
    (fun g h a _ => (le_abs_self _).trans (hvx g a)) hreg.rkPl hreg.rnPl hJ).congr fun g h => ?_
  · simp only [lastEntryRead_write hibs.1, lastEntryRead_write hix.1, getD_write_ne hreg.ixIb,
      getD_write_self]
  · rw [h.2.1, h.2.2]
    exact diffDigit_rankApprox_eq fun a _ => (le_abs_self _).trans (hvx g a)

/-- **The final rank at a budget** from the updated entry and the default of the last group: the
frame sets the last group, the signal `0` and the rank registers, and the compiled maximum asks the
default procedure and the rank procedure (`finalRank_rank`). The row calls of the requests of the
last group store valid frames (`hvalid`). -/
private theorem finalRank_digitProc {R : FinalRankProcs} {X : GroupProcs} {L s B J₁ α β c₀ : ℕ}
    (hR : R.Wired X Q pl A E)
    (hue : UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ue Ok Y A E J₁ D α β c₀
      (groups M - 1))
    (hdf : DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E J₁ D α β c₀
      (groups M - 1))
    (hreg : X.Regs Ok Y A E pl L s M (groups M - 1)) (hib : X.ib ≠ E.signal)
    (hlen : ∀ g, Ok g → E.group < g.length)
    (hv : groups M - 1 < 2 ^ s ∧ concreteParams.K < 2 ^ s ∧
      compatibleCapacity concreteParams.K 1 0 < 2 ^ s)
    (hvalid : ∀ g, E.At A Ok M (groups M - 1) g →
      (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t)
    (hD : 8 ≤ D) (hs : J₁ + 1024 ≤ 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G) (hWB : 16 * (2 * B + 1) ≤ W) (hB : (J + 5) / 4 + 24 ≤ B)
    (hJ : J + 10 ≤ J₁) :
    DigitProc Q w W G pl R.dr (fun g => Ok g ∧ g.getD A.budget 0 = M)
      (fun g t => (finalRankRead P read p N ζBits ηBits c margin (A.call concreteParams.m Y g)
        (Y.curAt g) t).val) J D (groupNeed α β c₀ M (groups M - 1) + finalRankConst D s) := by
  have hgr := hreg.scratch E.group (by simp)
  have hbg : A.budget ≠ E.group := fun e => hgr.1 (by simp [e, RowArgIdx.regs])
  have hat : ∀ g, Ok g ∧ g.getD A.budget 0 = M →
      E.At A Ok M (groups M - 1) (write g E.group (groups M - 1)) := fun g h =>
    ⟨hgr.2 g h.1 _ hv.1, (getD_write_ne hbg).trans h.2, getD_write_self .., by simp [groups]⟩
  have hroot := Compiled.digitProc (L := fun _ => True) (J := J + 5)
    (b := groupNeed α β c₀ M (groups M - 1) + 5 * D + 19 * (2 * s + 1) + 49)
    (Ok := fun g => (E.At A Ok M (groups M - 1) g ∧ g.getD E.signal 0 = 0) ∧
      g.getD X.rk 0 = concreteParams.K ∧ g.getD X.rn 0 = compatibleCapacity concreteParams.K 1 0)
    (x := finalRankInputs P read p N ζBits ηBits c margin Y A M) (fun b _ => by
      cases b
      · rw [hR.dflt]
        exact ((hdf.le (by omega)).of_imp fun g h => h.1.1).mono (by omega)
      · rw [hR.rank]
        exact finalRank_rank hR hue hreg hib hv.2.2 (by omega) hs hW hG (by omega)) hD
    (fun g h j hj => ((hreg.small g h.1.1.1).write hreg.pl (by omega)).width_le.trans hG) hWB hB
    finalRankExpr [] J (by simp [finalRankExpr, NumExpr.Plain]) hR.max
    (fun g _ => ⟨abs_streamVal_finalRankInputs_le g false, abs_streamVal_finalRankInputs_le g true⟩)
    (by simp [finalRankExpr, exprNeed])
  have hk : ∀ g : List ℕ, g.getD A.budget 0 = M →
      [(E.group, R.kg), (E.signal, R.kz), (X.rk, R.kk), (X.rn, R.kc)].map (fun e =>
        (e.1, (Q.prim e.2).f ([g.getD A.budget 0, g.getD E.group 0], w))) =
      [(E.group, groups M - 1), (E.signal, 0), (X.rk, concreteParams.K),
        (X.rn, compatibleCapacity concreteParams.K 1 0)] := fun g h => by
    simp only [List.map_cons, List.map_nil, hR.kg _, hR.kz _, hR.kk _, hR.kc _,
      List.getD_cons_zero, h]
  refine ((withPrimsBody_digitProc hR.dr hroot (fun g h => ?_) (fun g h => ?_)
    (by simp [hreg.grPl, hreg.sgPl, hreg.rkPl, hreg.rnPl]) hreg.buPl hreg.grPl hreg.pl
    (by omega) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) hG).congr
    fun g h => ?_).mono (by
      unfold finalRankConst
      simp only [List.length_cons, List.length_nil]
      omega)
  · rw [hk g h.2]
    simp only [writes]
    have h₂ := hreg.sigWrite _ (hat g h) 0
    simp only [Fin.val_zero] at h₂
    refine ⟨⟨(hreg.scratch X.rn (by simp)).at_write hreg.rnGr
      ((hreg.scratch X.rk (by simp)).at_write hreg.rkGr h₂ hv.2.1) hv.2.2, ?_⟩, ?_,
      getD_write_self ..⟩
    · rw [getD_write_ne hreg.sgRn, getD_write_ne hreg.sgRk, getD_write_self]
    · rw [getD_write_ne hreg.rkRn, getD_write_self]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      hR.kg _, hR.kz _, hR.kk _, hR.kc _, List.getD_cons_zero, h.2]
    have hl := length_write_of_lt (hlen g h.1) _ ▸ hreg.len _ (hat g h)
    exact ⟨hreg.small g h.1, ⟨hlen g h.1, hv.1⟩, ⟨hl _ (by simp), by positivity⟩,
      ⟨hl _ (by simp), hv.2.1⟩, hl _ (by simp), hv.2.2⟩
  · funext t
    rw [hk g h.2]
    simp only [writes, finalRankInputs_write (hreg.scratch X.rn (by simp)).1,
      finalRankInputs_write (hreg.scratch X.rk (by simp)).1, finalRankInputs_write hreg.sig,
      finalRankInputs_write hgr.1]
    rw [finalRankRead_eq h.2 (by simpa only [(call_write hgr.1).1] using hvalid _ (hat g h))]

/-- **The final rank procedure at the constants of the group induction.** If every budget `M`
that some registers of `Ok` hold has its places below the register width `s` and its frame within
the tape width `W`, and every group of it has its procedure inputs (`GroupInputsAt`), then the
final rank procedure `R.dr` meets `FinalRankProc` with the need `2 * β * M + β + finalRankConst`
for the margin `β = groupMargin`. The frame of the final rank writes the group register, which
the requests reach (`hlen`; the group inputs give the other registers), and the signal is not the
second index of the rank (`hib`). -/
theorem finalRankProc_of_inputs {X : GroupProcs} {F : GroupFront} {S : Spec} {R : FinalRankProcs}
    {s L nI nR nS nr : ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hF : F.Wired X Q pl A E)
    (hR : R.Wired X Q pl A E)
    (hD : 8 ≤ D)
    (hJ : c + margin + ηBits + exprNeed retentionCutoffExpr + 38 ≤ J) (hib : X.ib ≠ E.signal)
    (hlen : ∀ g, Ok g → E.group < g.length)
    (hin : ∀ M, (∃ g, Ok g ∧ g.getD A.budget 0 = M) →
      J + groupPlaceFactor * (2 * (M + 1)) + 1024 ≤ 2 ^ s ∧
      16 * (2 * groupFrame J M + 1) ≤ W ∧
      ∀ j < groups M, GroupInputsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J D
        X F S groupPlaceFactor s L nI nR nS nr j) :
    FinalRankProc P Q w W G pl R.dr Ok Y A read p J D
      (2 * groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr)
      (groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr + finalRankConst D s)
      N ζBits ηBits c margin := by
  intro M g hg
  obtain ⟨hw, hWB, hgi⟩ := hin M ⟨g, hg⟩
  have hlast : groups M - 1 < groups M := by simp [groups]
  have hreg := (hgi _ hlast).regs
  have hκM := Nat.le_mul_of_pos_right groupPlaceFactor (show 0 < 2 * (M + 1) by omega)
  have hκ : 40 ≤ groupPlaceFactor := Nat.le_add_left 40 _
  have h40 := Nat.mul_le_mul_right (2 * (M + 1)) hκ
  have hsteps := updatedEntry_default_of_steps hX hF hD
    (fun j hj => (hgi j hj).stepAt hj hw hWB hJ) _ hlast
  have h1 : dyadicSlack (groups M) (groups M - 1) = 1 := dyadicSlack_last _
  rw [h1, Nat.mul_one] at hsteps
  have hgs : groups M - 1 < 2 ^ s := by
    have := Nat.log_le_self 2 M
    simp only [groups, Nat.add_sub_cancel]
    omega
  refine ((finalRank_digitProc hR hsteps.1 hsteps.2 hreg hib hlen
    ⟨hgs, (compatibleCapacity_bounds _ (groups M) _).1.trans_lt (hgi _ hlast).bounds.1,
      by simpa only [compatibleCapacity, h1, dyadicSlack_last] using (hgi _ hlast).bounds.1⟩
    (hgi _ hlast).valid hD (by omega) (hgi _ hlast).hW
    (hgi _ hlast).hG hWB ?_ (by omega)).mono ?_) g hg
  · unfold groupFrame
    exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _
  · unfold groupNeed
    omega

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
