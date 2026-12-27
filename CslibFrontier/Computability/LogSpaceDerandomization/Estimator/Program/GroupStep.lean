/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupUpdated

/-!
# One group of the clamped row from the previous group

The procedures of a group `j` at the budget `M` read the previous group `j - 1` only through its
updated entry (`UpdatedEntryAt`) and its default (`DefaultAt`), both at the need
`P = groupNeed α β c₀ M (j - 1)`. The group `0` reads no previous group, and there `P` is `0`.

The old entry procedure of the group (`oldEntryBody_oldEntryAt`) states its calls at the previous
group with the same three need constants as its own need. Those constants are free at a fixed
budget and group. For `0 < j < groups M` and the slack `d` of the group, the constants `ω * d`,
`ω * (M - 1)` and `P` give the need `P` at the group `j - 1` and `P + ω * d` at the group `j`
(`groupNeed_shift`). So the old entry procedure costs `P + ω * d`, where `ω` pays its frame and
the representative test.

The candidate entries combine the old entry, the delayed increment of need `nI` and the compiled
input expression. They cost
`max (P + ω * d) (nI + 3 * (2 * s + 1) + 1) + exprCost D retentionInputExpr`. This file does not
compare that cost with the budget `groupNeed α β c₀ M j` of the group; the assembly of the group
step does.

The procedures after the candidate entries (the threshold and the cutoff, the retention test, the
default, the entry update and the updated entry) run on one layout (`GroupProcs`), whose bodies
and primitives `GroupProcs.Wired` fixes and whose registers `GroupProcs.Regs` constrains. Each of
them is stated at the need constants `0 0 n`, that is at the plain need `n`, and only the default
and the updated entry of the group are raised to `groupNeed α β c₀ M j`. The needs `n` are
explicit (`defaultNeed`, `updatedNeed`); they grow with the slack `d` of the group and with the
place through which the cutoff is asked.

## Main definitions

* `GroupProcs`, `GroupProcs.Wired`, `GroupProcs.Regs`: the layout of the procedures after the
  candidate entries, its bodies and primitives, and its registers.
* `cutoffLeafNeed`, `thresholdNeed`, `defaultNeed`, `halfSizeNeed`, `keepNeed`,
  `entryUpdateNeed`, `updatedNeed`: the needs of those procedures.

## Main results

* `candEntryAt_of_prev`: the candidate entries of a group from the updated entry and the default
  of the previous group, with the old entry procedure at `P + ω * d` and the cost above.
* `GroupProcs.defaultAt_of_candEntry`: the default of a group from its candidate entries and the
  default of the previous group.
* `GroupProcs.updatedEntryAt_of_candEntry`: the updated entry of a group from its candidate
  entries, the default of the previous group and the representative test.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- **The need of the old entry procedure** of a group `0 < j < groups M`, for the slack `d` of
the group: the need constants `ω * d`, `ω * (M - 1)`
and `P` give the need `P` at the group `j - 1` and `P + ω * d` at the group `j`. -/
private theorem groupNeed_shift {ω M j : ℕ} (P : ℕ) (hj : 0 < j) (hjM : j < groups M) :
    groupNeed (ω * dyadicSlack (groups M) j) (ω * (M - 1)) P M (j - 1) = P ∧
      groupNeed (ω * dyadicSlack (groups M) j) (ω * (M - 1)) P M j =
        P + ω * dyadicSlack (groups M) j := by
  have h2 := dyadicSlack_succ (m := groups M) (i := j - 1) (by omega)
  rw [Nat.sub_add_cancel hj] at h2
  obtain ⟨e, rfl⟩ : ∃ e, M = e + 2 := by
    refine ⟨M - 2, (Nat.sub_add_cancel ?_).symm⟩
    by_contra h
    interval_cases M <;> simp [groups] at hjM <;> omega
  unfold groupNeed
  rw [h2, show e + 2 - 1 = e + 1 by omega]
  generalize dyadicSlack (groups (e + 2)) j = d
  constructor
  · rw [Nat.sub_eq_zero_of_le ((Nat.le_add_right _ (ω * d * e)).trans_eq (by ring))]
    omega
  · rw [Nat.sub_eq_of_eq_add (show ω * d * (e + 2) = ω * d + ω * (e + 1) * d by ring)]
    omega

/-! ### The procedures of a group after its candidate entries -/

/-- **The procedure layout of a group** after its candidate entries: the procedures of the compiled
expressions, frames and loops that the default and the updated entry of a group run, the
primitives of their frames, and their scratch registers. All groups share it. -/
structure GroupProcs where
  /-- The candidate entry procedure. -/
  ce : ℕ
  /-- The nodes of the compiled entry size. -/
  esIx : List ℕ → ℕ
  /-- The leaves of the entry size: the candidate entry at the signals `0` and `1`. -/
  esLf : Fin 2 → ℕ
  /-- The primitives of the signals of those leaves. -/
  esK : Fin 2 → ℕ
  /-- The comparison of the rank over the entry sizes. -/
  cm : ℕ
  /-- The swap of the rank over the entry sizes. -/
  sw : ℕ
  /-- The position of the rank over the entry sizes. -/
  ps : ℕ
  /-- The comparison of the rank over the first coordinates. -/
  frCm : ℕ
  /-- The swap of the rank over the first coordinates. -/
  frSw : ℕ
  /-- The position of the rank over the first coordinates. -/
  frPs : ℕ
  /-- The leaves of the threshold inputs. -/
  cutLf : RetentionCutoffInput → ℕ
  /-- The call of the old default leaf at the previous group. -/
  pd : ℕ
  /-- The nodes of the compiled threshold. -/
  thIx : List ℕ → ℕ
  /-- The nodes of the compiled cutoff. -/
  cuIx : List ℕ → ℕ
  /-- The frame of the cutoff. -/
  cu : ℕ
  /-- The primitive of the floor place. -/
  kp : ℕ
  /-- The primitive of the capacity. -/
  kn : ℕ
  /-- The primitive of the number of candidates. -/
  kc : ℕ
  /-- The nodes of the compiled half entry size. -/
  hsIx : List ℕ → ℕ
  /-- The retention test. -/
  keep : ℕ
  /-- The comparison of the retention test. -/
  keepCm : ℕ
  /-- The representative test of the retention test. -/
  rt : ℕ
  /-- The primitive of the place of the retention test. -/
  keepK : ℕ
  /-- The leaves of the default: the old default, the threshold frame and the first rank. -/
  dfLf : DefaultDigitInput → ℕ
  /-- The nodes of the compiled default quarter. -/
  dfIx : List ℕ → ℕ
  /-- The default procedure. -/
  df : ℕ
  /-- The clip of the default. -/
  dfCl : ℕ
  /-- The primitive of the shift of the default. -/
  dfK : ℕ
  /-- The primitive of `concreteParams.K`. -/
  kK : ℕ
  /-- The zero test of the signal. -/
  zt : ℕ
  /-- The leaves of the entry update. -/
  euLf : EntryUpdateInput → ℕ
  /-- The nodes of the compiled entry update. -/
  euIx : List ℕ → ℕ
  /-- The entry update procedure. -/
  eu : ℕ
  /-- The clip of the entry update. -/
  euCl : ℕ
  /-- The primitive of the shift of the entry update. -/
  euK : ℕ
  /-- The updated entry procedure. -/
  ue : ℕ
  /-- The selection of the updated entry. -/
  se : ℕ
  /-- The scratch register of the floor place. -/
  pr : ℕ
  /-- The scratch register of the capacity or of `concreteParams.K`. -/
  rk : ℕ
  /-- The scratch register of the number of candidates. -/
  rn : ℕ
  /-- The scratch register of the shift of a clip. -/
  gv : ℕ
  /-- The scratch register of the second index of a rank. -/
  ib : ℕ

/-- **The bodies and primitives of a group layout** in the program `Q`, with the place register
`pl` and the argument registers `A` and `E`. -/
structure GroupProcs.Wired (X : GroupProcs) (Q : WithCalls) (pl : ℕ) (A : RowArgIdx)
    (E : GroupArgIdx) (p : EstimatorParams) (N ηBits c margin : ℕ) : Prop where
  es : Compiled Q pl X.esIx X.esLf [] entrySizeExpr
  esLf : ∀ ν, Q.body (X.esLf ν) = withPrimsBody [(E.signal, X.esK ν)] A.budget E.group X.ce
  esK : ∀ ν : Fin 2, PrimComputes Q (X.esK ν) fun _ _ => ν
  rank : Q.body (X.cutLf .rank) = rankBody pl E.index X.ib X.rk X.rn X.cm X.ps
  cm : Q.body X.cm = cmpBody pl (X.esIx []) X.sw
  sw : Q.body X.sw = swapBody E.index X.ib (X.esIx [])
  ps : Q.body X.ps = posBody pl (X.esIx [])
  oldDefault : Q.body (X.cutLf .oldDefault) = delayBody pl X.pd 1
  pd : Q.body X.pd = prevDefaultBody E.group X.df
  floor : Q.body (X.cutLf .floor) = unitVarBody pl X.rk X.pr
  th : Compiled Q pl X.thIx X.cutLf [] retentionThresholdExpr
  cu : Compiled Q pl X.cuIx X.cutLf [] retentionCutoffExpr
  thFrame : Q.body (X.dfLf .threshold) =
    withPrimsBody [(X.pr, X.kp), (X.rk, X.kn), (X.rn, X.kc)] A.budget E.group (X.thIx [])
  cuFrame : Q.body X.cu =
    withPrimsBody [(X.pr, X.kp), (X.rk, X.kn), (X.rn, X.kc)] A.budget E.group (X.cuIx [])
  kp : PrimComputes Q X.kp fun M j => ηBits + 10 * dyadicSlack (groups M) j +
    retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j)
  kn : PrimComputes Q X.kn fun M j => compatibleCapacity concreteParams.K (groups M) j
  kc : PrimComputes Q X.kc fun M j =>
    CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
      descCount concreteParams.m p.walk N (dyadicSlack (groups M) j)
  hs : Compiled Q pl X.hsIx (fun _ => X.esIx []) [] halfSizeExpr
  keep : Q.body X.keep = keepBody pl A.budget E.group X.keepK X.rt X.keepCm
  keepCm : Q.body X.keepCm = cmpBody pl (X.hsIx []) X.cu
  keepK : PrimComputes Q X.keepK fun M j =>
    retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j)
  dfOld : X.dfLf .oldDefault = X.cutLf .oldDefault
  firstRank : Q.body (X.dfLf .firstRank) = rankBody pl E.index X.ib X.rk X.rn X.frCm X.frPs
  frCm : Q.body X.frCm = cmpBody pl (X.esLf 0) X.frSw
  frSw : Q.body X.frSw = swapBody E.index X.ib (X.esLf 0)
  frPs : Q.body X.frPs = posBody pl (X.esLf 0)
  dq : Compiled Q pl X.dfIx X.dfLf [] defaultQuarterExpr
  df : Q.body X.df =
    withPrimsBody [(X.gv, X.dfK), (X.rk, X.kK), (X.rn, X.kc)] A.budget E.group X.dfCl
  dfCl : Q.body X.dfCl = clipVarBody pl (X.dfIx []) X.gv
  dfK : PrimComputes Q X.dfK fun M j => 3 * dyadicSlack (groups M) j + 3
  kK : PrimComputes Q X.kK fun _ _ => concreteParams.K
  euLf : X.euLf .halfSize = X.hsIx [] ∧ X.euLf .threshold = X.dfLf .threshold ∧
    X.euLf .coordinate = X.ce
  qd : Q.body (X.euLf .quarterDefault) = gateBody X.zt (X.dfIx [])
  zt : Q.body X.zt = zeroTestBody E.signal
  eu' : Compiled Q pl X.euIx X.euLf [] entryUpdateExpr
  eu : Q.body X.eu =
    withPrimsBody [(X.gv, X.euK), (X.rk, X.kK), (X.rn, X.kc)] A.budget E.group X.euCl
  euCl : Q.body X.euCl = clipVarBody pl (X.euIx []) X.gv
  euK : PrimComputes Q X.euK fun M j => 3 * dyadicSlack (groups M) j + 7
  ue : Q.body X.ue = withPrimsBody [(X.rn, X.kc)] A.budget E.group X.se
  se : Q.body X.se = selectBody E.index X.rn X.keep X.eu

/-- **The registers of a group layout** at the requests `Ok`, the budget `M` and the group `j`: the
distinct scratch, argument and place registers that the procedures of the group need apart, with
`pl < L`; the scratch registers and the index and group registers hold any value below `2 ^ s`;
the requests are at most `L` registers of `s` bits that reach the scratch registers and the
signal; and setting the signal keeps a request of the group. -/
structure GroupProcs.Regs (X : GroupProcs) (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx)
    (E : GroupArgIdx) (pl L s M j : ℕ) : Prop where
  prRk : X.pr ≠ X.rk
  prRn : X.pr ≠ X.rn
  rkRn : X.rk ≠ X.rn
  gvRk : X.gv ≠ X.rk
  gvRn : X.gv ≠ X.rn
  prGr : X.pr ≠ E.group
  rkGr : X.rk ≠ E.group
  rnGr : X.rn ≠ E.group
  gvGr : X.gv ≠ E.group
  ibGr : X.ib ≠ E.group
  ixGr : E.index ≠ E.group
  ixIb : E.index ≠ X.ib
  ixGv : E.index ≠ X.gv
  ixRk : E.index ≠ X.rk
  ixRn : E.index ≠ X.rn
  sgIx : E.signal ≠ E.index
  sgGv : E.signal ≠ X.gv
  sgRk : E.signal ≠ X.rk
  sgRn : E.signal ≠ X.rn
  prPl : X.pr ≠ pl
  rkPl : X.rk ≠ pl
  rnPl : X.rn ≠ pl
  gvPl : X.gv ≠ pl
  ibPl : X.ib ≠ pl
  ixPl : E.index ≠ pl
  sgPl : E.signal ≠ pl
  grPl : E.group ≠ pl
  buPl : A.budget ≠ pl
  pl : pl < L
  scratch : ∀ r ∈ [X.pr, X.rk, X.rn, X.gv, X.ib, E.index, E.group], ScratchReg Ok Y A s r
  small : ∀ g, Ok g → Small L s g
  len : ∀ g, E.At A Ok M j g → ∀ r ∈ [X.pr, X.rk, X.rn, X.gv, X.ib, E.index, E.signal],
    r < g.length
  sig : E.signal ∉ Y.cur :: A.regs Y
  sigWrite : ∀ g, E.At A Ok M j g → ∀ ν : Fin 2, E.At A Ok M j (write g E.signal ν)

/-- The need of the leaves of the threshold inputs of a group: the rank over the entry sizes of
candidate entries of need `b`, and the old default at the need `P` of the previous group. -/
@[expose] def cutoffLeafNeed (D s b P : ℕ) : ℕ :=
  max (b + 4 * (2 * s + 1) + 1 + exprCost D entrySizeExpr + 5 * D + 19 * (2 * s + 1) + 49)
    (P + 7 * (2 * s + 1) + 3)

/-- The need of the threshold of a group. -/
@[expose] def thresholdNeed (D s b P : ℕ) : ℕ :=
  cutoffLeafNeed D s b P + exprCost D retentionThresholdExpr + 6 * (2 * s + 1) + 1

/-- The need of the default of a group with the slack `d`. -/
@[expose] def defaultNeed (D s b P d : ℕ) : ℕ :=
  thresholdNeed D s b P + exprCost D defaultQuarterExpr + (3 * d + 3 + 5) * D + 127 +
    6 * (2 * s + 1) + 1

/-- The need of the half entry size of a group. -/
@[expose] def halfSizeNeed (D s b : ℕ) : ℕ :=
  b + 4 * (2 * s + 1) + 1 + exprCost D entrySizeExpr + exprCost D halfSizeExpr

/-- The need of the retention test of a group, with the representative test of need `nr` and the
cutoff asked through the place `Jc`. -/
@[expose] def keepNeed (D s b P nr Jc : ℕ) : ℕ :=
  max (nr + 1) (5 * (2 * s + 1) + 1 + (D * Jc + (max (halfSizeNeed D s b)
    (cutoffLeafNeed D s b P + exprCost D retentionCutoffExpr + 6 * (2 * s + 1) + 1) + D + 24)))

/-- The need of the entry update of a group with the slack `d`. -/
@[expose] def entryUpdateNeed (D s b P d : ℕ) : ℕ :=
  max (halfSizeNeed D s b) (thresholdNeed D s b P + exprCost D defaultQuarterExpr + 4) +
    exprCost D entryUpdateExpr + (3 * d + 7 + 5) * D + 127 + 6 * (2 * s + 1) + 1

/-- The need of the updated entry of a group. -/
@[expose] def updatedNeed (D s b P nr Jc d : ℕ) : ℕ :=
  max (keepNeed D s b P nr Jc) (entryUpdateNeed D s b P d) + 16 * (2 * s + 1) + 2

/-- A need written with the constants `0` and `0` is its third constant. -/
private theorem groupNeed_zero_zero (c₀ M j : ℕ) : groupNeed 0 0 c₀ M j = c₀ := by
  simp [groupNeed]

section Specs

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin M : ℕ} {Q : WithCalls} {w : List Bool} {W G pl : ℕ}
  {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {E : GroupArgIdx} {J D α β c₀ : ℕ}

/-- **The candidate entries of a group from the previous group.** The compiled input expression
(`candEntry_candEntryAt`) over the old entry procedure `lf false` (`oldEntryBody_oldEntryAt`) and
the delayed increment procedure `inc` (`IncrAt`, of need `nI`) meets `CandEntryAt` at the group
`j`, with the updated entry procedure `ue` and the default procedure `df` of the previous group
at the need constants `α β c₀`. The old entry procedure, with need constants of its own at the
fixed budget and group (`groupNeed_shift`), costs the need of the previous group plus `ω * d`,
where `ω` covers its frame and the representative test (`hω`). The candidate entries cost the
larger of that and the cost of the increment, plus the cost of the expression. Whether this fits
the budget of the group `j` is left to the assembly of the group step. -/
theorem candEntryAt_of_prev {a : DescentIdx} {S : Spec} {ix : List ℕ → ℕ} {lf : Bool → ℕ}
    {cap rp ue df reach same nR nS sh inc nI ω J' B L s j : ℕ}
    (hp : Q.body (lf false) = oldEntryBody E.index E.group A.budget E.signal cap rp ue df)
    (hcap : PrimComputes Q cap fun M j =>
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j)
    (hrp : Q.body rp = isRepBody a reach same) (hpair : PrimComputes Q a.pair Nat.pair)
    (hR : RepCallsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J S reach same nR nS j)
    (hue : 0 < j →
      UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl ue Ok Y A E J D α β c₀ (j - 1))
    (hdf : 0 < j →
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl df Ok Y A E J D α β c₀ (j - 1))
    (hOk : ∀ g, E.At A Ok M j g → 0 < j → Ok (write g E.group (j - 1)))
    (hcall : ∀ g v, A.call concreteParams.m Y (write g E.group v) = A.call concreteParams.m Y g)
    (hcur : Y.cur ≠ E.group) (hidx : E.index ≠ E.group) (hsig : E.signal ≠ E.group)
    (hg : ∀ g, E.At A Ok M j g → Small L s g ∧
      ∀ i ≤ g.getD E.index 0, Nat.pair
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i)
        (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i) <
          2 ^ s)
    (hN : CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j < 2 ^ s)
    (hc : Compiled Q pl ix lf [] retentionInputExpr)
    (hdl : Q.body (lf true) = delayVarBody pl inc sh A.budget E.group)
    (hsh : (Q.prim sh).f ([M, j], w) = 3 * dyadicSlack (groups M) j)
    (hI : IncrAt P read p N ζBits ηBits c margin M Q w W G pl inc Ok Y A E J D 0 0 nI j)
    (hii : E.index ≠ pl) (hig : E.group ≠ pl) (hib : A.budget ≠ pl) (his : E.signal ≠ pl)
    (hpl : pl < L) (hk : 3 * dyadicSlack (groups M) j < 2 ^ s)
    (hJ : J < 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 2 ≤ D) (hWB : 12 * (2 * B + 1) ≤ W) (hB : J' + 10 + 1024 ≤ 2 ^ B) (hJ' : J' + 10 ≤ J)
    (hω : 7 * (2 * s + 1) + 1 + (16 * (2 * s + 1) + 1 + max nR nS) ≤ ω) :
    CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl (ix []) Ok Y A E J' D 0 0
      (max ((if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) + ω * dyadicSlack (groups M) j)
        (nI + 3 * (2 * s + 1) + 1) + exprCost D retentionInputExpr) j := by
  have hd := dyadicSlack_pos (groups M) j
  have hs : 16 ≤ 2 ^ s := by
    rcases Nat.lt_or_ge s 4 with h | h
    · interval_cases s <;> simp at hJ <;> omega
    · exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
  have hωd : ω ≤ ω * dyadicSlack (groups M) j := Nat.le_mul_of_pos_right _ hd
  have hO : OldEntryAt P read p N ζBits ηBits c margin M Q w W G pl (lf false) Ok Y A E J D 0 0
      ((if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) + ω * dyadicSlack (groups M) j) j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine DigitProc.mono (oldEntryBody_oldEntryAt (α := 0) (β := 0)
        (c₀ := ω * dyadicSlack (groups M) 0) hp hcap hrp hpair hR (fun h => absurd h (by omega))
        (fun h => absurd h (by omega)) hOk hcall hcur hidx hsig hg hN hii hig hib his hpl hJ hs hW
        hG (by simp only [groupNeed]; omega) (fun h => absurd h (by omega))) (by simp [groupNeed])
    by_cases hjM : j < groups M
    · obtain ⟨h1, h3⟩ := groupNeed_shift (ω := ω) (groupNeed α β c₀ M (j - 1)) hj hjM
      refine DigitProc.mono (oldEntryBody_oldEntryAt hp hcap hrp hpair hR
        (fun h => DigitProc.mono (hue h) h1.ge) (fun h => DigitProc.mono (hdf h) h1.ge) hOk hcall
        hcur hidx hsig hg hN hii hig hib his hpl hJ hs hW hG (by omega) (fun _ => by omega)) ?_
      exact h3.le.trans (by simp [groupNeed, show j ≠ 0 by omega])
    · exact fun g hg => absurd hg.2.2.2 hjM
  intro g hA
  have hMs : M < 2 ^ s := hA.2.1 ▸ (hg g hA).1.getD_lt A.budget
  exact candEntry_candEntryAt hc hdl hsh hO hI hMs hk hib hig (by omega) (by omega) hD hWB hB hJ'
    (by simp only [groupNeed, Nat.zero_mul, Nat.zero_sub, Nat.zero_add]; omega) g hA


/-- The entry sizes of the candidate entries of need `b` answered through the place `J₁`. -/
private theorem GroupProcs.entrySizeAt {X : GroupProcs} {b J₁ B L s j : ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hR : X.Regs Ok Y A E pl L s M j)
    (hce : CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ce Ok Y A E J₁ D 0 0 b j)
    (h10 : 10 ≤ J₁) (hs : J₁ + 1024 ≤ 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J₁ / 4 + 24 ≤ B) :
    DigitProc Q w W G pl (X.esIx []) (E.At A Ok M j) (fun g t => (entrySizeExpr.digits
      (candEntryRead P read p N ζBits ηBits c margin Y A j g (g.getD E.index 0)) t).val)
      (J₁ - 10) D (b + 4 * (2 * s + 1) + 1 + exprCost D entrySizeExpr) := by
  refine (entrySize_digitProc hX.es hX.esLf (fun ν => hX.esK ν ([M, j], w)) hce hR.sig
    hR.sigWrite hR.sgIx (fun g h => hR.small g h.1) (fun g h => hR.len g h _ (by simp)) hR.sgPl
    hR.buPl hR.grPl hR.pl (by omega) (by omega) (by omega) hG hD hWB hB (by omega)).mono ?_
  rw [groupNeed_zero_zero]

/-- **A threshold expression of a group** over the leaves of the layout: the rank over the entry
sizes of the candidate entries of need `b`, the old default of the previous group, and the floor,
all answered through the place `J₁ - 15`. -/
private theorem GroupProcs.cutoffAt {X : GroupProcs} {e : NumExpr RetentionCutoffInput}
    {ix : List ℕ → ℕ} {fr b J₁ J' B L s j : ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hR : X.Regs Ok Y A E pl L s M j)
    (hce : CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ce Ok Y A E J₁ D 0 0 b j)
    (hdf : 0 < j →
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E J₁ D α β c₀ (j - 1))
    (hfr : Q.body fr =
      withPrimsBody [(X.pr, X.kp), (X.rk, X.kn), (X.rn, X.kc)] A.budget E.group (ix []))
    (hc : Compiled Q pl ix X.cutLf [] e) (he : e.Plain fun _ => True)
    (hev : ∀ a : RetentionCutoffInput → ℝ, (∀ i, |a i| ≤ 1) → e.Valid a)
    (hv : ηBits + 10 * dyadicSlack (groups M) j +
        retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j) < 2 ^ s ∧
      compatibleCapacity concreteParams.K (groups M) j < 2 ^ s ∧
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) < 2 ^ s)
    (hs : J₁ + 1024 ≤ 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J₁ / 4 + 24 ≤ B)
    (hJ' : J' + exprNeed e + 15 ≤ J₁) :
    CutoffExprAt P read p N ζBits ηBits c margin M Q w W G pl fr Ok Y A E J' D 0 0
      (cutoffLeafNeed D s b (if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) + exprCost D e +
        6 * (2 * s + 1) + 1) e j := by
  have hrk := cutoffRank_digitProc (J' := J₁ - 15) hX.rank hX.cm hX.sw hX.ps
    (GroupProcs.entrySizeAt hX hR hce (by omega) hs hW hG hD hWB hB) (hR.scratch _ (by simp))
    (hR.scratch _ (by simp)) hR.ixGr hR.ibGr hR.ixIb hR.small
    (fun g h => ⟨hR.len g h _ (by simp), hR.len g h _ (by simp)⟩) hR.ixPl hR.ibPl hR.rkPl
    hR.rnPl hR.pl (by omega) (by omega) (by omega) hG (by omega)
  have hod := cutoffOldDefault_digitProc (J := J₁ - 15) hX.oldDefault hX.pd
    (fun h => DigitProc.le (hdf h) (by omega)) (hR.scratch _ (by simp)) hR.small hR.grPl hR.pl
    (by omega) (by omega) hG
  refine cutoffExpr_cutoffExprAt (J := J₁ - 15)
    (b := cutoffLeafNeed D s b (if j = 0 then 0 else groupNeed α β c₀ M (j - 1))) hfr (hX.kp _)
    (hX.kn _) (hX.kc _) hc he hev (hod.mono (le_max_right _ _))
    (cutoffFloor_digitProc hX.floor hR.small hR.prPl hR.rkPl hR.pl (by omega) (by omega)
      (by omega) hG) (hrk.mono (le_max_left _ _)) (hR.scratch _ (by simp))
    (hR.scratch _ (by simp)) (hR.scratch _ (by simp)) ⟨hR.prRk, hR.prRn, hR.rkRn⟩
    ⟨hR.prGr, hR.rkGr, hR.rnGr⟩ ⟨hR.prPl, hR.rkPl, hR.rnPl, hR.buPl, hR.grPl, hR.pl⟩ hR.small
    (fun g h => ⟨hR.len g h _ (by simp), hR.len g h _ (by simp), hR.len g h _ (by simp)⟩) hv
    (by omega) (by omega) (by omega) hG hD hWB (by omega) (by omega) ?_
  rw [groupNeed_zero_zero]

/-- **The leaves of the default** of a group through the place `J₁ - 15 - exprNeed
retentionThresholdExpr`, at the need of the threshold: the old default of the previous group, the
threshold, and the rank of the first coordinates of the candidate entries of need `b`. -/
private theorem GroupProcs.defaultLeaves {X : GroupProcs} {b J₁ B L s j : ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hR : X.Regs Ok Y A E pl L s M j)
    (hce : CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ce Ok Y A E J₁ D 0 0 b j)
    (hdf : 0 < j →
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E J₁ D α β c₀ (j - 1))
    (hv : ηBits + 10 * dyadicSlack (groups M) j +
        retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j) < 2 ^ s ∧
      compatibleCapacity concreteParams.K (groups M) j < 2 ^ s ∧
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) < 2 ^ s)
    (hs : J₁ + 1024 ≤ 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J₁ / 4 + 24 ≤ B)
    (hJ : exprNeed retentionThresholdExpr + 15 ≤ J₁) :
    DigitProc Q w W G pl (X.dfLf .oldDefault) (E.At A Ok M j) (fun g t =>
        (cutoffInputRead P read p N ζBits ηBits c margin M Y A j g .oldDefault t).val)
      (J₁ - 15 - exprNeed retentionThresholdExpr) D
      (thresholdNeed D s b (if j = 0 then 0 else groupNeed α β c₀ M (j - 1))) ∧
    CutoffExprAt P read p N ζBits ηBits c margin M Q w W G pl (X.dfLf .threshold) Ok Y A E
      (J₁ - 15 - exprNeed retentionThresholdExpr) D 0 0
      (thresholdNeed D s b (if j = 0 then 0 else groupNeed α β c₀ M (j - 1)))
      retentionThresholdExpr j ∧
    DigitProc Q w W G pl (X.dfLf .firstRank) (fun g => E.At A Ok M j g ∧
        g.getD X.rk 0 = concreteParams.K ∧
        g.getD X.rn 0 = CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
      (fun g t => (rankDigits concreteParams.K
        (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
        (fun i => candEntryRead P read p N ζBits ηBits c margin Y A j g i 0) t).val)
      (J₁ - 15 - exprNeed retentionThresholdExpr) D
      (thresholdNeed D s b (if j = 0 then 0 else groupNeed α β c₀ M (j - 1))) := by
  have hod := cutoffOldDefault_digitProc (J := J₁ - 15 - exprNeed retentionThresholdExpr)
    hX.oldDefault hX.pd (fun h => DigitProc.le (hdf h) (by omega)) (hR.scratch _ (by simp))
    hR.small hR.grPl hR.pl (by omega) (by omega) hG
  have hfr := firstRank_digitProc (J := J₁) (J' := J₁ - 15 - exprNeed retentionThresholdExpr)
    (hX.esLf 0) (hX.esK 0 _) hce hX.firstRank hX.frCm hX.frSw hX.frPs hR.sig
    (fun g h => hR.sigWrite g h 0)
    hR.sgIx (fun g h => hR.len g h _ (by simp)) (hR.scratch _ (by simp))
    (hR.scratch _ (by simp)) hR.ixGr hR.ibGr hR.ixIb hR.small
    (fun g h => ⟨hR.len g h _ (by simp), hR.len g h _ (by simp)⟩)
    ⟨hR.sgPl, hR.buPl, hR.grPl, hR.ixPl, hR.ibPl, hR.rkPl, hR.rnPl, hR.pl⟩ (by omega)
    (by omega) (by omega) hG (by omega)
  refine ⟨?_, GroupProcs.cutoffAt hX hR hce hdf hX.thFrame hX.th ⟨trivial, trivial, trivial⟩
    (fun a ha => ⟨ha _, ha _, ha _⟩) hv hs hW hG hD hWB hB (by omega), hfr.mono ?_⟩
  · rw [hX.dfOld]
    exact hod.mono (by unfold thresholdNeed cutoffLeafNeed; omega)
  · simp only [groupNeed_zero_zero, thresholdNeed, cutoffLeafNeed]
    omega

/-- **The default of a group from its candidate entries.** The layout `X` runs the default
(`default_defaultAt_of_valid`) over the old default of the previous group, the threshold of the
group, and the rank of the first coordinates of the candidate entries `ce` of need `b`
(`CandEntryAt`), all asked through the place `J₁`. The default procedure `df` of the previous group
has the need constants `α β c₀`; the default of the group gets them too, if they cover
`defaultNeed` (`hneed`). Every call of the group stores a valid frame (`hvalid`). -/
theorem GroupProcs.defaultAt_of_candEntry {X : GroupProcs} {b J₁ B L s j : ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hR : X.Regs Ok Y A E pl L s M j)
    (hce : CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ce Ok Y A E J₁ D 0 0 b j)
    (hdf : 0 < j →
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E J₁ D α β c₀ (j - 1))
    (hvalid : ∀ g, E.At A Ok M j g → (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t)
    (hv : ηBits + 10 * dyadicSlack (groups M) j +
        retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j) < 2 ^ s ∧
      compatibleCapacity concreteParams.K (groups M) j < 2 ^ s ∧
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) < 2 ^ s)
    (hs : J₁ + 1024 ≤ 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J₁ / 4 + 24 ≤ B)
    (hJ : J + (3 * dyadicSlack (groups M) j + 3) + 5 + exprNeed defaultQuarterExpr +
      exprNeed retentionThresholdExpr + 15 ≤ J₁)
    (hneed : defaultNeed D s b (if j = 0 then 0 else groupNeed α β c₀ M (j - 1))
      (dyadicSlack (groups M) j) ≤ groupNeed α β c₀ M j) :
    DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E J D α β c₀ j := by
  have hK : concreteParams.K < 2 ^ s :=
    (compatibleCapacity_bounds _ (groups M) j).1.trans_lt hv.2.1
  obtain ⟨hod, hth, hfr⟩ := GroupProcs.defaultLeaves hX hR hce hdf hv hs hW
    hG hD hWB hB (by omega)
  refine DigitProc.mono (default_defaultAt_of_valid
    (J' := J₁ - 15 - exprNeed retentionThresholdExpr)
    (c₀ := defaultNeed D s b (if j = 0 then 0 else groupNeed α β c₀ M (j - 1))
      (dyadicSlack (groups M) j)) hX.df hX.dfCl (hX.dfK _) (hX.kK _) (hX.kc _) hX.dq hod hth hfr
    hvalid (hR.scratch _ (by simp)) (hR.scratch _ (by simp)) (hR.scratch _ (by simp))
    ⟨hR.gvRk, hR.gvRn, hR.rkRn⟩ ⟨hR.gvGr, hR.rkGr, hR.rnGr⟩
    ⟨hR.gvPl, hR.rkPl, hR.rnPl, hR.buPl, hR.grPl, hR.pl⟩ hR.small
    (fun g h => ⟨hR.len g h _ (by simp), hR.len g h _ (by simp), hR.len g h _ (by simp)⟩)
    ⟨hK, hv.2.2⟩ (by omega) (by omega) hG hD hWB (by omega) (by omega)
    (by rw [groupNeed_zero_zero]) (by rw [groupNeed_zero_zero]; unfold defaultNeed; omega)) ?_
  rw [groupNeed_zero_zero]
  exact hneed

/-- A scratch register stays one for the registers of `Ok` whose call has the property `V`. -/
private theorem ScratchReg.and_call {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx}
    {s r : ℕ} (V : RowCallData concreteParams.m → Prop) (hr : ScratchReg Ok Y A s r) :
    ScratchReg (fun g => Ok g ∧ V (A.call concreteParams.m Y g)) Y A s r :=
  ⟨hr.1, fun g h v hv => ⟨hr.2 g h.1 v hv, by rw [(call_write hr.1).1]; exact h.2⟩⟩

/-- The input exponent of the retention test is below `2 ^ s` once the place of the cutoff is. -/
private theorem retentionInputExp_lt {b ηBits d J₁ s : ℕ}
    (hJc : retentionPlace (b + 2) 6 ηBits d + 1 + exprNeed retentionCutoffExpr + 15 ≤ J₁)
    (hs : J₁ + 1024 ≤ 2 ^ s) : ηBits + 10 * d + retentionInputExp b d < 2 ^ s := by
  simp only [retentionInputExp, retentionPlace] at hJc ⊢
  omega

open Classical in
/-- **The updated entry of a group from its candidate entries.** The layout `X` runs the updated
entry (`updatedEntry_updatedEntryAt`) over the retention test (`keep_keepAt`, with the
representative test `rt` of need `nr` and the cutoff asked through the place
`Jc = retentionPlace … + 1`) and the entry update (`entryUpdate_entryUpdateAt`, with its half
entry size, threshold, coordinate and gated quarter default). All leaves read the candidate entries
`ce` of need `b` and the default `df` of the previous group through the place `J₁`. The updated
entry of the group gets the need constants `α β c₀`, if they cover `updatedNeed` (`hneed`). -/
theorem GroupProcs.updatedEntryAt_of_candEntry {X : GroupProcs} {b nr J₁ B L s j : ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hR : X.Regs Ok Y A E pl L s M j)
    (hce : CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ce Ok Y A E J₁ D 0 0 b j)
    (hdf : 0 < j →
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E J₁ D α β c₀ (j - 1))
    (hrt : TestProc Q w W G pl X.rt (E.At A Ok M j) (fun g =>
      decide (IsRep (candRead P read p N ζBits ηBits c margin Y A j g) (g.getD E.index 0))) J nr)
    (hv : compatibleCapacity concreteParams.K (groups M) j < 2 ^ s ∧
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) < 2 ^ s)
    (hs : J₁ + 1024 ≤ 2 ^ s) (hW : 16 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W) (hB : J₁ / 4 + 24 ≤ B)
    (hJ : J + (3 * dyadicSlack (groups M) j + 7) + 5 + exprNeed entryUpdateExpr +
      exprNeed defaultQuarterExpr + exprNeed retentionThresholdExpr + 15 ≤ J₁)
    (hJc : retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j) + 1 +
      exprNeed retentionCutoffExpr + 15 ≤ J₁)
    (hneed : updatedNeed D s b (if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) nr
      (retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j) + 1)
      (dyadicSlack (groups M) j) ≤ groupNeed α β c₀ M j) :
    UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ue Ok Y A E J D α β c₀ j := by
  have hJ₀ : J < 2 ^ s := by omega
  have hth₅ : 5 ≤ exprNeed retentionThresholdExpr := by decide
  have hcu₅ : 5 ≤ exprNeed retentionCutoffExpr := by decide
  have hK : concreteParams.K < 2 ^ s :=
    (compatibleCapacity_bounds _ (groups M) j).1.trans_lt hv.1
  replace hv := And.intro (retentionInputExp_lt hJc hs) hv
  obtain ⟨hod, hth, hfr⟩ := GroupProcs.defaultLeaves hX hR hce hdf hv hs hW
    hG hD hWB hB (by omega)
  have hes := GroupProcs.entrySizeAt hX hR hce (by omega) hs hW hG hD hWB hB
  have hcu := GroupProcs.cutoffAt
    (J' := retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j) + 1) hX hR hce
    hdf hX.cuFrame hX.cu ⟨le_rfl, ⟨trivial, trivial, trivial⟩, le_rfl, trivial, trivial⟩
    (fun a ha => NumExpr.valid_halfAdd ⟨ha _, ha _, ha _⟩
      (NumExpr.valid_halfAdd (ha _) (by simp [NumExpr.Valid]))) hv hs hW
    hG hD hWB hB (by omega)
  have hqd := quarterDefault_digitProc
    (J := J + (3 * dyadicSlack (groups M) j + 7) + 5 + exprNeed entryUpdateExpr) hX.qd hX.zt hX.dq
    hod hth hfr (by rw [groupNeed_zero_zero]) (fun g h => (hR.small g h.1).getD_lt _) hR.sgPl
    (by omega) hD hWB (by omega) (by omega)
  have hkp := keep_keepAt (J'' := J₁ - 10) (c₀ := keepNeed D s b
    (if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) nr
    (retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j) + 1)) hX.keep hrt
    hX.keepCm hX.hs hes hcu (hX.keepK _) le_rfl (fun g h => hR.small g h.1) hR.buPl hR.grPl
    hR.pl hJ₀ (by omega) (by omega) (by omega) hG (by omega)
    (by simp only [groupNeed_zero_zero, keepNeed]; omega)
    (by simp only [groupNeed_zero_zero, keepNeed, halfSizeNeed]; omega)
  have hsc := fun r hr => (hR.scratch r hr).and_call
    fun τ => τ.task.frame.source ≠ τ.task.frame.terminal ∧ τ.task.frame.a ≤ τ.task.frame.t
  have heu := entryUpdate_entryUpdateAt
    (J' := J + (3 * dyadicSlack (groups M) j + 7) + 5 + exprNeed entryUpdateExpr)
    (b := max (halfSizeNeed D s b) (thresholdNeed D s b
      (if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) + exprCost D defaultQuarterExpr + 4))
    (c₀ := entryUpdateNeed D s b (if j = 0 then 0 else groupNeed α β c₀ M (j - 1))
      (dyadicSlack (groups M) j)) hX.eu hX.euCl (hX.euK _) (hX.kK _) (hX.kc _) hX.eu'
    ((hX.euLf.1 ▸ (halfSize_digitProc (s := s) hX.hs hes (by omega) (by omega)
      (by omega) (by omega)).mono (le_max_left _ _)).of_imp fun _ h => ⟨h.1.1, h.2⟩)
    ((hX.euLf.2.1 ▸ DigitProc.le hth (by omega)).of_imp fun _ h => ⟨h.1.1, h.2⟩)
    ((hX.euLf.2.2 ▸ DigitProc.le hce (by omega)).of_imp fun _ h => ⟨h.1.1, h.2⟩)
    ((hqd.mono (le_max_right _ _)).of_imp fun _ h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩)
    (fun _ h => h.1.2)
    (hsc _ (by simp)) (hsc _ (by simp)) (hsc _ (by simp))
    ⟨hR.gvRk, hR.gvRn, hR.rkRn⟩ ⟨hR.gvGr, hR.rkGr, hR.rnGr⟩
    ⟨hR.ixGv, hR.ixRk, hR.ixRn⟩ ⟨hR.sgGv, hR.sgRk, hR.sgRn⟩
    ⟨hR.gvPl, hR.rkPl, hR.rnPl, hR.buPl, hR.grPl, hR.pl⟩ (fun g h => hR.small g h.1)
    (fun g h => ⟨hR.len g ⟨h.1.1, h.2⟩ _ (by simp), hR.len g ⟨h.1.1, h.2⟩ _ (by simp),
      hR.len g ⟨h.1.1, h.2⟩ _ (by simp)⟩)
    ⟨hK, hv.2.2⟩ (by omega) (by omega) hG hD hWB (by omega) le_rfl
    ⟨by simp only [groupNeed_zero_zero]; omega,
      by simp only [groupNeed_zero_zero, halfSizeNeed]; omega⟩
    (by simp only [groupNeed_zero_zero, entryUpdateNeed]; omega)
  refine DigitProc.mono (updatedEntry_updatedEntryAt (c₀ := updatedNeed D s b
    (if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) nr
    (retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j) + 1)
    (dyadicSlack (groups M) j)) hX.ue hX.se (hX.kc _) hkp heu
    (hR.scratch _ (by simp)) (hR.scratch _ (by simp)) hR.ixRn ⟨hR.ixGr, hR.rnGr⟩ ⟨hR.sgIx, hR.sgRn⟩
    ⟨hR.ixPl, hR.rnPl, hR.buPl, hR.grPl, hR.pl⟩ hR.small
    (fun g h => ⟨hR.len g h _ (by simp), hR.len g h _ (by simp)⟩) hv.2.2 hJ₀ (by omega)
    (by omega) hG (by simp only [groupNeed_zero_zero, updatedNeed]; omega)) ?_
  rw [groupNeed_zero_zero]
  exact hneed

end Specs

/-- **The register contract admits a request.** Over `25` registers of `8` bits, with the row call
in `0`–`15`, the group arguments in `16`–`18`, the scratch registers of the layout in `19`–`23`
and the place in `24`, every layout satisfies `GroupProcs.Regs` and the group `0` at the budget
`5` has a request. -/
private example (X : GroupProcs) :
    let Ok := fun g : List ℕ => Small 25 8 g ∧ 24 < g.length
    let Y : RowCallIdx := ⟨![0, 1, 2], 3, 4, 5⟩
    let A : RowArgIdx := ⟨⟨6, 7, 8, 9, 10, 11, 12, 13⟩, 14, 15⟩
    let E : GroupArgIdx := ⟨16, 17, 18⟩
    ({ X with pr := 19, rk := 20, rn := 21, gv := 22, ib := 23 } : GroupProcs).Regs Ok Y A E
      24 25 8 5 0 ∧ ∃ g, E.At A Ok 5 0 g := by
  intro Ok Y A E
  have hOk : ∀ r < 25, ∀ g, Ok g → ∀ v < 2 ^ 8, Ok (write g r v) := fun r hr g h v hv =>
    ⟨h.1.write hr hv, by rw [length_write]; omega⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ⟨?_, hOk r ?_⟩, fun g h => h.1,
    fun g h r hr => ?_, ?_, fun g h ν => ?_⟩, ?_⟩
  all_goals try (simp +zetaDelta [RowArgIdx.regs, RowTaskArgs.toList]; done)
  · simp +zetaDelta only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +zetaDelta [RowArgIdx.regs, RowTaskArgs.toList]
  · simp +zetaDelta only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · simp +zetaDelta only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have := h.1.2
    omega
  · exact ⟨hOk 18 (by decide) g h.1 ν (by omega), by rw [getD_write_ne (by decide)]; exact h.2.1,
      by rw [getD_write_ne (by decide)]; exact h.2.2.1, h.2.2.2⟩
  · refine ⟨(List.replicate 25 0).set 14 5, ⟨⟨by simp, fun v hv => ?_⟩, by simp⟩,
      by simp +zetaDelta, by simp +zetaDelta, by simp [groups]⟩
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · rw [(List.mem_replicate.1 hv).2]
      omega
    · omega

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
