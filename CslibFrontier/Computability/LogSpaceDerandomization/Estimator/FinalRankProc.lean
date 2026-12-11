/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CandidateScan
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Procedures for the final padded row rank

The retained slots supply a zero-padded order statistic. A maximum with the final
default accounts for positions omitted by compression. Both procedures send relative
digit requests, so their saved frames can use the place released at each call.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open NormalizedMoments

noncomputable section

private def operandIndex (r : Option (Bool × ℕ)) : Option (ℕ × ℕ) :=
  r.map fun (rank, j) => (if rank then 1 else 0, j)

private theorem operandIndex_space :
    ComputableInSpace operandIndex encNumReq encIndexedDigitRequest fun r => (encNumReq r).length :=
  let enc := encPair encBool encNat
  let someIndex := budget_optionSome
    (budget_prod (budget_ite (fst encBool encNat) (budget_const 1) (budget_const 0))
      (snd encBool encNat))
  (optionElim (encA := enc) (encE := encIndexedDigitRequest) none someIndex).of_enc_eq
    fun r => by cases r <;> rfl

private def maximum : Proc encUnary encIndexedDigitRequest encDig encDig :=
  let node := (NumNode.main finalRankExpr).proc.comap (encP' := encUnary) (fun t => (t, 0))
    (budget_prod (budget_id (.refl _)) (budget_const 0))
  node.mapAsk (fun q => operandIndex q.2)
    (budget_comp_linear operandIndex_space (snd encUnary encNumReq))

/-- The maximum reads the default at operand zero and the order statistic at operand one. -/
def finalRankMaximumProc : Proc encUnary (encOption encIndexedDigitOffset) encDig encDig :=
  relativeDigitRequests maximum (budget_unaryToNat (budget_id (.refl _)))

/-- Rank the final retained slots at the hierarchy's rank, padding holes with zero. -/
def finalRankStatisticProc (capacity : ℕ) :
    Proc encNat (encOption encIndexedDigitOffset) encDig encDig :=
  relativeRankProc.comap (fun place => ⟨place, compatibleCapacity capacity 1 0, capacity⟩)
    (encRankPar_mk_budget (budget_id (.refl _)) (budget_const _) (budget_const _))

/-- The order statistic reads the supplied signed streams and restores the shared state. -/
theorem run_finalRankStatisticProc {S : Type} (capacity t : ℕ) (s : S)
    (digits : ℕ → ℕ → Dig) (read : Option IndexedDigitOffset → S → Dig × S)
    (hread : ∀ i j, read (IndexedDigitOffset.ofRequest t (some (i, j))) s = (digits i j, s))
    (hidle : (read none s).2 = s)
    (hval : |Finset.kthLargest capacity (Finset.range (compatibleCapacity capacity 1 0))
      (fun i => streamVal fun j => (digits i j).val)| ≤ 1) :
    ((finalRankStatisticProc capacity).script t).run read s =
      (rankDigits capacity (compatibleCapacity capacity 1 0) digits t, s) := by
  rw [finalRankStatisticProc, Proc.script_comap]
  exact run_relativeRankProc _ s digits read hread hidle hval

/-- The maximum uses the same finite digit choices as the expression evaluator. -/
theorem run_finalRankMaximumProc_ofOperands {S : Type} (t : ℕ) (s : S)
    (digit : Bool → ℕ → Dig) (read : Option IndexedDigitOffset → S → Dig × S)
    (hread : ∀ k j, read (IndexedDigitOffset.ofRequest t (some (k.toNat, j))) s = (digit k j, s))
    (hidle : read none s = (zeroDig, s)) :
    (finalRankMaximumProc.script t).run read s =
      (NumCtx.dig digit ⟨.main finalRankExpr, t, 0⟩, s) := by
  let oracle (q : Option (ℕ × ℕ)) := read (IndexedDigitOffset.ofRequest t q)
  rw [finalRankMaximumProc, run_relativeDigitRequests_encoded, maximum]
  change (((NumNode.main finalRankExpr).proc.script (t, 0)).mapAsk operandIndex).run oracle s = _
  rw [Proc.run_mapAsk operandIndex _ (fun _ _ => rfl)]
  apply NumCtx.run_proc _ (c := (⟨.main finalRankExpr, t, 0⟩ : NumCtx Bool)) rfl
  rintro (_ | ⟨rank, j⟩)
  · rw [NumCtx.answer_none]
    exact hidle
  · have hstep : (⟨.main finalRankExpr, t, 0⟩ : NumCtx Bool).step (rank, j) =
        some ⟨.main (.leaf rank), j, 0⟩ := by cases rank <;> rfl
    rw [NumCtx.answer_some _ _ hstep, NumCtx.dig_leaf]
    cases rank
    · exact hread false j
    · exact hread true j

/-- Interpret the maximum's requests through the final default and the retained rank.
Each order-statistic call reads clamped entries at the reconstructed ordinal and place.
An absent request preserves the live cursor. -/
def finalRankOracle {S : Type} (capacity place : ℕ)
    (read : Option ℕ → ℕ → S → Dig × S) (r : Option IndexedDigitOffset) (s : S) :
    Dig × S :=
  match IndexedDigitOffset.decodeRequest place r with
  | none => (zeroDig, s)
  | some (i, j) =>
    if i = 0 then read none j s
    else ((finalRankStatisticProc capacity).script j).run (fun q live =>
      (IndexedDigitOffset.decodeRequest j q).elim (zeroDig, live)
        (fun (ordinal, place) => read (some ordinal) place live)) s

/-- The two procedures compute exactly the prescribed final-rank digits. The slot reader
returns zero for holes while the default is read separately, even at rank zero. -/
theorem run_finalRankMaximumProc {ι S : Type} (x : RetentionInputDigits ι)
    (pos : ℕ → Option ι) (capacity t : ℕ) (s : S)
    (clamped : Option ℕ → ℕ → S → Dig × S)
    (hdefault : ∀ j, clamped none j s = (x.oldDefault j, s))
    (hentry : ∀ i j, clamped (some i) j s = (x.firstRankOperand pos i j, s))
    (hval : |Finset.kthLargest capacity (Finset.range (compatibleCapacity capacity 1 0))
      (fun i => streamVal fun j => (x.firstRankOperand pos i j).val)| ≤ 1) :
    (finalRankMaximumProc.script t).run (finalRankOracle capacity t clamped) s =
      (x.finalRankDigits pos capacity (compatibleCapacity capacity 1 0) t, s) := by
  unfold RetentionInputDigits.finalRankDigits
  apply run_finalRankMaximumProc_ofOperands _ _
  · intro k j
    cases k
    · change finalRankOracle capacity t clamped
          (IndexedDigitOffset.ofRequest t (some (0, j))) s = (x.oldDefault j, s)
      simpa only [finalRankOracle, IndexedDigitOffset.decodeRequest_ofRequest, ↓reduceIte]
        using hdefault j
    · change finalRankOracle capacity t clamped
          (IndexedDigitOffset.ofRequest t (some (1, j))) s =
        (rankDigits capacity (compatibleCapacity capacity 1 0) (x.firstRankOperand pos) j, s)
      simp only [finalRankOracle, IndexedDigitOffset.decodeRequest_ofRequest,
        one_ne_zero, ↓reduceIte]
      exact run_finalRankStatisticProc capacity j s _ _
        (fun i k => by rw [IndexedDigitOffset.decodeRequest_ofRequest]; exact hentry i k) rfl hval
  · rfl

/-- The order statistic queries only retained ordinals and looks ahead by at most four
digit positions. The local frame and request are charged to the remaining distance. -/
theorem finalRankStatisticProc_saves (capacity : ℕ) {t : ℕ}
    {z : (finalRankStatisticProc capacity).Z} {r : Option IndexedDigitOffset}
    (h : (finalRankStatisticProc capacity).Saves t z r) :
    let a := IndexedDigitOffset.decodeRequest t r
    let j := (a.map Prod.snd).getD 0
    ((finalRankStatisticProc capacity).enc z).length +
        2 * (encOption encIndexedDigitOffset r).length + 1 ≤
          20 * (encNat (compatibleCapacity capacity 1 0)).length + 4 * (t + 4 - j) +
            (4 * Nat.card Cmp + 2 * Nat.card Dig + 285) ∧
      r = IndexedDigitOffset.ofRequest t a ∧
      ∀ i j, a = some (i, j) → i < compatibleCapacity capacity 1 0 ∧ j ≤ t + 4 :=
  relativeRankProc_saves (p := ⟨t, compatibleCapacity capacity 1 0, capacity⟩) h

/-- The maximum's requests address just the final default and the order statistic. The
request and saved frame fit a fixed allowance plus the released digit distance. -/
theorem finalRankMaximumProc_saves {t : ℕ}
    {z : finalRankMaximumProc.Z} {r : Option IndexedDigitOffset}
    (h : finalRankMaximumProc.Saves t z r) :
    let a := IndexedDigitOffset.decodeRequest t r
    let j := (a.map Prod.snd).getD 0
    (finalRankMaximumProc.enc z).length + 2 * (encOption encIndexedDigitOffset r).length + 1 ≤
        (NumNode.main finalRankExpr).slack + 66 * (t + 20 - j) + 60 ∧
      r = IndexedDigitOffset.ofRequest t a ∧
      ∀ i j, a = some (i, j) → i ≤ 1 ∧ j ≤ t + 20 := by
  obtain ⟨_, ⟨req, hs, rfl⟩, rfl⟩ := h
  rw [IndexedDigitOffset.decodeRequest_ofRequest]
  let node : NumNode Bool := .main finalRankExpr
  change node.proc.Saves (t, 0) z req at hs
  rcases req with _ | ⟨rank, j⟩
  · have hf := NumNode.length_saves_none_le hs
    change (node.proc.enc z).length ≤ node.slack + 64 * t at hf
    refine ⟨?_, rfl, fun _ _ h => by cases h⟩
    change (node.proc.enc z).length + 2 * (encOption encIndexedDigitOffset none).length + 1 ≤
      node.slack + 66 * (t + 20) + 60
    simp only [encOption_none, List.length_nil]
    omega
  · obtain ⟨next, hnext, hf, hj⟩ := NumNode.length_saves_some_le hs
    have he : next = ⟨.main (.leaf rank), j, 0⟩ := by
      cases rank <;> exact (Option.some.inj hnext).symm
    subst next
    change (node.proc.enc z).length + 64 * j ≤ node.slack + 64 * t at hf
    have hj' : j ≤ t + 20 := le_trans (le_max_left _ _) hj
    let d := t + 20 - j
    let i := if rank then 1 else 0
    have hi : i ≤ 1 := by cases rank <;> decide
    have hiSize : i.size ≤ 1 := (Nat.size_le_size hi).trans (by decide)
    have hdist : (d + 20).size ≤ d + 20 := by
      rw [← length_encNat_eq_size]
      exact length_encNat_le_self _
    have hr := IndexedDigitOffset.length_ofRequest t i j (d + 20) (by omega) (by
      dsimp only [d]
      omega)
    refine ⟨?_, rfl, ?_⟩
    · let r := IndexedDigitOffset.ofRequest t (some (i, j))
      change (node.proc.enc z).length + 2 * (encOption encIndexedDigitOffset r).length + 1 ≤
        node.slack + 66 * d + 60
      dsimp only [r]
      omega
    · intro a b hab
      change some (i, j) = some (a, b) at hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab)
      exact ⟨hi, hj'⟩

end
end Matrix.HierarchyParams.H4RankEnvironment
