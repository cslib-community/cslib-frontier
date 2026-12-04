/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonQueryPlan
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import Mathlib.Data.List.Basic

/-!
# Reading an encoded Reed–Solomon leaf query plan

A supplied plan lists the word-oracle requests for one leaf and routes a reply to each
evaluation point. Several points can refer to the same reply. The program reads only
the requested prefix of each reply and fills missing bits with zeros. Its strict oracle
PPT certificate covers reading the plan and assembling the leaf word. Plan construction
and checking the assembled word are separate phases. The semantic conversion from a typed plan
shows that reading its encoded requests reproduces the same leaf word.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM

/-- Route one oracle reply to a point of the Reed–Solomon leaf. -/
structure ReedSolomonLeafRoutingRow where
  /-- The evaluation point as a raw field coordinate word. -/
  point : List Bool
  /-- One-based index into the list of replies. Zero or an out-of-range index gives zero. -/
  replyIndex : ℕ

namespace ReedSolomonLeafRoutingRow

/-- The framed raw point word followed by the unary reply index. -/
enc_structure enc : ReedSolomonLeafRoutingRow where
  point : encBits, replyIndex : encUnary

end ReedSolomonLeafRoutingRow

/-- The word requests and reply routing for one Reed–Solomon leaf. -/
structure ReedSolomonLeafRequestPlan where
  /-- Number of bits of each field-value word. -/
  width : ℕ
  /-- Requests in call order, with `false` selecting input and `true` selecting proof. -/
  requests : List (Bool × List Bool)
  /-- Reply routing in evaluation-point order. -/
  rows : List ReedSolomonLeafRoutingRow

namespace ReedSolomonLeafRequestPlan

/-- Framed unary width and framed request list, followed by the row list. Each request
frames the channel bit before the raw payload. Each row frames the point before the unary index. -/
enc_structure enc : ReedSolomonLeafRequestPlan where
  width : encUnary, requests : (encList (encProd encBool encBits)),
  rows : (encList ReedSolomonLeafRoutingRow.enc)

private def assemble (p : ReedSolomonLeafRequestPlan) (replies : List (List Bool)) :
    List (List Bool × List Bool) :=
  p.rows.map fun row =>
    (row.point, BitString.listRow p.width 0 (([] :: replies).getD row.replyIndex []))

/-- Issue each listed request once and return the point/value pairs in row order, using at most
the first `width` bits of each reply. Short replies are padded with zeros. An index of zero
or past the last reply supplies an all-zero word. -/
def read (p : ReedSolomonLeafRequestPlan) : WordOracleComp Bool (List (List Bool × List Bool)) :=
  p.assemble <$> p.requests.mapM fun request =>
    List.take p.width <$> ProbOracleComp.query request

/-- Reading the plan uses at most one query for every listed request. -/
theorem isQueryBounded_read (p : ReedSolomonLeafRequestPlan) :
    (p.read).IsQueryBounded p.requests.length := by
  unfold read
  rw [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  simpa only [Nat.mul_one] using OracleComp.IsCostBounded.mapM (inputs := p.requests)
    (cost := Sum.elim (fun _ => 0) (fun _ => 1)) (n := 1)
    (program := fun request => List.take p.width <$> ProbOracleComp.query request)
    (fun request _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query request))

/-- With fixed replies, reading selects the indexed word and interprets it at the field width. -/
theorem run_read (p : ReedSolomonLeafRequestPlan) (reply : Bool × List Bool → List Bool) :
    p.read.run (fun request => pure (reply request)) =
      pure (p.rows.map fun row =>
        (row.point, List.ofFn (BitString.ofList p.width
          (([] :: p.requests.map reply).getD row.replyIndex [])))) := by
  simp only [read, ProbOracleComp.run_map, ProbOracleComp.run_mapM, ProbOracleComp.run_query,
    map_pure, List.mapM_pure, assemble, BitString.listRow_zero]
  congr 1
  apply List.map_congr_left
  rintro ⟨point, index⟩ _
  cases index with
  | zero => rfl
  | succ index =>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map]
    cases p.requests[index]? <;> simp [BitString.ofList_take]

private theorem polyTime_assemble :
    ComputableInPolyTime (Function.uncurry assemble)
      (encProd enc (encList encBits)) (encList (encProd encBits encBits)) := by
  let input := encProd enc (encList encBits)
  let row := ReedSolomonLeafRoutingRow.enc
  have hwidth : ComputableInPolyTime
      (fun x : (ReedSolomonLeafRequestPlan × List (List Bool)) × ReedSolomonLeafRoutingRow =>
        x.1.1.width) (encProd input row) encUnary := by
    dsimp [input, row]
    fun_prop
  have hstep : ComputableInPolyTime
      (fun x : (ReedSolomonLeafRequestPlan × List (List Bool)) × ReedSolomonLeafRoutingRow =>
        (x.2.point, BitString.listRow x.1.1.width 0 (([] :: x.1.2).getD x.2.replyIndex [])))
      (encProd input row) (encProd encBits encBits) := by
    have hrow := ComputableInPolyTime.snd input row
    have hget := ComputableInPolyTime.listGetDWithInput
      (encIn := encProd input row) (encA := encBits) (list := fun x => [] :: x.1.2)
      (by dsimp [input, row]; fun_prop) (ReedSolomonLeafRoutingRow.enc_replyIndex_polyTime hrow) []
    exact (ReedSolomonLeafRoutingRow.enc_point_polyTime hrow).prod
      (ComputableInPolyTime.bitsRowWithInput hwidth (.const 0) hget)
  exact ComputableInPolyTime.mapWith hstep .id' (by dsimp [input, row]; fun_prop)

/-- Collecting a supplied encoded plan's replies and assembling the leaf word is strict oracle
PPT, including for arbitrary reply lengths. The unary width caps the prefix consumed. -/
theorem isOraclePPTOn_read :
    IsOraclePPTOn enc (encList (encProd encBits encBits)) read := by
  have hwidth : ComputableInPolyTime width enc encUnary := by fun_prop
  have hreads : IsOraclePPTOn enc (encList encBits) (fun p : ReedSolomonLeafRequestPlan =>
      p.requests.mapM fun request =>
        List.take p.width <$> ProbOracleComp.query request) := by
    let requestEncoding := encProd encBool encBits
    have hrequest := ComputableInPolyTime.snd enc requestEncoding
    exact IsOraclePPTOn.mapM_with_of_bounded_output (false, []) (item := requestEncoding)
      (by dsimp [requestEncoding]; fun_prop)
      (IsOraclePPTOn.query_take_with ((ComputableInPolyTime.fst encBool encBits).comp hrequest)
        ((ComputableInPolyTime.snd encBool encBits).comp hrequest)
        (hwidth.comp (.fst enc requestEncoding))) hwidth (fun _ _ _ hresult => by
          obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
          exact List.length_take_le _ _)
  exact hreads.map_with polyTime_assemble

section TypedPlan

variable {F Addr : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ}

/-- Represent a typed plan using binary point coordinates and a word address encoder.
The given points specify the output order. Requests enumerate the distinct source addresses. -/
noncomputable def ofQueryPlan (B : Module.Basis (Fin n) (ZMod 2) F)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) : ReedSolomonLeafRequestPlan := by
  classical
  let : FiniteDimensional (ZMod 2) F := B.finiteDimensional_of_finite
  let addresses := plan.addresses.toList
  exact ⟨n, addresses.map encode, points.map fun z =>
    ⟨List.ofFn (BinaryField.basisEquivBits B z.val),
      ((plan.source z).map fun a => addresses.idxOf a + 1).getD 0⟩⟩

/-- The encoded plan takes its reply width from the coordinate basis. -/
theorem width_ofQueryPlan (B : Module.Basis (Fin n) (ZMod 2) F)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) : (ofQueryPlan B plan encode points).width = n := by
  simp [ofQueryPlan]

/-- A represented typed plan uses at most 64 requests. -/
theorem length_requests_ofQueryPlan (B : Module.Basis (Fin n) (ZMod 2) F)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) : (ofQueryPlan B plan encode points).requests.length ≤ 64 := by
  let : FiniteDimensional (ZMod 2) F := B.finiteDimensional_of_finite
  simpa only [ofQueryPlan, List.length_map, Finset.length_toList] using plan.card_addresses_le

/-- Against fixed word replies, the encoded plan computes the typed leaf word in point order.
The basis decodes each reply at its fixed width. -/
theorem run_read_ofQueryPlan (B : Module.Basis (Fin n) (ZMod 2) F)
    (plan : ReedSolomonQueryPlan F Addr) (encode : Addr → Bool × List Bool)
    (points : List plan.domain) (reply : Bool × List Bool → List Bool) :
    (ofQueryPlan B plan encode points).read.run (fun request => pure (reply request)) =
      pure (points.map fun z =>
        (List.ofFn (BinaryField.basisEquivBits B z.val),
          List.ofFn (BinaryField.basisEquivBits B
            (plan.word (fun a => BinaryField.fieldOfBits B (reply (encode a))) z)))) := by
  classical
  let : FiniteDimensional (ZMod 2) F := B.finiteDimensional_of_finite
  simp only [run_read, ofQueryPlan, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  have hbits (word : List Bool) :
      BinaryField.basisEquivBits B (BinaryField.fieldOfBits B word) =
        BitString.ofList n word := by
    change BinaryField.basisEquivBits B (BinaryField.ofBits B (BitString.ofList n word)) = _
    rw [← BinaryField.basisEquivBits_symm_apply, AddEquiv.apply_symm_apply]
  cases h : plan.source z with
  | none => simp [ReedSolomonQueryPlan.word, h, ← hbits]
  | some a =>
    have ha : a ∈ plan.addresses.toList :=
      Finset.mem_toList.mpr (plan.mem_addresses_of_source_eq_some h)
    simp [ReedSolomonQueryPlan.word, h, List.getD_eq_getElem?_getD,
      List.getElem?_idxOf ha, hbits]

end TypedPlan

end ReedSolomonLeafRequestPlan

end Cslib.PCP
