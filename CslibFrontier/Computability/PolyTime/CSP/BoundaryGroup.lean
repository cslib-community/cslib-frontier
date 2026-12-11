/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.BoundaryGroup
public import CslibFrontier.Computability.PolyTime.CSP.BoundaryFusion
public import CslibFrontier.Computability.PolyTime.CSP.BoundaryHiding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.PolyTime.CSP.StateSize
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Tactic.Linarith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Plain native cost of closing one metadata run

The actual run tail clocks the fold. Every reachable body retains the original relation
payload and scope lengths; every name is selected from the original body/ports. After the
first fusion, the literal prefix restriction bounds the whole table independently of raw
entry magnitudes. An internal polynomial envelope covers ALL prefixes, including the raw
initial table. The envelope is a storage bound, not an exact clock. No tidy API is used.
-/

public section

namespace Cslib.Complexity.CSP.CrossInsertion

open Cslib.Logic.PL Cslib.Logic.PL.CSP OrderedBoundary Graph Turing.MultiTapeTM Cslib.BitString

variable {Rel : Type}

/-- Framed State first (binary body names/ports/table), then the framed list of binary
ORIGINAL metadata keys. This is the generic uncurried input, with no layout change. -/
abbrev encStateMetadata (encRel : Rel ↪ List Bool) :=
  encProd (encState encRel) (encList encNat)

private def tasks (p : State Rel × List ℕ) : List ℕ :=
  if p.2.length=p.1.ports.length then
    p.2.takeWhile (fun b => decide (b=p.2.headD 0)) |>.tail else []

private theorem tasks_bound (p : State Rel × List ℕ) :
    (tasks p).length≤p.1.ports.length-1 := by
  unfold tasks
  split
  · have h := (List.takeWhile_sublist (fun b => decide (b=p.2.headD 0)) (l := p.2)).length_le
    simp only [List.length_tail]; omega
  · simp

private theorem fold_resource (I : State Rel) (ts : List ℕ)
    (hlen : ts.length ≤ I.ports.length - 1) :
    let J := ts.foldl (fun J _ => fuseHead J) I
    ∃ f : ℕ → ℕ, J.body=I.body.relabel f ∧ J.ports=(I.ports.drop ts.length).map f ∧
      (∀ z∈I.body.vars++I.ports, f z∈I.body.vars++I.ports) ∧
      (ts=[] → J=I) ∧ (ts≠[] → J.rotation.successor.length=
        2*(I.body.occurrences.length+I.ports.length-ts.length) ∧
        ∀ v∈J.rotation.successor, v<2*(I.body.occurrences.length+I.ports.length-ts.length)) := by
  induction ts using List.reverseRecOn with
  | nil =>
    exact ⟨id, (List.map_id'' (fun c => by cases c; simp [Constraint.relabel]) _).symm, by simp,
      by simp, by simp, by simp⟩
  | append_singleton ts t ih =>
    simp only [List.length_append, List.length_singleton] at hlen
    obtain ⟨f, hb, hp, hn, _, _⟩ := ih (by omega)
    set J := ts.foldl (fun J _ => fuseHead J) I with hJ_def
    have hP : J.ports.length = I.ports.length - ts.length := by simp [hp]
    have htwo : 2 ≤ J.ports.length := by omega
    rcases he : J.ports with _ | ⟨x, _ | ⟨y, ps⟩⟩
    · simp [he] at htwo
    · simp [he] at htwo
    · let u := Function.update id y x
      have hx : x ∈ I.body.vars ++ I.ports := by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (hp ▸ he ▸ List.mem_cons_self)
        exact hn z (List.mem_append_right _ ((List.drop_sublist _ _).subset hz))
      dsimp only
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hJ_def]
      refine ⟨u ∘ f, ?_, ?_, ?_, by simp, ?_⟩
      · simp only [fuseHead, he, hb, CSP.relabel, List.map_map]
        exact List.map_congr_left fun c _ => by
          cases c; simp [Constraint.relabel, Function.comp_def, List.map_map, u]
      · have ht : (y :: ps) = (I.ports.drop ts.length).tail.map f := by
          simpa only [he, List.tail_cons, ← List.map_tail] using congrArg List.tail hp
        simp only [fuseHead, he]
        simp [ht, ← List.drop_one, List.drop_drop, u]
      · intro z hz
        by_cases h : f z = y
        · simpa only [Function.comp_apply, u, Function.update_apply, h, ↓reduceIte] using hx
        · simpa only [Function.comp_apply, u, Function.update_of_ne h, id_eq] using hn z hz
      · intro _
        have hm : J.body.occurrences.length = I.body.occurrences.length := by
          rw [← CSP.vars_length_eq_occurrences, hb, CSP.vars_relabel, List.length_map,
            CSP.vars_length_eq_occurrences]
        have hsize : 2 * (J.body.occurrences.length + (ps.length + 1)) =
            2 * (I.body.occurrences.length + I.ports.length - (ts ++ [t]).length) := by
          simp only [he, List.length_cons] at hP
          simp only [List.length_append, List.length_singleton]; omega
        simp only [fuseHead, he, equalDropCertificate, length_restrictPrefix]
        exact ⟨hsize, fun v hv => (entries_restrictPrefix_lt _ _ v hv).trans_eq hsize⟩


private def scale (encRel : Rel ↪ List Bool) (p : State Rel × List ℕ) : ℕ :=
  (encStateMetadata encRel p).length+
    (encList encNat (p.1.body.vars++p.1.ports)).length+
    p.1.body.length+p.1.body.occurrences.length+p.1.ports.length+1

private theorem scale_poly (encRel : Rel ↪ List Bool) :
    PolyBounded (fun p => (encStateMetadata encRel p).length) (scale encRel) := by
  have _ := computableInPolyTime_vars encRel encNat
  have hn : ComputableInPolyTime (fun p : State Rel × List ℕ => p.1.body.vars ++ p.1.ports)
      (encStateMetadata encRel) (encList encNat) := by polytime
  have hQ : ComputableInPolyTime (fun p : State Rel × List ℕ => p.1.body.length)
      (encStateMetadata encRel) encUnary := by polytime
  have hM : ComputableInPolyTime (fun p : State Rel × List ℕ => p.1.body.occurrences.length)
      (encStateMetadata encRel) encUnary := by
    simpa only [Function.comp_def, CSP.vars_length_eq_occurrences] using
      (computableInPolyTime_length_vars encRel encNat).comp
        (encState_body_polyTime encRel (.fst _ _))
  have hP : ComputableInPolyTime (fun p : State Rel × List ℕ => p.1.ports.length)
      (encStateMetadata encRel) encUnary := by polytime
  unfold scale
  growth_poly

private theorem prefix_size (encRel : Rel ↪ List Bool) (p : State Rel × List ℕ)
    (ts : List ℕ) (hp : ts <+: tasks p) :
    (encState encRel (ts.foldl (fun J _ => fuseHead J) p.1)).length ≤
      64 * (4 * scale encRel p + 1) ^ 3 := by
  let N := scale encRel p
  let I := p.1
  let J := ts.foldl (fun J _ => fuseHead J) I
  have hts : ts.length ≤ I.ports.length - 1 := hp.length_le.trans (tasks_bound p)
  obtain ⟨f, hb, ht, hn, he, hd⟩ := fold_resource I ts hts
  have hS : (encState encRel I).length ≤ N := by enc_len [I, N, scale, encStateMetadata]
  by_cases hz : ts = []
  · rw [he hz]
    exact hS.trans (by nlinarith [Nat.zero_le (N * N * N)])
  · obtain ⟨hD, hV⟩ := hd hz
    obtain ⟨hQ, hP, _, hRel, hNames⟩ := State.component_size_le_encoding encRel I
    have hM : I.body.occurrences.length ≤ N := by
      dsimp [N, scale, I]
      omega
    have hq : J.body.length ≤ 4 * N := by
      rw [hb, CSP.relabel, List.length_map]
      omega
    have hm : J.body.occurrences.length ≤ 4 * N := by
      rw [← CSP.vars_length_eq_occurrences, hb, CSP.vars_relabel, List.length_map,
        CSP.vars_length_eq_occurrences]
      omega
    have hp' : J.ports.length ≤ 4 * N := by
      rw [ht, List.length_map, List.length_drop]
      omega
    have hr : ((J.body.map Constraint.rel).map fun r => (encRel r).length).sum ≤ 4 * N := by
      have hmap : J.body.map Constraint.rel = I.body.map Constraint.rel := by
        rw [hb, CSP.relabel, List.map_map]
        rfl
      rw [hmap]
      omega
    have hw : ∀ z ∈ J.body.vars ++ J.ports, z.size ≤ 4 * N := fun z hz => by
      have hmem : z ∈ I.body.vars ++ I.ports := by
        rcases List.mem_append.mp hz with h | h
        · rw [hb, CSP.vars_relabel] at h
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
          exact hn v (List.mem_append_left _ hv)
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (ht ▸ h)
          exact hn v (List.mem_append_right _ ((List.drop_sublist _ _).subset hv))
      exact (hNames z hmem).trans (by omega)
    exact State.encoding_length_le encRel J (4 * N) hq hm hp' (hD ▸ by omega) hr hw
      fun v hv => (Nat.size_le_self v).trans <| by
        have := hV v hv
        omega

/-- Close one actual run in plain polynomial time on EVERY raw State and binary metadata
list. Source list projections and unary counts fund the internal prefix envelope; malformed
initial entries remain data. No validity, arity, name/table bound or runtime provider is used. -/
theorem computableInPolyTime_closeFirstMetadataRun (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × List ℕ => closeFirstMetadataRun p.1 p.2)
      (encStateMetadata encRel) (encState encRel) := by
  have _ := ComputableInPolyTime.takeWhileWithInput
    (pred := fun (p : State Rel × List ℕ) (b : ℕ) => decide (b = p.2.headD 0))
    (ComputableInPolyTime.snd (encState encRel) (encList encNat)) (by polytime)
  have ht : ComputableInPolyTime tasks (encStateMetadata encRel) (encList encNat) := by
    unfold tasks
    exact ComputableInPolyTime.ite_decide (by polytime [encStateMetadata]) (by polytime) (.const [])
  have hfold := (ComputableInPolyTime.foldl_spec (step := fun J (_ : ℕ) => fuseHead J)
    ht (ComputableInPolyTime.fst _ _)
    ((computableInPolyTime_fuseHead encRel).comp (.fst (encState encRel) encNat))
    (fun p consumed J => J = consumed.foldl (fun J _ => fuseHead J) p.1)
    (fun _ => rfl)
    (fun _ c J _ _ hJ => by simp only [hJ, List.foldl_append, List.foldl_cons, List.foldl_nil])
    (size := fun p => 64 * (4 * scale encRel p + 1) ^ 3) (by growth_poly [scale_poly encRel])
    (fun p c J hp hJ => hJ ▸ prefix_size encRel p c hp)).1
  have hclosed := (computableInPolyTime_hideHead encRel).comp hfold
  refine (ComputableInPolyTime.ite_decide
    (condition := fun p : State Rel × List ℕ => p.2.length ≠ p.1.ports.length)
    (by polytime) (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.ite
      (by polytime [encStateMetadata] : ComputableInPolyTime
        (fun p : State Rel × List ℕ => p.2.isEmpty) (encStateMetadata encRel) encBool)
      (ComputableInPolyTime.fst _ _) hclosed)).of_enc_eq
    fun ⟨I, keys⟩ => congrArg (encState encRel) ?_
  by_cases h : keys.length=I.ports.length
  · cases keys <;> simp [closeFirstMetadataRun,tasks,h]
    rfl
  · simp [closeFirstMetadataRun,h]

end Cslib.Complexity.CSP.CrossInsertion
