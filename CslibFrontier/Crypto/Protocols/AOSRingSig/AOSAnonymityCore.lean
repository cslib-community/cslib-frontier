/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AOSRingSig.CDSAnonymity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product

/-!
# Table-State Simulator Helpers for AOS Ring Signer Anonymity

This module develops the finite-domain RO table state (`AOSTblState`), lazy-walk kernels,
and ideal-to-simulation kernel equivalence (`aosIdealTblKernel_eq_sim_good`) for
`AOSRingSig.Anonymity`.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.AOSTblState`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosTblInsert`,
  `Cslib.Crypto.Protocols.AOSRingSig.toAOSTbl`: RO table state tracking queried points.
* `Cslib.Crypto.Protocols.AOSRingSig.aosQueryFlag`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosWalkPtsFlag`: flagged lazy RO table queries.
* `Cslib.Crypto.Protocols.AOSRingSig.aosStepPt`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosChainStepFns`: AOS chain point helpers.
* `Cslib.Crypto.Protocols.AOSRingSig.aosSimChallengeIn`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosSimPt`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosSimBad`: simulated AOS anonymity kernel primitives.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Turing.MultiTapeTM
open Cslib.Crypto
open Cslib.Crypto.Game
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.OracleComp
open Cslib.Probability
open Cslib.RandomOracle
open scoped NNReal

section AOSSimulator

variable (F : PrimeOrderGroupFamily)

/-- Finite-domain RO table state tracking queried points and their assigned bitstrings. -/
abbrev AOSTblState (w : ℕ) :=
  { s : (List Bool → Option (BitString w)) × Finset (List Bool) //
    ∀ k, (s.1 k).isSome → k ∈ s.2 }

/-- Inserts `(k, v)` into an `AOSTblState` while maintaining its domain membership invariant. -/
def aosTblInsert {w : ℕ} (st : AOSTblState w) (k : List Bool) (v : BitString w) :
    AOSTblState w :=
  ⟨(fun x => if x == k then some v else st.val.1 x, insert k st.val.2), fun x hx => by
    by_cases hxk : x == k
    · rw [beq_iff_eq.mp hxk]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_insert]; right; exact st.property x (by simpa [hxk] using hx)⟩

private lemma aosTblInsert_comm {w : ℕ} (st : AOSTblState w) {k₁ k₂ : List Bool}
    (hne : k₁ ≠ k₂) (v₁ v₂ : BitString w) :
    aosTblInsert (aosTblInsert st k₁ v₁) k₂ v₂ =
      aosTblInsert (aosTblInsert st k₂ v₂) k₁ v₁ := by
  refine Subtype.ext (Prod.ext (funext fun x => ?_) (Finset.insert_comm _ _ _))
  dsimp only [aosTblInsert]
  by_cases h1 : x = k₁
  · subst h1; simp [beq_false_of_ne hne]
  · by_cases h2 : x = k₂
    · subst h2; simp [beq_false_of_ne h1]
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

lemma aosTblInsert_card_le {w : ℕ} (st : AOSTblState w) (k : List Bool) (v : BitString w) :
    (aosTblInsert st k v).val.2.card ≤ st.val.2.card + 1 :=
  Finset.card_insert_le _ _

/-- Converts an association-list RO cache into an `AOSTblState`. -/
def toAOSTbl (w : ℕ) (cache : List (List Bool × BitString w)) : AOSTblState w :=
  ⟨(fun k => List.lookup k cache, (cache.map Prod.fst).toFinset), fun k hk => by
    obtain ⟨p, hp, heq⟩ := List.lookup_isSome_iff.mp hk
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨p, hp, (eq_of_beq heq).symm⟩⟩

lemma toAOSTbl_cons {w : ℕ} (k : List Bool) (v : BitString w)
    (cache : List (List Bool × BitString w)) :
    toAOSTbl w ((k, v) :: cache) = aosTblInsert (toAOSTbl w cache) k v := by
  refine Subtype.ext (Prod.ext (funext fun x => ?_) (by simp [toAOSTbl, aosTblInsert]))
  dsimp only [toAOSTbl, aosTblInsert, List.lookup]
  by_cases hkx : x = k
  · subst hkx; simp
  · simp [beq_false_of_ne hkx]

private lemma aosTblInsert_foldl_perm {w : ℕ} {α : Type}
    (f : α → List Bool × BitString w) {l₁ l₂ : List α} (hp : l₁.Perm l₂)
    (hnodup : (l₁.map (fun x => (f x).1)).Nodup) (st : AOSTblState w) :
    l₁.foldl (fun s x => aosTblInsert s (f x).1 (f x).2) st =
      l₂.foldl (fun s x => aosTblInsert s (f x).1 (f x).2) st := by
  induction hp generalizing st with
  | nil => rfl
  | cons x _ ih =>
    exact ih (List.nodup_cons.mp hnodup).2 (aosTblInsert st (f x).1 (f x).2)
  | swap x y l =>
    have hxy : (f y).1 ≠ (f x).1 := fun heq => by
      have hd := (List.nodup_cons.mp hnodup).1
      exact hd (by simp [heq])
    simp [List.foldl_cons, aosTblInsert_comm _ hxy]
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    have hn₂ : (l₂.map (fun x => (f x).1)).Nodup := (h₁₂.map _).nodup_iff.mp hnodup
    exact (ih₁ hnodup st).trans (ih₂ hn₂ st)

/-- Flagged lazy RO query on `AOSTblState w × Bool`, setting the collision flag on a hit. -/
noncomputable def aosQueryFlag (w : ℕ) (pt : List Bool)
    (st : AOSTblState w × Bool) : PMF (BitString w × AOSTblState w × Bool) :=
  match st.1.val.1 pt with
  | some ans => PMF.pure (ans, st.1, true)
  | none => (PMF.uniformOfFintype (BitString w)).map fun ans =>
      (ans, aosTblInsert st.1 pt ans, st.2)

/-- Iterates flagged lazy RO queries along a list of point-computing step functions. -/
noncomputable def aosWalkPtsFlag (w : ℕ) :
    List (List Bool → List Bool) → List Bool → AOSTblState w × Bool →
      PMF (List Bool × AOSTblState w × Bool)
  | [], c, st => PMF.pure (c, st)
  | f :: fs, c, st =>
    (aosQueryFlag w (f c) st).bind fun (ans, st') =>
      aosWalkPtsFlag w fs (List.ofFn ans) st'

private def aosWalkPtsDet {w : ℕ} :
    List (List Bool → List Bool) → List (BitString w) → List Bool → AOSTblState w × Bool →
      List Bool × AOSTblState w × Bool
  | [], _, c, st => (c, st)
  | _, [], c, st => (c, st)
  | f :: fs, h :: hs, c, st =>
    let pt := f c
    let bad' := st.2 || (st.1.val.1 pt).isSome
    let st' := if (st.1.val.1 pt).isSome then st.1 else aosTblInsert st.1 pt h
    aosWalkPtsDet fs hs (List.ofFn h) (st', bad')

private lemma aosQueryFlag_absorb {w : ℕ} (pt : List Bool) (st : AOSTblState w)
    {x : BitString w × AOSTblState w × Bool} (hx : x ∈ (aosQueryFlag w pt (st, true)).support) :
    x.2.2 = true := by
  dsimp only [aosQueryFlag] at hx
  cases h : st.val.1 pt with
  | none =>
    simp only [h, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl
  | some _ =>
    simp only [h, PMF.mem_support_pure_iff] at hx
    rcases hx with rfl; rfl

private lemma aosWalkPtsFlag_bad_absorb {w : ℕ} (fs : List (List Bool → List Bool))
    (c : List Bool) (st : AOSTblState w) {x : List Bool × AOSTblState w × Bool}
    (hx : x ∈ (aosWalkPtsFlag w fs c (st, true)).support) : x.2.2 = true := by
  induction fs generalizing c st with
  | nil =>
    simp only [aosWalkPtsFlag, PMF.mem_support_pure_iff] at hx
    rcases hx with rfl; rfl
  | cons f fs ih =>
    simp only [aosWalkPtsFlag, PMF.mem_support_bind_iff] at hx
    rcases hx with ⟨⟨ans, st', b'⟩, hq, htail⟩
    have hb : b' = true := aosQueryFlag_absorb (f c) st hq
    subst hb
    exact ih _ st' htail

private lemma aosWalkPtsDet_bad_absorb {w : ℕ} (fs : List (List Bool → List Bool))
    (hs : List (BitString w)) (c : List Bool) (st : AOSTblState w) :
    (aosWalkPtsDet fs hs c (st, true)).2.2 = true := by
  induction fs generalizing hs c st with
  | nil => rfl
  | cons f fs ih =>
    cases hs with
    | nil => rfl
    | cons h hs => exact ih hs (List.ofFn h) _

private lemma aosWalkPtsFlag_eq_det_good {w : ℕ} (fs : List (List Bool → List Bool))
    (c : List Bool) (st : AOSTblState w × Bool) (cOut : List Bool) (stOut : AOSTblState w) :
    aosWalkPtsFlag w fs c st (cOut, stOut, false) =
      ((PMF.uniformOfFintype (Fin fs.length → BitString w)).map fun hs =>
        aosWalkPtsDet fs (List.ofFn hs) c st) (cOut, stOut, false) := by
  induction fs generalizing c st with
  | nil => simp [aosWalkPtsFlag, aosWalkPtsDet, PMF.pure_apply]
  | cons f fs ih =>
    rcases st with ⟨st0, b0⟩
    cases b0
    · by_cases hlk : (st0.val.1 (f c)).isSome
      · obtain ⟨ans, hans⟩ := Option.isSome_iff_exists.mp hlk
        have hL : aosWalkPtsFlag w (f :: fs) c (st0, false) (cOut, stOut, false) = 0 := by
          rw [PMF.apply_eq_zero_iff]; intro hmem
          simp only [aosWalkPtsFlag, aosQueryFlag, hans, PMF.pure_bind] at hmem
          exact Bool.false_ne_true (aosWalkPtsFlag_bad_absorb fs _ st0 hmem)
        have hR : ((PMF.uniformOfFintype (Fin (f :: fs).length → BitString w)).map fun hs =>
            aosWalkPtsDet (f :: fs) (List.ofFn hs) c (st0, false)) (cOut, stOut, false) = 0 := by
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨hs, -, hhs⟩
          simp only [List.ofFn_succ, aosWalkPtsDet, hlk, Bool.false_or, ite_true] at hhs
          have hbad := aosWalkPtsDet_bad_absorb fs (List.ofFn fun i => hs i.succ)
            (List.ofFn (hs 0)) st0
          rw [hhs] at hbad; exact Bool.false_ne_true hbad
        exact hL.trans hR.symm
      · have hnone : st0.val.1 (f c) = none := by cases h : st0.val.1 (f c) <;> simp_all
        rw [List.length_cons, ← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_fin_succ]
        simp only [Probability.PMF.pi_uniformOfFintype, PMF.map_bind, PMF.map_comp,
          Function.comp_def, aosWalkPtsFlag, aosQueryFlag, hnone, PMF.bind_map]
        rw [PMF.bind_apply]; conv_rhs => rw [PMF.bind_apply]
        refine tsum_congr fun h => congrArg (_ * ·) ?_
        rw [ih (List.ofFn h) (aosTblInsert st0 (f c) h, false), PMF.map_apply]
        conv_rhs => rw [PMF.map_apply]
        apply tsum_congr; intro g
        have hsucc : List.ofFn (Fin.cons h g) = h :: List.ofFn g := by simp
        rw [hsucc]
        rw [show aosWalkPtsDet (f :: fs) (h :: List.ofFn g) c (st0, false) =
            aosWalkPtsDet fs (List.ofFn g) (List.ofFn h) (aosTblInsert st0 (f c) h, false) by
          dsimp only [aosWalkPtsDet]; rw [hnone]; simp]
    · have hL : aosWalkPtsFlag w (f :: fs) c (st0, true) (cOut, stOut, false) = 0 := by
        rw [PMF.apply_eq_zero_iff]; intro hmem
        exact Bool.false_ne_true (aosWalkPtsFlag_bad_absorb (f :: fs) c st0 hmem)
      have hR : ((PMF.uniformOfFintype (Fin (f :: fs).length → BitString w)).map fun hs =>
          aosWalkPtsDet (f :: fs) (List.ofFn hs) c (st0, true)) (cOut, stOut, false) = 0 := by
        rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨hs, -, hhs⟩
        have hbad := aosWalkPtsDet_bad_absorb (f :: fs) (List.ofFn hs) c st0
        rw [hhs] at hbad; exact Bool.false_ne_true hbad
      exact hL.trans hR.symm

private lemma aosWalkPtsFlag_bind_good_zero {w : ℕ} {α : Type}
    (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool) (st0 : AOSTblState w)
    (g : List Bool → List Bool → AOSTblState w → α) (aOut : α) (stOut : AOSTblState w) :
    ((aosWalkPtsFlag w fs₁ c (st0, true)).bind fun (c1, st1) =>
        (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
        (aOut, (stOut, false)) = 0 := by
  rw [PMF.apply_eq_zero_iff]; intro hmem
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨_, st1⟩, h1, ⟨_, st2⟩, h2, h3⟩
  have hb1 : st1.2 = true := aosWalkPtsFlag_bad_absorb fs₁ _ st0 h1
  have hb2 : st2.2 = true := by
    rw [show st1 = (st1.1, true) from Prod.ext rfl hb1] at h2
    exact aosWalkPtsFlag_bad_absorb fs₂ _ st1.1 h2
  have h3' := congrArg (fun p => p.2.2) h3
  simp only at h3'; rw [hb2] at h3'; exact Bool.false_ne_true h3'.symm

private lemma aosWalkPtsDet_bind_good_zero {w : ℕ} {α : Type}
    (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool) (st0 : AOSTblState w)
    (g : List Bool → List Bool → AOSTblState w → α) (aOut : α) (stOut : AOSTblState w) :
    ((PMF.uniformOfFintype (Fin (fs₁.length + fs₂.length) → BitString w)).map fun hs =>
      let r1 := aosWalkPtsDet fs₁ ((List.ofFn hs).take fs₁.length) c (st0, true)
      let r2 := aosWalkPtsDet fs₂ ((List.ofFn hs).drop fs₁.length) r1.1 r1.2
      (g r1.1 r2.1 r2.2.1, r2.2)) (aOut, (stOut, false)) = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨hs, -, hhs⟩
  have hbad1 := aosWalkPtsDet_bad_absorb fs₁ ((List.ofFn hs).take fs₁.length) c st0
  set r1 := aosWalkPtsDet fs₁ ((List.ofFn hs).take fs₁.length) c (st0, true)
  have hbad2 := aosWalkPtsDet_bad_absorb fs₂ ((List.ofFn hs).drop fs₁.length) r1.1 r1.2.1
  have hhs' := congrArg (fun p => p.2.2) hhs
  dsimp only at hhs'
  rw [show r1.2 = (r1.2.1, true) from Prod.ext rfl hbad1, hbad2] at hhs'
  exact Bool.false_ne_true hhs'.symm

private lemma aosWalkPtsFlag_bind_eq_det_good_nil {w : ℕ} {α : Type}
    (fs₂ : List (List Bool → List Bool)) (c : List Bool) (st : AOSTblState w × Bool)
    (g : List Bool → List Bool → AOSTblState w → α) (aOut : α) (stOut : AOSTblState w) :
    ((aosWalkPtsFlag w [] c st).bind fun (c1, st1) =>
        (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
        (aOut, (stOut, false)) =
      ((PMF.uniformOfFintype (Fin (0 + fs₂.length) → BitString w)).map fun hs =>
        let hL := (List.ofFn hs).take 0
        let hR := (List.ofFn hs).drop 0
        let r1 := aosWalkPtsDet [] hL c st
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (g r1.1 r2.1 r2.2.1, r2.2)) (aOut, (stOut, false)) := by
  simp only [aosWalkPtsFlag, PMF.pure_bind, List.drop_zero, aosWalkPtsDet]
  let e0 : (Fin (0 + fs₂.length) → BitString w) ≃ (Fin fs₂.length → BitString w) :=
    Equiv.piCongrLeft' (fun _ => BitString w) (finCongr (zero_add _))
  have hmap : (fun hs : Fin (0 + fs₂.length) → BitString w =>
        let r2 := aosWalkPtsDet fs₂ (List.ofFn hs) c st; (g c r2.1 r2.2.1, r2.2)) =
      (fun r2 : List Bool × AOSTblState w × Bool => (g c r2.1 r2.2.1, r2.2)) ∘
        (fun hs : Fin fs₂.length → BitString w => aosWalkPtsDet fs₂ (List.ofFn hs) c st) ∘ e0 := by
    refine funext fun hs => ?_
    have hfn : List.ofFn hs = List.ofFn (e0 hs) :=
      List.ext_getElem (by simp [zero_add]) fun i hi _ => by
        simp only [List.getElem_ofFn, e0, Equiv.piCongrLeft'_apply]
        exact congrArg hs (Fin.ext rfl)
    dsimp only [Function.comp_def]; rw [hfn]
  rw [hmap, ← PMF.map_comp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv e0]
  have hLmap2 : ((aosWalkPtsFlag w fs₂ c st).map fun (c2, st2) => (g c c2 st2.1, st2)) =
      (aosWalkPtsFlag w fs₂ c st).map fun r2 => (g c r2.1 r2.2.1, r2.2) := rfl
  rw [hLmap2, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : y.2 = (stOut, false)
  · rcases y with ⟨c2, st2, b2⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    simp only [aosWalkPtsFlag_eq_det_good]
  · have hne : (aOut, stOut, false) ≠ (g c y.1 y.2.1, y.2) := fun h =>
      hy (congrArg Prod.snd h).symm
    simp [hne]

private lemma aosWalkPtsFlag_bind_eq_det_good_hlk {w : ℕ} {α : Type}
    (f : List Bool → List Bool) (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool)
    (st0 : AOSTblState w) (g : List Bool → List Bool → AOSTblState w → α)
    (aOut : α) (stOut : AOSTblState w) (hlk : (st0.val.1 (f c)).isSome) :
    ((aosWalkPtsFlag w (f :: fs₁) c (st0, false)).bind fun (c1, st1) =>
        (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
        (aOut, stOut, false) =
      ((PMF.uniformOfFintype (Fin ((f :: fs₁).length + fs₂.length) → BitString w)).map fun hs =>
        let hL := (List.ofFn hs).take (f :: fs₁).length
        let hR := (List.ofFn hs).drop (f :: fs₁).length
        let r1 := aosWalkPtsDet (f :: fs₁) hL c (st0, false)
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (g r1.1 r2.1 r2.2.1, r2.2)) (aOut, stOut, false) := by
  obtain ⟨ans, hans⟩ := Option.isSome_iff_exists.mp hlk
  have hL : ((aosWalkPtsFlag w (f :: fs₁) c (st0, false)).bind fun (c1, st1) =>
      (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
      (aOut, stOut, false) = 0 := by
    simpa [aosWalkPtsFlag, aosQueryFlag, hans, PMF.pure_bind] using
      aosWalkPtsFlag_bind_good_zero fs₁ fs₂ (List.ofFn ans) st0 g aOut stOut
  have hR : ((PMF.uniformOfFintype (Fin ((f :: fs₁).length + fs₂.length) →
      BitString w)).map (fun hs =>
        let hL := (List.ofFn hs).take (f :: fs₁).length
        let hR := (List.ofFn hs).drop (f :: fs₁).length
        let r1 := aosWalkPtsDet (f :: fs₁) hL c (st0, false)
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (g r1.1 r2.1 r2.2.1, r2.2))) (aOut, stOut, false) = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨hs, -, hhs⟩
    have hsucc : List.ofFn hs = hs 0 :: List.ofFn fun i : Fin (fs₁.length + fs₂.length) =>
        hs ⟨i.val + 1, by simp only [List.length_cons]; omega⟩ := by
      refine List.ext_getElem (by simp [List.length_cons]; omega) fun i hi _ => ?_
      cases i <;> simp
    simp only [hsucc, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      aosWalkPtsDet, hlk, Bool.false_or, ite_true] at hhs
    have hb1 := aosWalkPtsDet_bad_absorb fs₁
      ((List.ofFn fun i : Fin (fs₁.length + fs₂.length) =>
        hs ⟨i.val + 1, by simp only [List.length_cons]; omega⟩).take fs₁.length)
      (List.ofFn (hs 0)) st0
    set r1 := aosWalkPtsDet fs₁
      ((List.ofFn fun i : Fin (fs₁.length + fs₂.length) =>
        hs ⟨i.val + 1, by simp only [List.length_cons]; omega⟩).take fs₁.length)
      (List.ofFn (hs 0)) (st0, true)
    have hb2 := aosWalkPtsDet_bad_absorb fs₂
      ((List.ofFn fun i : Fin (fs₁.length + fs₂.length) =>
        hs ⟨i.val + 1, by simp only [List.length_cons]; omega⟩).drop fs₁.length)
      r1.1 r1.2.1
    have hhs' := congrArg (fun p => p.2.2) hhs; dsimp only at hhs'
    rw [show r1.2 = (r1.2.1, true) from Prod.ext rfl hb1, hb2] at hhs'
    exact Bool.false_ne_true hhs'.symm
  exact hL.trans hR.symm

private lemma aosWalkPtsFlag_bind_eq_det_good_det {w : ℕ} {α : Type}
    (f : List Bool → List Bool) (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool)
    (st0 : AOSTblState w) (hnone : st0.val.1 (f c) = none)
    (g : List Bool → List Bool → AOSTblState w → α)
    (e1 : (Fin ((fs₁.length + fs₂.length) + 1) → BitString w) ≃
      (Fin ((f :: fs₁).length + fs₂.length) → BitString w))
    (he1 : ∀ (h : BitString w) (gs : Fin (fs₁.length + fs₂.length) → BitString w),
      List.ofFn (e1 (Fin.cons h gs)) = h :: List.ofFn gs)
    (h : BitString w) (gs : Fin (fs₁.length + fs₂.length) → BitString w) :
    (let hL := List.take fs₁.length (List.ofFn gs)
     let hR := List.drop fs₁.length (List.ofFn gs)
     let r1 := aosWalkPtsDet fs₁ hL (List.ofFn h) (aosTblInsert st0 (f c) h, false)
     let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
     (g r1.1 r2.1 r2.2.1, r2.2)) =
    (let hL := List.take (f :: fs₁).length (List.ofFn (e1 (Fin.cons h gs)))
     let hR := List.drop (f :: fs₁).length (List.ofFn (e1 (Fin.cons h gs)))
     let r1 := aosWalkPtsDet (f :: fs₁) hL c (st0, false)
     let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
     (g r1.1 r2.1 r2.2.1, r2.2)) := by
  rw [he1 h gs]
  simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons]
  dsimp only [aosWalkPtsDet]; rw [hnone]; simp

private lemma aosWalkPtsFlag_bind_eq_det_good {w : ℕ} {α : Type}
    (fs₁ fs₂ : List (List Bool → List Bool)) (c : List Bool) (st : AOSTblState w × Bool)
    (g : List Bool → List Bool → AOSTblState w → α) (aOut : α) (stOut : AOSTblState w) :
    ((aosWalkPtsFlag w fs₁ c st).bind fun (c1, st1) =>
        (aosWalkPtsFlag w fs₂ c1 st1).map fun (c2, st2) => (g c1 c2 st2.1, st2))
        (aOut, (stOut, false)) =
      ((PMF.uniformOfFintype (Fin (fs₁.length + fs₂.length) → BitString w)).map fun hs =>
        let hL := (List.ofFn hs).take fs₁.length
        let hR := (List.ofFn hs).drop fs₁.length
        let r1 := aosWalkPtsDet fs₁ hL c st
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (g r1.1 r2.1 r2.2.1, r2.2)) (aOut, (stOut, false)) := by
  induction fs₁ generalizing c st with
  | nil => simpa [List.length_nil] using aosWalkPtsFlag_bind_eq_det_good_nil fs₂ c st g aOut stOut
  | cons f fs₁ ih =>
    rcases st with ⟨st0, b0⟩
    cases b0
    · by_cases hlk : (st0.val.1 (f c)).isSome
      · exact aosWalkPtsFlag_bind_eq_det_good_hlk f fs₁ fs₂ c st0 g aOut stOut hlk
      · have hnone : st0.val.1 (f c) = none := by cases h : st0.val.1 (f c) <;> simp_all
        let e1 : (Fin ((fs₁.length + fs₂.length) + 1) → BitString w) ≃
            (Fin ((f :: fs₁).length + fs₂.length) → BitString w) :=
          Equiv.piCongrLeft' (fun _ => BitString w)
            (finCongr (by simp only [List.length_cons]; omega))
        have he1 : ∀ h gs, List.ofFn (e1 (Fin.cons h gs)) = h :: List.ofFn gs := by
          intro h gs
          refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
          cases i with
          | zero => simp [e1, Equiv.piCongrLeft'_apply]
          | succ k =>
            have hk : k < fs₁.length + fs₂.length := by
              simp only [List.length_ofFn, List.length_cons] at hi; omega
            simp only [List.getElem_ofFn, e1, Equiv.piCongrLeft'_apply, List.getElem_cons_succ]
            rw [← Fin.cons_succ (α := fun _ => BitString w) h gs ⟨k, hk⟩]
            exact congrArg (Fin.cons h gs) (Fin.ext (by simp))
        rw [← Probability.PMF.uniformOfFintype_map_equiv e1, PMF.map_comp,
          ← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_fin_succ]
        simp only [Probability.PMF.pi_uniformOfFintype, pmf_norm, PMF.map_bind, PMF.map_comp,
          Function.comp_def, aosWalkPtsFlag, aosQueryFlag, hnone]
        rw [PMF.bind_apply]; conv_rhs => rw [PMF.bind_apply]
        refine tsum_congr fun h => congrArg (_ * ·) ?_
        rw [ih (List.ofFn h) (aosTblInsert st0 (f c) h, false), PMF.map_apply]
        conv_rhs => rw [PMF.map_apply]
        refine tsum_congr fun gs => ?_
        rw [aosWalkPtsFlag_bind_eq_det_good_det f fs₁ fs₂ c st0 hnone g e1 he1 h gs]
    · exact (aosWalkPtsFlag_bind_good_zero (f :: fs₁) fs₂ c st0 g aOut stOut).trans
        (aosWalkPtsDet_bind_good_zero (f :: fs₁) fs₂ c st0 g aOut stOut).symm

/-- Single AOS cyclic-chain RO point map for ring index `i` and incoming challenge `c`. -/
def aosStepPt (d : F.Desc) (ringW : List (List Bool)) (msg : List Bool)
    (resps : List (List Bool)) (i : ℕ) (c : List Bool) : List Bool :=
  encRingHashInput ⟨ringW, msg,
    F.schnorrRecoverCommitBits (d, ringW.getD i [], c, resps.getD i [])⟩

/-- Builds the sequence of AOS cyclic-chain RO point maps along ring indices `idxs`. -/
def aosChainStepFns (d : F.Desc) (ringW : List (List Bool)) (msg : List Bool)
    (resps : List (List Bool)) (idxs : List ℕ) : List (List Bool → List Bool) :=
  idxs.map (aosStepPt F d ringW msg resps)

private noncomputable def aosQueryUnflagged (w : ℕ) (pt : List Bool)
    (st : AOSTblState w) : PMF (BitString w × AOSTblState w) :=
  match st.val.1 pt with
  | some ans => PMF.pure (ans, st)
  | none => (PMF.uniformOfFintype (BitString w)).map fun ans => (ans, aosTblInsert st pt ans)

private noncomputable def aosWalkPtsUnflagged (w : ℕ) :
    List (List Bool → List Bool) → List Bool → AOSTblState w → PMF (List Bool × AOSTblState w)
  | [], c, st => PMF.pure (c, st)
  | f :: fs, c, st =>
    (aosQueryUnflagged w (f c) st).bind fun (ans, st') =>
      aosWalkPtsUnflagged w fs (List.ofFn ans) st'

private lemma aosWalkPtsFlag_map_fst {w : ℕ} (fs : List (List Bool → List Bool))
    (c : List Bool) (st : AOSTblState w) (flag : Bool) :
    (aosWalkPtsFlag w fs c (st, flag)).map (Prod.map id Prod.fst) =
      aosWalkPtsUnflagged w fs c st := by
  induction fs generalizing c st flag with
  | nil => simp [aosWalkPtsFlag, aosWalkPtsUnflagged]
  | cons f fs ih =>
    simp only [aosWalkPtsFlag, aosWalkPtsUnflagged, PMF.map_bind]
    dsimp only [aosQueryFlag, aosQueryUnflagged]
    cases st.val.1 (f c) with
    | some ans => simpa [PMF.pure_bind] using ih (List.ofFn ans) st true
    | none =>
      simp only [PMF.bind_map]
      exact congrArg (PMF.bind _)
        (funext fun ans => ih (List.ofFn ans) (aosTblInsert st (f c) ans) flag)

private lemma aosWalkStep_iterate_bind_tbl {w : ℕ} {β : Type} (d : F.Desc)
    (ringW : List (List Bool)) (msg : List Bool) (resps : List (List Bool))
    (count start : ℕ) (c0 : List Bool) (cache : List (List Bool × BitString w))
    (cont : List Bool → AOSTblState w → PMF β) :
    ((wordCacheRunWith w (OracleComp.iterate count (aosWalkStep F d w ringW msg resps)
        (start, c0)) cache).bind fun ((_, c), cache') => cont c (toAOSTbl w cache')) =
      (aosWalkPtsUnflagged w
        (aosChainStepFns F d ringW msg resps ((List.range count).map (start + ·)))
        c0 (toAOSTbl w cache)).bind fun (c, st') => cont c st' := by
  induction count generalizing start c0 cache with
  | zero =>
    simp [OracleComp.iterate_zero, aosWalkPtsUnflagged, wordCacheRunWith,
      ProbOracleComp.runWith_pure, aosChainStepFns]
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind]
    simp only [wordCacheRunWith, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind,
      aosWalkStep, aosChainStepFns, aosStepPt, List.range_succ_eq_map, List.map_cons,
      aosWalkPtsUnflagged, List.map_map, memoize, aosQueryUnflagged, add_zero]
    rcases hlk : cache.lookup (encRingHashInput ⟨ringW, msg,
        F.schnorrRecoverCommitBits (d, ringW.getD start [], c0, resps.getD start [])⟩) with
      _ | ans
    · have hlk' : (toAOSTbl w cache).val.1 _ = none := hlk
      simp only [hlk', PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp,
        Function.comp_def, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString w))) (funext fun ans => ?_)
      rw [List.take_of_length_le (by simp), ← toAOSTbl_cons]
      simpa [wordCacheRunWith, memoize, aosChainStepFns, aosStepPt, List.map_map,
        Function.comp_def, ← PMF.bind_pure_comp, add_assoc, add_comm 1] using
        ih (start + 1) (List.ofFn ans) ((encRingHashInput ⟨ringW, msg,
          F.schnorrRecoverCommitBits (d, ringW.getD start [], c0, resps.getD start [])⟩,
          ans) :: cache)
    · have hlk' : (toAOSTbl w cache).val.1 _ = some ans := hlk
      simp only [hlk', PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp, Function.comp_def,
        PMF.pure_bind, Prod.map_apply, id_eq]
      rw [List.take_of_length_le (by simp)]
      simpa [wordCacheRunWith, memoize, aosChainStepFns, aosStepPt, List.map_map,
        Function.comp_def, ← PMF.bind_pure_comp, add_assoc, add_comm 1] using
        ih (start + 1) (List.ofFn ans) cache

/-- Ideal signing oracle kernel tracking bad collisions inside `AOSTblState`. -/
noncomputable def aosIdealTblKernel (d : F.Desc) (w : ℕ) (ringW skWords : List (List Bool))
    (b : Bool) (req : Bool × List Bool) (st : AOSTblState w) :
    PMF (List Bool × AOSTblState w × Bool) :=
  if req.1 then
    match st.val.1 req.2 with
    | some ans => PMF.pure (List.ofFn ans, st, false)
    | none => (PMF.uniformOfFintype (BitString w)).map fun ans =>
        (List.ofFn ans, aosTblInsert st req.2 ans, false)
  else
    let q := decoderRingAnonQuery.decode req.2
    let m := ringW.length
    if (encRingAnonQuery q == req.2) && (q.i0 < m) && (q.i1 < m) then
      let π := if b then q.i1 else q.i0
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
          let resps0 := List.ofFn fun i : Fin m => (ss i).val.bits
          let pt0 := encRingHashInput ⟨ringW, q.msg, F.schnorrCommitBits (d, r.val.bits)⟩
          let tailIdxs := (List.range (m - 1 - π)).map (π + 1 + ·)
          let headIdxs := (List.range π).map (0 + ·)
          (aosWalkPtsFlag w ((fun _ => pt0) :: aosChainStepFns F d ringW q.msg resps0 tailIdxs)
              [] (st, false)).bind fun (c0, st2) =>
            (aosWalkPtsFlag w (aosChainStepFns F d ringW q.msg resps0 headIdxs) c0 st2).map
              fun (cPi, st3) =>
                let sPi := F.schnorrRespondBits (d, skWords.getD π [], r.val.bits, cPi)
                let resps := resps0.zipIdx.map fun (s, i) => if i == π then sPi else s
                (encAOSRingSigWord ⟨c0, resps⟩, st3)
    else PMF.pure ([], st, false)

lemma aosIdealTblKernel_map_fst_cont (d : F.Desc) (w : ℕ)
    (ringW : List (List Bool)) (msg : List Bool) (resps0 : List (List Bool)) (πVal : ℕ)
    (mkSig : List Bool → List Bool → List Bool)
    (ans0 : BitString w) (cache1 : List (List Bool × BitString w)) (fl1 : Bool) :
    let tailIdxs := (List.range (ringW.length - 1 - πVal)).map (πVal + 1 + ·)
    let headIdxs := (List.range πVal).map (0 + ·)
    let tailFns := aosChainStepFns F d ringW msg resps0 tailIdxs
    let headFns := aosChainStepFns F d ringW msg resps0 headIdxs
    ((wordCacheRunWith w (OracleComp.iterate (ringW.length - 1 - πVal)
        (aosWalkStep F d w ringW msg resps0) (πVal + 1, List.ofFn ans0))
        cache1).bind fun ((_, c0), cache2) =>
      (wordCacheRunWith w (OracleComp.iterate πVal
        (aosWalkStep F d w ringW msg resps0) (0, c0))
        cache2).bind fun ((_, cPi), cache3) => PMF.pure (mkSig c0 cPi, toAOSTbl w cache3)) =
      (aosWalkPtsFlag w tailFns (List.ofFn ans0) (toAOSTbl w cache1, fl1)).bind
        fun (c0, st2) =>
          ((aosWalkPtsFlag w headFns c0 st2).map fun (cPi, st3) =>
            (mkSig c0 cPi, st3)).map (Prod.map id Prod.fst) := by
  intro tailIdxs headIdxs tailFns headFns
  have hLHS :
      ((wordCacheRunWith w (OracleComp.iterate (ringW.length - 1 - πVal)
          (aosWalkStep F d w ringW msg resps0) (πVal + 1, List.ofFn ans0))
          cache1).bind fun ((_, c0), cache2) =>
        (wordCacheRunWith w (OracleComp.iterate πVal
          (aosWalkStep F d w ringW msg resps0) (0, c0))
          cache2).bind fun ((_, cPi), cache3) => PMF.pure (mkSig c0 cPi, toAOSTbl w cache3)) =
        (aosWalkPtsUnflagged w tailFns (List.ofFn ans0) (toAOSTbl w cache1)).bind
          fun (c0, st2) => (aosWalkPtsUnflagged w headFns c0 st2).bind fun (cPi, st3) =>
            PMF.pure (mkSig c0 cPi, st3) := by
    have h2 : ∀ c0 cache2,
        ((wordCacheRunWith w (OracleComp.iterate πVal
            (aosWalkStep F d w ringW msg resps0) (0, c0))
            cache2).bind fun ((_, cPi), cache3) => PMF.pure (mkSig c0 cPi, toAOSTbl w cache3)) =
          (aosWalkPtsUnflagged w headFns c0 (toAOSTbl w cache2)).bind fun (cPi, st3) =>
            PMF.pure (mkSig c0 cPi, st3) := fun c0 cache2 => by
      have h := aosWalkStep_iterate_bind_tbl F d ringW msg resps0 πVal 0 c0 cache2
        (fun cPi st3 => PMF.pure (mkSig c0 cPi, st3))
      simpa only [headFns, headIdxs, Nat.zero_add] using h
    simp_rw [h2]
    exact aosWalkStep_iterate_bind_tbl F d ringW msg resps0 (ringW.length - 1 - πVal)
      (πVal + 1) (List.ofFn ans0) cache1
      (fun c0 st2 => (aosWalkPtsUnflagged w headFns c0 st2).bind fun (cPi, st3) =>
        PMF.pure (mkSig c0 cPi, st3))
  have hRHS :
      ((aosWalkPtsFlag w tailFns (List.ofFn ans0) (toAOSTbl w cache1, fl1)).bind
          fun (c0, st2) =>
        ((aosWalkPtsFlag w headFns c0 st2).map fun (cPi, st3) =>
          (mkSig c0 cPi, st3)).map (Prod.map id Prod.fst)) =
        (aosWalkPtsUnflagged w tailFns (List.ofFn ans0) (toAOSTbl w cache1)).bind
          fun (c0, st2) => (aosWalkPtsUnflagged w headFns c0 st2).bind fun (cPi, st3) =>
            PMF.pure (mkSig c0 cPi, st3) := by
    have hstep : ∀ (st2 : AOSTblState w × Bool) (c0 : List Bool),
        ((aosWalkPtsFlag w headFns c0 st2).map fun x => (mkSig c0 x.1, x.2)).map
            (Prod.map id Prod.fst) =
          (aosWalkPtsUnflagged w headFns c0 st2.1).bind fun (cPi, st3) =>
            PMF.pure (mkSig c0 cPi, st3) := fun st2 c0 => by
      rw [PMF.map_comp, show (Prod.map id Prod.fst ∘ fun x : List Bool × AOSTblState w × Bool =>
          (mkSig c0 x.1, x.2)) = (fun x => (mkSig c0 x.1, x.2)) ∘ Prod.map id Prod.fst from rfl,
        ← PMF.map_comp, aosWalkPtsFlag_map_fst headFns c0 st2.1 st2.2, ← PMF.bind_pure_comp]
      rfl
    simp_rw [hstep]
    rw [← aosWalkPtsFlag_map_fst tailFns (List.ofFn ans0) (toAOSTbl w cache1) fl1,
      PMF.bind_map]
    rfl
  exact hLHS.trans hRHS.symm

private lemma aosIdealTblKernel_map_fst_sign_valid (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (b : Bool) (word : List Bool)
    (cache : List (List Bool × BitString w))
    (hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
      ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
      ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true) :
    (ringAnonStep F (fun _ => aosRingSignIdeal F) 0 d w ringW skWords b (false, word) cache).map
        (Prod.map id (toAOSTbl w)) =
      (aosIdealTblKernel F d w ringW skWords b (false, word) (toAOSTbl w cache)).map
        (Prod.map id Prod.fst) := by
  simp only [ringAnonStep, aosIdealTblKernel, Bool.false_eq_true, ↓reduceIte, hcond]
  have hlt0 : (decoderRingAnonQuery.decode word).i0 < ringW.length := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1.2
  have hm0 : (ringW.length == 0) = false :=
    beq_false_of_ne (lt_of_le_of_lt (Nat.zero_le _) hlt0).ne'
  have hpi : (!(decide ((if b then (decoderRingAnonQuery.decode word).i1 else
      (decoderRingAnonQuery.decode word).i0) < ringW.length))) = false := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases b <;> simp [hcond.1.2, hcond.2]
  rw [aosRingSignIdeal, ite_eq_right_of_eq_false _ _ (by simp [hm0, hpi])]
  conv_lhs => rw [wordCacheRunWith]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.map_bind, PMF.pure_map, Function.comp_def, ProbComp.eval_uniform,
    ProbComp.eval_replicate_iid, PMF.iid_eq_pi, PMF.pi_uniformOfFintype, PMF.bind_map,
    Prod.map_apply, id_eq]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun r => ?_)
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d))))
    (funext fun ss => ?_)
  have hmod1 : r.val % F.order d = r.val := Nat.mod_eq_of_lt (ZMod.val_lt r)
  have hresps : (List.ofFn ss).map (fun s => (s.val % F.order d).bits) =
      List.ofFn fun i : Fin ringW.length => (ss i).val.bits := by
    simp [List.map_ofFn, Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [hmod1, hresps]
  simp only [memoize, aosWalkPtsFlag]
  let q := decoderRingAnonQuery.decode word
  let πVal := if b then q.i1 else q.i0
  let resps0 := List.ofFn fun i : Fin ringW.length => (ss i).val.bits
  let mkSig : List Bool → List Bool → List Bool := fun c0 cPi =>
    encAOSRingSigWord ⟨c0, resps0.zipIdx.map fun (s, i) =>
      if i == πVal then F.schnorrRespondBits (d, skWords.getD πVal [], r.val.bits, cPi) else s⟩
  rcases hlk : cache.lookup (encRingHashInput ⟨ringW, q.msg,
      F.schnorrCommitBits (d, r.val.bits)⟩) with _ | ans0
  · have hlk' : (toAOSTbl w cache).val.1 (encRingHashInput ⟨ringW,
        (decoderRingAnonQuery.decode word).msg, F.schnorrCommitBits (d, r.val.bits)⟩) = none := hlk
    simp only [aosQueryFlag, hlk', pmf_norm, Function.comp_def, Prod.map_apply, id_eq]
    refine congrArg (PMF.bind _) (funext fun ans0 => ?_)
    rw [← toAOSTbl_cons, List.take_of_length_le (by simp : (List.ofFn ans0).length ≤ w)]
    simpa only [wordCacheRunWith, memoize, pmf_norm, Function.comp_def, Prod.map_apply, id_eq] using
      aosIdealTblKernel_map_fst_cont F d w ringW q.msg resps0 πVal mkSig ans0
        ((encRingHashInput ⟨ringW, q.msg, F.schnorrCommitBits (d, r.val.bits)⟩, ans0) :: cache)
        false
  · have hlk' : (toAOSTbl w cache).val.1 (encRingHashInput ⟨ringW,
        (decoderRingAnonQuery.decode word).msg, F.schnorrCommitBits (d, r.val.bits)⟩) =
        some ans0 := hlk
    simp only [aosQueryFlag, hlk', PMF.monad_pure_eq_pure, PMF.pure_bind,
      Prod.map_apply, id_eq, List.take_of_length_le (by simp : (List.ofFn ans0).length ≤ w)]
    exact aosIdealTblKernel_map_fst_cont F d w ringW q.msg resps0 πVal mkSig ans0 cache true

private lemma aosIdealTblKernel_map_fst_sign (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (b : Bool) (word : List Bool)
    (cache : List (List Bool × BitString w)) :
    (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords b (false, word) cache).map
        (Prod.map id (toAOSTbl w)) =
      (aosIdealTblKernel F d w ringW skWords b (false, word) (toAOSTbl w cache)).map
        (Prod.map id Prod.fst) := by
  by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
      ((decoderRingAnonQuery.decode word).i0 < ringW.length) &&
      ((decoderRingAnonQuery.decode word).i1 < ringW.length)) = true
  · simpa [ringAnonStep] using
      aosIdealTblKernel_map_fst_sign_valid F d w ringW skWords b word cache hcond
  · simp only [ringAnonStep, aosIdealTblKernel, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right_of_eq_false _ _ (eq_false hcond), PMF.pure_map]
    rfl

/-- Projection of the ideal table-state kernel onto the lazy RO word cache. -/
theorem aosIdealTblKernel_map_fst (n : ℕ) (d : F.Desc) (w : ℕ)
    (ringW skWords : List (List Bool)) (b : Bool) (req : Bool × List Bool)
    (cache : List (List Bool × BitString w)) :
    (ringAnonStep F (fun _ => aosRingSignIdeal F) n d w ringW skWords b req cache).map
        (Prod.map id (toAOSTbl w)) =
      (aosIdealTblKernel F d w ringW skWords b req (toAOSTbl w cache)).map
        (Prod.map id Prod.fst) := by
  rcases req with ⟨op, word⟩
  cases op with
  | true =>
    simp only [ringAnonStep, aosIdealTblKernel, ↓reduceIte, memoize]
    rcases hlk : cache.lookup word with _ | ans
    · have hlk' : (toAOSTbl w cache).val.1 word = none := hlk
      simp only [hlk', Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind]
      simp [toAOSTbl_cons]
    · have hlk' : (toAOSTbl w cache).val.1 word = some ans := hlk
      simp [hlk', PMF.pure_map]
  | false => exact aosIdealTblKernel_map_fst_sign F n d w ringW skWords b word cache

/-- Entering `w`-bit RO challenge for ring member `i` derived from output vector `hs`. -/
def aosSimChallengeIn (d : F.Desc) {w m : ℕ} [NeZero m]
    (hs : Fin m → BitString w) (i : Fin m) : ZMod (F.order d) :=
  ofBits (List.ofFn (hs ⟨(i.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩))

/-- Ideal-simulation RO hash input at ring member `i` for AOS anonymity. -/
def aosSimPt (d : F.Desc) {w m : ℕ} [NeZero m] (ringW : List (List Bool))
    (ringElems : Fin m → F.Carrier d) (msg : List Bool) (hs : Fin m → BitString w)
    (ss : Fin m → ZMod (F.order d)) (i : Fin m) : List Bool :=
  encRingHashInput ⟨ringW, msg,
    F.encode d (ss i • F.generator d - aosSimChallengeIn F d hs i • ringElems i)⟩

/-- Collision predicate for the AOS anonymity simulator: checks table hits or duplicate chain
points. -/
def aosSimBad {w m : ℕ} (st : AOSTblState w) (pts : Fin m → List Bool) : Bool :=
  decide (∃ i : Fin m, (st.val.1 (pts i)).isSome) ||
    decide (∃ i j : Fin m, i ≠ j ∧ pts i = pts j)

/-- Collision-tracking uniform simulation kernel for AOS anonymity queries. -/
noncomputable def aosSimTblKernel (d : F.Desc) (w : ℕ) {m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (req : Bool × List Bool) (st : AOSTblState w) :
    PMF (List Bool × AOSTblState w × Bool) :=
  if req.1 then
    match st.val.1 req.2 with
    | some ans => PMF.pure (List.ofFn ans, st, false)
    | none => (PMF.uniformOfFintype (BitString w)).map fun ans =>
        (List.ofFn ans, aosTblInsert st req.2 ans, false)
  else
    let q := decoderRingAnonQuery.decode req.2
    if (encRingAnonQuery q == req.2) && (q.i0 < ringW.length) && (q.i1 < ringW.length) then
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
          let pts := aosSimPt F d ringW ringElems q.msg hs ss
          let bad := aosSimBad st pts
          let st' := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st
          let c0 := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
          let sigW := encAOSRingSigWord ⟨c0, List.ofFn fun i => F.encScalar d (ss i)⟩
          (sigW, st', bad)
    else PMF.pure ([], st, false)

private lemma aosChainStepFns_eval_idx (d : F.Desc) {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (hringW : ringW = List.ofFn fun i => F.encode d (ringElems i))
    (msg : List Bool) (hs : Fin m → BitString w) (ss : Fin m → ZMod (F.order d))
    (resps0 : List (List Bool)) (i : Fin m)
    (hresp : resps0.getD i.val [] = (ss i).val.bits) :
    aosStepPt F d ringW msg resps0 i.val
        (List.ofFn (hs ⟨(i.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)) =
      aosSimPt F d ringW ringElems msg hs ss i := by
  dsimp only [aosStepPt]
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hpk : ringW.getD i.val [] = F.encode d (ringElems i) := by
    simp [hringW, List.getD_eq_getElem?_getD, i.isLt]
  rw [hpk, hresp, F.schnorrRecoverCommitBits_encode]
  simp [aosSimPt, aosSimChallengeIn, ofBits_bits]

private lemma aosTblInsert_ne_lookup_none {w : ℕ} (st : AOSTblState w) (k₀ k : List Bool)
    (v : BitString w) :
    (aosTblInsert st k₀ v).val.1 k = none ↔ st.val.1 k = none ∧ k₀ ≠ k := by
  dsimp only [aosTblInsert]
  by_cases h : k = k₀
  · subst h; simp
  · simp [beq_false_of_ne h, ne_comm.mpr h]

private lemma aosWalkPtsDet_chain_spec (d : F.Desc) {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (hringW : ringW = List.ofFn fun i => F.encode d (ringElems i))
    (msg : List Bool) (hs : Fin m → BitString w) (ss : Fin m → ZMod (F.order d))
    (resps0 : List (List Bool)) (count start : ℕ) (hst : start + count ≤ m)
    (hresps : ∀ i ∈ (List.range count).map (start + ·),
      resps0.getD i [] = (ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).val.bits)
    (st : AOSTblState w) :
    let idxs := (List.range count).map (start + ·)
    let ansList := idxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩
    let cInit := List.ofFn (hs ⟨(start + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)
    let cOut := List.ofFn (hs ⟨(start + count + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)
    let pts := fun i =>
      aosSimPt F d ringW ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩
    let res := aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 idxs) ansList cInit (st, false)
    (res.2.2 = false ↔ (∀ i ∈ idxs, st.val.1 (pts i) = none) ∧ (idxs.map pts).Nodup) ∧
      (res.2.2 = false → res.1 = cOut ∧
        res.2.1 = idxs.foldl (fun s i =>
          aosTblInsert s (pts i) (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)) st) := by
  induction count generalizing start st with
  | zero => simp [aosChainStepFns, aosWalkPtsDet]
  | succ count ih =>
    have hstLt : start < m := by omega
    have hmem0 : start ∈ (List.range (count + 1)).map (start + ·) :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ count), Nat.add_zero start⟩
    have hresp0 := hresps start hmem0
    have hfin0 : (⟨start % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ⟨start, hstLt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hstLt)
    rw [hfin0] at hresp0
    have hpt := aosChainStepFns_eval_idx F d ringW ringElems hringW msg hs ss resps0
      ⟨start, hstLt⟩ hresp0
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, aosChainStepFns, aosWalkPtsDet, List.map_map, Function.comp_def,
      add_zero]
    rw [hpt]
    cases hlk : st.val.1 (aosSimPt F d ringW ringElems msg hs ss ⟨start, hstLt⟩) with
    | some _ =>
      have habs := aosWalkPtsDet_bad_absorb (aosChainStepFns F d ringW msg resps0
        ((List.range count).map fun x => start + x + 1))
        ((List.range count).map fun x => hs ⟨(start + x + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩)
        (List.ofFn (hs ⟨start, hstLt⟩)) st
      simp only [aosChainStepFns, List.map_map, Function.comp_def] at habs
      simp only [Option.isSome_some, ↓reduceIte, Bool.or_true, Nat.mod_eq_of_lt hstLt,
        Nat.succ_eq_add_one, ← Nat.add_assoc]
      rw [habs]
      simp only [Bool.true_eq_false, false_iff, not_and, List.mem_cons, forall_eq_or_imp]
      simp only [Nat.mod_eq_of_lt hstLt, hlk]
      simp
    | none =>
      have hnextC : (⟨start, hstLt⟩ : Fin m) = ⟨(start + 1 + m - 1) % m,
          Nat.mod_lt _ (NeZero.pos m)⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hstLt])
      have ih1 := ih (start + 1) (by omega) (fun i hi => by
        rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
        exact hresps _ (List.mem_map.mpr ⟨x + 1, List.mem_range.mpr (by
          have := List.mem_range.mp hx; omega), by omega⟩))
        (aosTblInsert st (aosSimPt F d ringW ringElems msg hs ss ⟨start, hstLt⟩)
          (hs ⟨start, hstLt⟩))
      rw [← hnextC] at ih1
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
        Nat.succ_eq_add_one, ← Nat.add_assoc, add_right_comm start 1] at ih1 ⊢
      simp only [aosChainStepFns, List.map_map, Function.comp_def, List.nodup_cons,
        List.mem_cons, forall_eq_or_imp, hlk, true_and, aosTblInsert_ne_lookup_none,
        List.foldl_cons, Nat.mod_eq_of_lt hstLt] at ih1 ⊢
      refine ⟨?_, fun hg => ih1.2 hg⟩
      rw [ih1.1]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun t ht => (h1 t ht).1, fun hmem => by
          rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
          exact (h1 (start + (x + 1)) (List.mem_map.mpr ⟨x, hx, rfl⟩)).2 heq.symm, h2⟩,
        fun ⟨h1, h2, h3⟩ => ⟨fun t ht => ⟨h1 t ht, fun heq => by
          rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
          exact h2 (List.mem_map.mpr ⟨x, hx, heq.symm⟩)⟩, h3⟩⟩

private lemma aosTblInsert_foldl_lookup_none {w : ℕ} {α : Type} (f : α → List Bool × BitString w)
    (l : List α) (st : AOSTblState w) (k : List Bool) :
    (l.foldl (fun s x => aosTblInsert s (f x).1 (f x).2) st).val.1 k = none ↔
      st.val.1 k = none ∧ k ∉ l.map (fun x => (f x).1) := by
  induction l generalizing st with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.map_cons, List.mem_cons, not_or, ih, aosTblInsert_ne_lookup_none]
    tauto

private def aosRotEquiv {m : ℕ} (π : Fin m) : Fin m ≃ Fin m where
  toFun t := ⟨(π.val + t.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩
  invFun i := ⟨(i.val + m - π.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩
  left_inv t := Fin.ext (by
    dsimp only
    have ht := t.isLt; have hp := π.isLt
    by_cases h : π.val + t.val < m
    · have hsum : π.val + t.val + m - π.val = t.val + m := by omega
      rw [Nat.mod_eq_of_lt h, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have hsub : (π.val + t.val) % m = π.val + t.val - m := by
        have hadd : π.val + t.val = (π.val + t.val - m) + m := by omega
        have hlt : π.val + t.val - m < m := by omega
        conv_lhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have hlt2 : π.val + t.val - m + m - π.val < m := by omega
      rw [hsub, Nat.mod_eq_of_lt hlt2]; omega)
  right_inv i := Fin.ext (by
    dsimp only
    have hi := i.isLt; have hp := π.isLt
    by_cases h : i.val < π.val
    · have hlt1 : i.val + m - π.val < m := by omega
      have hsum : π.val + (i.val + m - π.val) = i.val + m := by omega
      rw [Nat.mod_eq_of_lt hlt1, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hsub : (i.val + m - π.val) % m = i.val - π.val := by
        have hadd : i.val + m - π.val = (i.val - π.val) + m := by omega
        have hlt : i.val - π.val < m := by omega
        conv_lhs => rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have hlt2 : π.val + (i.val - π.val) < m := by omega
      rw [hsub, Nat.mod_eq_of_lt hlt2]; omega)

private def aosRespEquiv (q m : ℕ) (π : Fin m) (sk cPi : ZMod q) :
    (ZMod q × (Fin m → ZMod q)) ≃ (ZMod q × (Fin m → ZMod q)) where
  toFun p := (p.2 π, Function.update p.2 π (p.1 + cPi * sk))
  invFun p := (p.2 π - cPi * sk, Function.update p.2 π p.1)
  left_inv p := Prod.ext (by simp) (by ext i; by_cases hi : i = π <;> simp [hi])
  right_inv p := Prod.ext (by simp) (by ext i; by_cases hi : i = π <;> simp [hi])

private lemma aosRotEquiv_take_drop {w m : ℕ} (π : Fin m) (hs : Fin m → BitString w) :
    let tailLen := m - 1 - π.val
    let hVec : Fin ((1 + tailLen) + π.val) → BitString w :=
      fun t => hs (aosRotEquiv π ⟨t.val, by omega⟩)
    (List.ofFn hVec).take (1 + tailLen) =
        hs π :: ((List.range tailLen).map (π.val + 1 + ·)).map
          (fun i => hs ⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩) ∧
      (List.ofFn hVec).drop (1 + tailLen) =
        ((List.range π.val).map (0 + ·)).map
          (fun i => hs ⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩) := by
  have hp := π.isLt
  constructor
  · refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    cases i with
    | zero => simp [aosRotEquiv, Nat.mod_eq_of_lt hp]
    | succ k =>
      have hk : k < m - 1 - π.val := by
        simpa [List.length_cons, List.length_map, List.length_range] using hi2
      simp only [List.getElem_take, List.getElem_ofFn, List.getElem_cons_succ, List.getElem_map,
        List.getElem_range]
      refine congrArg hs (Fin.ext ?_); dsimp only [aosRotEquiv, Equiv.coe_fn_mk]
      have hlt1 : π.val + (k + 1) < m := by omega
      have hlt2 : π.val + 1 + k < m := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
  · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < π.val := by simpa using hi2
    simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    refine congrArg hs (Fin.ext ?_)
    dsimp only [aosRotEquiv, Equiv.coe_fn_mk]; simp only [Nat.zero_add]
    have hsum : π.val + (1 + (m - 1 - π.val) + i) = m + i := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (lt_trans hi hp)]

private lemma aosDetPack_rotIdxs_perm {m : ℕ} (π : Fin m) :
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let headIdxs := (List.range π.val).map (0 + ·)
    (π :: (tailIdxs ++ headIdxs).map
      (fun i => (⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩ : Fin m))).Perm
      (List.finRange m) := by
  intro tailIdxs headIdxs
  have hp := π.isLt
  have hlist : (π :: (tailIdxs ++ headIdxs).map
      (fun i => (⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt π.isLt)⟩ : Fin m))) =
      List.ofFn (aosRotEquiv π) := by
    refine List.ext_getElem (by simp [tailIdxs, headIdxs]; omega) fun i hi1 hi2 => ?_
    cases i with
    | zero => simp [aosRotEquiv, Nat.mod_eq_of_lt hp]
    | succ k =>
      have hklt : k < (m - 1 - π.val) + π.val := by
        simpa [tailIdxs, headIdxs] using hi1
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn]
      by_cases hk : k < m - 1 - π.val
      · have htl : k < tailIdxs.length := by simpa [tailIdxs] using hk
        rw [List.getElem_append_left htl]
        ext; dsimp [aosRotEquiv, Equiv.coe_fn_mk, tailIdxs]
        simp only [List.getElem_map, List.getElem_range]
        have hlt1 : π.val + 1 + k < m := by omega
        have hlt2 : π.val + (k + 1) < m := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
      · have htl : ¬(k < tailIdxs.length) := by simpa [tailIdxs] using hk
        rw [List.getElem_append_right (Nat.le_of_not_lt htl)]
        ext; simp only [aosRotEquiv, Equiv.coe_fn_mk, tailIdxs, headIdxs, List.getElem_map,
          List.getElem_range, List.length_map, List.length_range, Nat.zero_add]
        have hsum : π.val + (k + 1) = m + (k - (m - 1 - π.val)) := by omega
        have hlt3 : k - (m - 1 - π.val) < m := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt3]
  rw [hlist]
  refine List.perm_iff_count.mpr fun x => ?_
  have hcard : (Finset.univ.filter fun i : Fin m => aosRotEquiv π i = x).card = 1 :=
    Finset.card_eq_one.mpr ⟨(aosRotEquiv π).symm x, Finset.ext fun y => by
      simp [← Equiv.eq_symm_apply]⟩
  simp [List.count_ofFn, List.count_finRange, hcard]

private lemma aosDetPack_badS_iff {w m : ℕ} (st : AOSTblState w) (pts : Fin m → List Bool) :
    aosSimBad st pts = false ↔
      (∀ i : Fin m, st.val.1 (pts i) = none) ∧ Function.Injective pts := by
  have hnone : ∀ o : Option (BitString w), ¬o.isSome = true ↔ o = none :=
    fun o => by cases o <;> simp
  simp only [aosSimBad, Bool.or_eq_false_eq_eq_false_and_eq_false, decide_eq_false_iff_not,
    not_exists, hnone, not_and]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i j hij => by_contra fun hne => h2 i j hne hij⟩,
    fun ⟨h1, hinj⟩ => ⟨h1, fun i j hne hij => hne (hinj hij)⟩⟩

private lemma aosDetPack_good_iff {w m : ℕ} [NeZero m] (π : Fin m) (st : AOSTblState w)
    (hs : Fin m → BitString w) (pts : Fin m → List Bool)
    (hlk0 : st.val.1 (pts π) = none)
    (h1 : ∀ i ∈ (List.range (m - 1 - π.val)).map (π.val + 1 + ·),
      (aosTblInsert st (pts π) (hs π)).val.1
        (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none)
    (hnd1 : (((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).map
      fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup) :
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let headIdxs := (List.range π.val).map (0 + ·)
    let st1 := tailIdxs.foldl (fun s i =>
      aosTblInsert s (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
        (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)) (aosTblInsert st (pts π) (hs π))
    ((∀ i ∈ headIdxs, st1.val.1 (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none) ∧
        (headIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup) ↔
      aosSimBad st pts = false := by
  intro tailIdxs headIdxs st1
  have hperm := ((aosDetPack_rotIdxs_perm π).map pts).nodup_iff
  have hfr : (List.finRange m).map pts = List.ofFn pts :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hfr] at hperm
  have hst1_none : ∀ j, st1.val.1 (pts ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none ↔
      (st.val.1 (pts ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none ∧
        pts π ≠ pts ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩) ∧
        pts ⟨j % m, Nat.mod_lt _ (NeZero.pos m)⟩ ∉
          tailIdxs.map (fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) := fun j => by
    dsimp only [st1]
    rw [aosTblInsert_foldl_lookup_none (f := fun i => (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩,
      hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)), aosTblInsert_ne_lookup_none]
  have hpermNodup : (List.ofFn pts).Nodup ↔
      pts π ∉ (tailIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) ++
        (headIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) ∧
      (tailIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup ∧
      (headIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup ∧
      ∀ a ∈ tailIdxs.map (fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩),
        ∀ b ∈ headIdxs.map (fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩), a ≠ b := by
    rw [← hperm]
    simp only [tailIdxs, headIdxs, List.map_cons, List.nodup_cons, List.map_append,
      List.nodup_append, List.map_map, Function.comp_def]
  rw [aosDetPack_badS_iff, ← List.nodup_ofFn, hpermNodup]
  constructor
  · rintro ⟨hnone, hnd2⟩
    refine ⟨fun i => ?_, ?_, hnd1, hnd2, ?_⟩
    · have hfin : (⟨i.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      by_cases hiπ : i = π
      · subst hiπ; exact hlk0
      · have hmem : i.val ∈ tailIdxs ∨ i.val ∈ headIdxs := by
          simp only [tailIdxs, headIdxs, List.mem_map, List.mem_range]
          rcases lt_trichotomy i.val π.val with h | h | h
          · exact Or.inr ⟨i.val, h, Nat.zero_add _⟩
          · exact absurd (Fin.ext h) hiπ
          · exact Or.inl ⟨i.val - π.val - 1, by omega, by omega⟩
        rcases hmem with ht | hh
        · rw [← hfin]; exact (aosTblInsert_ne_lookup_none st (pts π) _ (hs π)).mp (h1 i.val ht) |>.1
        · rw [← hfin]; exact ((hst1_none i.val).mp (hnone i.val hh)).1.1
    · simp only [List.mem_append, List.mem_map]
      rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
      · exact ((aosTblInsert_ne_lookup_none st (pts π) _ (hs π)).mp (h1 k hk)).2 heq.symm
      · exact ((hst1_none k).mp (hnone k hk)).1.2 heq.symm
    · intro a ha b hb heq
      rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
      exact ((hst1_none j).mp (hnone j hj)).2 (heq ▸ ha)
  · rintro ⟨hall, hpiMem, -, hnd2', hdisj⟩
    simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hpiMem
    refine ⟨fun j hj => (hst1_none j).mpr ⟨⟨hall _, fun heq => hpiMem.2 j hj heq.symm⟩, ?_⟩,
      hnd2'⟩
    intro hmem
    exact hdisj _ hmem _ (List.mem_map.mpr ⟨j, hj, rfl⟩) rfl

private lemma aosDetPack_bad_of_fail1 {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (hs : Fin m → BitString w) (ss : Fin m → ZMod (F.order d))
    (hfail : ¬(∀ i ∈ (List.range (m - 1 - π.val)).map (π.val + 1 + ·),
      (aosTblInsert st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss π) (hs π)).val.1
        (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none) ∨
      ¬(((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).map fun i =>
        aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup) :
    aosSimBad st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
      ringElems msg hs ss) = true := by
  let ringW := List.ofFn fun j => F.encode d (ringElems j)
  let pts := aosSimPt F d ringW ringElems msg hs ss
  let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
  by_contra hbf
  have hspec := (aosDetPack_badS_iff st pts).mp (Bool.eq_false_of_not_eq_true hbf)
  have h1 : ∀ i ∈ tailIdxs, (aosTblInsert st (pts π) (hs π)).val.1
      (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none := fun i hi => by
    rw [aosTblInsert_ne_lookup_none]
    refine ⟨hspec.1 _, fun heq => ?_⟩
    have him : i < m := by simp only [tailIdxs, List.mem_map, List.mem_range] at hi; omega
    have hfin : (⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = π := hspec.2 heq.symm
    have hv : i % m = π.val := congrArg Fin.val hfin
    rw [Nat.mod_eq_of_lt him] at hv
    simp only [tailIdxs, List.mem_map, List.mem_range] at hi; omega
  have hnd : (tailIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup := by
    have hperm := ((aosDetPack_rotIdxs_perm π).map pts).nodup_iff.mpr
      ((List.nodup_finRange m).map hspec.2)
    simp only [List.map_cons, List.nodup_cons, List.map_append, List.nodup_append] at hperm
    simpa only [tailIdxs, List.map_map, Function.comp_def] using hperm.2.1
  rcases hfail with hf | hf <;> exact hf (by first | exact h1 | exact hnd)

private lemma aosDetPack_resps_eq {d : F.Desc} {w m : ℕ} [NeZero m]
    (_ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (π : Fin m) (hs : Fin m → BitString w) (sUnused : ZMod (F.order d))
    (ss : Fin m → ZMod (F.order d)) :
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let cPi := aosSimChallengeIn F d hs π
    let r : ZMod (F.order d) := ss π - cPi * sks π
    let resps0 := List.ofFn fun i : Fin m => (Function.update ss π sUnused i).val.bits
    let sPi := F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits,
      List.ofFn (hs ⟨(π.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩))
    let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
    resps = List.ofFn fun i => F.encScalar d (ss i) := by
  intro skWords cPi r resps0 sPi resps
  refine List.ext_getElem (by simp [resps, resps0]) fun i hi1 _ => ?_
  have him : i < m := by simpa [resps, resps0] using hi1
  simp only [resps, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add]
  by_cases hip : i = π.val
  · subst hip
    simp only [beq_self_eq_true, ↓reduceIte, sPi, skWords, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, π.isLt, ↓reduceDIte, Option.getD_some,
      PrimeOrderGroupFamily.schnorrRespondBits, PrimeOrderGroupFamily.encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits]
    congr 1; rw [← ZMod.val_natCast (n := F.order d)]
    simp [r, cPi, aosSimChallengeIn]
  · simp only [beq_false_of_ne hip, Bool.false_eq_true, ↓reduceIte, resps0, List.getElem_ofFn,
      Function.update_of_ne (show (⟨i, him⟩ : Fin m) ≠ π from fun h => hip (congrArg Fin.val h)),
      PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply]

private lemma aosDetPack_eq_simPack_good_core {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (msg : List Bool) (π : Fin m) (st : AOSTblState w) (hs : Fin m → BitString w)
    (sUnused : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d))
    (c1 c2 : List Bool) (st1 st2 : AOSTblState w)
    (hc1 : c1 = List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩))
    (hc2 : c2 = List.ofFn (hs ⟨(π.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩))
    (hst1 : st1 = ((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).foldl (fun s i =>
      aosTblInsert s (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs
        ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩))
      (aosTblInsert st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs
        ss π) (hs π)))
    (hst2 : st2 = ((List.range π.val).map (0 + ·)).foldl (fun s i =>
      aosTblInsert s (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs
        ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)) st1)
    (hinj : Function.Injective
      (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss)) :
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let r : ZMod (F.order d) := ss π - aosSimChallengeIn F d hs π * sks π
    let ss0 := Function.update ss π sUnused
    let resps0 := List.ofFn fun i : Fin m => (ss0 i).val.bits
    let sPi := F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, c2)
    let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
    (encAOSRingSigWord ⟨c1, resps⟩, st2) =
      (encAOSRingSigWord ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
        List.ofFn fun i => F.encScalar d (ss i)⟩,
        (List.finRange m).foldl (fun s i => aosTblInsert s
          (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss i)
          (hs i)) st) := by
  intro skWords r ss0 resps0 sPi resps
  have hresps_eq : resps = List.ofFn fun i : Fin m => F.encScalar d (ss i) := by
    dsimp only [resps, sPi]; rw [hc2]; exact aosDetPack_resps_eq F ringElems sks π hs sUnused ss
  have hst_eq : st2 = (List.finRange m).foldl (fun s i => aosTblInsert s
      (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss i)
      (hs i)) st := by
    rw [hst2, hst1]
    have hnd : ((List.finRange m).map (aosSimPt F d
        (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss)).Nodup := by
      have hfr : (List.finRange m).map (aosSimPt F d
            (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss) =
          List.ofFn (aosSimPt F d
            (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss) :=
        List.ext_getElem (by simp) fun i hi _ => by simp
      rw [hfr]; exact List.nodup_ofFn.mpr hinj
    have hperm := (aosDetPack_rotIdxs_perm π).symm
    have hfr : (List.finRange m).map
        (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss) =
        List.ofFn
          (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss) :=
      List.ext_getElem (by simp) fun i hi _ => by simp
    have hndRot : ((π :: ((List.range (m - 1 - π.val)).map (π.val + 1 + ·) ++
        (List.range π.val).map (0 + ·)).map fun i =>
          (⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m)).map
        (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss)).Nodup :=
      (hperm.map _).nodup_iff.mp (hfr ▸ hnd)
    simpa [List.foldl_cons, List.foldl_append, List.foldl_map] using
      (aosTblInsert_foldl_perm (fun i : Fin m =>
        (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j)) ringElems msg hs ss i, hs i))
        hperm hnd st).symm
  exact Prod.ext (congrArg encAOSRingSigWord (by simp [hc1, hresps_eq])) hst_eq

private lemma aosDetPack_eq_simPack_good_branch {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (msg : List Bool) (π : Fin m) (st : AOSTblState w) (hs : Fin m → BitString w)
    (sUnused : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d))
    (hresps_ne : ∀ i, i ∈ (List.range π.val).map (0 + ·) →
      (List.ofFn fun j : Fin m => (Function.update ss π sUnused j).val.bits).getD i [] =
        (ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).val.bits)
    (r1 : List Bool × AOSTblState w × Bool)
    (r2 : List Bool × AOSTblState w × Bool)
    (hlk0' : st.val.1 (aosSimPt F d (List.ofFn fun i => F.encode d (ringElems i))
      ringElems msg hs ss π) = none)
    (h1b : r1.2.2 = false)
    (h1spec : (∀ i ∈ (List.range (m - 1 - π.val)).map (π.val + 1 + ·),
        (aosTblInsert st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss π) (hs π)).val.1
          (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
            ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none) ∧
      (((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).map fun i =>
        aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
          ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup)
    (hc1 : r1.1 = List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩))
    (hst1 : r1.2.1 = ((List.range (m - 1 - π.val)).map (π.val + 1 + ·)).foldl
      (fun s i => aosTblInsert s (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
        ringElems msg hs ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
        (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩))
      (aosTblInsert st (aosSimPt F d (List.ofFn fun j => F.encode d (ringElems j))
        ringElems msg hs ss π) (hs π)))
    (hr2_eq : r2 = aosWalkPtsDet
      (aosChainStepFns F d (List.ofFn fun i => F.encode d (ringElems i)) msg
        (List.ofFn fun i : Fin m => (Function.update ss π sUnused i).val.bits)
        ((List.range π.val).map (0 + ·)))
      (((List.range π.val).map (0 + ·)).map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
      r1.1 r1.2) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let cPi := aosSimChallengeIn F d hs π
    let r : ZMod (F.order d) := ss π - cPi * sks π
    let resps0 := List.ofFn fun i : Fin m => (Function.update ss π sUnused i).val.bits
    let sPi := F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1)
    let sigI := encAOSRingSigWord
      ⟨r1.1, resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s⟩
    let pts := aosSimPt F d ringW ringElems msg hs ss
    let stS := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st
    let sigS := encAOSRingSigWord
      ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
        List.ofFn fun i => F.encScalar d (ss i)⟩
    (r2.2.2 = false → (sigI, r2.2.1) = (sigS, stS)) ∧ (r2.2.2 = aosSimBad st pts) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hmPos := NeZero.pos m
  let ringW := List.ofFn fun i => F.encode d (ringElems i)
  let resps0 := List.ofFn fun i : Fin m => (Function.update ss π sUnused i).val.bits
  let headIdxs := (List.range π.val).map (0 + ·)
  let pts := aosSimPt F d ringW ringElems msg hs ss
  have hmodC : (0 + m - 1) % m = m - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hmodD : (0 + π.val + m - 1) % m = (π.val + m - 1) % m := by rw [Nat.zero_add]
  have hmodM1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (Nat.sub_lt hmPos Nat.zero_lt_one)
  have hsp2 := aosWalkPtsDet_chain_spec F d ringW ringElems rfl msg hs ss resps0
    π.val 0 (by simp) hresps_ne r1.2.1
  have hsp2' :
      (r2.2.2 = false ↔
        (∀ i ∈ headIdxs, r1.2.1.val.1 (pts ⟨i % m, Nat.mod_lt _ hmPos⟩) = none) ∧
        (headIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ hmPos⟩).Nodup) ∧
      (r2.2.2 = false →
        r2.1 = List.ofFn (hs ⟨(π.val + m - 1) % m, Nat.mod_lt _ hmPos⟩) ∧
        r2.2.1 = headIdxs.foldl (fun s i => aosTblInsert s
          (pts ⟨i % m, Nat.mod_lt _ hmPos⟩) (hs ⟨i % m, Nat.mod_lt _ hmPos⟩)) r1.2.1) := by
    obtain ⟨st1, b1, hr1_pair⟩ : ∃ st1 b1, r1.2 = (st1, b1) := ⟨r1.2.1, r1.2.2, rfl⟩
    have hb1 : b1 = false := by rw [← h1b, hr1_pair]
    subst hb1
    simpa only [hr2_eq, headIdxs, List.map_map, Function.comp_def, Nat.zero_add,
      hc1, hmodC, hmodD, hmodM1, hr1_pair, List.mem_map, List.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using hsp2
  have hgood : r2.2.2 = false ↔ aosSimBad st pts = false :=
    hsp2'.1.trans (hst1 ▸ aosDetPack_good_iff π st hs pts hlk0' h1spec.1 h1spec.2)
  refine ⟨fun hr2 => ?_, Bool.eq_iff_iff.mpr (by simpa using hgood)⟩
  obtain ⟨hc2, hst2⟩ := hsp2'.2 hr2
  exact aosDetPack_eq_simPack_good_core F ringElems sks msg π st hs sUnused ss
    r1.1 r2.1 r1.2.1 r2.2.1 hc1 hc2 hst1 hst2 ((aosDetPack_badS_iff st pts).mp (hgood.mp hr2)).2

private lemma aosDetPack_eq_simPack_hr1 {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (hs : Fin m → BitString w) (sUnused : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let cPi := aosSimChallengeIn F d hs π
    let r : ZMod (F.order d) := ss π - cPi * sks π
    let ss0 : Fin m → ZMod (F.order d) := Function.update ss π sUnused
    let resps0 := List.ofFn fun i : Fin m => (ss0 i).val.bits
    let pt0 := encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let headIdxs := (List.range π.val).map (0 + ·)
    let fs₁ := (fun _ => pt0) :: aosChainStepFns F d ringW msg resps0 tailIdxs
    let fs₂ := aosChainStepFns F d ringW msg resps0 headIdxs
    let hVec : Fin (fs₁.length + fs₂.length) → BitString w :=
      fun t => hs (aosRotEquiv π ⟨t.val, by
        have ht := t.isLt; have := π.isLt
        simp only [fs₁, fs₂, tailIdxs, headIdxs, aosChainStepFns, List.length_cons,
          List.length_map, List.length_range] at ht
        omega⟩)
    let r1 := aosWalkPtsDet fs₁ ((List.ofFn hVec).take fs₁.length) [] (st, false)
    let r2 := aosWalkPtsDet fs₂ ((List.ofFn hVec).drop fs₁.length) r1.1 r1.2
    let pts := aosSimPt F d ringW ringElems msg hs ss
    (r1 = if (st.val.1 (pts π)).isSome then
        aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
          (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
          (List.ofFn (hs π)) (st, true)
      else aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
        (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (List.ofFn (hs π))
        (aosTblInsert st (pts π) (hs π), false)) ∧
    (r2 = aosWalkPtsDet fs₂
      (headIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) r1.1 r1.2) := by
  intro ringW cPi r ss0 resps0 pt0 tailIdxs headIdxs fs₁ fs₂ hVec r1 r2 pts
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hpt0 : pt0 = pts π := by
    have hc : F.schnorrCommitBits (d, r.val.bits) = F.encode d (r • F.generator d) := by
      simpa [PrimeOrderGroupFamily.encScalar] using F.schnorrCommitBits_encScalar d r
    simp only [pt0, pts, aosSimPt, hc, hkeys π]; congr 2; congr 1
    dsimp only [r]; rw [sub_smul, mul_smul]
  have htd := aosRotEquiv_take_drop π hs
  have hlen1 : fs₁.length = 1 + (m - 1 - π.val) := by
    simp only [fs₁, tailIdxs, aosChainStepFns, List.length_cons, List.length_map, List.length_range]
    omega
  have hvecEq : List.ofFn hVec =
      List.ofFn (fun t : Fin ((1 + (m - 1 - π.val)) + π.val) =>
        hs (aosRotEquiv π ⟨t.val, by omega⟩)) :=
    List.ext_getElem (by
        simp only [List.length_ofFn, fs₁, fs₂, tailIdxs, headIdxs, aosChainStepFns,
          List.length_cons, List.length_map, List.length_range]
        omega)
      fun i hi1 hi2 => by simp [hVec]
  refine ⟨?_, by dsimp only [r2]; rw [hvecEq, hlen1, htd.2]⟩
  dsimp only [r1, fs₁]
  rw [hvecEq, hlen1, htd.1, aosWalkPtsDet, hpt0]
  cases h : (st.val.1 (pts π)).isSome <;> simp [h, tailIdxs]

private lemma aosDetPack_hsp1 {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (msg : List Bool) (π : Fin m)
    (st : AOSTblState w) (hs : Fin m → BitString w) (sUnused : ZMod (F.order d))
    (ss : Fin m → ZMod (F.order d))
    (hresps_ne : ∀ i, i ∈ (List.range (m - 1 - π.val)).map (π.val + 1 + ·) →
      (List.ofFn fun j : Fin m => (Function.update ss π sUnused j).val.bits).getD i [] =
        (ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).val.bits) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let resps0 := List.ofFn fun j : Fin m => (Function.update ss π sUnused j).val.bits
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let pts := aosSimPt F d ringW ringElems msg hs ss
    let r1 := aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
      (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (List.ofFn (hs π))
      (aosTblInsert st (pts π) (hs π), false)
    (r1.2.2 = false ↔
      (∀ i ∈ tailIdxs, (aosTblInsert st (pts π) (hs π)).val.1
        (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) = none) ∧
      (tailIdxs.map fun i => pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).Nodup) ∧
    (r1.2.2 = false →
      r1.1 = List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩) ∧
      r1.2.1 = tailIdxs.foldl (fun s i => aosTblInsert s
        (pts ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩))
        (aosTblInsert st (pts π) (hs π))) := by
  intro ringW resps0 tailIdxs pts r1
  have hmPos := NeZero.pos m; have hpLt := π.isLt
  have hmodA : (π.val + 1 + (m - 1 - π.val) + m - 1) % m = m - 1 := by
    rw [show π.val + 1 + (m - 1 - π.val) + m - 1 = m + (m - 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmodB : (π.val + 1 + m - 1) % m = π.val := by
    rw [show π.val + 1 + m - 1 = m + π.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hpLt]
  have hsp1 := aosWalkPtsDet_chain_spec F d ringW ringElems rfl msg hs ss resps0
    (m - 1 - π.val) (π.val + 1) (by omega) hresps_ne (aosTblInsert st (pts π) (hs π))
  simpa only [r1, tailIdxs, List.map_map, Function.comp_def, Nat.mod_eq_of_lt hpLt,
    hmodA, hmodB, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] using hsp1

private lemma aosDetPack_eq_simPack {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (hs : Fin m → BitString w) (sUnused : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let cPi := aosSimChallengeIn F d hs π
    let r : ZMod (F.order d) := ss π - cPi * sks π
    let ss0 : Fin m → ZMod (F.order d) := Function.update ss π sUnused
    let resps0 := List.ofFn fun i : Fin m => (ss0 i).val.bits
    let pt0 := encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩
    let tailIdxs := (List.range (m - 1 - π.val)).map (π.val + 1 + ·)
    let headIdxs := (List.range π.val).map (0 + ·)
    let fs₁ := (fun _ => pt0) :: aosChainStepFns F d ringW msg resps0 tailIdxs
    let fs₂ := aosChainStepFns F d ringW msg resps0 headIdxs
    let hVec : Fin (fs₁.length + fs₂.length) → BitString w :=
      fun t => hs (aosRotEquiv π ⟨t.val, by
        have ht := t.isLt; have := π.isLt
        simp only [fs₁, fs₂, tailIdxs, headIdxs, aosChainStepFns, List.length_cons,
          List.length_map, List.length_range] at ht
        omega⟩)
    let r1 := aosWalkPtsDet fs₁ ((List.ofFn hVec).take fs₁.length) [] (st, false)
    let r2 := aosWalkPtsDet fs₂ ((List.ofFn hVec).drop fs₁.length) r1.1 r1.2
    let sPi := F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1)
    let resps := resps0.zipIdx.map fun (s, i) => if i == π.val then sPi else s
    let sigI := encAOSRingSigWord ⟨r1.1, resps⟩
    let pts := aosSimPt F d ringW ringElems msg hs ss
    let badS := aosSimBad st pts
    let stS := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st
    let c0S := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
    let sigS := encAOSRingSigWord ⟨c0S, List.ofFn fun i => F.encScalar d (ss i)⟩
    (r2.2.2 = false → (sigI, r2.2.1) = (sigS, stS)) ∧ (r2.2.2 = badS) := by
  intro ringW skWords cPi r ss0 resps0 pt0 tailIdxs headIdxs fs₁ fs₂ hVec r1 r2 sPi resps
    sigI pts badS stS c0S sigS
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hresps_ne : ∀ i, i ∈ tailIdxs ∨ i ∈ headIdxs →
      resps0.getD i [] = (ss ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩).val.bits := fun i hi => by
    have him : i < m := by
      rcases hi with h | h <;>
        simp only [tailIdxs, headIdxs, List.mem_map, List.mem_range] at h <;> omega
    have hne : (⟨i, him⟩ : Fin m) ≠ π := fun heq => by
      have hv : i = π.val := congrArg Fin.val heq
      rcases hi with h | h <;>
        simp only [tailIdxs, headIdxs, List.mem_map, List.mem_range] at h <;> omega
    simp only [resps0, List.getD_eq_getElem?_getD, List.getElem?_ofFn, him, ↓reduceDIte,
      Option.getD_some, ss0, Function.update_of_ne hne]
    exact congrArg (fun k => (ss k).val.bits) (Fin.ext (by simp [Nat.mod_eq_of_lt him]))
  obtain ⟨hr1_eq, hr2_eq⟩ := aosDetPack_eq_simPack_hr1 F ringElems sks hkeys msg π st hs sUnused ss
  have hr1_eq' : r1 = if (st.val.1 (pts π)).isSome then
      aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
        (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩)
        (List.ofFn (hs π)) (st, true)
    else aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
      (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (List.ofFn (hs π))
      (aosTblInsert st (pts π) (hs π), false) := hr1_eq
  have hr2_eq' : r2 = aosWalkPtsDet fs₂
      (headIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) r1.1 r1.2 := hr2_eq
  cases hlk0 : (st.val.1 (pts π)).isSome
  · have hlk0' : st.val.1 (pts π) = none := by cases h : st.val.1 (pts π) <;> simp_all
    have hr1_val : r1 = aosWalkPtsDet (aosChainStepFns F d ringW msg resps0 tailIdxs)
        (tailIdxs.map fun i => hs ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩) (List.ofFn (hs π))
        (aosTblInsert st (pts π) (hs π), false) := by
      rw [hr1_eq', hlk0, ite_eq_right_of_eq_false _ _ (by simp)]
    have hsp1' := aosDetPack_hsp1 F ringElems msg π st hs sUnused ss
      (fun i hi => hresps_ne i (Or.inl hi))
    dsimp only at hsp1'; rw [← hr1_val] at hsp1'
    by_cases h1b : r1.2.2 = false
    · have h1spec := hsp1'.1.mp h1b; obtain ⟨hc1, hst1⟩ := hsp1'.2 h1b
      exact aosDetPack_eq_simPack_good_branch F ringElems sks msg π st hs sUnused ss
        (fun i hi => hresps_ne i (Or.inr hi)) r1 r2 hlk0' h1b h1spec hc1 hst1 hr2_eq'
    · have hr1p : r1.2 = (r1.2.1, true) := Prod.ext rfl (Bool.eq_true_of_not_eq_false h1b)
      have hr2t : r2.2.2 = true := by
        dsimp only [r2]; rw [hr1p]
        exact aosWalkPtsDet_bad_absorb fs₂ (List.drop fs₁.length (List.ofFn hVec)) r1.1 r1.2.1
      have hbadS : badS = true := aosDetPack_bad_of_fail1 F ringElems msg π st hs ss
        (not_and_or.mp fun h => h1b (hsp1'.1.mpr h))
      exact ⟨fun h => absurd h (by simp [hr2t]), hr2t.trans hbadS.symm⟩
  · have hr1t : r1.2.2 = true := by
      rw [hr1_eq', hlk0, ite_eq_left_of_eq_true _ _ (by simp)]
      exact aosWalkPtsDet_bad_absorb _ _ _ st
    have hr1p : r1.2 = (r1.2.1, true) := Prod.ext rfl hr1t
    have hr2t : r2.2.2 = true := by
      dsimp only [r2]; rw [hr1p]
      exact aosWalkPtsDet_bad_absorb fs₂ (List.drop fs₁.length (List.ofFn hVec)) r1.1 r1.2.1
    exact ⟨fun h => absurd h (by simp [hr2t]),
      hr2t.trans (Eq.symm (by
        simp only [badS, aosSimBad, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl ⟨π, hlk0⟩))⟩

private lemma pmf_map_apply_tsum {α β : Type*} [DecidableEq β] (p : PMF α) (f : α → β) (y : β) :
    (p.map f) y = ∑' x : α, p x * if f x = y then 1 else 0 := by
  rw [PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases h : f x = y <;> simp [h, Ne.symm]

private lemma aosDetPack_eq_simPack_iff {w : ℕ} {α : Type} {aOut : α} {stOut : AOSTblState w}
    {sigI sigS : α} {stI stS : AOSTblState w} {bI bS : Bool}
    (h : (bI = false → (sigI, stI) = (sigS, stS)) ∧ bI = bS) :
    (sigI, stI, bI) = (aOut, stOut, false) ↔ (sigS, stS, bS) = (aOut, stOut, false) := by
  rcases h with ⟨hg, hb⟩
  constructor <;> rintro h'
  · rcases Prod.mk.inj h' with ⟨rfl, h''⟩; rcases Prod.mk.inj h'' with ⟨rfl, h0⟩
    have hst := hg h0; cases Prod.mk.inj hst with | intro hs1 hs2 => simp [hs1, hs2, ← hb, h0]
  · rcases Prod.mk.inj h' with ⟨rfl, h''⟩; rcases Prod.mk.inj h'' with ⟨rfl, h0⟩
    have hst := hg (hb ▸ h0); cases Prod.mk.inj hst with | intro hs1 hs2 => simp [hs1, hs2, hb, h0]

open Classical in
private lemma aosIdealTblKernel_eq_sim_rot {d : F.Desc} {w m : ℕ}
    (ringW skWords : List (List Bool)) (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w)
    (r : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) :
    let uHS := PMF.uniformOfFintype (Fin m → BitString w)
    let fs₁ := (fun _ => encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩) ::
      aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
        ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))
    let fs₂ := aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
      ((List.range π.val).map (0 + ·))
    ((PMF.uniformOfFintype (Fin (fs₁.length + fs₂.length) → BitString w)).map fun hs =>
        let hL := (List.ofFn hs).take fs₁.length
        let hR := (List.ofFn hs).drop fs₁.length
        let r1 := aosWalkPtsDet fs₁ hL [] (st, false)
        let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
        (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
          fun (s, i) => if i == π.val then
            F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
          r2.2)) (aOut, stOut, false) =
      ∑' hs : Fin m → BitString w, uHS hs * if
        (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
         let hL := rotHs.take (1 + (m - 1 - π.val))
         let hR := rotHs.drop (1 + (m - 1 - π.val))
         let r1 := aosWalkPtsDet fs₁ hL [] (st, false)
         let r2 := aosWalkPtsDet fs₂ hR r1.1 r1.2
         (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
           fun (s, i) => if i == π.val then
             F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
           r2.2)) = (aOut, stOut, false) then 1 else 0 := by
  intro uHS fs₁ fs₂
  have hlenWalk : fs₁.length + fs₂.length = (1 + (m - 1 - π.val)) + π.val := by
    simp [fs₁, fs₂, aosChainStepFns]; omega
  have hmEq : m = fs₁.length + fs₂.length := by rw [hlenWalk]; omega
  let eF : (Fin m → BitString w) ≃ (Fin (fs₁.length + fs₂.length) → BitString w) :=
    Equiv.piCongrLeft' (fun _ => BitString w) ((aosRotEquiv π).symm.trans (finCongr hmEq))
  have hlen1 : fs₁.length = 1 + (m - 1 - π.val) := by
    simp only [fs₁, aosChainStepFns, List.length_cons, List.length_map, List.length_range]; omega
  have hrot : ∀ hs : Fin m → BitString w, List.ofFn (eF hs) =
      List.ofFn fun i : Fin m => hs (aosRotEquiv π i) := fun hs =>
    List.ext_getElem (by simp only [List.length_ofFn, hlenWalk]; omega) fun i hi _ => by
      simp only [List.getElem_ofFn, eF, Equiv.piCongrLeft'_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, finCongr_symm]; rfl
  rw [← Probability.PMF.uniformOfFintype_map_equiv eF, PMF.map_comp, pmf_map_apply_tsum]
  simp only [Function.comp_def]
  refine tsum_congr fun hs => congrArg (uHS hs * ·) ?_
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  rw [hrot hs, hlen1]

open Classical in
private lemma aosIdealTblKernel_eq_sim_reparam {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w) (hs : Fin m → BitString w) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    let uQ := PMF.uniformOfFintype (ZMod (F.order d))
    let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
    let uHS := PMF.uniformOfFintype (Fin m → BitString w)
    let fs₁ := fun (r : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) =>
      (fun _ => encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩) ::
        aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
          ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))
    let fs₂ := fun (ss : Fin m → ZMod (F.order d)) =>
      aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
        ((List.range π.val).map (0 + ·))
    (∑' r : ZMod (F.order d), ∑' ss : Fin m → ZMod (F.order d), uQ r * (uSS ss * (uHS hs * if
        (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
         let hL := rotHs.take (1 + (m - 1 - π.val))
         let hR := rotHs.drop (1 + (m - 1 - π.val))
         let r1 := aosWalkPtsDet (fs₁ r ss) hL [] (st, false)
         let r2 := aosWalkPtsDet (fs₂ ss) hR r1.1 r1.2
         (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
           fun (s, i) => if i == π.val then
             F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
           r2.2)) = (aOut, stOut, false) then 1 else 0))) =
      ∑' ss' : Fin m → ZMod (F.order d), uSS ss' * (uHS hs * if
        (encAOSRingSigWord
          ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
            List.ofFn fun i => F.encScalar d (ss' i)⟩,
          (List.finRange m).foldl (fun s i => aosTblInsert s
            (aosSimPt F d ringW ringElems msg hs ss' i) (hs i)) st,
          aosSimBad st (aosSimPt F d ringW ringElems msg hs ss')) =
            (aOut, stOut, false) then 1 else 0) := by
  classical
  intro ringW skWords uQ uSS uHS fs₁ fs₂
  simp only [tsum_eq_sum (s := Finset.univ) fun _ h => absurd (Finset.mem_univ _) h]
  refine (Fintype.sum_prod_type (fun p : ZMod (F.order d) × (Fin m → ZMod (F.order d)) =>
    uQ p.1 * (uSS p.2 * (uHS hs * if
      (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
       let hL := rotHs.take (1 + (m - 1 - π.val))
       let hR := rotHs.drop (1 + (m - 1 - π.val))
       let r1 := aosWalkPtsDet (fs₁ p.1 p.2) hL [] (st, false)
       let r2 := aosWalkPtsDet (fs₂ p.2) hR r1.1 r1.2
       (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (p.2 i).val.bits).zipIdx.map
         fun (s, i) => if i == π.val then
           F.schnorrRespondBits (d, skWords.getD π.val [], p.1.val.bits, r2.1) else s⟩,
         r2.2)) = (aOut, stOut, false) then 1 else 0)))).symm.trans ?_
  refine (Equiv.sum_comp (aosRespEquiv (F.order d) m π (sks π)
    (aosSimChallengeIn F d hs π)).symm _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  trans (∑ sU : ZMod (F.order d), uQ sU * (∑ ss' : Fin m → ZMod (F.order d),
    uSS ss' * (uHS hs * if
      (encAOSRingSigWord
        ⟨List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩),
          List.ofFn fun i => F.encScalar d (ss' i)⟩,
        (List.finRange m).foldl (fun s i => aosTblInsert s
          (aosSimPt F d ringW ringElems msg hs ss' i) (hs i)) st,
        aosSimBad st (aosSimPt F d ringW ringElems msg hs ss')) =
          (aOut, stOut, false) then 1 else 0)))
  · refine Finset.sum_congr rfl fun sU _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ss' _ => ?_
    have hconstQ : uQ (ss' π - aosSimChallengeIn F d hs π * sks π) = uQ sU := by simp [uQ]
    have hconstSS : uSS (Function.update ss' π sU) = uSS ss' := by simp [uSS]
    have hraw := aosDetPack_eq_simPack_iff (aOut := aOut) (stOut := stOut)
      (aosDetPack_eq_simPack F ringElems sks hkeys msg π st hs sU ss')
    dsimp only at hraw
    have hrot : ∀ (n' : ℕ) (f' : Fin n' → BitString w) (hn : n' = m)
        (hf : ∀ i : Fin n', f' i = hs (aosRotEquiv π ⟨i.val, hn ▸ i.isLt⟩)),
        List.ofFn f' = List.ofFn fun i : Fin m => hs (aosRotEquiv π i) :=
      fun n' f' hn hf => List.ext_getElem (by simp [hn]) fun i hi _ => by
        simpa [hn] using hf ⟨i, by simpa using hi⟩
    rw [hrot _ _ (by simp only [aosChainStepFns, List.length_cons, List.length_map,
        List.length_range]; omega) (fun _ => rfl)] at hraw
    have hlen1' : ((fun _ => encRingHashInput ⟨List.ofFn fun i => F.encode d (ringElems i),
          msg, F.schnorrCommitBits (d, (ss' π -
            aosSimChallengeIn F d hs π * sks π).val.bits)⟩) ::
        aosChainStepFns F d (List.ofFn fun i => F.encode d (ringElems i)) msg
          (List.ofFn fun i => (Function.update ss' π sU i).val.bits)
          ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))).length =
        1 + (m - 1 - π.val) := by
      simp only [aosChainStepFns, List.length_cons, List.length_map, List.length_range]; omega
    rw [hlen1'] at hraw
    simp only [aosRespEquiv, Equiv.coe_fn_symm_mk, hconstQ, hconstSS]
    refine congrArg (fun x => uQ sU * (uSS ss' * (uHS hs * x))) ?_
    exact ite_congr (propext (by simpa only [Prod.mk.eta, fs₁, fs₂, ringW, skWords] using hraw))
      (fun _ => rfl) (fun _ => rfl)
  · have hqsum : (∑ _sU : ZMod (F.order d), uQ _sU) = 1 := by
      simp only [uQ, PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)
    rw [← Finset.sum_mul, hqsum, one_mul]

open Classical in
private lemma aosIdealTblKernel_eq_sim_bindL {d : F.Desc} {w m : ℕ}
    (ringW skWords : List (List Bool)) (msg : List Bool) (π : Fin m) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w) :
    let uQ := PMF.uniformOfFintype (ZMod (F.order d))
    let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
    let uHS := PMF.uniformOfFintype (Fin m → BitString w)
    let fs₁ := fun (r : ZMod (F.order d)) (ss : Fin m → ZMod (F.order d)) =>
      (fun _ => encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩) ::
        aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
          ((List.range (m - 1 - π.val)).map (π.val + 1 + ·))
    let fs₂ := fun (ss : Fin m → ZMod (F.order d)) =>
      aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
        ((List.range π.val).map (0 + ·))
    (∑' r : ZMod (F.order d), uQ r * ((uSS.bind fun ss =>
        (aosWalkPtsFlag w (fs₁ r ss) [] (st, false)).bind fun (c0, st2) =>
          (aosWalkPtsFlag w (fs₂ ss) c0 st2).map fun (cPi, st3) =>
            (encAOSRingSigWord ⟨c0, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
              fun (s, i) => if i == π.val then
                F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi) else s⟩,
              st3)) (aOut, stOut, false))) =
      ∑' r, ∑' ss, ∑' hs : Fin m → BitString w, uQ r * (uSS ss * (uHS hs * if
        (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
         let hL := rotHs.take (1 + (m - 1 - π.val))
         let hR := rotHs.drop (1 + (m - 1 - π.val))
         let r1 := aosWalkPtsDet (fs₁ r ss) hL [] (st, false)
         let r2 := aosWalkPtsDet (fs₂ ss) hR r1.1 r1.2
         (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
           fun (s, i) => if i == π.val then
             F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
           r2.2)) = (aOut, stOut, false) then 1 else 0)) := by
  intro uQ uSS uHS fs₁ fs₂
  refine tsum_congr fun r => ?_
  rw [PMF.bind_apply]
  have hinner : ∀ ss : Fin m → ZMod (F.order d),
      uSS ss * ((aosWalkPtsFlag w (fs₁ r ss) [] (st, false)).bind fun (c0, st2) =>
        (aosWalkPtsFlag w (fs₂ ss) c0 st2).map fun (cPi, st3) =>
          (encAOSRingSigWord ⟨c0, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
            fun (s, i) => if i == π.val then
              F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi) else s⟩,
            st3)) (aOut, stOut, false) =
        ∑' hs : Fin m → BitString w, uSS ss * (uHS hs * if
          (let rotHs := List.ofFn fun i : Fin m => hs (aosRotEquiv π i)
           let hL := rotHs.take (1 + (m - 1 - π.val))
           let hR := rotHs.drop (1 + (m - 1 - π.val))
           let r1 := aosWalkPtsDet (fs₁ r ss) hL [] (st, false)
           let r2 := aosWalkPtsDet (fs₂ ss) hR r1.1 r1.2
           (encAOSRingSigWord ⟨r1.1, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
             fun (s, i) => if i == π.val then
               F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, r2.1) else s⟩,
             r2.2)) = (aOut, stOut, false) then 1 else 0) := fun ss => by
    rw [aosWalkPtsFlag_bind_eq_det_good (w := w) (fs₁ r ss) (fs₂ ss) [] (st, false)
        (fun c0 cPi (_ : AOSTblState w) => encAOSRingSigWord ⟨c0,
          (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map fun (s, i) =>
            if i == π.val then F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi)
            else s⟩) aOut stOut,
      aosIdealTblKernel_eq_sim_rot F ringW skWords msg π st aOut stOut r ss,
      ENNReal.tsum_mul_left]
  simp_rw [hinner, ENNReal.tsum_mul_left]

open Classical in
lemma aosIdealTblKernel_eq_sim_core {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (msg : List Bool) (π : Fin m) (st s1 : AOSTblState w) (aOut : List Bool) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    (∑' r : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) r *
      (((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (aosWalkPtsFlag w
            ((fun _ => encRingHashInput ⟨ringW, msg, F.schnorrCommitBits (d, r.val.bits)⟩) ::
              aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
                ((List.range (m - 1 - π.val)).map (π.val + 1 + ·)))
            [] (st, false)).bind fun (c0, st2) =>
          (aosWalkPtsFlag w
            (aosChainStepFns F d ringW msg (List.ofFn fun i : Fin m => (ss i).val.bits)
              ((List.range π.val).map (0 + ·)))
            c0 st2).map fun (cPi, st3) =>
            (encAOSRingSigWord ⟨c0, (List.ofFn fun i : Fin m => (ss i).val.bits).zipIdx.map
              fun (s, i) => if i == π.val then
                F.schnorrRespondBits (d, skWords.getD π.val [], r.val.bits, cPi) else s⟩,
              st3)) (aOut, s1, false))) =
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
        (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
          let pts := aosSimPt F d ringW ringElems msg hs ss
          let st' := (List.finRange m).foldl (fun s i => aosTblInsert s (pts i) (hs i)) st
          let c0 := List.ofFn (hs ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩)
          (encAOSRingSigWord ⟨c0, List.ofFn fun i => F.encScalar d (ss i)⟩,
            st', aosSimBad st pts)) (aOut, s1, false) := by
  intro ringW skWords
  rw [aosIdealTblKernel_eq_sim_bindL F ringW skWords msg π st aOut s1,
    tsum_congr fun r => tsum_comm, tsum_comm]
  refine (tsum_congr fun hs =>
    aosIdealTblKernel_eq_sim_reparam F ringElems sks hkeys msg π st aOut s1 hs).trans ?_
  rw [PMF.bind_apply, tsum_comm]
  refine tsum_congr fun ss' => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg (PMF.uniformOfFintype (Fin m → ZMod (F.order d)) ss' * ·)
    (pmf_map_apply_tsum (PMF.uniformOfFintype (Fin m → BitString w)) _ (aOut, s1, false)).symm

private lemma aosIdealTblKernel_eq_sim_valid {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (b : Bool) (word : List Bool) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w)
    (hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
      ((decoderRingAnonQuery.decode word).i0 < m) &&
      ((decoderRingAnonQuery.decode word).i1 < m)) = true) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    aosIdealTblKernel F d w ringW skWords b (false, word) st (aOut, stOut, false) =
      aosSimTblKernel F d w ringW ringElems (false, word) st (aOut, stOut, false) := by
  classical
  intro ringW skWords
  simp only [aosIdealTblKernel, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte]
  set q := decoderRingAnonQuery.decode word
  have hlen : ringW.length = m := by simp [ringW]
  let eSS : (Fin ringW.length → ZMod (F.order d)) ≃ (Fin m → ZMod (F.order d)) :=
    Equiv.piCongrLeft' (fun _ => ZMod (F.order d)) (finCongr hlen)
  have hssCast : PMF.uniformOfFintype (Fin ringW.length → ZMod (F.order d)) =
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map eSS.symm :=
    (Probability.PMF.uniformOfFintype_map_equiv eSS.symm).symm
  have hcond' : ((encRingAnonQuery q == word) && (q.i0 < ringW.length) &&
      (q.i1 < ringW.length)) = true := hlen ▸ hcond
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond')]
  simp only [hssCast, PMF.bind_map, Function.comp_def]
  let π : Fin m := ⟨if b then q.i1 else q.i0, by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases b <;> simp [hcond.1.2, hcond.2]⟩
  let uQ := PMF.uniformOfFintype (ZMod (F.order d))
  let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
  let uHS := PMF.uniformOfFintype (Fin m → BitString w)
  have hofFnCast : ∀ ss : Fin m → ZMod (F.order d),
      (List.ofFn fun i : Fin ringW.length => (eSS.symm ss i).val.bits) =
        List.ofFn fun i : Fin m => (ss i).val.bits := fun ss =>
    List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [eSS, Equiv.piCongrLeft'_apply]
  simp_rw [show (if b then q.i1 else q.i0) = π.val from rfl, hofFnCast, hlen]
  rw [PMF.bind_apply, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  exact aosIdealTblKernel_eq_sim_core F ringElems sks hkeys q.msg π st stOut aOut

/-- Equality between the ideal and simulated AOS anonymity kernels away from collisions. -/
theorem aosIdealTblKernel_eq_sim_good {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringElems : Fin m → F.Carrier d) (sks : Fin m → ZMod (F.order d))
    (hkeys : ∀ i, ringElems i = sks i • F.generator d)
    (b : Bool) (req : Bool × List Bool) (st : AOSTblState w)
    (aOut : List Bool) (stOut : AOSTblState w) :
    let ringW := List.ofFn fun i => F.encode d (ringElems i)
    let skWords := List.ofFn fun i => F.encScalar d (sks i)
    aosIdealTblKernel F d w ringW skWords b req st (aOut, stOut, false) =
      aosSimTblKernel F d w ringW ringElems req st (aOut, stOut, false) := by
  intro ringW skWords
  rcases req with ⟨op, word⟩
  cases op with
  | true => simp [aosIdealTblKernel, aosSimTblKernel]
  | false =>
    have hlen : ringW.length = m := by simp [ringW]
    by_cases hcond : ((encRingAnonQuery (decoderRingAnonQuery.decode word) == word) &&
        ((decoderRingAnonQuery.decode word).i0 < m) &&
        ((decoderRingAnonQuery.decode word).i1 < m)) = true
    · exact aosIdealTblKernel_eq_sim_valid F ringElems sks hkeys b word st aOut stOut hcond
    · simp only [aosIdealTblKernel, aosSimTblKernel, Bool.false_eq_true, ↓reduceIte, hlen, hcond]


private lemma uniform_pi_toOuterMeasure_le_inv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] [DecidableEq α] (i : α) (P : (α → β) → Prop)
    (hinj : ∀ f₁ f₂ : α → β, P f₁ → P f₂ →
      Function.update f₁ i (Classical.arbitrary β) =
        Function.update f₂ i (Classical.arbitrary β) → f₁ = f₂) :
    (PMF.uniformOfFintype (α → β)).toOuterMeasure {f | P f} ≤ (Fintype.card β : ENNReal)⁻¹ := by
  classical
  let b₀ : β := Classical.arbitrary β
  let S₀ : Finset (α → β) := Finset.univ.filter fun f => f i = b₀
  have heq : (β × {f : α → β // f ∈ S₀}) ≃ (α → β) :=
    { toFun := fun ⟨b, f, _⟩ => Function.update f i b
      invFun := fun f => (f i, ⟨Function.update f i b₀, by simp [S₀]⟩)
      left_inv := fun ⟨b, f, hf⟩ => Prod.ext (by simp) (Subtype.ext (by
        have hfi : f i = b₀ := (Finset.mem_filter.mp hf).2
        ext j; by_cases hj : j = i <;> simp [hj, hfi]))
      right_inv := fun f => by ext j; by_cases hj : j = i <;> simp [hj] }
  have hcardEq : Fintype.card (α → β) = Fintype.card β * S₀.card := by
    simpa [Fintype.card_prod, Fintype.card_coe] using (Fintype.card_congr heq).symm
  have hcardLe : (Finset.univ.filter P).card ≤ S₀.card :=
    Finset.card_le_card_of_injOn (fun f => Function.update f i b₀)
      (fun f _ => by simp [S₀])
      (fun f₁ h₁ f₂ h₂ h => hinj f₁ f₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 h)
  have hS0pos : 0 < S₀.card := Finset.card_pos.mpr ⟨fun _ => b₀, by simp [S₀]⟩
  rw [PMF.toOuterMeasure_apply]
  have hsum : (∑' f : α → β, ({f : α → β | P f}.indicator (PMF.uniformOfFintype (α → β))) f) =
      ((Finset.univ.filter P).card : ENNReal) * (Fintype.card (α → β) : ENNReal)⁻¹ := by
    rw [tsum_fintype]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply]
    simp [Finset.sum_ite, nsmul_eq_mul]
  rw [hsum, hcardEq, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inr (Nat.cast_ne_zero.mpr hS0pos.ne'))]
  calc
    ((Finset.univ.filter P).card : ENNReal) *
        ((Fintype.card β : ENNReal)⁻¹ * (S₀.card : ENNReal)⁻¹)
      = ((Fintype.card β : ENNReal)⁻¹) *
          (((Finset.univ.filter P).card : ENNReal) * (S₀.card : ENNReal)⁻¹) := by ring
    _ ≤ (Fintype.card β : ENNReal)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [ENNReal.mul_inv_le_iff (Nat.cast_ne_zero.mpr hS0pos.ne') (ENNReal.natCast_ne_top _)]
        simpa using (Nat.cast_le (α := ENNReal)).mpr hcardLe
    _ = (Fintype.card β : ENNReal)⁻¹ := mul_one _

private lemma aosSimPt_coord_inj {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d) (msg : List Bool)
    (hs : Fin m → BitString w) (i : Fin m) {ss₁ ss₂ : Fin m → ZMod (F.order d)}
    (h : aosSimPt F d ringW ringElems msg hs ss₁ i =
      aosSimPt F d ringW ringElems msg hs ss₂ i) : ss₁ i = ss₂ i := by
  have h1 := congrArg RingHashInput.point (encRingHashInput.injective h)
  have h2 := F.encode_injective d h1
  exact F.smul_generator_injective d (sub_left_injective h2)

private lemma aosSimTbl_bad_per_hs_pairs {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d) (msg : List Bool)
    (hs : Fin m → BitString w) :
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
        {ss | ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, i ≠ j ∧
          aosSimPt F d ringW ringElems msg hs ss i =
            aosSimPt F d ringW ringElems msg hs ss j} ≤
      (m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simpa using PMF.toOuterMeasure_exists_pair_le
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))) (Finset.univ : Finset (Fin m))
    (fun ss i j => aosSimPt F d ringW ringElems msg hs ss i =
      aosSimPt F d ringW ringElems msg hs ss j)
    (fun _ _ _ h => h.symm) fun i _ j _ hne =>
      (uniform_pi_toOuterMeasure_le_inv i
        (fun ss => aosSimPt F d ringW ringElems msg hs ss i =
          aosSimPt F d ringW ringElems msg hs ss j) fun ss₁ ss₂ h₁ h₂ hup => by
          have hj : ss₁ j = ss₂ j := by simpa [hne.symm] using congrFun hup j
          have hptj : aosSimPt F d ringW ringElems msg hs ss₁ j =
              aosSimPt F d ringW ringElems msg hs ss₂ j := by simp [aosSimPt, hj]
          have hi : ss₁ i = ss₂ i :=
            aosSimPt_coord_inj F ringW ringElems msg hs i ((h₁.trans hptj).trans h₂.symm)
          ext k; by_cases hk : k = i
          · subst hk; exact hi
          · exact by simpa [hk] using congrFun hup k).trans_eq (by simp [ZMod.card])

/-- Per-challenge-vector bad-event upper bound for the AOS simulated RO table kernel. -/
lemma aosSimTbl_bad_per_hs {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d) (msg : List Bool)
    (st0 : AOSTblState w) (hs : Fin m → BitString w) :
    (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
        {ss | aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true} ≤
      (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let uSS := PMF.uniformOfFintype (Fin m → ZMod (F.order d))
  have hsub : {ss | aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true} ⊆
      (⋃ i : Fin m, {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}) ∪
        {ss | ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, i ≠ j ∧
          aosSimPt F d ringW ringElems msg hs ss i =
            aosSimPt F d ringW ringElems msg hs ss j} := by
    intro ss hss
    simp only [aosSimBad, Bool.or_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq] at hss
    rcases hss with ⟨i, hi⟩ | ⟨i, j, hne, heq⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Finset.mem_toList.mpr (st0.property _ hi)⟩)
    · exact Or.inr ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hne, heq⟩
  have hpoint : ∀ (i : Fin m) (pt : List Bool),
      uSS.toOuterMeasure {ss | aosSimPt F d ringW ringElems msg hs ss i = pt} ≤
        (F.order d : ENNReal)⁻¹ := fun i pt =>
    (uniform_pi_toOuterMeasure_le_inv i (fun ss => aosSimPt F d ringW ringElems msg hs ss i = pt)
      fun ss₁ ss₂ h₁ h₂ hup => by
        ext k; by_cases hk : k = i
        · subst hk; exact aosSimPt_coord_inj F ringW ringElems msg hs k (h₁.trans h₂.symm)
        · exact by simpa [hk] using congrFun hup k).trans_eq (by simp [ZMod.card])
  have h1 : uSS.toOuterMeasure
      (⋃ i : Fin m, {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}) ≤
      (m * st0.val.2.card : ℕ) * (F.order d : ENNReal)⁻¹ := by
    refine (MeasureTheory.measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    calc ∑ i : Fin m, uSS.toOuterMeasure
          {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}
        ≤ ∑ _i : Fin m, (st0.val.2.toList.length : ENNReal) * (F.order d : ENNReal)⁻¹ :=
          Finset.sum_le_sum fun i _ => PMF.toOuterMeasure_mem_list_le uSS _ (hpoint i) _
      _ = (m * st0.val.2.card : ℕ) * (F.order d : ENNReal)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc uSS.toOuterMeasure _
      ≤ uSS.toOuterMeasure
          ((⋃ i : Fin m, {ss | aosSimPt F d ringW ringElems msg hs ss i ∈ st0.val.2.toList}) ∪
            {ss | ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ, i ≠ j ∧
              aosSimPt F d ringW ringElems msg hs ss i =
                aosSimPt F d ringW ringElems msg hs ss j}) := uSS.toOuterMeasure.mono hsub
    _ ≤ _ + _ := MeasureTheory.measure_union_le _ _
    _ ≤ (m * st0.val.2.card : ℕ) * (F.order d : ENNReal)⁻¹ +
          (m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ :=
        add_le_add h1 (aosSimTbl_bad_per_hs_pairs F ringW ringElems msg hs)
    _ = (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
        rw [← add_mul, Nat.cast_add]

/-- Averaged bad-event upper bound over `(ss, hs)` for the AOS simulated RO table kernel. -/
lemma aosSimTbl_bad_bind_true_le {d : F.Desc} {w m : ℕ} [NeZero m]
    (ringW : List (List Bool)) (ringElems : Fin m → F.Carrier d)
    (msg : List Bool) (st0 : AOSTblState w) :
    ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun ss =>
      (PMF.uniformOfFintype (Fin m → BitString w)).map fun hs =>
        aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss)) true ≤
      (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
  let uHS := PMF.uniformOfFintype (Fin m → BitString w)
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  simp only [PMF.bind_apply]
  have hsum : (∑' hs : Fin m → BitString w, uHS hs *
      (∑' ss : Fin m → ZMod (F.order d),
        PMF.uniformOfFintype (Fin m → ZMod (F.order d)) ss *
          PMF.pure (aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss)) true)) =
      ∑' hs : Fin m → BitString w, uHS hs *
        (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).toOuterMeasure
          {ss | aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true} := by
    refine tsum_congr fun hs => congrArg (uHS hs * ·) ?_
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun ss => ?_
    by_cases h : aosSimBad st0 (aosSimPt F d ringW ringElems msg hs ss) = true <;>
      simp [PMF.pure_apply, h]
  rw [hsum]
  calc ∑' hs, uHS hs * _
      ≤ ∑' hs, uHS hs * ((m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹) :=
        tsum_le_tsum fun hs => mul_le_mul_of_nonneg_left
          (aosSimTbl_bad_per_hs F ringW ringElems msg st0 hs) bot_le
    _ = (m * st0.val.2.card + m.choose 2 : ℕ) * (F.order d : ENNReal)⁻¹ := by
        rw [ENNReal.tsum_mul_right, uHS.tsum_coe, one_mul]


end AOSSimulator

end Cslib.Crypto.Protocols.AOSRingSig
