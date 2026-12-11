/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Exact Simulation of `hComProtocol0` When Committer `0` Is Honest (`0 ∉ C`)

This module proves exact distributional equality (`advantage = 0`) between `hComProtocol0 cap`
with `dummyAdversary` and `fHCom 0 cap` with `hComSim0 cap` whenever committer `0` is honest
(`0 ∉ C`, covering both the both-honest case `C = ∅` and the corrupted-verifier case `C = {1}`).

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.eval_exec_honestCommitter`: exact equality for `0 ∉ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open scoped ENNReal

/-! ### Finite product PMF over `Fin m` -/

private noncomputable def pmfFinPrefix {m : ℕ} {α : Type} (base : Fin m → α)
    (f : Fin m → PMF α) : (k : ℕ) → k ≤ m → PMF (Fin m → α)
  | 0, _ => PMF.pure base
  | k + 1, hk =>
    (pmfFinPrefix base f k (by omega)).bind fun acc =>
      (f ⟨k, hk⟩).map fun x => Function.update acc ⟨k, hk⟩ x

private noncomputable def pmfFinPi {m : ℕ} {α : Type} [Inhabited α] (f : Fin m → PMF α) :
    PMF (Fin m → α) :=
  pmfFinPrefix (fun _ => default) f m le_rfl

open Classical in
private theorem pmfFinPrefix_apply {m : ℕ} {α : Type} (base : Fin m → α) (f : Fin m → PMF α) :
    ∀ (k : ℕ) (hk : k ≤ m) (g : Fin m → α),
      (pmfFinPrefix base f k hk) g =
        if ∀ j : Fin m, k ≤ j.val → g j = base j then
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), f j (g j)
        else 0
  | 0, _, g => by
    have hfilt : Finset.univ.filter (fun j : Fin m => j.val < 0) = ∅ := by
      ext j
      simp
    simp only [pmfFinPrefix, PMF.pure_apply, hfilt, Finset.prod_empty, Nat.zero_le,
      forall_true_left]
    by_cases h : g = base
    · subst h
      simp
    · have hne : ¬∀ j : Fin m, g j = base j := fun hall => h (funext hall)
      simp [h, hne]
  | k + 1, hk, g => by
    let jk : Fin m := ⟨k, hk⟩
    rw [pmfFinPrefix, PMF.bind_apply]
    have hterm (acc : Fin m → α) :
        (pmfFinPrefix base f k (by omega)) acc *
          ((f jk).map fun x => Function.update acc jk x) g =
        if acc = Function.update g jk (base jk) ∧ ∀ j : Fin m, k + 1 ≤ j.val → g j = base j then
          (∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), f j (g j)) * f jk (g jk)
        else 0 := by
      rw [pmfFinPrefix_apply base f k (by omega) acc, PMF.map_apply]
      by_cases hcond :
          acc = Function.update g jk (base jk) ∧ ∀ j : Fin m, k + 1 ≤ j.val → g j = base j
      · rcases hcond with ⟨rfl, htail⟩
        have hacc : ∀ j : Fin m, k ≤ j.val → Function.update g jk (base jk) j = base j := by
          intro j hj
          by_cases hjk : j = jk
          · subst hjk
            simp
          · have hlt : k + 1 ≤ j.val := by
              have hne : j.val ≠ k := fun e => hjk (Fin.ext e)
              omega
            simp [Function.update_of_ne hjk, htail j hlt]
        have hprod : ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k),
              f j (Function.update g jk (base jk) j) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), f j (g j) :=
          Finset.prod_congr rfl fun j hj => by
            have hne : j ≠ jk := fun e => by
              have := (Finset.mem_filter.mp hj).2
              simp [e, jk] at this
            simp [Function.update_of_ne hne]
        have hsum : (∑' x : α, if g = Function.update (Function.update g jk (base jk)) jk x
            then f jk x else 0) = f jk (g jk) := by
          rw [tsum_eq_single (g jk)]
          · simp
          · intro x hx
            have hne : g ≠ Function.update (Function.update g jk (base jk)) jk x := fun heq => by
              have h := congrFun heq jk
              simp only [Function.update_self] at h
              exact hx h.symm
            simp only [hne, ↓reduceIte]
        split_ifs with h1
        · rw [hprod]
          exact congrArg _ (Eq.trans (tsum_congr fun x => by congr 1) hsum)
        · exact absurd ⟨rfl, htail⟩ h1
      · simp only [hcond, ↓reduceIte]
        by_cases hacc : ∀ j : Fin m, k ≤ j.val → acc j = base j
        · split_ifs
          have hzero : (∑' x : α, if g = Function.update acc jk x then f jk x else 0) = 0 := by
            refine tsum_eq_zero_iff.mpr fun x => ?_
            have hne : g ≠ Function.update acc jk x := by
              intro heq
              apply hcond
              refine ⟨funext fun j => ?_, fun j hj => ?_⟩
              · by_cases hjk : j = jk
                · subst hjk
                  simpa using hacc jk le_rfl
                · simp [Function.update_of_ne hjk, heq]
              · have hjk : j ≠ jk := fun e => by simp [e, jk] at hj
                rw [heq, Function.update_of_ne hjk]
                exact hacc j (by omega)
            simp only [hne, ↓reduceIte]
          convert mul_zero _ using 2
          convert hzero
        · split_ifs
          exact zero_mul _
    rw [tsum_congr hterm]
    by_cases htail : ∀ j : Fin m, k + 1 ≤ j.val → g j = base j
    · rw [tsum_eq_single (Function.update g jk (base jk))]
      · simp only [true_and]
        have hins : Finset.univ.filter (fun j : Fin m => j.val < k + 1) =
            insert jk (Finset.univ.filter (fun j : Fin m => j.val < k)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jk,
            Fin.ext_iff]
          omega
        have hnot : jk ∉ Finset.univ.filter (fun j : Fin m => j.val < k) := by simp [jk]
        rw [hins, Finset.prod_insert hnot, mul_comm]
      · intro acc hne
        simp [hne]
    · trans 0
      · exact tsum_eq_zero_iff.mpr fun acc => by simp only [htail, and_false, ↓reduceIte]
      · simp only [htail, ↓reduceIte]

private theorem pmfFinPi_apply {m : ℕ} {α : Type} [Inhabited α] (f : Fin m → PMF α)
    (g : Fin m → α) : (pmfFinPi f) g = ∏ j : Fin m, f j (g j) := by
  have hall : ∀ j : Fin m, m ≤ j.val → g j = default := fun j hj => absurd j.isLt (by omega)
  have hfilt : Finset.univ.filter (fun j : Fin m => j.val < m) = Finset.univ := by
    ext j
    simp
  rw [pmfFinPi, pmfFinPrefix_apply]
  split_ifs
  rw [hfilt]

private theorem pmfFinPrefix_eq_pmfFinPi {m : ℕ} {α : Type} [Inhabited α] (base : Fin m → α)
    (f : Fin m → PMF α) : pmfFinPrefix base f m le_rfl = pmfFinPi f := by
  ext g
  have hall : ∀ j : Fin m, m ≤ j.val → g j = base j := fun j hj => absurd j.isLt (by omega)
  have hfilt : Finset.univ.filter (fun j : Fin m => j.val < m) = Finset.univ := by
    ext j
    simp
  rw [pmfFinPrefix_apply, pmfFinPi_apply]
  split_ifs
  rw [hfilt]

private theorem pmfFinPi_uniformOfFintype (m : ℕ) (α : Type) [Inhabited α] [Fintype α] :
    pmfFinPi (fun _ : Fin m => PMF.uniformOfFintype α) = PMF.uniformOfFintype (Fin m → α) := by
  ext g
  rw [pmfFinPi_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
  simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]

private theorem pmfFinPi_update {m : ℕ} {α : Type} [Inhabited α] (f : Fin m → PMF α)
    (j₀ : Fin m) :
    pmfFinPi f = (f j₀).bind fun x => pmfFinPi (Function.update f j₀ (PMF.pure x)) := by
  ext g
  rw [pmfFinPi_apply, PMF.bind_apply, tsum_eq_single (g j₀)]
  · rw [pmfFinPi_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j => f j (g j)) (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => Function.update f j₀ (PMF.pure (g j₀)) j (g j)) (Finset.mem_univ j₀)]
    simp only [Function.update_self, PMF.pure_apply_self, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · intro x hx
    rw [pmfFinPi_apply,
      ← Finset.mul_prod_erase Finset.univ
        (fun j => Function.update f j₀ (PMF.pure x) j (g j)) (Finset.mem_univ j₀)]
    simp [PMF.pure_apply, Ne.symm hx]

private theorem pmfFinPi_bind {m : ℕ} {α β : Type} [Inhabited α] [Inhabited β] [Finite α]
    (p : Fin m → PMF α) (q : Fin m → α → PMF β) :
    (pmfFinPi p).bind (fun c => pmfFinPi (fun j => q j (c j))) =
      pmfFinPi (fun j => (p j).bind (q j)) := by
  have := Fintype.ofFinite α
  ext g
  rw [PMF.bind_apply, tsum_fintype, pmfFinPi_apply]
  simp only [pmfFinPi_apply, PMF.bind_apply, tsum_fintype, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j a => p j a * q j a (g j))).symm

private theorem pmfFinPi_map {m : ℕ} {α β : Type} [Inhabited α] [Inhabited β] [Finite α]
    (f : Fin m → PMF α) (φ : Fin m → α → β) :
    (pmfFinPi f).map (fun g j => φ j (g j)) = pmfFinPi (fun j => (f j).map (φ j)) := by
  have h1 : (pmfFinPi f).map (fun g j => φ j (g j)) =
      (pmfFinPi f).bind fun g => pmfFinPi (fun j => PMF.pure (φ j (g j))) := by
    rw [PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun g _ => ?_
    ext h
    simp only [Function.comp_apply, PMF.pure_apply, pmfFinPi_apply]
    by_cases heq : h = fun j => φ j (g j)
    · subst heq
      simp
    · have hex : ∃ j, h j ≠ φ j (g j) := by
        by_contra hall
        push Not at hall
        exact heq (funext hall)
      obtain ⟨j, hj⟩ := hex
      split_ifs
      rw [Finset.prod_eq_zero (Finset.mem_univ j)]
      simp [hj]
  rw [h1, pmfFinPi_bind (q := fun j a => PMF.pure (φ j a))]
  rfl

/-! ### Simulator loop evaluations as `pmfFinPi` -/

private theorem getD_ofFnHC {α : Type*} {n : ℕ} (f : Fin n → α) (j : Fin n) (d : α) :
    (List.ofFn f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD, j.isLt]

private theorem eval_simSetupTagsLoop {c κ : ℕ} (es : List (List Bool)) (ys : List Bool)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ)) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ),
      (simSetupTagsLoop es ys delQ k hk).eval =
        pmfFinPrefix (fun _ => 0)
          (fun j => match delQ j with
            | some entry =>
              PMF.pure fun t : Fin κ =>
                entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^
                  (entry.choice && ys.getD t.val false)
            | none => PMF.uniformOfFintype (BitString κ)) k hk
  | 0, _ => by simp [simSetupTagsLoop, pmfFinPrefix]
  | k + 1, hk => by
    dsimp only [simSetupTagsLoop, pmfFinPrefix]
    rw [ProbComp.eval_bind, eval_simSetupTagsLoop es ys delQ k (by omega)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun acc _ => ?_
    cases delQ ⟨k, hk⟩ with
    | some entry => simp [ProbComp.eval_pure]
    | none =>
      rw [ProbComp.eval_bind, eval_uniformBits, uniformList, PMF.bind_map, PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun col _ => ?_
      simp [ofList_ofFn, ProbComp.eval_pure]

private def updateOpenEqs {c κ : ℕ} (a : BitString c) (v : Bool)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) (tag : BitString (4 * κ)) :
    Fin (4 * κ) → List (OpenEq c) := fun j =>
  match delQ j with
  | some _ => openEqs j
  | none => { vec := a, idealVal := v, tagBit := tag j } :: openEqs j

private noncomputable def simOpenBitLaw {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) (j : Fin (4 * κ)) : PMF Bool :=
  let a := linVec c ids
  match delQ j with
  | some entry => PMF.pure ((a ⬝ᵥ entry.main) ^^ (entry.choice && (v ^^ xorBits sentD ids)))
  | none =>
    let eqs0 := (openEqs j).map fun e => (e.vec, e.tagBit)
    let h0 := (linSol c ((a, false) :: eqs0)).Nonempty
    let h1 := (linSol c ((a, true) :: eqs0)).Nonempty
    if h0 ∧ h1 then PMF.uniformOfFintype Bool else PMF.pure (if h0 then false else true)

private theorem eval_simOpenTagLoop_prefix {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ),
      (simOpenTagLoop ids v sentD delQ openEqs k hk).eval =
        (pmfFinPrefix 0 (simOpenBitLaw ids v sentD delQ openEqs) k hk).map fun tag =>
          (tag, fun j => if j.val < k then
              updateOpenEqs (linVec c ids) v delQ openEqs tag j
            else openEqs j)
  | 0, _ => by simp [simOpenTagLoop, pmfFinPrefix]
  | k + 1, hk => by
    dsimp only [simOpenTagLoop, pmfFinPrefix]
    rw [ProbComp.eval_bind, eval_simOpenTagLoop_prefix ids v sentD delQ openEqs k (by omega),
      PMF.map_bind, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
    dsimp only [Function.comp_def]
    have heq_j : (fun j : Fin (4 * κ) => if j.val < k then
        updateOpenEqs (linVec c ids) v delQ openEqs tag j else openEqs j) ⟨k, hk⟩ =
        openEqs ⟨k, hk⟩ := by simp
    have hupd_eq (b : Bool) (hdel : delQ ⟨k, hk⟩ = none) :
        Function.update
          (fun j : Fin (4 * κ) => if j.val < k then
            updateOpenEqs (linVec c ids) v delQ openEqs tag j else openEqs j)
          ⟨k, hk⟩ ({ vec := linVec c ids, idealVal := v, tagBit := b } :: openEqs ⟨k, hk⟩) =
        fun j : Fin (4 * κ) => if j.val < k + 1 then
          updateOpenEqs (linVec c ids) v delQ openEqs (Function.update tag ⟨k, hk⟩ b) j
        else openEqs j := by
      funext j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        simp [updateOpenEqs, hdel]
      · have hne : j.val ≠ k := fun e => hjk (Fin.ext e)
        by_cases hlt' : j.val < k
        · have hlt'' : j.val < k + 1 := by omega
          simp [Function.update_of_ne hjk, hlt', hlt'', updateOpenEqs]
        · have hlt'' : ¬ (j.val < k + 1) := by omega
          simp [Function.update_of_ne hjk, hlt', hlt'']
    cases hdel : delQ ⟨k, hk⟩ with
    | some entry =>
      simp only [simOpenBitLaw, hdel, ProbComp.eval_pure, PMF.pure_map]
      congr 1
      refine Prod.ext rfl ?_
      funext j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        simp [updateOpenEqs, hdel]
      · have hne : j.val ≠ k := fun e => hjk (Fin.ext e)
        by_cases hlt' : j.val < k
        · have hlt'' : j.val < k + 1 := by omega
          simp [hlt', hlt'', updateOpenEqs, Function.update_of_ne hjk]
        · have hlt'' : ¬ (j.val < k + 1) := by omega
          simp [hlt', hlt'']
    | none =>
      simp only [simOpenBitLaw, hdel, heq_j]
      by_cases hboth :
          (linSol c ((linVec c ids, false) ::
            (openEqs ⟨k, hk⟩).map fun e => (e.vec, e.tagBit))).Nonempty ∧
          (linSol c ((linVec c ids, true) ::
            (openEqs ⟨k, hk⟩).map fun e => (e.vec, e.tagBit))).Nonempty
      · simp only [hboth.1, hboth.2, and_self, ↓reduceIte, ProbComp.eval_bind, eval_unifBool]
        rw [PMF.map_comp, PMF.map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
        rw [ProbComp.eval_pure, hupd_eq b hdel]
        rfl
      · simp only [hboth, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
          PMF.pure_map, hupd_eq _ hdel]

private theorem eval_simOpenTagLoop {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) :
    (simOpenTagLoop ids v sentD delQ openEqs (4 * κ) le_rfl).eval =
      (pmfFinPi (simOpenBitLaw ids v sentD delQ openEqs)).map fun tag =>
        (tag, updateOpenEqs (linVec c ids) v delQ openEqs tag) := by
  rw [eval_simOpenTagLoop_prefix, pmfFinPrefix_eq_pmfFinPi]
  congr 1
  funext tag
  exact Prod.ext rfl (funext fun j => by simp [j.isLt])

/-! ### Invariant and exact coupling kernel for `0 ∉ C` -/

private def sentDSet (c : ℕ) (sentD : ℕ → Option Bool) : Finset (Fin c) :=
  Finset.univ.filter fun i : Fin c => (sentD i.val).isSome

private def rMainKnown (c : ℕ) (sentD bits : ℕ → Option Bool) : BitString c :=
  fun i => (sentD i.val).getD false ^^ (bits i.val).getD false

private noncomputable def rMaskLaw (c κ : ℕ) (setupResp : Option (List (List Bool) × SetupResp))
    (rMain : BitString c) : PMF (BitString κ) :=
  match setupResp with
  | none => PMF.uniformOfFintype (BitString κ)
  | some (es, resp) =>
    PMF.pure fun t : Fin κ => resp.ys.getD t.val false ^^ (ofList c (es.getD t.val []) ⬝ᵥ rMain)

private noncomputable def m0MainLaw {c κ : ℕ} (sS : HComSimState c κ) (rMain : BitString c)
    (j : Fin (4 * κ)) : PMF (BitString c) :=
  match sS.delQ j with
  | some entry => PMF.pure (entry.main + if entry.choice then rMain else 0)
  | none =>
    let eqs0 := (sS.openEqs j).map fun e => (e.vec, e.tagBit)
    if hne : (linSol c eqs0).Nonempty then PMF.uniformOfFinset (linSol c eqs0) hne
    else PMF.pure 0

private noncomputable def m0MaskLaw {c κ : ℕ} (sS : HComSimState c κ) (rMask : BitString κ)
    (j : Fin (4 * κ)) (m0M : BitString c) : PMF (BitString κ) :=
  match sS.delQ j with
  | some entry => PMF.pure (entry.mask + if entry.choice then rMask else 0)
  | none =>
    match sS.setupResp with
    | none => PMF.uniformOfFintype (BitString κ)
    | some (es, resp) =>
      PMF.pure fun t : Fin κ =>
        (resp.tags.getD t.val []).getD j.val false ^^ (ofList c (es.getD t.val []) ⬝ᵥ m0M)

private noncomputable def m0SessLaw {c κ : ℕ} (sS : HComSimState c κ) (rMain : BitString c)
    (rMask : BitString κ) (j : Fin (4 * κ)) : PMF (BitString c × BitString κ) :=
  (m0MainLaw sS rMain j).bind fun m0M => (m0MaskLaw sS rMask j m0M).map fun m0K => (m0M, m0K)

private def mkWord {c κ : ℕ} (p : BitString c × BitString κ) : List Bool :=
  List.ofFn p.1 ++ List.ofFn p.2

private def realStateHC {c κ : ℕ} (C : Finset (Fin 2)) (sS : HComSimState c κ) (sF : HComState)
    (optS : Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ)))
    (optΔ : Option (BitString (4 * κ))) : HComHybridState × (ℕ → FixedLenOTState) :=
  let qsOpt : List (List Bool) :=
    match optS, optΔ with
    | some (rp, m0), some Δ =>
      List.ofFn fun j : Fin (4 * κ) =>
        if Δ j then listXor (c + κ) [mkWord (m0 j), mkWord rp] else mkWord (m0 j)
    | _, _ => []
  ({ sender :=
       { bits := sF.bits
         opened := sF.opened
         setup := optS.map fun p => (mkWord p.1, List.ofFn fun j => mkWord (p.2 j))
         setupResp := sS.setupResp.map Prod.snd
         sentD := sS.sentD
         sentOpen := sS.sentOpen }
     receiver :=
       if (1 : Fin 2) ∈ C then {}
       else
         { delta := optΔ.map List.ofFn
           chal := sS.chalEs.map fun es => (qsOpt, es)
           setupPassed := sS.setupPassed
           recvD := sS.recvD
           recvOpen := sS.recvOpen
           aborted := sS.aborted } },
   fun sid =>
     if h : sid < 4 * κ then
       { sS.sub sid with
         ot :=
           { (sS.sub sid).ot with
             senderMsgs := optS.map fun p =>
               ⟨mkWord (p.2 ⟨sid, h⟩), listXor (c + κ) [mkWord (p.2 ⟨sid, h⟩), mkWord p.1]⟩
             receiverChoice :=
               if (1 : Fin 2) ∈ C then (sS.sub sid).ot.receiverChoice
               else optΔ.map fun Δ => Δ ⟨sid, h⟩ } }
     else sS.sub sid)

private noncomputable def kernelHC {c κ : ℕ} (C : Finset (Fin 2))
    (st : HComSimState c κ × HComState) : PMF (HComHybridState × (ℕ → FixedLenOTState)) :=
  let sS := st.1
  let sF := st.2
  let deltaLaw : PMF (Option (BitString (4 * κ))) :=
    if (1 : Fin 2) ∉ C ∧ sS.verifierSetup then
      (PMF.uniformOfFintype (BitString (4 * κ))).map some
    else PMF.pure none
  let setupLaw : PMF (Option ((BitString c × BitString κ) ×
      (Fin (4 * κ) → BitString c × BitString κ))) :=
    if sS.committerSetup then
      (PMF.uniformOfFinset (affSet (sentDSet c sS.sentD) (rMainKnown c sS.sentD sF.bits))
        (affSet_nonempty _ _)).bind fun rMain =>
      (rMaskLaw c κ sS.setupResp rMain).bind fun rMask =>
      (pmfFinPi (m0SessLaw sS rMain rMask)).map fun m0 => some ((rMain, rMask), m0)
    else PMF.pure none
  deltaLaw.bind fun optΔ => setupLaw.map fun optS => realStateHC C sS sF optS optΔ

/-- Invariant relating `(sS, sF)` whenever committer `0` is honest (`0 ∉ C`). -/
private structure InvHC (c κ : ℕ) (C : Finset (Fin 2)) (sS : HComSimState c κ) (sF : HComState) :
    Prop where
  cap_eq : sF.cap = c
  bits_lt : ∀ id, (sF.bits id).isSome = true → id < c
  opened_eq : ∀ ids v, sF.opened ids = some v →
    (∀ id ∈ ids, (sF.bits id).isSome = true) ∧ v = xorBits sF.bits ids
  msgLen_eq : ∀ sid, (sS.sub sid).msgLen = c + κ
  sub_ge_none : ∀ sid, 4 * κ ≤ sid →
    (sS.sub sid).ot.senderMsgs = none ∧ (sS.sub sid).ot.delivered = false
  sub_sm : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.senderMsgs.isSome = sS.committerSetup
  sub_not_both : ∀ j : Fin (4 * κ),
    ¬((sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = true)
  sub_del_imp : ∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true →
    sS.committerSetup = true ∧ (sS.sub j.val).ot.receiverChoice.isSome = true
  not_cs : sS.committerSetup = false →
    sS.setupResp = none ∧ (∀ id, sS.sentD id = none) ∧ (∀ ids, sS.sentOpen ids = none) ∧
    (∀ j, sS.openEqs j = [] ∧ sS.delQ j = none)
  sentD_imp : ∀ id, (sS.sentD id).isSome = true → id < c ∧ (sF.bits id).isSome = true
  setupResp_wf : ∀ es resp, sS.setupResp = some (es, resp) →
    es.length = κ ∧ resp.ys.length = κ ∧ resp.tags.length = κ ∧
    (∀ t : Fin κ, (resp.tags.getD t.val []).length = 4 * κ) ∧
    ((1 : Fin 2) ∉ C → sS.chalEs = some es) ∧
    ∀ j : Fin (4 * κ), ∀ entry, sS.delQ j = some entry → ∀ t : Fin κ,
      (resp.tags.getD t.val []).getD j.val false =
        (entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^
          (entry.choice && resp.ys.getD t.val false))
  openEqs_ne : ∀ j : Fin (4 * κ),
    (linSol c ((sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty
  openEqs_wf : ∀ j : Fin (4 * κ), ∀ e ∈ sS.openEqs j,
    (∀ i : Fin c, e.vec i = true → (sS.sentD i.val).isSome = true) ∧
    e.vec ⬝ᵥ (fun i : Fin c => (sF.bits i.val).getD false) = e.idealVal
  sentOpen_wf : ∀ ids y tag, sS.sentOpen ids = some (y, tag) →
    sF.opened ids = some y ∧ (∀ id ∈ ids, (sS.sentD id).isSome = true) ∧
    tag.length = 4 * κ ∧
    ∀ j : Fin (4 * κ),
      match sS.delQ j with
      | none =>
        { vec := linVec c ids, idealVal := y, tagBit := tag.getD j.val false } ∈ sS.openEqs j
      | some entry =>
        tag.getD j.val false =
          ((linVec c ids ⬝ᵥ entry.main) ^^ (entry.choice && (y ^^ xorBits sS.sentD ids)))
  delQ_iff : ∀ j : Fin (4 * κ),
    ((1 : Fin 2) ∉ C → sS.delQ j = none) ∧
    ((1 : Fin 2) ∈ C →
      (sS.delQ j = none ↔ (sS.sub j.val).ot.delivered = false) ∧
      ∀ entry, sS.delQ j = some entry →
        (sS.sub j.val).ot.delivered = true ∧
        (sS.sub j.val).ot.receiverChoice = some entry.choice ∧
        (sS.sub j.val).ot.senderMsgs = some ⟨mkWord (entry.main, entry.mask),
          mkWord (entry.main, entry.mask)⟩)
  honVer_rc : (1 : Fin 2) ∉ C → ∀ j : Fin (4 * κ),
    (sS.sub j.val).ot.receiverChoice = if sS.verifierSetup then some false else none
  honVer_ab : (1 : Fin 2) ∉ C → sF.aborted = sS.aborted
  honVer_chal : (1 : Fin 2) ∉ C → ∀ es, sS.chalEs = some es →
    (0 < κ → sS.committerSetup = true) ∧ sS.verifierSetup = true ∧ es.length = κ ∧
    ∀ j : Fin (4 * κ), (sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = false
  honVer_sp : (1 : Fin 2) ∉ C → sS.setupPassed = true →
    sS.verifierSetup = true ∧ sS.chalEs.isSome = true
  honVer_recvD : (1 : Fin 2) ∉ C → ∀ id,
    ((sS.recvD id).isSome ↔ sF.comDelivered id = true) ∧
    ∀ d, sS.recvD id = some d → id < c ∧ sS.sentD id = some d
  honVer_recvOpen : (1 : Fin 2) ∉ C → ∀ ids,
    (∀ y, sS.recvOpen ids = some y ↔ sF.openDelivered ids = true ∧ sF.opened ids = some y) ∧
    (sS.recvOpen ids = none → sF.openDelivered ids = false)

/-! ### Reusable algebraic & kernel helpers for `0 ∉ C` -/

private theorem length_mkWord {c κ : ℕ} (p : BitString c × BitString κ) :
    (mkWord p).length = c + κ := by
  simp [mkWord]

private theorem getD_mkWord_lt {c κ : ℕ} (p : BitString c × BitString κ) {id : ℕ} (h : id < c) :
    (mkWord p).getD id false = p.1 ⟨id, h⟩ := by
  simp [mkWord, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]

private theorem getD_mkWord_add {c κ : ℕ} (p : BitString c × BitString κ) (t : Fin κ) :
    (mkWord p).getD (c + t.val) false = p.2 t := by
  simp [mkWord, List.getD_eq_getElem?_getD, t.isLt]

private theorem ofList_mkWord {c κ : ℕ} (p : BitString c × BitString κ) :
    ofList c (mkWord p) = p.1 := funext fun i => getD_mkWord_lt p i.isLt

private theorem checkVal_mkWord {c κ : ℕ} (p : BitString c × BitString κ) (t : Fin κ)
    (e : List Bool) :
    checkVal c t.val e (mkWord p) = (p.2 t ^^ (ofList c e ⬝ᵥ p.1)) := by
  simp only [checkVal, dotMain, getD_mkWord_add, ofList_mkWord]

private theorem xorList_mkWord {c κ : ℕ} (p : BitString c × BitString κ) {ids : List ℕ}
    (hids : ∀ id ∈ ids, id < c) :
    xorList (mkWord p) ids = linVec c ids ⬝ᵥ p.1 := by
  rw [← linVec_dotProduct_ofList (mkWord p) hids, ofList_mkWord]

private theorem listXor_mkWord_pair {c κ : ℕ} (p q : BitString c × BitString κ) :
    listXor (c + κ) [mkWord p, mkWord q] = mkWord (p.1 + q.1, p.2 + q.2) := by
  refine List.ext_getElem (by simp [length_mkWord]) fun i hi _ => ?_
  have hiL : i < c + κ := by simpa [length_mkWord] using hi
  have hget := getD_listXor_pair (c + κ) (mkWord p) (mkWord q) i hiL
  have h1 : (listXor (c + κ) [mkWord p, mkWord q])[i] =
      (listXor (c + κ) [mkWord p, mkWord q]).getD i false := by
    simp [List.getD_eq_getElem?_getD, hiL]
  have h2 : (mkWord (p.1 + q.1, p.2 + q.2))[i] =
      (mkWord (p.1 + q.1, p.2 + q.2)).getD i false := by
    simp [List.getD_eq_getElem?_getD, length_mkWord, hiL]
  rw [h1, h2, hget]
  by_cases hic : i < c
  · simp only [getD_mkWord_lt _ hic, Pi.add_apply, Bool.add_eq_xor]
  · have ht : i - c < κ := by omega
    have hiEq : i = c + (i - c) := by omega
    conv_lhs => rw [hiEq]
    conv_rhs => rw [hiEq]
    simp only [getD_mkWord_add _ ⟨i - c, ht⟩, Pi.add_apply, Bool.add_eq_xor]

private theorem dotProduct_openEq_rMain {c : ℕ} {sentD bits : ℕ → Option Bool}
    {rMain : BitString c} {e : OpenEq c}
    (hr : rMain ∈ affSet (sentDSet c sentD) (rMainKnown c sentD bits))
    (hsupp : ∀ i : Fin c, e.vec i = true → (sentD i.val).isSome = true)
    (hval : e.vec ⬝ᵥ (fun i : Fin c => (bits i.val).getD false) = e.idealVal) :
    e.vec ⬝ᵥ rMain = ((e.vec ⬝ᵥ fun i : Fin c => (sentD i.val).getD false) ^^ e.idealVal) := by
  rw [← hval, ← Bool.add_eq_xor, ← dotProduct_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases he : e.vec i
  · simp [Bool.mul_eq_and]
  · have hi : i ∈ sentDSet c sentD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp i he⟩
    have hri := (mem_affSet_iff.mp hr) i hi
    simp [hri, rMainKnown, Bool.mul_eq_and, Bool.add_eq_xor]

private def InvHCState (c κ : ℕ) (C : Finset (Fin 2)) : HComSimState c κ × HComState → Prop
  | (sS, sF) => InvHC c κ C sS sF

private theorem mem_of_mem_support_uniformOfFinset {α : Type*} {S : Finset α} {hS : S.Nonempty}
    {x : α} (hx : x ∈ (PMF.uniformOfFinset S hS).support) : x ∈ S := by
  by_contra hnot
  simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply, hnot] at hx

private theorem realStep_outer_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {nq : HComNetQ} {sH sH' : HComHybridState} {sub : ℕ → FixedLenOTState} {r : HComNetR}
    (h : ((hComHybrid0 cap κ C).handle (.inr nq)).run sH = pure (r, sH')) :
    realStep cap κ C (.inr (.inr (.outer nq))) (sH, sub) =
      PMF.pure (.inr (.inl r), (sH', sub)) := by
  rw [realStep_outer, h]
  erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem realStep_sub_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {sid : ℕ}
    {rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor}
    {sH : HComHybridState} {sub sub' : ℕ → FixedLenOTState}
    {r : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply}
    (hr : (routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sub sid)).1 = r)
    (hsub : ∀ sid', Function.update sub sid
      (routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sub sid)).2 sid' = sub' sid') :
    realStep cap κ C (.inr (.inr (.sub sid rq))) (sH, sub) =
      PMF.pure (.inr (.inr r), (sH, sub')) := by
  rw [realStep_sub]
  exact congrArg PMF.pure (Prod.ext (congrArg (Sum.inr ∘ Sum.inr) hr)
    (Prod.ext rfl (funext hsub)))

private def StepHC (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComExecQ)
    (sS : HComSimState (cap κ) κ) (sF : HComState) : Prop :=
  (kernelHC C (sS, sF)).bind (fun t => realStep cap κ C q t) =
    (idealStep cap κ C q (sS, sF)).bind (fun y => (kernelHC C y.2).map (y.1, ·)) ∧
  ∀ y ∈ (idealStep cap κ C q (sS, sF)).support, InvHCState (cap κ) κ C y.2

private theorem stepHC_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {sS sS' : HComSimState (cap κ) κ} {sF sF' : HComState} (r : HComExecSpec q)
    (hideal : idealStep cap κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ optΔ optS,
      (sS.committerSetup = true ↔ optS.isSome = true) →
      ((1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) →
      (∀ rp m0, optS = some (rp, m0) →
        rp.1 ∈ affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) ∧
        rp.2 ∈ (rMaskLaw (cap κ) κ sS.setupResp rp.1).support ∧
        ∀ j : Fin (4 * κ), m0 j ∈ (m0SessLaw sS rp.1 rp.2 j).support) →
      realStep cap κ C q (realStateHC C sS sF optS optΔ) =
        PMF.pure (r, realStateHC C sS' sF' optS optΔ))
    (hI' : InvHC (cap κ) κ C sS' sF')
    (hvs : sS'.verifierSetup = sS.verifierSetup := by rfl)
    (hcs : sS'.committerSetup = sS.committerSetup := by rfl)
    (haff : affSet (sentDSet (cap κ) sS'.sentD) (rMainKnown (cap κ) sS'.sentD sF'.bits) =
      affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) := by rfl)
    (hsr : sS'.setupResp = sS.setupResp := by rfl)
    (hm0 : ∀ rMain rMask j, m0SessLaw sS' rMain rMask j = m0SessLaw sS rMain rMask j :=
      by intro _ _ _; rfl) : StepHC cap κ C q sS sF := by
  refine ⟨?_, fun y hy => ?_⟩
  · rw [hideal, PMF.pure_bind]
    dsimp only [kernelHC]
    rw [hvs, hcs]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ hΔ => ?_
    have hΔiff : ((1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) := by
      split_ifs at hΔ with h1
      · rw [PMF.mem_support_map_iff] at hΔ
        obtain ⟨Δ, _, rfl⟩ := hΔ
        simp [h1]
      · rw [PMF.mem_support_pure_iff] at hΔ
        subst hΔ
        simp [h1]
    by_cases hcsT : sS.committerSetup = true
    · simp only [hcsT, ↓reduceIte, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
      have haffPMF : PMF.uniformOfFinset
          (affSet (sentDSet (cap κ) sS'.sentD) (rMainKnown (cap κ) sS'.sentD sF'.bits))
          (affSet_nonempty _ _) =
          PMF.uniformOfFinset
          (affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits))
          (affSet_nonempty _ _) := by congr 1
      rw [haffPMF, hsr]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM => ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rMask hrK => ?_
      have hm0Eq : pmfFinPi (m0SessLaw sS' rMain rMask) = pmfFinPi (m0SessLaw sS rMain rMask) :=
        congrArg pmfFinPi (funext (hm0 rMain rMask))
      rw [hm0Eq]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 hm0s => ?_
      have hrMem : rMain ∈ affSet (sentDSet (cap κ) sS.sentD)
          (rMainKnown (cap κ) sS.sentD sF.bits) := by
        by_contra hnot
        simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply, hnot] at hrM
      have hm0Mem (j : Fin (4 * κ)) : m0 j ∈ (m0SessLaw sS rMain rMask j).support := by
        rw [PMF.mem_support_iff, pmfFinPi_apply] at hm0s
        intro h0
        exact hm0s (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      exact hreal optΔ (some ((rMain, rMask), m0)) (by simp [hcsT]) hΔiff
        fun rp m0' heq => by
          rcases Prod.mk.inj (Option.some.inj heq) with ⟨rfl, rfl⟩
          exact ⟨hrMem, hrK, hm0Mem⟩
    · have hcsF : sS.committerSetup = false := Bool.eq_false_iff.mpr hcsT
      simp only [hcsF, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.pure_map]
      exact hreal optΔ none (by simp [hcsF]) hΔiff (fun _ _ h => by cases h)
  · rcases y with ⟨r', sS1, sF1⟩
    rw [hideal, PMF.mem_support_pure_iff] at hy
    rcases Prod.mk.inj hy with ⟨_, hs⟩
    rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
    exact hI'

/-! ### Key sampling / disintegration steps (`0 ∉ C`) -/

private def splitBitString (c κ : ℕ) : BitString (c + κ) ≃ BitString c × BitString κ :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin c) (Fin κ) Bool)

private theorem ofFn_eq_mkWord_split {c κ : ℕ} (w : BitString (c + κ)) :
    List.ofFn w = mkWord (splitBitString c κ w) := by
  refine List.ext_getElem (by simp [length_mkWord]) fun i hi _ => ?_
  have hiL : i < c + κ := by simpa using hi
  have hget : (mkWord (splitBitString c κ w))[i] =
      (mkWord (splitBitString c κ w)).getD i false := by
    simp [List.getD_eq_getElem?_getD, length_mkWord, hiL]
  rw [List.getElem_ofFn, hget]
  by_cases hic : i < c
  · simp only [getD_mkWord_lt _ hic, splitBitString, Equiv.trans_apply,
      Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.refl_apply]
    rfl
  · have ht : i - c < κ := by omega
    have hiEq : i = c + (i - c) := by omega
    conv_rhs => rw [hiEq]
    rw [getD_mkWord_add _ ⟨i - c, ht⟩]
    dsimp only [splitBitString, Equiv.trans_apply, Equiv.sumArrowEquivProdArrow_apply_snd,
      Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm]
    congr 1
    exact Fin.ext (by simp [finSumFinEquiv_apply_right]; omega)

private theorem uniform_splitBitString (c κ : ℕ) :
    (PMF.uniformOfFintype (BitString (c + κ))).map (splitBitString c κ) =
      (PMF.uniformOfFintype (BitString c)).bind fun rM =>
        (PMF.uniformOfFintype (BitString κ)).map fun rK => (rM, rK) := by
  rw [Probability.PMF.uniformOfFintype_map_equiv]
  ext ⟨rM, rK⟩
  rw [PMF.uniformOfFintype_apply, PMF.bind_apply, tsum_eq_single rM]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.mul_inv]
  · intro x hx
    simp [PMF.map_apply, Ne.symm hx]

private theorem stepHC_startCommitterSetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer .startCommitterSetup))) sS sF := by
  by_cases hcs : sS.committerSetup = true
  · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS hcsI _ _ => ?_) hI
    · rw [idealStep_outer]
      simp [simOuter, h0, hcs, ProbOracleComp.runWith_pure]
    · rw [realStep_outer]
      have his : optS.isSome = true := hcsI.mp hcs
      simp only [hComHybrid0, realStateHC, h0, Option.isSome_map, his, Bool.or_true, ↓reduceIte,
        StateT.run, liftDynParty_fixed_pure]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · have hcsF : sS.committerSetup = false := Bool.eq_false_iff.mpr hcs
    obtain ⟨hsrNone, hsdNone, hsoNone, hoeNil⟩ := hI.not_cs hcsF
    let dummy := List.replicate (cap κ + κ) false
    let sub' := fun sid =>
      if sid < 4 * κ && (sS.sub sid).ot.senderMsgs.isNone then
        { sS.sub sid with ot := { (sS.sub sid).ot with senderMsgs := some ⟨dummy, dummy⟩ } }
      else sS.sub sid
    let sS' : HComSimState (cap κ) κ := { sS with committerSetup := true, sub := sub' }
    have hsmNone (j : Fin (4 * κ)) : (sS.sub j.val).ot.senderMsgs = none :=
      Option.isNone_iff_eq_none.mp
        (Option.isSome_eq_false_iff.mp (by simpa [hcsF] using hI.sub_sm j))
    have hI' : InvHC (cap κ) κ C sS' sF :=
      { hI with
        msgLen_eq := fun sid => by dsimp only [sS', sub']; split_ifs <;> exact hI.msgLen_eq sid
        sub_ge_none := fun sid hge => by
          have hlt : ¬ (sid < 4 * κ) := by omega
          simpa [sS', sub', hlt] using hI.sub_ge_none sid hge
        sub_sm := fun j => by simp [sS', sub', j.isLt, hsmNone j]
        sub_not_both := fun j => by
          simp only [sS', sub', j.isLt, hsmNone j, Option.isNone_none, decide_true, Bool.and_self,
            ↓reduceIte]
          exact hI.sub_not_both j
        sub_del_imp := fun j hdel => by
          simp only [sS', sub', j.isLt, hsmNone j, Option.isNone_none, decide_true, Bool.and_self,
            ↓reduceIte] at hdel
          exact ⟨rfl, by
            simp only [sS', sub', j.isLt, hsmNone j, Option.isNone_none, decide_true, Bool.and_self,
              ↓reduceIte]
            exact (hI.sub_del_imp j hdel).2⟩
        not_cs := fun h => by simp [sS'] at h
        delQ_iff := fun j => by
          refine ⟨(hI.delQ_iff j).1, fun h1 => ?_⟩
          have hdel0 : (sS.sub j.val).ot.delivered = false :=
            ((hI.delQ_iff j).2 h1).1.mp (hoeNil j).2
          have hsubEq : (sub' j.val).ot.delivered = false := by
            simp [sub', j.isLt, hsmNone j, hdel0]
          exact ⟨by simp [sS', (hoeNil j).2, hsubEq],
            fun entry he => by simp [sS', (hoeNil j).2] at he⟩
        honVer_rc := fun h1 j => by
          simp only [sS', sub', j.isLt, hsmNone j, Option.isNone_none, decide_true, Bool.and_self,
            ↓reduceIte]
          exact hI.honVer_rc h1 j
        honVer_chal := fun h1 es hch => by
          obtain ⟨_, hvs, hlen, hdelAll⟩ := hI.honVer_chal h1 es hch
          refine ⟨fun _ => rfl, hvs, hlen, fun j => ?_⟩
          simp only [sS', sub', j.isLt, hsmNone j, Option.isNone_none, decide_true, Bool.and_self,
            ↓reduceIte]
          exact hdelAll j }
    refine ⟨?_, fun y hy => ?_⟩
    · rw [idealStep_outer]
      simp only [simOuter, h0, hcsF, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
      dsimp only [kernelHC]
      simp only [hcsF, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.pure_map,
        PMF.bind_bind, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => ?_
      rw [realStep_outer]
      conv_lhs => dsimp only [hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run]
      simp only [h0, decide_false, Option.map_none, Option.isSome_none, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, closeEval_runFrom_liftDynParty_fixed_sample_bind,
        eval_uniformBits, uniformList, eval_sampleBitList, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      have haffR : PMF.uniformOfFinset
            (affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits))
            (affSet_nonempty _ _) = PMF.uniformOfFintype (BitString (cap κ)) := by
        have hE : sentDSet (cap κ) sS.sentD = ∅ := by
          ext i
          simp [sentDSet, hsdNone]
        have hU : affSet (∅ : Finset (Fin (cap κ)))
            (rMainKnown (cap κ) sS.sentD sF.bits) = Finset.univ := by
          ext x
          simp [mem_affSet_iff]
        ext x
        simp [hE, hU, PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply]
      have hm0Eq (rM : BitString (cap κ)) (rK : BitString κ) :
          pmfFinPi (m0SessLaw sS' rM rK) =
            (PMF.uniformOfFintype (Fin (4 * κ) → BitString (cap κ + κ))).map
              (fun f j => splitBitString (cap κ) κ (f j)) := by
        have hsess (j : Fin (4 * κ)) :
            m0SessLaw sS' rM rK j =
              (PMF.uniformOfFintype (BitString (cap κ + κ))).map (splitBitString (cap κ) κ) := by
          rw [uniform_splitBitString]
          simp only [m0SessLaw, m0MainLaw, m0MaskLaw, sS', (hoeNil j).1, (hoeNil j).2, hsrNone,
            List.map_nil, linSol_nil, Finset.univ_nonempty, ↓reduceDIte]
          rfl
        rw [← pmfFinPi_uniformOfFintype, pmfFinPi_map]
        exact congrArg pmfFinPi (funext hsess)
      have hrMaskNone (rM : BitString (cap κ)) :
          rMaskLaw (cap κ) κ sS.setupResp rM = PMF.uniformOfFintype (BitString κ) := by
        simp [rMaskLaw, hsrNone]
      rw [haffR]
      simp only [hrMaskNone, PMF.map_comp, Function.comp_def]
      dsimp only [sS', sub', dummy] at hm0Eq
      have hsplitR {α : Type} (F : BitString (cap κ) → BitString κ → PMF α) :
          ((PMF.uniformOfFintype (BitString (cap κ))).bind fun rM =>
            (PMF.uniformOfFintype (BitString κ)).bind fun rK => F rM rK) =
          (PMF.uniformOfFintype (BitString (cap κ + κ))).bind fun rVec =>
            F (splitBitString (cap κ) κ rVec).1 (splitBitString (cap κ) κ rVec).2 := by
        have hbm : ((PMF.uniformOfFintype (BitString (cap κ + κ))).map
            (splitBitString (cap κ) κ)).bind (fun p => F p.1 p.2) =
            (PMF.uniformOfFintype (BitString (cap κ + κ))).bind fun rVec =>
              F (splitBitString (cap κ) κ rVec).1 (splitBitString (cap κ) κ rVec).2 :=
          PMF.bind_map ..
        rw [← hbm, uniform_splitBitString, PMF.bind_bind]
        simp only [PMF.bind_map]
        rfl
      conv_rhs => rw [hsplitR]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rVec _ => ?_
      rw [hm0Eq (splitBitString (cap κ) κ rVec).1 (splitBitString (cap κ) κ rVec).2, PMF.map_comp,
        PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun m0Vec _ => ?_
      dsimp only [Function.comp_def]
      rw [liftDynParty_fixed_bind]
      erw [Machine.runFrom_bind, runFrom_eagerFixed_sendLoop h0, pure_bind,
        liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      congr 1
      have hm0L : (List.ofFn fun j : Fin (4 * κ) => List.ofFn (m0Vec j)) =
          (List.ofFn fun j : Fin (4 * κ) => mkWord (splitBitString (cap κ) κ (m0Vec j))) :=
        congrArg List.ofFn (funext fun j => ofFn_eq_mkWord_split (m0Vec j))
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only [realStateHC]
        refine congrArg₂ HComHybridState.mk ?_ ?_
        · simp [ofFn_eq_mkWord_split rVec, hm0L, Prod.mk.eta]
        · by_cases h1 : (1 : Fin 2) ∈ C
          · simp [h1]
          · cases hch : sS.chalEs with
            | none => simp [h1]
            | some es =>
              have hκ0 : κ = 0 := by
                by_contra hne
                exact hcs ((hI.honVer_chal h1 es hch).1 (Nat.pos_of_ne_zero hne))
              subst hκ0
              cases optΔ <;> simp [h1]
      · funext sid
        by_cases hlt : sid < 4 * κ
        · have hml := hI.msgLen_eq sid
          have hfit : fitOTMessages (cap κ + κ)
              ⟨mkWord (splitBitString (cap κ) κ (m0Vec ⟨sid, hlt⟩)),
               listXor (cap κ + κ) [mkWord (splitBitString (cap κ) κ (m0Vec ⟨sid, hlt⟩)),
                 mkWord (splitBitString (cap κ) κ rVec)]⟩ =
              ⟨mkWord (splitBitString (cap κ) κ (m0Vec ⟨sid, hlt⟩)),
               listXor (cap κ + κ) [mkWord (splitBitString (cap κ) κ (m0Vec ⟨sid, hlt⟩)),
                 mkWord (splitBitString (cap κ) κ rVec)]⟩ :=
            fitOTMessages_eq (length_mkWord _) (by simp)
          simp only [sendFixedLenSubState, realStateHC, hlt, ↓reduceIte, ↓reduceDIte,
            hsmNone ⟨sid, hlt⟩, Option.isNone_none, Option.map_some, hml, decide_true,
            Bool.and_self, hm0L, ofFn_eq_mkWord_split rVec, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, Option.getD_some, Prod.mk.eta, hfit]
        · simp [sendFixedLenSubState, realStateHC, hlt]
    · rcases y with ⟨r', sS1, sF1⟩
      rw [idealStep_outer] at hy
      simp only [simOuter, h0, hcsF, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rcases Prod.mk.inj hy with ⟨_, hs⟩
      rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
      exact hI'

private theorem stepHC_sendCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (id : ℕ) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.sendCommit id)))) sS sF := by
  cases hsd : sS.sentD id with
  | some d =>
    refine stepHC_pure (.inr (.inl (.commitBit (some d)))) ?_ (fun optΔ optS _ _ _ => ?_) hI
    · rw [idealStep_outer]
      simp [simOuter, h0, hsd, ProbOracleComp.runWith_pure]
    · exact realStep_outer_pure (by simp [hComHybrid0, h0, hsd, StateT.run])
  | none =>
    by_cases hcs : sS.committerSetup = false
    · refine stepHC_pure (.inr (.inl (.commitBit none))) ?_ (fun optΔ optS hcsI _ _ => ?_) hI
      · rw [idealStep_outer]
        simp [simOuter, h0, hsd, hcs, ProbOracleComp.runWith_pure]
      · have hopt : optS = none :=
          Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (by
            by_contra h
            have := hcsI.mpr (Bool.eq_true_of_not_eq_false h)
            simp [hcs] at this))
        exact realStep_outer_pure (by
          simp [hComHybrid0, h0, hsd, hopt, StateT.run])
    · have hcsT : sS.committerSetup = true := Bool.eq_true_of_not_eq_false hcs
      cases hb : sF.bits id with
      | none =>
        refine stepHC_pure (.inr (.inl (.commitBit none))) ?_ (fun optΔ optS _ _ _ => ?_) hI
        · rw [idealStep_outer]
          simp only [simOuter, h0, hsd, hcsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor, HComState.stepBackdoor, hb,
            Option.isSome_none, PMF.pure_bind]
          cases sF.aborted <;> simp [ProbOracleComp.runWith_pure]
        · rw [realStep_outer]
          simp only [hComHybrid0, realStateHC, h0, hsd, hb, ↓reduceIte, StateT.run]
          cases optS <;>
            erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure,
              PMF.pure_map]
      | some b =>
        have hid : id < cap κ := hI.bits_lt id (by simp [hb])
        let idx : Fin (cap κ) := ⟨id, hid⟩
        have hnotMem : idx ∉ sentDSet (cap κ) sS.sentD := by simp [sentDSet, idx, hsd]
        let sS' (d : Bool) : HComSimState (cap κ) κ :=
          { sS with sentD := Function.update sS.sentD id (some d) }
        have hI' (d : Bool) : InvHC (cap κ) κ C (sS' d) sF :=
          { hI with
            not_cs := fun h => by simp [sS', hcsT] at h
            sentD_imp := fun id' h' => by
              by_cases h : id' = id
              · subst h
                exact ⟨hid, by simp [hb]⟩
              · simpa [sS', Function.update_of_ne h] using hI.sentD_imp id'
                  (by simpa [sS', Function.update_of_ne h] using h')
            openEqs_wf := fun j e he => by
              obtain ⟨hs, hv⟩ := hI.openEqs_wf j e he
              refine ⟨fun i hi => ?_, hv⟩
              by_cases h : i.val = id
              · simp [sS', h]
              · simpa [sS', Function.update_of_ne h] using hs i hi
            sentOpen_wf := fun ids y tag ho => by
              obtain ⟨h1, h2, h3, h4⟩ := hI.sentOpen_wf ids y tag ho
              refine ⟨h1, fun id' hid' => ?_, h3, fun j => ?_⟩
              · by_cases h : id' = id
                · simp [sS', h]
                · simpa [sS', Function.update_of_ne h] using h2 id' hid'
              · have hne : id ∉ ids := fun hmem => by
                  have := h2 id hmem
                  simp [hsd] at this
                have hxor : xorBits (Function.update sS.sentD id (some d)) ids =
                    xorBits sS.sentD ids := by
                  have hids' : ∀ x ∈ ids, x < cap κ := fun x hx => (hI.sentD_imp x (h2 x hx)).1
                  rw [← linVec_dotProduct_eq_xorBits _ hids',
                    ← linVec_dotProduct_eq_xorBits _ hids']
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases h : i.val = id
                  · simp [linVec_apply_of_notMem (h ▸ hne), Bool.mul_eq_and]
                  · simp [Function.update_of_ne h]
                simpa [sS', hxor] using h4 j
            honVer_recvD := fun h1 id' => by
              refine ⟨(hI.honVer_recvD h1 id').1, fun d' hd' => ?_⟩
              obtain ⟨hlt, hsd'⟩ := (hI.honVer_recvD h1 id').2 d' hd'
              have hne : id' ≠ id := fun e => by simp [e, hsd] at hsd'
              exact ⟨hlt, by simp [sS', Function.update_of_ne hne, hsd']⟩ }
        have hideal : idealStep cap κ C (.inr (.inr (.outer (.sendCommit id)))) (sS, sF) =
            (PMF.uniformOfFintype Bool).map fun d =>
              (.inr (.inl (.commitBit (some d))), (sS' d, sF)) := by
          rw [idealStep_outer]
          simp only [simOuter, h0, hsd, hcsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor, HComState.stepBackdoor, hb,
            Option.isSome_some, PMF.pure_bind, ProbOracleComp.runWith_sample, eval_unifBool,
            ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map,
            Function.comp_def]
          rw [PMF.map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
          simp [sS', hcsT]
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hideal, PMF.bind_map]
          dsimp only [kernelHC]
          simp only [hcsT, ↓reduceIte, sS', PMF.bind_bind, PMF.bind_map, PMF.map_bind,
            PMF.map_comp, Function.comp_def]
          pmf_hoist (if (1 : Fin 2) ∉ C ∧ sS.verifierSetup = true then
            (PMF.uniformOfFintype (BitString (4 * κ))).map some else PMF.pure none)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => ?_
          rw [uniform_affSet_eq_bind_insert hnotMem, PMF.bind_bind]
          let eB : Bool ≃ Bool :=
            { toFun := (b ^^ ·), invFun := (b ^^ ·)
              left_inv := fun x => by cases b <;> cases x <;> rfl
              right_inv := fun x => by cases b <;> cases x <;> rfl }
          conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv eB, PMF.bind_map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun rBit _ => ?_
          dsimp only [Function.comp_def, eB, Equiv.coe_fn_mk]
          have haffU : affSet (sentDSet (cap κ) (Function.update sS.sentD id (some (b ^^ rBit))))
                (rMainKnown (cap κ) (Function.update sS.sentD id (some (b ^^ rBit))) sF.bits) =
              affSet (insert idx (sentDSet (cap κ) sS.sentD))
                (Function.update (rMainKnown (cap κ) sS.sentD sF.bits) idx rBit) := by
            ext rM
            simp only [mem_affSet_iff, Finset.mem_insert, sentDSet, Finset.mem_filter,
              Finset.mem_univ, true_and]
            refine forall_congr' fun i => ?_
            by_cases hi : i = idx
            · subst hi
              have hxb : ((b ^^ rBit) ^^ b) = rBit := by cases b <;> cases rBit <;> rfl
              simp [idx, rMainKnown, hb, hxb]
            · have hne : i.val ≠ id := fun e => hi (Fin.ext e)
              simp [hi, Function.update_of_ne hne, rMainKnown]
          have hpmfU : PMF.uniformOfFinset
                (affSet (sentDSet (cap κ) (Function.update sS.sentD id (some (b ^^ rBit))))
                  (rMainKnown (cap κ) (Function.update sS.sentD id (some (b ^^ rBit))) sF.bits))
                (affSet_nonempty _ _) =
              PMF.uniformOfFinset (affSet (insert idx (sentDSet (cap κ) sS.sentD))
                (Function.update (rMainKnown (cap κ) sS.sentD sF.bits) idx rBit))
                (affSet_nonempty _ _) := by congr 1
          rw [hpmfU]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM => ?_
          have hri : rMain idx = rBit := by
            have hmem : rMain ∈ affSet (insert idx (sentDSet (cap κ) sS.sentD))
                (Function.update (rMainKnown (cap κ) sS.sentD sF.bits) idx rBit) := by
              by_contra hnot
              simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply, hnot] at hrM
            simpa using (mem_affSet_iff.mp hmem) idx (Finset.mem_insert_self _ _)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun rMask _ => ?_
          refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ => ?_
          rw [realStep_outer]
          simp only [hComHybrid0, realStateHC, h0, hsd, hb, Option.map_some, ↓reduceIte,
            StateT.run, liftDynParty_fixed_pure, getD_mkWord_lt _ hid]
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
          simp [idx, hri]
        · rw [hideal, PMF.mem_support_map_iff] at hy
          obtain ⟨d, _, rfl⟩ := hy
          exact hI' d

private theorem sendSetupResponse_m0_dis {c κ : ℕ} (es : List (List Bool)) (ys : BitString κ)
    {sS : HComSimState c κ} (hsr : sS.setupResp = none)
    (rMain : BitString c) (rMask : BitString κ)
    (hys : ys = fun t : Fin κ => rMask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ rMain)) :
    let mkResp (cols : Fin (4 * κ) → BitString κ) : SetupResp :=
      { ys := List.ofFn ys
        tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }
    let sS' (cols : Fin (4 * κ) → BitString κ) : HComSimState c κ :=
      { sS with setupResp := some (es, mkResp cols) }
    let colLaw (j : Fin (4 * κ)) : PMF (BitString κ) :=
      match sS.delQ j with
      | some entry =>
        PMF.pure fun t : Fin κ =>
          entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^ (entry.choice && ys t)
      | none => PMF.uniformOfFintype (BitString κ)
    (pmfFinPi (m0SessLaw sS rMain rMask)).map (fun m0 =>
        ((fun j t => (m0 j).2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ (m0 j).1)), m0)) =
      (pmfFinPi colLaw).bind fun cols =>
        (pmfFinPi (m0SessLaw (sS' cols) rMain rMask)).map (cols, ·) := by
  dsimp only
  let mkResp (cols : Fin (4 * κ) → BitString κ) : SetupResp :=
    { ys := List.ofFn ys
      tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }
  let sS' (cols : Fin (4 * κ) → BitString κ) : HComSimState c κ :=
    { sS with setupResp := some (es, mkResp cols) }
  let colLaw (j : Fin (4 * κ)) : PMF (BitString κ) :=
    match sS.delQ j with
    | some entry =>
      PMF.pure fun t : Fin κ =>
        entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^ (entry.choice && ys t)
    | none => PMF.uniformOfFintype (BitString κ)
  have hm0_dis (j : Fin (4 * κ)) :
      (m0SessLaw sS rMain rMask j).map
        (fun p => ((fun t : Fin κ => p.2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ p.1)), p)) =
      (colLaw j).bind fun col => (m0SessLaw (sS' (fun _ => col)) rMain rMask j).map (col, ·) := by
    cases hdel : sS.delQ j with
    | some entry =>
      simp only [m0SessLaw, m0MainLaw, m0MaskLaw, colLaw, sS', hdel, PMF.pure_bind, PMF.pure_map]
      congr 1
      refine Prod.ext ?_ rfl
      funext t
      rw [hys]
      cases entry.choice
      · simp
      · simp only [↓reduceIte, Bool.true_and, Pi.add_apply, dotProduct_add, Bool.add_eq_xor]
        cases entry.mask t <;> cases rMask t <;>
          cases ofList c (es.getD t.val []) ⬝ᵥ entry.main <;>
          cases ofList c (es.getD t.val []) ⬝ᵥ rMain <;> rfl
    | none =>
      have hml (col : BitString κ) :
          m0MainLaw { sS with setupResp := some (es, mkResp (fun _ => col)) } rMain j =
            m0MainLaw sS rMain j := rfl
      simp only [m0SessLaw, m0MaskLaw, colLaw, hdel, hsr, sS', PMF.map_bind,
        PMF.map_comp, PMF.pure_map, Function.comp_def]
      simp_rw [hml]
      pmf_hoist (m0MainLaw sS rMain j)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun m0M _ => ?_
      let dotM : BitString κ := fun t => ofList c (es.getD t.val []) ⬝ᵥ m0M
      let shiftM : BitString κ ≃ BitString κ :=
        { toFun := (· + dotM), invFun := (· + dotM)
          left_inv := fun x => by dsimp only; rw [add_assoc, add_self_bitString, add_zero]
          right_inv := fun x => by dsimp only; rw [add_assoc, add_self_bitString, add_zero] }
      conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv shiftM, PMF.bind_map]
      rw [PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun m0K _ => ?_
      dsimp only [Function.comp_def]
      congr 1
      refine Prod.ext ?_ ?_
      · funext t
        simp [shiftM, dotM, Bool.add_eq_xor]
      · refine Prod.ext rfl ?_
        funext t
        simp only [mkResp, shiftM, dotM, Equiv.coe_fn_mk, getD_ofFnHC, Pi.add_apply,
          Bool.add_eq_xor]
        cases m0K t <;> cases ofList c (es.getD t.val []) ⬝ᵥ m0M <;> rfl
  have h1 : (pmfFinPi (m0SessLaw sS rMain rMask)).map (fun m0 j =>
        ((fun t : Fin κ => (m0 j).2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ (m0 j).1)), m0 j)) =
      (pmfFinPi colLaw).bind fun cols =>
        (pmfFinPi (m0SessLaw (sS' cols) rMain rMask)).map fun m0 j => (cols j, m0 j) := by
    rw [pmfFinPi_map (φ := fun _ (p : BitString c × BitString κ) =>
        ((fun t : Fin κ => p.2 t ^^ (ofList c (es.getD t.val []) ⬝ᵥ p.1)), p)),
      congrArg pmfFinPi (funext hm0_dis), ← pmfFinPi_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun cols _ => ?_
    rw [pmfFinPi_map (φ := fun j (p : BitString c × BitString κ) => (cols j, p))]
    refine congrArg pmfFinPi (funext fun j => ?_)
    congr 1
    cases hdel : sS.delQ j <;> simp [m0SessLaw, m0MainLaw, m0MaskLaw, hdel, sS', mkResp]
  have h2 := congrArg (PMF.map fun f => (fun j => (f j).1, fun j => (f j).2)) h1
  simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def] using h2

private theorem stepHC_sendSetupResponse {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (es : List (List Bool)) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.sendSetupResponse es)))) sS sF := by
  cases hsr : sS.setupResp with
  | some p =>
    refine stepHC_pure (.inr (.inl (.setupResp (some p.2)))) ?_ (fun optΔ optS _ _ _ => ?_) hI
    · rw [idealStep_outer]
      simp [simOuter, h0, hsr, ProbOracleComp.runWith_pure]
    · rw [realStep_outer]
      simp only [hComHybrid0, realStateHC, h0, hsr, Option.map_some, ↓reduceIte, StateT.run,
        liftDynParty_fixed_pure]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | none =>
    let authOk := if (1 : Fin 2) ∈ C then true else sS.chalEs == some es
    by_cases hcond : (sS.committerSetup && authOk && (es.length == κ)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hcsT, hauth⟩, hlen⟩
      have hchalEq : (1 : Fin 2) ∉ C → sS.chalEs = some es := fun h1 => by
        simpa [authOk, h1] using hauth
      let mkResp (ys : BitString κ) (cols : Fin (4 * κ) → BitString κ) : SetupResp :=
        { ys := List.ofFn ys
          tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }
      let sS' (ys : BitString κ) (cols : Fin (4 * κ) → BitString κ) : HComSimState (cap κ) κ :=
        { sS with setupResp := some (es, mkResp ys cols) }
      let colLaw (ys : BitString κ) (j : Fin (4 * κ)) : PMF (BitString κ) :=
        match sS.delQ j with
        | some entry =>
          PMF.pure fun t : Fin κ =>
            entry.mask t ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ entry.main) ^^
              (entry.choice && ys t)
        | none => PMF.uniformOfFintype (BitString κ)
      have hideal : idealStep cap κ C (.inr (.inr (.outer (.sendSetupResponse es)))) (sS, sF) =
          (PMF.uniformOfFintype (BitString κ)).bind fun ys =>
            (pmfFinPi (colLaw ys)).map fun cols =>
              (.inr (.inl (.setupResp (some (mkResp ys cols)))), (sS' ys cols, sF)) := by
        rw [idealStep_outer]
        simp only [simOuter, h0, hsr, hcsT, hlen, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          show (if (1 : Fin 2) ∈ C then true else sS.chalEs == some es) = true from hauth,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, eval_uniformBits,
          uniformList, eval_simSetupTagsLoop, pmfFinPrefix_eq_pmfFinPi,
          ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ys _ => ?_
        rw [PMF.map]
        congr 1
        · ext g
          simp only [pmfFinPi_apply]
          refine Finset.prod_congr rfl fun j _ => ?_
          cases hdj : sS.delQ j <;> simp [colLaw, hdj]
        · funext cols
          simp [sS', mkResp, hcsT]
      refine ⟨?_, fun y hy => ?_⟩
      · rw [hideal, PMF.bind_bind]
        dsimp only [kernelHC]
        simp only [hcsT, ↓reduceIte, sS', PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
          Function.comp_def]
        pmf_hoist (if (1 : Fin 2) ∉ C ∧ sS.verifierSetup = true then
          (PMF.uniformOfFintype (BitString (4 * κ))).map some else PMF.pure none)
        refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => ?_
        pmf_hoist (PMF.uniformOfFinset (affSet (sentDSet (cap κ) sS.sentD)
          (rMainKnown (cap κ) sS.sentD sF.bits)) (affSet_nonempty _ _))
        refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain _ => ?_
        let dotR : BitString κ := fun t => ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain
        let shiftR : BitString κ ≃ BitString κ :=
          { toFun := (· + dotR), invFun := (· + dotR)
            left_inv := fun x => by dsimp only; rw [add_assoc, add_self_bitString, add_zero]
            right_inv := fun x => by dsimp only; rw [add_assoc, add_self_bitString, add_zero] }
        conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv shiftR, PMF.bind_map]
        simp only [rMaskLaw, hsr]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun rMask _ => ?_
        let ys := shiftR rMask
        have hys : ys = fun t : Fin κ => rMask t ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain) :=
          funext fun t => by simp [ys, shiftR, dotR, Bool.add_eq_xor]
        have hrMaskEq (cols : Fin (4 * κ) → BitString κ) :
            (fun t : Fin κ => (mkResp ys cols).ys.getD t.val false ^^
              (ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain)) = rMask := funext fun t => by
          simp only [mkResp, getD_ofFnHC, hys]
          cases rMask t <;> cases ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain <;> rfl
        have hLHS_step (m0 : Fin (4 * κ) → BitString (cap κ) × BitString κ) :
            realStep cap κ C (.inr (.inr (.outer (.sendSetupResponse es))))
              (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ) =
            let cols : Fin (4 * κ) → BitString κ :=
              fun j t => (m0 j).2 t ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ (m0 j).1)
            PMF.pure (.inr (.inl (.setupResp (some (mkResp ys cols)))),
              realStateHC C (sS' ys cols) sF (some ((rMain, rMask), m0)) optΔ) := by
          rw [realStep_outer]
          have hauthR : (if (1 : Fin 2) ∈ C then true else
              match (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ).1.receiver.chal with
              | some (_, es') => es == es' | none => false) = true := by
            by_cases h1 : (1 : Fin 2) ∈ C
            · simp [h1]
            · simp [realStateHC, h1, hchalEq h1]
          have hmk : mkSetupResp (cap κ) κ (mkWord (rMain, rMask))
              (List.ofFn fun j : Fin (4 * κ) => mkWord (m0 j)) es =
              mkResp ys (fun j t =>
                (m0 j).2 t ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ (m0 j).1)) := by
            simp only [mkSetupResp, mkResp, hys]
            congr 1
            · exact congrArg List.ofFn (funext fun t => checkVal_mkWord (rMain, rMask) t _)
            · exact congrArg List.ofFn (funext fun t => congrArg List.ofFn (funext fun j => by
                rw [getD_ofFnHC]
                exact checkVal_mkWord (m0 j) t _))
          simp only [hComHybrid0, realStateHC, h0, hsr, Option.map_none, Option.map_some, hlen,
            beq_self_eq_true, ↓reduceIte, StateT.run]
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp only [h1, ↓reduceIte, Bool.true_and, hmk]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
            simp [sS']
          · simp only [h1, hchalEq h1, Option.map_some, beq_self_eq_true, ↓reduceIte,
              Bool.true_and, hmk]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
            simp [sS', hchalEq h1]
        have hLHS_rw :
            ((pmfFinPi (m0SessLaw sS rMain rMask)).bind fun m0 =>
              realStep cap κ C (.inr (.inr (.outer (.sendSetupResponse es))))
                (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ)) =
            ((pmfFinPi (m0SessLaw sS rMain rMask)).map fun m0 =>
                ((fun j t => (m0 j).2 t ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ (m0 j).1)),
                  m0)).map
              fun p => (.inr (.inl (.setupResp (some (mkResp ys p.1)))),
                realStateHC C (sS' ys p.1) sF (some ((rMain, rMask), p.2)) optΔ) := by
          rw [PMF.map_comp, PMF.map]
          exact Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ => hLHS_step m0
        rw [hLHS_rw, sendSetupResponse_m0_dis es ys hsr rMain rMask hys, PMF.map_bind]
        refine Eq.trans (b := (pmfFinPi (colLaw (shiftR rMask))).bind _)
          (congrArg (fun p : PMF (Fin (4 * κ) → BitString κ) => p.bind _) ?_) ?_
        · ext g
          simp only [pmfFinPi_apply]
          refine Finset.prod_congr rfl fun j _ => ?_
          cases hdj : sS.delQ j <;> simp [colLaw, hdj, ys]
        · refine Probability.PMF.bind_congr_on_support _ _ _ fun cols _ => ?_
          rw [PMF.map_comp, PMF.pure_bind, hrMaskEq cols]
          rfl
      · rw [hideal] at hy
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
        obtain ⟨ys, _, cols, hcols, rfl⟩ := hy
        have hcolMem (j : Fin (4 * κ)) (entry : DelQEntry (cap κ) κ) (hd : sS.delQ j = some entry) :
            cols j = fun t : Fin κ =>
              entry.mask t ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ entry.main) ^^
                (entry.choice && ys t) := by
          rw [PMF.mem_support_iff, pmfFinPi_apply] at hcols
          by_contra hne
          have h0c : colLaw ys j (cols j) = 0 := by
            simp only [colLaw, hd, PMF.pure_apply, hne, ↓reduceIte]
          exact hcols (Finset.prod_eq_zero (Finset.mem_univ j) h0c)
        exact
          { hI with
            not_cs := fun h => by simp [sS', hcsT] at h
            setupResp_wf := fun es' resp' heq => by
              rcases Prod.mk.inj (Option.some.inj heq.symm) with ⟨rfl, rfl⟩
              refine ⟨hlen, List.length_ofFn, List.length_ofFn, fun t => by simp [mkResp],
                hchalEq, fun j entry hd t => by
                  dsimp only [sS'] at hd
                  simp [mkResp, hcolMem j entry hd]⟩ }
    · refine stepHC_pure (.inr (.inl (.setupResp none))) ?_ (fun optΔ optS hcsI _ _ => ?_) hI
      · rw [idealStep_outer]
        simp only [simOuter, h0, hsr, ↓reduceIte]
        rw [show (sS.committerSetup && (if (1 : Fin 2) ∈ C then true else sS.chalEs == some es) &&
            (es.length == κ)) = false from Bool.eq_false_iff.mpr hcond]
        simp [ProbOracleComp.runWith_pure]
      · rw [realStep_outer]
        dsimp only [hComHybrid0, realStateHC, StateT.run]
        simp only [h0, hsr, Option.map_none, ↓reduceIte]
        cases hopt : optS with
        | none =>
          erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        | some p =>
          have hcsT : sS.committerSetup = true := hcsI.mpr (by simp [hopt])
          have hcond' : (authOk && (es.length == κ)) = false := by
            have := Bool.eq_false_iff.mpr hcond
            simpa [hcsT] using this
          by_cases h1 : (1 : Fin 2) ∈ C
          · have hlenF : (es.length == κ) = false := by simpa [authOk, h1] using hcond'
            simp only [h1, ↓reduceIte, hlenF, Bool.true_and, Bool.false_eq_true]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
          · cases hch : sS.chalEs with
            | none =>
              simp only [h1, Option.map_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
            | some es' =>
              have hfalse : ((es == es') && (es.length == κ)) = false := by
                have heq : (es == es') = (some es' == some es) := by
                  by_cases h : es = es' <;> simp [h, eq_comm]
                simpa [authOk, h1, hch, heq] using hcond'
              simp only [h1, Option.map_some, hfalse, Bool.false_eq_true, ↓reduceIte,
                liftDynParty_fixed_pure]
              erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem sendOpen_m0_dis {c κ : ℕ} (ids : List ℕ) (v : Bool)
    {sS : HComSimState c κ} (hneAll : ∀ j : Fin (4 * κ),
      (linSol c ((sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty)
    (rMain : BitString c) (rMask : BitString κ)
    (ha_rMain : linVec c ids ⬝ᵥ rMain = (xorBits sS.sentD ids ^^ v)) :
    let a := linVec c ids
    let sS' (tag : BitString (4 * κ)) : HComSimState c κ :=
      { sS with
        sentOpen := Function.update sS.sentOpen ids (some (v, List.ofFn tag))
        openEqs := updateOpenEqs a v sS.delQ sS.openEqs tag }
    (pmfFinPi (m0SessLaw sS rMain rMask)).map (fun m0 => ((fun j => a ⬝ᵥ (m0 j).1), m0)) =
      (pmfFinPi (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs)).bind fun tag =>
        (pmfFinPi (m0SessLaw (sS' tag) rMain rMask)).map (tag, ·) := by
  dsimp only
  let a := linVec c ids
  let sS' (tag : BitString (4 * κ)) : HComSimState c κ :=
    { sS with
      sentOpen := Function.update sS.sentOpen ids (some (v, List.ofFn tag))
      openEqs := updateOpenEqs a v sS.delQ sS.openEqs tag }
  have hm0_dis (j : Fin (4 * κ)) :
      (m0SessLaw sS rMain rMask j).map (fun p => (a ⬝ᵥ p.1, p)) =
      (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs j).bind fun bit =>
        (m0SessLaw (sS' (fun _ => bit)) rMain rMask j).map (bit, ·) := by
    cases hdel : sS.delQ j with
    | some entry =>
      simp only [m0SessLaw, m0MainLaw, m0MaskLaw, simOpenBitLaw, hdel, sS',
        PMF.pure_bind, PMF.pure_map]
      congr 1
      refine Prod.ext ?_ rfl
      cases entry.choice
      · simp [a]
      · simp only [↓reduceIte, Bool.true_and, dotProduct_add, Bool.add_eq_xor, a, ha_rMain]
        cases linVec c ids ⬝ᵥ entry.main <;> cases xorBits sS.sentD ids <;> cases v <;> rfl
    | none =>
      let eqs0 := (sS.openEqs j).map fun e => (e.vec, e.tagBit)
      have hne := hneAll j
      have hmain : (m0MainLaw sS rMain j).map (fun m0M => (a ⬝ᵥ m0M, m0M)) =
          (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs j).bind fun bit =>
            (m0MainLaw (sS' (fun _ => bit)) rMain j).map (bit, ·) := by
        have hdot (bit : Bool) (hbit : (linSol c ((a, bit) :: eqs0)).Nonempty) :
            (PMF.uniformOfFinset (linSol c ((a, bit) :: eqs0)) hbit).map
                (fun m0M => (a ⬝ᵥ m0M, m0M)) =
              (PMF.uniformOfFinset (linSol c ((a, bit) :: eqs0)) hbit).map (bit, ·) :=
          Probability.PMF.map_congr_on_support _ _ _ fun m0M hm0M =>
            Prod.ext
              ((mem_linSol_iff.mp (mem_of_mem_support_uniformOfFinset hm0M))
                (a, bit) (List.mem_cons_self ..))
              rfl
        simp only [m0MainLaw, simOpenBitLaw, hdel, sS', updateOpenEqs, hne, ↓reduceDIte]
        by_cases h0ne : (linSol c ((a, false) :: eqs0)).Nonempty
        · by_cases h1ne : (linSol c ((a, true) :: eqs0)).Nonempty
          · simp only [a, eqs0, h0ne, h1ne, and_self, ↓reduceIte]
            rw [uniform_linSol_disintegrate hne a h0ne h1ne, PMF.map_bind]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
            have hneB : (linSol c ((a, bit) :: eqs0)).Nonempty := by cases bit <;> assumption
            simpa only [List.map_cons, a, eqs0, hneB, ↓reduceDIte] using hdot bit hneB
          · simp only [a, eqs0, h0ne, h1ne, and_false, ↓reduceIte, PMF.pure_bind, List.map_cons,
              ↓reduceDIte]
            have hpmf : PMF.uniformOfFinset (linSol c eqs0) hne =
                PMF.uniformOfFinset (linSol c ((a, false) :: eqs0)) h0ne := by
              congr 1
              exact (linSol_cons_eq_self_of_empty (b := false) h1ne).symm
            simpa only [a, eqs0, hpmf] using hdot false h0ne
        · have h1ne : (linSol c ((a, true) :: eqs0)).Nonempty := by
            obtain ⟨x, hx⟩ := hne
            cases hax : a ⬝ᵥ x
            · exact absurd ⟨x, by rw [linSol_cons, Finset.mem_filter]; exact ⟨hx, hax⟩⟩ h0ne
            · exact ⟨x, by rw [linSol_cons, Finset.mem_filter]; exact ⟨hx, hax⟩⟩
          simp only [a, eqs0, h0ne, false_and, ↓reduceIte, PMF.pure_bind, List.map_cons,
            h1ne, ↓reduceDIte]
          have hpmf : PMF.uniformOfFinset (linSol c eqs0) hne =
              PMF.uniformOfFinset (linSol c ((a, true) :: eqs0)) h1ne := by
            congr 1
            exact (linSol_cons_eq_self_of_empty (b := true) h0ne).symm
          simpa only [a, eqs0, hpmf] using hdot true h1ne
      have hlift : (m0SessLaw sS rMain rMask j).map (fun p => (a ⬝ᵥ p.1, p)) =
          ((m0MainLaw sS rMain j).map (fun m0M => (a ⬝ᵥ m0M, m0M))).bind fun q =>
            (m0MaskLaw sS rMask j q.2).map fun m0K => (q.1, (q.2, m0K)) := by
        simp [m0SessLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      rw [hlift, hmain, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun bit _ => ?_
      simp [m0SessLaw, m0MaskLaw, sS', hdel, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
  have h1 : (pmfFinPi (m0SessLaw sS rMain rMask)).map (fun m0 j => (a ⬝ᵥ (m0 j).1, m0 j)) =
      (pmfFinPi (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs)).bind fun tag =>
        (pmfFinPi (m0SessLaw (sS' tag) rMain rMask)).map fun m0 j => (tag j, m0 j) := by
    rw [pmfFinPi_map (φ := fun _ (p : BitString c × BitString κ) => (a ⬝ᵥ p.1, p)),
      congrArg pmfFinPi (funext hm0_dis), ← pmfFinPi_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
    rw [pmfFinPi_map (φ := fun j (p : BitString c × BitString κ) => (tag j, p))]
    rfl
  have h2 := congrArg (PMF.map fun f => (fun j => (f j).1, fun j => (f j).2)) h1
  simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def] using h2

private theorem stepHC_sendOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (ids : List ℕ) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.sendOpen ids)))) sS sF := by
  cases hso : sS.sentOpen ids with
  | some msg =>
    refine stepHC_pure (.inr (.inl (.openMsg (some msg)))) ?_ (fun optΔ optS _ _ _ => ?_) hI
    · rw [idealStep_outer]
      simp [simOuter, h0, hso, ProbOracleComp.runWith_pure]
    · exact realStep_outer_pure (by simp [hComHybrid0, h0, hso, StateT.run])
  | none =>
    by_cases hg : (!sS.committerSetup || !ids.all fun id => (sS.sentD id).isSome) = true
    · refine stepHC_pure (.inr (.inl (.openMsg none))) ?_ (fun optΔ optS hcsI _ _ => ?_) hI
      · rw [idealStep_outer]
        simp [simOuter, h0, hso, hg, ProbOracleComp.runWith_pure]
      · refine realStep_outer_pure ?_
        dsimp only [hComHybrid0, realStateHC, StateT.run]
        simp only [h0, hso, ↓reduceIte]
        cases hopt : optS with
        | none => cases sF.opened ids <;> rfl
        | some p =>
          have hcsT : sS.committerSetup = true := hcsI.mpr (by simp [hopt])
          have hallF : ids.all (fun id => (sS.sentD id).isSome) = false := by
            simpa [hcsT] using hg
          cases sF.opened ids with
          | none => rfl
          | some y => simp [hallF]
    · have hgf : (!sS.committerSetup || !ids.all fun id => (sS.sentD id).isSome) = false :=
        Bool.eq_false_iff.mpr hg
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf
      obtain ⟨hcsT, hallD⟩ := hgf
      cases hop : sF.opened ids with
      | none =>
        refine stepHC_pure (.inr (.inl (.openMsg none))) ?_ (fun optΔ optS _ _ _ => ?_) hI
        · rw [idealStep_outer]
          simp only [simOuter, h0, hso, hcsT, hallD, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor,
            HComState.stepBackdoor, hop, PMF.pure_bind]
          cases sF.aborted <;> simp [ProbOracleComp.runWith_pure]
        · rw [realStep_outer]
          simp only [hComHybrid0, realStateHC, h0, hso, hop, ↓reduceIte, StateT.run]
          cases optS <;>
            erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure,
              PMF.pure_map]
      | some v =>
        have hids_sd : ∀ id ∈ ids, (sS.sentD id).isSome = true := List.all_eq_true.mp hallD
        have hids_lt : ∀ id ∈ ids, id < cap κ := fun id hid => (hI.sentD_imp id (hids_sd id hid)).1
        have hvEq : v = xorBits sF.bits ids := (hI.opened_eq ids v hop).2
        let a := linVec (cap κ) ids
        let sS' (tag : BitString (4 * κ)) : HComSimState (cap κ) κ :=
          { sS with
            sentOpen := Function.update sS.sentOpen ids (some (v, List.ofFn tag))
            openEqs := updateOpenEqs a v sS.delQ sS.openEqs tag }
        have hideal : idealStep cap κ C (.inr (.inr (.outer (.sendOpen ids)))) (sS, sF) =
            (pmfFinPi (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs)).map fun tag =>
              (.inr (.inl (.openMsg (some (v, List.ofFn tag)))), (sS' tag, sF)) := by
          rw [idealStep_outer]
          simp only [simOuter, h0, hso, hcsT, hallD, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor,
            HComState.stepBackdoor, hop, PMF.pure_bind, ProbOracleComp.runWith_sample,
            eval_simOpenTagLoop, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
            PMF.pure_map, Function.comp_def]
          rw [PMF.map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
          simp [sS', a, hcsT]
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hideal, PMF.bind_map]
          dsimp only [kernelHC]
          simp only [hcsT, ↓reduceIte, sS', PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
            Function.comp_def]
          pmf_hoist (if (1 : Fin 2) ∉ C ∧ sS.verifierSetup = true then
              (PMF.uniformOfFintype (BitString (4 * κ))).map some else PMF.pure none)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => ?_
          pmf_hoist (PMF.uniformOfFinset (affSet (sentDSet (cap κ) sS.sentD)
            (rMainKnown (cap κ) sS.sentD sF.bits)) (affSet_nonempty _ _))
          refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM => ?_
          have hrMem := mem_of_mem_support_uniformOfFinset hrM
          have ha_rMain : a ⬝ᵥ rMain = (xorBits sS.sentD ids ^^ v) := by
            have h1 := dotProduct_openEq_rMain hrMem
              (e := { vec := a, idealVal := v, tagBit := false })
              (fun i hi => by
                by_contra hnot
                simp [a, linVec_apply_of_notMem (fun hmem => hnot (hids_sd i.val hmem))] at hi)
              (by rw [linVec_dotProduct_eq_xorBits sF.bits hids_lt, hvEq])
            rwa [linVec_dotProduct_eq_xorBits sS.sentD hids_lt] at h1
          pmf_hoist (rMaskLaw (cap κ) κ sS.setupResp rMain)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun rMask _ => ?_
          have hLHS_step (m0 : Fin (4 * κ) → BitString (cap κ) × BitString κ) :
              realStep cap κ C (.inr (.inr (.outer (.sendOpen ids))))
                (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ) =
              let tag : BitString (4 * κ) := fun j => a ⬝ᵥ (m0 j).1
              PMF.pure (.inr (.inl (.openMsg (some (v, List.ofFn tag)))),
                realStateHC C (sS' tag) sF (some ((rMain, rMask), m0)) optΔ) := by
            rw [realStep_outer]
            have htag : mkOpenTag κ (List.ofFn fun j : Fin (4 * κ) => mkWord (m0 j)) ids =
                List.ofFn (fun j : Fin (4 * κ) => a ⬝ᵥ (m0 j).1) :=
              congrArg List.ofFn (funext fun j => by
                rw [getD_ofFnHC]; exact xorList_mkWord (m0 j) hids_lt)
            simp only [hComHybrid0, realStateHC, h0, hso, Option.map_some, hop, hallD, ↓reduceIte,
              htag, StateT.run, liftDynParty_fixed_pure]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
          have hLHS_rw :
              ((pmfFinPi (m0SessLaw sS rMain rMask)).bind fun m0 =>
                realStep cap κ C (.inr (.inr (.outer (.sendOpen ids))))
                  (realStateHC C sS sF (some ((rMain, rMask), m0)) optΔ)) =
              ((pmfFinPi (m0SessLaw sS rMain rMask)).map fun m0 =>
                  ((fun j => a ⬝ᵥ (m0 j).1), m0)).map
                fun p => (.inr (.inl (.openMsg (some (v, List.ofFn p.1)))),
                  realStateHC C (sS' p.1) sF (some ((rMain, rMask), p.2)) optΔ) := by
            rw [PMF.map_comp, PMF.map]
            exact Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ => hLHS_step m0
          rw [hLHS_rw, sendOpen_m0_dis ids v hI.openEqs_ne rMain rMask ha_rMain, PMF.map_bind]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
          rw [PMF.map_comp]
          rfl
        · rw [hideal, PMF.mem_support_map_iff] at hy
          obtain ⟨tag, htag, rfl⟩ := hy
          have htagJ (j : Fin (4 * κ)) :
              tag j ∈ (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs j).support := by
            rw [PMF.mem_support_iff, pmfFinPi_apply] at htag
            intro h0
            exact htag (Finset.prod_eq_zero (Finset.mem_univ j) h0)
          exact
            { hI with
              not_cs := fun h => by simp [sS', hcsT] at h
              openEqs_ne := fun j => by
                dsimp only [sS', updateOpenEqs]
                cases hdel : sS.delQ j with
                | some _ => exact hI.openEqs_ne j
                | none =>
                  have ht := htagJ j
                  simp only [simOpenBitLaw, hdel, List.map_cons] at ht ⊢
                  have hne := hI.openEqs_ne j
                  by_cases h0ne : (linSol (cap κ)
                      ((linVec (cap κ) ids, false) ::
                        (sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty
                  · by_cases h1ne : (linSol (cap κ)
                        ((linVec (cap κ) ids, true) ::
                          (sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty
                    · cases tag j <;> assumption
                    · simp only [h0ne, h1ne, and_false, ↓reduceIte, PMF.mem_support_pure_iff] at ht
                      simpa [a, ht] using h0ne
                  · have h1ne : (linSol (cap κ)
                        ((linVec (cap κ) ids, true) ::
                          (sS.openEqs j).map fun e => (e.vec, e.tagBit))).Nonempty := by
                      obtain ⟨x, hx⟩ := hne
                      cases hax : linVec (cap κ) ids ⬝ᵥ x
                      · exact absurd
                          ⟨x, by rw [linSol_cons, Finset.mem_filter]; exact ⟨hx, hax⟩⟩ h0ne
                      · exact ⟨x, by rw [linSol_cons, Finset.mem_filter]; exact ⟨hx, hax⟩⟩
                    simp only [h0ne, false_and, ↓reduceIte, PMF.mem_support_pure_iff] at ht
                    simpa [a, ht] using h1ne
              openEqs_wf := fun j e he => by
                dsimp only [sS', updateOpenEqs] at he
                cases hdel : sS.delQ j with
                | some _ => rw [hdel] at he; exact hI.openEqs_wf j e he
                | none =>
                  rw [hdel] at he
                  rcases List.mem_cons.mp he with rfl | he'
                  · refine ⟨fun i hi => ?_,
                        by rw [linVec_dotProduct_eq_xorBits sF.bits hids_lt, hvEq]⟩
                    by_contra hnot
                    simp [a, linVec_apply_of_notMem (fun hmem => hnot (hids_sd i.val hmem))] at hi
                  · exact hI.openEqs_wf j e he'
              sentOpen_wf := fun ids' y' tag' ho' => by
                by_cases h : ids' = ids
                · subst h
                  simp only [sS', Function.update_self, Option.some.injEq] at ho'
                  rcases Prod.mk.inj ho'.symm with ⟨rfl, rfl⟩
                  refine ⟨hop, hids_sd, List.length_ofFn, fun j => ?_⟩
                  dsimp only [sS', updateOpenEqs]
                  cases hdel : sS.delQ j with
                  | none => simp [a]
                  | some entry =>
                    have ht := htagJ j
                    simp only [simOpenBitLaw, hdel, PMF.mem_support_pure_iff] at ht
                    simp [ht]
                · simp only [sS', Function.update_of_ne h] at ho'
                  obtain ⟨h1, h2, h3, h4⟩ := hI.sentOpen_wf ids' y' tag' ho'
                  refine ⟨h1, h2, h3, fun j => ?_⟩
                  dsimp only [sS', updateOpenEqs]
                  have h4j := h4 j
                  cases hdel : sS.delQ j with
                  | some entry => rw [hdel] at h4j; exact h4j
                  | none => rw [hdel] at h4j; exact List.mem_cons_of_mem _ h4j }

private theorem deliver_j0_shift {c κ : ℕ} {sS : HComSimState c κ} {j₀ : Fin (4 * κ)}
    (hdelNone : sS.delQ j₀ = none) (δ : Bool) (rMain : BitString c) (rMask : BitString κ)
    (hrK : rMask ∈ (rMaskLaw c κ sS.setupResp rMain).support)
    {qEqs : List (BitString c × Bool)}
    (hne0 : (linSol c ((sS.openEqs j₀).map fun e => (e.vec, e.tagBit))).Nonempty)
    (hneQ : (linSol c qEqs).Nonempty)
    (hqEqs : ((sS.openEqs j₀).map fun e => (e.vec, e.tagBit)).map
        (fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ if δ then rMain else 0))) = qEqs) :
    let shiftMain : BitString c := if δ then rMain else 0
    let shiftMask : BitString κ := if δ then rMask else 0
    let qMaskLaw (qMain : BitString c) : PMF (BitString κ) :=
      match sS.setupResp with
      | some (es, resp) =>
        PMF.pure fun t : Fin κ =>
          (resp.tags.getD t.val []).getD j₀.val false ^^ (ofList c (es.getD t.val []) ⬝ᵥ qMain) ^^
            (δ && resp.ys.getD t.val false)
      | none => PMF.uniformOfFintype (BitString κ)
    (m0SessLaw sS rMain rMask j₀).map (fun p => ((p.1 + shiftMain, p.2 + shiftMask), p)) =
      (PMF.uniformOfFinset (linSol c qEqs) hneQ).bind fun qMain =>
        (qMaskLaw qMain).map fun qMask =>
          ((qMain, qMask), (qMain + shiftMain, qMask + shiftMask)) := by
  dsimp only
  let shiftMain : BitString c := if δ then rMain else 0
  let shiftMask : BitString κ := if δ then rMask else 0
  have hmain_shift : (m0MainLaw sS rMain j₀).map (fun m0M => (m0M + shiftMain, m0M)) =
      (PMF.uniformOfFinset (linSol c qEqs) hneQ).map fun qMain => (qMain, qMain + shiftMain) := by
    have h1' : (m0MainLaw sS rMain j₀).map (· + shiftMain) =
        PMF.uniformOfFinset (linSol c qEqs) hneQ := by
      simp only [m0MainLaw, hdelNone, hne0, ↓reduceDIte]
      rw [uniform_linSol_map_add hne0 shiftMain]
      congr 1
      exact congrArg (linSol c) hqEqs
    rw [← h1', PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun m0M _ => ?_
    simp [add_assoc, add_self_bitString]
  have hstep1 : (m0SessLaw sS rMain rMask j₀).map
      (fun p => ((p.1 + shiftMain, p.2 + shiftMask), p)) =
      ((m0MainLaw sS rMain j₀).map (fun m0M => (m0M + shiftMain, m0M))).bind fun q =>
        (m0MaskLaw sS rMask j₀ q.2).map fun m0K => ((q.1, m0K + shiftMask), (q.2, m0K)) := by
    simp [m0SessLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hstep1, hmain_shift, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun qMain _ => ?_
  cases hsr : sS.setupResp with
  | none =>
    let eK : BitString κ ≃ BitString κ :=
      { toFun := (· + shiftMask), invFun := (· + shiftMask)
        left_inv := fun x => by dsimp only; rw [add_assoc, add_self_bitString, add_zero]
        right_inv := fun x => by dsimp only; rw [add_assoc, add_self_bitString, add_zero] }
    simp only [m0MaskLaw, hdelNone, hsr]
    conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv eK, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun m0K _ => ?_
    simp [eK, shiftMain, shiftMask, add_assoc, add_self_bitString]
  | some p =>
    rcases p with ⟨es, resp⟩
    simp only [rMaskLaw, hsr, PMF.mem_support_pure_iff] at hrK
    simp only [m0MaskLaw, hdelNone, hsr, PMF.pure_map, Function.comp_def]
    congr 1
    have hqMask : (fun t : Fin κ => (resp.tags.getD t.val []).getD j₀.val false ^^
          (ofList c (es.getD t.val []) ⬝ᵥ (qMain + shiftMain))) + shiftMask =
        fun t : Fin κ => (resp.tags.getD t.val []).getD j₀.val false ^^
          (ofList c (es.getD t.val []) ⬝ᵥ qMain) ^^ (δ && resp.ys.getD t.val false) := by
      funext t
      simp only [Pi.add_apply, Bool.add_eq_xor, shiftMain, shiftMask]
      cases δ
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Pi.zero_apply, Bool.false_and,
          Bool.xor_false, show (0 : Bool) = false from rfl]
      · simp only [↓reduceIte, Bool.true_and, dotProduct_add, Bool.add_eq_xor, hrK]
        cases (resp.tags.getD t.val []).getD j₀.val false <;>
          cases ofList c (es.getD t.val []) ⬝ᵥ qMain <;>
          cases ofList c (es.getD t.val []) ⬝ᵥ rMain <;>
          cases resp.ys.getD t.val false <;> rfl
    refine Prod.ext ?_ ?_
    · exact Prod.ext rfl hqMask
    · refine Prod.ext rfl ?_
      rw [← hqMask, add_assoc, add_self_bitString, add_zero]

private theorem stepHC_sub_deliver_corruptVerifier {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  have hack (st : FixedLenOTState) :
      (routedPure C fotFixedLenInput fotFixedLenBackdoor (.inr .deliver) st).1 = .inr .ack := by
    simp only [routedPure_inr, fotFixedLenBackdoor]
    split_ifs <;> rfl
  by_cases hact :
      sid < 4 * κ ∧ sS.committerSetup = true ∧ (sS.sub sid).ot.delivered = false ∧
      (sS.sub sid).ot.aborted = false ∧ (sS.sub sid).ot.receiverChoice.isSome = true
  · obtain ⟨hsid, hcsT, hnd, hna, hrcS⟩ := hact
    obtain ⟨δ, hrc⟩ := Option.isSome_iff_exists.mp hrcS
    let j₀ : Fin (4 * κ) := ⟨sid, hsid⟩
    have hdelNone : sS.delQ j₀ = none := ((hI.delQ_iff j₀).2 h1).1.mpr hnd
    let dVec : BitString (cap κ) := fun i => (sS.sentD i.val).getD false
    let qEqs : List (BitString (cap κ) × Bool) := (sS.openEqs j₀).map fun e =>
      (e.vec, e.tagBit ^^ (δ && ((e.vec ⬝ᵥ dVec) ^^ e.idealVal)))
    let eqs0 : List (BitString (cap κ) × Bool) := (sS.openEqs j₀).map fun e => (e.vec, e.tagBit)
    have hne0 : (linSol (cap κ) eqs0).Nonempty := hI.openEqs_ne j₀
    have hqEqs_eq (rMain : BitString (cap κ))
        (hr : rMain ∈ affSet (sentDSet (cap κ) sS.sentD)
          (rMainKnown (cap κ) sS.sentD sF.bits)) :
        eqs0.map (fun p => (p.1, p.2 ^^ (p.1 ⬝ᵥ if δ then rMain else 0))) = qEqs := by
      simp only [eqs0, qEqs, List.map_map]
      refine List.map_congr_left fun e he => ?_
      obtain ⟨hs, hv⟩ := hI.openEqs_wf j₀ e he
      have hd := dotProduct_openEq_rMain hr hs hv
      cases δ
      · simp [dotProduct_zero, show (0 : Bool) = false from rfl]
      · simp [hd, dVec]
    have hneQ : (linSol (cap κ) qEqs).Nonempty := by
      obtain ⟨r0, hr0⟩ := affSet_nonempty (sentDSet (cap κ) sS.sentD)
        (rMainKnown (cap κ) sS.sentD sF.bits)
      rw [← hqEqs_eq r0 hr0]
      exact linSol_shift_nonempty hne0 _
    let qMaskLaw (qMain : BitString (cap κ)) : PMF (BitString κ) :=
      match sS.setupResp with
      | some (es, resp) =>
        PMF.pure fun t : Fin κ =>
          (resp.tags.getD t.val []).getD sid false ^^
            (ofList (cap κ) (es.getD t.val []) ⬝ᵥ qMain) ^^
            (δ && resp.ys.getD t.val false)
      | none => PMF.uniformOfFintype (BitString κ)
    let sS' (qMain : BitString (cap κ)) (qMask : BitString κ) : HComSimState (cap κ) κ :=
      let qWord := mkWord (qMain, qMask)
      let st' : FixedLenOTState :=
        { sS.sub sid with ot := { (sS.sub sid).ot with
          senderMsgs := some ⟨qWord, qWord⟩, delivered := true } }
      { sS with
        sub := Function.update sS.sub sid st'
        delQ := Function.update sS.delQ j₀
          (some { choice := δ, main := qMain, mask := qMask }) }
    have hideal : idealStep cap κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
        (PMF.uniformOfFinset (linSol (cap κ) qEqs) hneQ).bind fun qMain =>
          (qMaskLaw qMain).map fun qMask =>
            (.inr (.inr (.inr .ack)), (sS' qMain qMask, sF)) := by
      rw [idealStep_inr]
      have hneQ' : (linSol (cap κ) ((sS.openEqs ⟨sid, hsid⟩).map fun e =>
          (e.vec, e.tagBit ^^ (δ && ((e.vec ⬝ᵥ fun i => (sS.sentD i.val).getD false) ^^
            e.idealVal))))).Nonempty := hneQ
      simp only [hComSim0, h0, h1, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, simSubCorruptVerifier, hsid,
        hcsT, hnd, hna, hrc, Bool.not_false, ↓reduceDIte, hneQ', ProbComp.eval_bind,
        eval_sampleFinset, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun qMain _ => ?_
      cases hsr : sS.setupResp with
      | some p =>
        rcases p with ⟨es, resp⟩
        simp [qMaskLaw, hsr, sS', j₀, mkWord, ProbComp.eval_pure, hrc, hna, hcsT]
      | none =>
        simp only [qMaskLaw, hsr, ProbComp.eval_bind, ProbComp.eval_map, eval_uniformBits,
          uniformList, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun qMask _ => ?_
        simp [sS', j₀, mkWord, ofList_ofFn, ProbComp.eval_pure, hrc, hna, hcsT, hsr]
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hideal, PMF.bind_bind]
      dsimp only [kernelHC]
      simp only [h1, not_true_eq_false, false_and, ↓reduceIte, hcsT, sS', PMF.pure_bind,
        PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      pmf_hoist (PMF.uniformOfFinset (affSet (sentDSet (cap κ) sS.sentD)
        (rMainKnown (cap κ) sS.sentD sF.bits)) (affSet_nonempty _ _))
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM => ?_
      have hrMem := mem_of_mem_support_uniformOfFinset hrM
      pmf_hoist (rMaskLaw (cap κ) κ sS.setupResp rMain)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rMask hrK => ?_
      rw [pmfFinPi_update (m0SessLaw sS rMain rMask) j₀, PMF.bind_bind]
      let shiftMain : BitString (cap κ) := if δ then rMain else 0
      let shiftMask : BitString κ := if δ then rMask else 0
      trans (((m0SessLaw sS rMain rMask j₀).map
          (fun p => ((p.1 + shiftMain, p.2 + shiftMask), p))).bind
        fun ⟨⟨qMain, qMask⟩, p⟩ =>
          (pmfFinPi (Function.update (m0SessLaw sS rMain rMask) j₀ (PMF.pure p))).map
            fun m0 => (.inr (.inr (.inr .ack)),
              realStateHC C (sS' qMain qMask) sF (some ((rMain, rMask), m0)) none))
      · rw [PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun p _ => ?_
        dsimp only [Function.comp_def]
        rw [PMF.map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ =>
          realStep_sub_eq (hack _) fun sid' => ?_
        rcases eq_or_ne sid' sid with rfl | heq
        · simp [routedPure_inr, fotFixedLenBackdoor, sS', hsid, h1, hrc, hna]
        · simp [Function.update_of_ne heq, sS']
      · rw [deliver_j0_shift hdelNone δ rMain rMask hrK hne0 hneQ (hqEqs_eq rMain hrMem),
          PMF.bind_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun qMain _ => ?_
        rw [PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun qMask _ => ?_
        dsimp only [Function.comp_def]
        refine congrArg (PMF.map _) (congrArg pmfFinPi (funext fun j => ?_))
        rcases eq_or_ne j j₀ with rfl | hj
        · simp [m0SessLaw, m0MainLaw, m0MaskLaw]
        · simp [Function.update_of_ne hj, m0SessLaw, m0MainLaw, m0MaskLaw]
    · rw [hideal] at hy
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
      obtain ⟨qMain, hqM, qMask, hqK, rfl⟩ := hy
      have hqMem := mem_of_mem_support_uniformOfFinset hqM
      exact
        { hI with
          msgLen_eq := fun sid' => by
            by_cases h : sid' = sid <;> simp [sS', h, hI.msgLen_eq]
          sub_ge_none := fun sid' hge => by
            simpa [sS', Function.update_of_ne (show sid' ≠ sid by omega)] using
              hI.sub_ge_none sid' hge
          sub_sm := fun j => by
            by_cases h : j.val = sid <;> simp [sS', h, hcsT, hI.sub_sm]
          sub_not_both := fun j => by
            by_cases h : j.val = sid <;> simp [sS', h, hna, hI.sub_not_both]
          sub_del_imp := fun j hdel => by
            rcases eq_or_ne j.val sid with h | h
            · exact ⟨hcsT, by simp [sS', h, hrc]⟩
            · simpa [sS', Function.update_of_ne h] using hI.sub_del_imp j
                (by simpa [sS', Function.update_of_ne h] using hdel)
          not_cs := fun h => by simp [sS', hcsT] at h
          setupResp_wf := fun es resp hsr => by
            obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hI.setupResp_wf es resp hsr
            refine ⟨h1', h2', h3', h4', h5', fun j entry hed t => ?_⟩
            rcases eq_or_ne j j₀ with rfl | hj
            · simp only [sS', Function.update_self, Option.some.injEq] at hed
              subst hed
              dsimp only [qMaskLaw] at hqK
              rw [hsr, PMF.mem_support_pure_iff] at hqK
              rw [hqK]
              simp only [j₀]
              cases (resp.tags.getD t.val []).getD sid false <;>
                cases ofList (cap κ) (es.getD t.val []) ⬝ᵥ qMain <;>
                cases δ && resp.ys.getD t.val false <;> rfl
            · simp only [sS', Function.update_of_ne hj] at hed
              exact h6' j entry hed t
          sentOpen_wf := fun ids y tag ho => by
            obtain ⟨h1', h2', h3', h4'⟩ := hI.sentOpen_wf ids y tag ho
            refine ⟨h1', h2', h3', fun j => ?_⟩
            rcases eq_or_ne j j₀ with rfl | hj
            · have hmem := h4' j₀
              rw [hdelNone] at hmem
              have hsat := (mem_linSol_iff.mp hqMem)
                (linVec (cap κ) ids, tag.getD j₀.val false ^^
                  (δ && ((linVec (cap κ) ids ⬝ᵥ dVec) ^^ y)))
                (List.mem_map.mpr ⟨_, hmem, rfl⟩)
              have hdEq : linVec (cap κ) ids ⬝ᵥ dVec = xorBits sS.sentD ids :=
                linVec_dotProduct_eq_xorBits sS.sentD fun id hid =>
                  (hI.sentD_imp id (h2' id hid)).1
              simp only [sS', Function.update_self]
              rw [hdEq] at hsat
              rw [hsat]
              cases tag.getD j₀.val false <;> cases δ <;> cases xorBits sS.sentD ids <;>
                cases y <;> rfl
            · simpa [sS', Function.update_of_ne hj] using h4' j
          delQ_iff := fun j => by
            refine ⟨fun hn => absurd h1 hn, fun _ => ?_⟩
            rcases eq_or_ne j j₀ with rfl | hj
            · simp [sS', j₀, hrc]
            · have hne : j.val ≠ sid := fun e => hj (Fin.ext e)
              simpa [sS', Function.update_of_ne hj, Function.update_of_ne hne] using
                (hI.delQ_iff j).2 h1
          honVer_rc := fun hn => absurd h1 hn
          honVer_ab := fun hn => absurd h1 hn
          honVer_chal := fun hn => absurd h1 hn
          honVer_sp := fun hn => absurd h1 hn
          honVer_recvD := fun hn => absurd h1 hn
          honVer_recvOpen := fun hn => absurd h1 hn }
  · refine stepHC_pure (.inr (.inr (.inr .ack))) ?_ (fun optΔ optS hcsI _ _ => ?_) hI
    · rw [idealStep_inr]
      by_cases hsid : sid < 4 * κ
      · cases hcs : sS.committerSetup <;> cases hnd : (sS.sub sid).ot.delivered <;>
          cases hna : (sS.sub sid).ot.aborted <;> cases hrc : (sS.sub sid).ot.receiverChoice <;>
          simp_all [hComSim0, simSubCorruptVerifier, ProbOracleComp.runWith_pure]
      · simp [hComSim0, h0, h1, simSubCorruptVerifier, hsid, ProbOracleComp.runWith_pure]
    · refine realStep_sub_eq (hack _) fun sid' => ?_
      rcases eq_or_ne sid sid' with rfl | heq
      · by_cases hsid : sid < 4 * κ
        · simp only [routedPure_inr, fotFixedLenBackdoor, hsid, ↓reduceDIte, h1,
            Option.isSome_map, Function.update_self]
          cases hopt : optS <;> cases hcs : sS.committerSetup <;>
            cases hnd : (sS.sub sid).ot.delivered <;> cases hna : (sS.sub sid).ot.aborted <;>
            cases hrc : (sS.sub sid).ot.receiverChoice <;> simp_all
        · have hsm := (hI.sub_ge_none sid (Nat.le_of_not_lt hsid)).1
          simp [routedPure_inr, fotFixedLenBackdoor, hsid, hsm]
      · simp [Function.update_of_ne heq.symm]

/-! ### Remaining exact steps (`party0`, `sub`, honest-verifier outer steps, `party1`) -/

private theorem stepHC_party0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : HComInput) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) : StepHC cap κ C (.inl (0, x)) sS sF := by
  cases x with
  | queryCommit _ | queryOpen _ =>
    refine stepHC_pure none ?_ (fun optΔ optS _ _ _ => ?_) hI
    · rw [idealStep_inl_of_notMem cap κ h0]
      simp [HComState.stepInput, HComState.stepSender]
    · rw [realStep_inl]
      simp only [h0, ↓reduceIte, hComHybrid0, realStateHC, StateT.run, liftDynParty_fixed_pure]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | commit id b =>
    by_cases hc : (id < cap κ && (sF.bits id).isNone) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
      rcases hc with ⟨hid, hbn⟩
      have hsdNone : sS.sentD id = none := by
        cases h : sS.sentD id with
        | none => rfl
        | some d =>
          have := (hI.sentD_imp id (by simp [h])).2
          simp [hbn] at this
      let sF' : HComState := { sF with bits := Function.update sF.bits id (some b) }
      have haff : affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF'.bits) =
          affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) := by
        ext rM
        simp only [mem_affSet_iff, sentDSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall_congr' fun i => forall_congr' fun hi => ?_
        have hne : i.val ≠ id := fun e => by simp [e, hsdNone] at hi
        simp [rMainKnown, sF', Function.update_of_ne hne]
      have hI' : InvHC (cap κ) κ C sS sF' :=
        { hI with
          bits_lt := fun id' h' => by
            by_cases h : id' = id
            · exact h ▸ hid
            · exact hI.bits_lt id' (by simpa [sF', Function.update_of_ne h] using h')
          opened_eq := fun ids v ho => by
            obtain ⟨hall, hv⟩ := hI.opened_eq ids v ho
            have hni : id ∉ ids := fun hm => by
              have := hall id hm
              simp [hbn] at this
            refine ⟨fun id' hid' => ?_, ?_⟩
            · have hne : id' ≠ id := fun e => hni (e ▸ hid')
              simpa [sF', Function.update_of_ne hne] using hall id' hid'
            · have hlt : ∀ id' ∈ ids, id' < cap κ := fun id' hid' => hI.bits_lt id' (hall id' hid')
              rw [hv, ← linVec_dotProduct_eq_xorBits _ hlt, ← linVec_dotProduct_eq_xorBits _ hlt]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : i.val = id
              · simp [linVec_apply_of_notMem (h ▸ hni), Bool.mul_eq_and]
              · simp [sF', Function.update_of_ne h]
          sentD_imp := fun id' h' => by
            obtain ⟨hlt, hbs⟩ := hI.sentD_imp id' h'
            have hne : id' ≠ id := fun e => by simp [e, hsdNone] at h'
            exact ⟨hlt, by simpa [sF', Function.update_of_ne hne] using hbs⟩
          openEqs_wf := fun j e he => by
            obtain ⟨hs, hv⟩ := hI.openEqs_wf j e he
            refine ⟨hs, ?_⟩
            rw [← hv]
            refine Finset.sum_congr rfl fun i _ => ?_
            cases hei : e.vec i
            · simp [Bool.mul_eq_and]
            · have hne : i.val ≠ id := fun h => by
                have := hs i hei
                simp [h, hsdNone] at this
              simp [sF', Function.update_of_ne hne] }
      refine stepHC_pure none ?_ (fun optΔ optS _ _ _ => ?_) hI' (haff := haff)
      · rw [idealStep_inl_of_notMem cap κ h0]
        simp [HComState.stepInput, HComState.stepSender, hI.cap_eq, hid, hbn, sF']
      · rw [realStep_inl]
        simp only [h0, ↓reduceIte, hComHybrid0, realStateHC, hid, hbn, Option.isNone_none,
          decide_true, Bool.and_self, StateT.run, liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    · refine stepHC_pure none ?_ (fun optΔ optS _ _ _ => ?_) hI
      · rw [idealStep_inl_of_notMem cap κ h0]
        simp [HComState.stepInput, HComState.stepSender, hI.cap_eq, Bool.eq_false_iff.mpr hc]
      · rw [realStep_inl]
        simp only [h0, ↓reduceIte, hComHybrid0, realStateHC, Bool.eq_false_iff.mpr hc,
          Bool.false_eq_true, StateT.run, liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | openLin ids =>
    by_cases hc : ids.all (fun id => (sF.bits id).isSome) = true
    · let sF' : HComState :=
        { sF with opened := Function.update sF.opened ids (some (xorBits sF.bits ids)) }
      have hI' : InvHC (cap κ) κ C sS sF' :=
        { hI with
          opened_eq := fun ids' v ho => by
            by_cases h : ids' = ids
            · subst h
              simp only [sF', Function.update_self, Option.some.injEq] at ho
              exact ⟨List.all_eq_true.mp hc, ho.symm⟩
            · exact hI.opened_eq ids' v (by simpa [sF', Function.update_of_ne h] using ho)
          sentOpen_wf := fun ids' y' tag' ho => by
            obtain ⟨h1, h2, h3, h4⟩ := hI.sentOpen_wf ids' y' tag' ho
            have hEq : sF'.opened ids' = some y' := by
              by_cases h : ids' = ids
              · subst h
                simp [sF', (hI.opened_eq ids' y' h1).2]
              · simpa [sF', Function.update_of_ne h] using h1
            exact ⟨hEq, h2, h3, h4⟩
          honVer_recvOpen := fun h1 ids' => by
            refine ⟨fun y' => ?_, (hI.honVer_recvOpen h1 ids').2⟩
            rw [(hI.honVer_recvOpen h1 ids').1 y']
            by_cases h : ids' = ids
            · subst h
              constructor
              · rintro ⟨hd, ho⟩
                exact ⟨hd, by simp [sF', (hI.opened_eq ids' y' ho).2]⟩
              · rintro ⟨hd, ho⟩
                cases hro : sS.recvOpen ids' with
                | none => exact absurd hd (by simp [sF', (hI.honVer_recvOpen h1 ids').2 hro])
                | some y'' =>
                  obtain ⟨_, ho''⟩ := ((hI.honVer_recvOpen h1 ids').1 y'').mp hro
                  simp only [sF', Function.update_self, Option.some.injEq] at ho
                  have hyEq : y'' = y' := (hI.opened_eq ids' y'' ho'').2.trans ho
                  exact ⟨hd, hyEq ▸ ho''⟩
            · simp [sF', Function.update_of_ne h] }
      refine stepHC_pure none ?_ (fun optΔ optS _ _ _ => ?_) hI'
      · rw [idealStep_inl_of_notMem cap κ h0]
        simp [HComState.stepInput, HComState.stepSender, HComState.allCommitted, hc, sF']
      · rw [realStep_inl]
        simp only [h0, ↓reduceIte, hComHybrid0, realStateHC, hc, StateT.run,
          liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    · refine stepHC_pure none ?_ (fun optΔ optS _ _ _ => ?_) hI
      · rw [idealStep_inl_of_notMem cap κ h0]
        simp [HComState.stepInput, HComState.stepSender, HComState.allCommitted,
          Bool.eq_false_iff.mpr hc]
      · rw [realStep_inl]
        simp only [h0, ↓reduceIte, hComHybrid0, realStateHC, Bool.eq_false_iff.mpr hc,
          Bool.false_eq_true, StateT.run, liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem routedPure_honestSender_fields {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (st : FixedLenOTState) :
    let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq st
    p.2.msgLen = st.msgLen ∧
    p.2.ot.senderMsgs = st.ot.senderMsgs ∧
    (¬(st.ot.delivered = true ∧ st.ot.aborted = true) →
      ¬(p.2.ot.delivered = true ∧ p.2.ot.aborted = true)) ∧
    (p.2.ot.delivered = true → st.ot.delivered = true ∨
      (st.ot.senderMsgs.isSome = true ∧ st.ot.receiverChoice.isSome = true)) ∧
    ((1 : Fin 2) ∉ C → p.2.ot.receiverChoice = st.ot.receiverChoice) ∧
    (rq ≠ .inr .deliver → p.2.ot.delivered = st.ot.delivered ∧
      (st.ot.receiverChoice.isSome = true → p.2.ot.receiverChoice = st.ot.receiverChoice)) ∧
    (st.ot.delivered = true → st.ot.aborted = false →
      p.2.ot.delivered = true ∧ p.2.ot.aborted = false) := by
  rcases rq with ⟨i, x⟩ | bq
  · simp only [routedPure_inl]
    by_cases hi : i ∈ C
    · have hi1 : i = 1 := by fin_cases i <;> simp_all
      have h1C : (1 : Fin 2) ∈ C := hi1 ▸ hi
      subst hi1
      simp only [hi, ↓reduceIte, fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide]
      cases x with
      | choose b =>
        cases hrc : st.ot.receiverChoice with
        | none => simp; tauto
        | some _ => simp [hrc]; tauto
      | send _ | query => simp; tauto
    · simp [hi]; tauto
  · simp only [routedPure_inr]
    cases bq with
    | query => simp [fotFixedLenBackdoor]; tauto
    | abort =>
      cases hd : st.ot.delivered with
      | false => simp [fotFixedLenBackdoor, hd]
      | true => simp [fotFixedLenBackdoor, hd]
    | deliver =>
      simp only [fotFixedLenBackdoor]
      by_cases hc :
          (st.ot.senderMsgs.isSome && st.ot.receiverChoice.isSome && !st.ot.aborted) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        rcases hc with ⟨⟨hsm, hrc⟩, hab⟩
        simp [hsm, hrc, hab]
      · have hcf := Bool.eq_false_iff.mpr hc
        simp [hcf]; tauto

private theorem stepHC_sub_other {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (sid : ℕ) (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (hnot : ¬((1 : Fin 2) ∈ C ∧ rq = .inr .deliver))
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.sub sid rq))) sS sF := by
  let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sS.sub sid)
  let sS' : HComSimState (cap κ) κ := { sS with sub := Function.update sS.sub sid p.2 }
  obtain ⟨hmlP, hsmP, hnbP, hdelP, hrcHonP, hndP, hfrzP⟩ :=
    routedPure_honestSender_fields h0 rq (sS.sub sid)
  have hrcPres (hrc0 : (sS.sub sid).ot.receiverChoice.isSome = true) :
      p.2.ot.receiverChoice = (sS.sub sid).ot.receiverChoice := by
    by_cases h1 : (1 : Fin 2) ∈ C
    · exact (hndP (fun he => hnot ⟨h1, he⟩)).2 hrc0
    · exact hrcHonP h1
  have hI' : InvHC (cap κ) κ C sS' sF :=
    { hI with
      msgLen_eq := fun sid' => by
        rcases eq_or_ne sid' sid with rfl | h
        · simpa [sS'] using hmlP.trans (hI.msgLen_eq sid')
        · simpa [sS', Function.update_of_ne h] using hI.msgLen_eq sid'
      sub_ge_none := fun sid' hge => by
        rcases eq_or_ne sid' sid with rfl | h
        · obtain ⟨hsm, hnd⟩ := hI.sub_ge_none sid' hge
          simp only [sS', Function.update_self]
          refine ⟨hsmP.trans hsm, ?_⟩
          by_contra hd
          rcases hdelP (Bool.eq_true_of_not_eq_false hd) with hd0 | ⟨hsm0, _⟩
          · simp [hnd] at hd0
          · simp [hsm] at hsm0
        · simpa [sS', Function.update_of_ne h] using hI.sub_ge_none sid' hge
      sub_sm := fun j => by
        rcases eq_or_ne j.val sid with h | h
        · simpa [sS', h] using (congrArg Option.isSome hsmP).trans (h ▸ hI.sub_sm j)
        · simpa [sS', Function.update_of_ne h] using hI.sub_sm j
      sub_not_both := fun j => by
        rcases eq_or_ne j.val sid with h | h
        · simpa [sS', h] using hnbP (h ▸ hI.sub_not_both j)
        · simpa [sS', Function.update_of_ne h] using hI.sub_not_both j
      sub_del_imp := fun j hd => by
        rcases eq_or_ne j.val sid with h | h
        · simp only [sS', h, Function.update_self] at hd ⊢
          rcases hdelP hd with hd0 | ⟨hsm0, hrc0⟩
          · obtain ⟨hcs0, hrc0⟩ := hI.sub_del_imp j (h ▸ hd0)
            exact ⟨hcs0, by rw [hrcPres (h ▸ hrc0)]; exact h ▸ hrc0⟩
          · exact ⟨hI.sub_sm j ▸ (h ▸ hsm0), by rw [hrcPres hrc0]; exact hrc0⟩
        · simpa [sS', Function.update_of_ne h] using
            hI.sub_del_imp j (by simpa [sS', Function.update_of_ne h] using hd)
      delQ_iff := fun j => by
        refine ⟨(hI.delQ_iff j).1, fun h1 => ?_⟩
        rcases eq_or_ne j.val sid with h | h
        · obtain ⟨hiff, hall⟩ := (hI.delQ_iff j).2 h1
          obtain ⟨hnd, hrcD⟩ := hndP (fun he => hnot ⟨h1, he⟩)
          simp only [sS', h, Function.update_self]
          refine ⟨by rw [hnd]; exact h ▸ hiff, fun entry he => ?_⟩
          obtain ⟨hd, hrc, hsm⟩ := hall entry he
          rw [h] at hd hrc hsm
          exact ⟨hnd.trans hd, (hrcD (by simp [hrc])).trans hrc, hsmP.trans hsm⟩
        · simpa [sS', Function.update_of_ne h] using (hI.delQ_iff j).2 h1
      honVer_rc := fun h1 j => by
        rcases eq_or_ne j.val sid with h | h
        · simpa [sS', h] using (hrcHonP h1).trans (h ▸ hI.honVer_rc h1 j)
        · simpa [sS', Function.update_of_ne h] using hI.honVer_rc h1 j
      honVer_chal := fun h1 es hch => by
        obtain ⟨hcs', hvs', hlen, hdelAll⟩ := hI.honVer_chal h1 es hch
        refine ⟨hcs', hvs', hlen, fun j => ?_⟩
        rcases eq_or_ne j.val sid with h | h
        · obtain ⟨hd, ha⟩ := hdelAll j
          simpa [sS', h] using hfrzP (h ▸ hd) (h ▸ ha)
        · simpa [sS', Function.update_of_ne h] using hdelAll j }
  refine stepHC_pure (.inr (.inr p.1)) ?_ (fun optΔ optS hcsI hΔI hsupp => ?_) hI'
  · rw [idealStep_inr]
    by_cases h1 : (1 : Fin 2) ∈ C
    · have hne : rq ≠ .inr .deliver := fun he => hnot ⟨h1, he⟩
      simp only [hComSim0, h0, h1, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample]
      rcases rq with ⟨i, x⟩ | bq
      · fin_cases i
        · simp [simSubCorruptVerifier, p, routedPure_inl, h0, sS', ProbComp.eval_pure,
            Function.update_eq_self]
        · simp [simSubCorruptVerifier, p, routedPure_inl, h1, sS', ProbComp.eval_pure]
      · cases bq with
        | query =>
          simp [simSubCorruptVerifier, p, routedPure_inr, fotFixedLenBackdoor, sS',
            ProbComp.eval_pure, Function.update_eq_self]
        | abort =>
          simp [simSubCorruptVerifier, p, routedPure_inr, sS', ProbComp.eval_pure]
        | deliver => exact (hne rfl).elim
    · simp [hComSim0, h0, h1, ProbOracleComp.runWith_pure, p, sS']
  · by_cases hlt : sid < 4 * κ
    · let j : Fin (4 * κ) := ⟨sid, hlt⟩
      have hopt_isSome : optS.isSome = (sS.sub sid).ot.senderMsgs.isSome := by
        rw [hI.sub_sm j]
        cases h1' : optS.isSome <;> cases h2' : sS.committerSetup <;> simp_all
      have hpair :
          let pR := routedPure C fotFixedLenInput fotFixedLenBackdoor rq
            ((realStateHC C sS sF optS optΔ).2 sid)
          pR.1 = p.1 ∧
          pR.2 = { p.2 with ot := { p.2.ot with
            senderMsgs := optS.map fun x =>
              ⟨mkWord (x.2 ⟨sid, hlt⟩), listXor (cap κ + κ) [mkWord (x.2 ⟨sid, hlt⟩), mkWord x.1]⟩
            receiverChoice := if (1 : Fin 2) ∈ C then p.2.ot.receiverChoice
              else optΔ.map fun Δ => Δ ⟨sid, hlt⟩ } } := by
        dsimp only [p, realStateHC]
        simp only [hlt, ↓reduceDIte]
        rcases rq with ⟨i, x⟩ | bq
        · simp only [routedPure_inl]
          by_cases hi : i ∈ C
          · have hi1 : i = 1 := by fin_cases i <;> simp_all
            have h1C : (1 : Fin 2) ∈ C := hi1 ▸ hi
            subst hi1
            simp only [hi, ↓reduceIte, fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide]
            cases x with
            | send _ => simp
            | choose b => cases hrc : (sS.sub sid).ot.receiverChoice <;> simp [hrc]
            | query =>
              refine ⟨?_, by simp⟩
              simp only [OTState.receiverOutput]
              cases hab : (sS.sub sid).ot.aborted
              · cases hdel : (sS.sub sid).ot.delivered
                · simp
                · have hdelS : sS.delQ j ≠ none := fun hn => by
                    have := ((hI.delQ_iff j).2 h1C).1.mp hn
                    dsimp only [j] at this
                    simp [hdel] at this
                  obtain ⟨entry, hent⟩ := Option.ne_none_iff_exists'.mp hdelS
                  obtain ⟨_, hrcE, hsmE⟩ := ((hI.delQ_iff j).2 h1C).2 entry hent
                  obtain ⟨⟨rp, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp
                    (hcsI.mp (hI.sub_del_imp j hdel).1)
                  obtain ⟨_, _, hm0S⟩ := hsupp rp m0 rfl
                  have hm0J := hm0S j
                  simp only [m0SessLaw, m0MainLaw, m0MaskLaw, hent, PMF.pure_bind, PMF.pure_map,
                    PMF.mem_support_pure_iff] at hm0J
                  have hsel : (⟨mkWord (m0 j), listXor (cap κ + κ) [mkWord (m0 j), mkWord rp]⟩ :
                      OTMessages (List Bool)).select entry.choice =
                      mkWord (entry.main, entry.mask) := by
                    rw [hm0J]
                    cases entry.choice
                    · simp [OTMessages.select]
                    · simp [OTMessages.select, listXor_mkWord_pair, add_assoc, add_self_bitString]
                  dsimp only [j, OTMessages.select] at hrcE hsmE hsel
                  simp only [hrcE, hsmE, Option.map_some, OTMessages.select, hsel]
                  cases entry.choice <;> rfl
              · simp
          · simp [hi]
        · simp only [routedPure_inr]
          have hΔs (h1 : (1 : Fin 2) ∉ C) : optΔ.isSome = sS.verifierSetup := by
            cases h1' : optΔ.isSome <;> cases h2' : sS.verifierSetup <;> simp_all
          cases bq with
          | query =>
            refine ⟨?_, rfl⟩
            simp only [fotFixedLenBackdoor, OTState.status, Option.isSome_map, hopt_isSome]
            by_cases h1 : (1 : Fin 2) ∈ C
            · simp [h1]
            · have hrc := hI.honVer_rc h1 j
              dsimp only [j] at hrc
              cases hvs : sS.verifierSetup <;> simp [h1, hrc, hΔs h1, hvs]
          | abort =>
            cases hdel : (sS.sub sid).ot.delivered <;> simp [fotFixedLenBackdoor, hdel]
          | deliver =>
            have h1not : (1 : Fin 2) ∉ C := fun h1 => hnot ⟨h1, rfl⟩
            have hrc := hI.honVer_rc h1not j
            dsimp only [j] at hrc
            simp only [fotFixedLenBackdoor, h1not, ↓reduceIte, Option.isSome_map, hopt_isSome,
              hrc, hΔs h1not]
            cases hvs : sS.verifierSetup <;>
              cases hsm : (sS.sub sid).ot.senderMsgs.isSome <;>
              cases hab : (sS.sub sid).ot.aborted <;> simp [hab]
      refine realStep_sub_eq hpair.1 fun sid' => ?_
      rcases eq_or_ne sid' sid with rfl | heq
      · have h2 := hpair.2
        simp only [realStateHC, hlt, ↓reduceDIte] at h2
        simpa only [realStateHC, hlt, ↓reduceDIte, sS', Function.update_self] using h2
      · simp [Function.update_of_ne heq, sS']
    · refine realStep_sub_eq (by simp [hlt, p]) fun sid' => ?_
      rcases eq_or_ne sid' sid with rfl | heq
      · simp [hlt, p, sS']
      · simp [Function.update_of_ne heq, sS']

private def realReadyQs (c κ : ℕ)
    (optS : Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ)))
    (optΔ : Option (BitString (4 * κ))) : List (List Bool) :=
  match optS, optΔ with
  | some (rp, m0), some Δ =>
    List.ofFn fun j : Fin (4 * κ) =>
      if Δ j then listXor (c + κ) [mkWord (m0 j), mkWord rp] else mkWord (m0 j)
  | _, _ => []

private theorem pollFixedLenSubState_realStateHC {c κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState c κ} {sF : HComState}
    (hI : InvHC c κ C sS sF) (hvsT : sS.verifierSetup = true)
    {optS : Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ))}
    {optΔ : Option (BitString (4 * κ))}
    (hcsI : sS.committerSetup = true ↔ optS.isSome = true)
    (hΔI : sS.verifierSetup = true ↔ optΔ.isSome = true) :
    (pollFixedLenSubState sS.sub (4 * κ) = .aborted →
      pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) = .aborted) ∧
    (pollFixedLenSubState sS.sub (4 * κ) = .pending →
      pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) = .pending) ∧
    (∀ qs, pollFixedLenSubState sS.sub (4 * κ) = .ready qs →
      pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) =
        .ready (realReadyQs c κ optS optΔ) ∧
      (0 < κ → sS.committerSetup = true) ∧
      ∀ j : Fin (4 * κ),
        (sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = false) := by
  by_cases hab : ∃ i < 4 * κ, (sS.sub i).ot.aborted = true
  · have h1' := pollFixedLenSubState_eq_aborted hab
    have h2' := pollFixedLenSubState_eq_aborted (sub := (realStateHC C sS sF optS optΔ).2)
      (let ⟨i, hi, ha⟩ := hab; ⟨i, hi, by simp [realStateHC, hi, ha]⟩)
    exact ⟨fun _ => h2', fun h => (by rw [h1'] at h; cases h),
      fun _ h => (by rw [h1'] at h; cases h)⟩
  · have hno : ∀ i < 4 * κ, (sS.sub i).ot.aborted = false := fun i hi =>
      Bool.eq_false_iff.mpr fun ha => hab ⟨i, hi, ha⟩
    have hnoR : ∀ i < 4 * κ, ((realStateHC C sS sF optS optΔ).2 i).ot.aborted = false :=
      fun i hi => by simp [realStateHC, hi, hno i hi]
    by_cases hnd : ∃ i < 4 * κ, (sS.sub i).ot.delivered = false
    · obtain ⟨i, hi, hd⟩ := hnd
      have hroS : (sS.sub i).ot.receiverOutput = none := by
        simp [OTState.receiverOutput, hno i hi, hd]
      have hroR : ((realStateHC C sS sF optS optΔ).2 i).ot.receiverOutput = none := by
        simp [OTState.receiverOutput, realStateHC, hi, hno i hi, hd]
      have h1' := pollFixedLenSubState_eq_pending hno ⟨i, hi, hroS⟩
      have h2' := pollFixedLenSubState_eq_pending hnoR ⟨i, hi, hroR⟩
      exact ⟨fun h => (by rw [h1'] at h; cases h), fun _ => h2',
        fun _ h => (by rw [h1'] at h; cases h)⟩
    · have hdel : ∀ i < 4 * κ, (sS.sub i).ot.delivered = true := fun i hi =>
        Bool.eq_true_of_not_eq_false fun hd => hnd ⟨i, hi, hd⟩
      have hqsS : ∃ qs', pollFixedLenSubState sS.sub (4 * κ) = .ready qs' := by
        refine ⟨_, pollFixedLenSubState_eq_ready (qs := fun i =>
            if h : i < 4 * κ then simSelectOT sS.sub ⟨i, h⟩ false else []) fun i hi => ?_⟩
        obtain ⟨hcsT, _⟩ := hI.sub_del_imp ⟨i, hi⟩ (hdel i hi)
        obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hI.sub_sm ⟨i, hi⟩ ▸ hcsT)
        simp [OTState.receiverOutput, hno i hi, hdel i hi, hm, hI.honVer_rc h1 ⟨i, hi⟩, hvsT,
          simSelectOT, hi]
      obtain ⟨qs', hqs'⟩ := hqsS
      have hcsPos : 0 < κ → sS.committerSetup = true := fun hpos =>
        (hI.sub_del_imp ⟨0, by omega⟩ (hdel 0 (by omega))).1
      have hqsR : pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) =
          .ready (realReadyQs c κ optS optΔ) := by
        by_cases hκ0 : κ = 0
        · subst hκ0
          cases optS <;> cases optΔ <;> simp [pollFixedLenSubState, realReadyQs]
        · have hpos : 0 < κ := Nat.pos_of_ne_zero hκ0
          obtain ⟨⟨rp, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp (hcsI.mp (hcsPos hpos))
          obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp hvsT)
          refine (pollFixedLenSubState_eq_ready (qs := fun i =>
              if h : i < 4 * κ then
                if Δ ⟨i, h⟩ then listXor (c + κ) [mkWord (m0 ⟨i, h⟩), mkWord rp]
                else mkWord (m0 ⟨i, h⟩)
              else []) fun i hi => ?_).trans ?_
          · simp [OTState.receiverOutput, realStateHC, hi, h1, hno i hi, hdel i hi,
              OTMessages.select]
          · congr 1
            exact congrArg List.ofFn (funext fun j => by simp [j.isLt])
      exact ⟨fun h => (by rw [hqs'] at h; cases h), fun h => (by rw [hqs'] at h; cases h),
        fun _ _ => ⟨hqsR, hcsPos, fun j => ⟨hdel j.val j.isLt, hno j.val j.isLt⟩⟩⟩

private theorem stepHC_honVer_startVerifierSetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer .startVerifierSetup))) sS sF := by
  by_cases hvs : sS.verifierSetup = true
  · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS _ hΔI _ => ?_) hI
    · rw [idealStep_outer]
      simp [simOuter, h1, hvs, ProbOracleComp.runWith_pure]
    · rw [realStep_outer]
      have his : optΔ.isSome = true := hΔI.mp ⟨h1, hvs⟩
      simp only [hComHybrid0, realStateHC, h1, Option.isSome_map, his, Bool.or_true, ↓reduceIte,
        StateT.run, liftDynParty_fixed_pure]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · have hvsF : sS.verifierSetup = false := Bool.eq_false_iff.mpr hvs
    have hchNone : sS.chalEs = none := by
      cases h : sS.chalEs with
      | none => rfl
      | some es => exact absurd (hI.honVer_chal h1 es h).2.1 hvs
    let sub' := fun sid =>
      if sid < 4 * κ && (sS.sub sid).ot.receiverChoice.isNone then
        { sS.sub sid with ot := { (sS.sub sid).ot with receiverChoice := some false } }
      else sS.sub sid
    let sS' : HComSimState (cap κ) κ := { sS with verifierSetup := true, sub := sub' }
    have hI' : InvHC (cap κ) κ C sS' sF :=
      { hI with
        msgLen_eq := fun sid => by dsimp only [sS', sub']; split_ifs <;> exact hI.msgLen_eq sid
        sub_ge_none := fun sid hge => by
          have hlt : ¬ (sid < 4 * κ) := by omega
          simpa [sS', sub', hlt] using hI.sub_ge_none sid hge
        sub_sm := fun j => by
          have hrc := hI.honVer_rc h1 j
          simp only [sS', sub', j.isLt, hrc, hvsF, decide_true]
          exact hI.sub_sm j
        sub_not_both := fun j => by
          have hrc := hI.honVer_rc h1 j
          simp only [sS', sub', j.isLt, hrc, hvsF, decide_true]
          exact hI.sub_not_both j
        sub_del_imp := fun j hdel => by
          have hrc := hI.honVer_rc h1 j
          simp only [sS', sub', j.isLt, hrc, hvsF, decide_true] at hdel ⊢
          exact ⟨(hI.sub_del_imp j hdel).1, by simp⟩
        delQ_iff := fun j => ⟨(hI.delQ_iff j).1, fun h => absurd h h1⟩
        honVer_rc := fun _ j => by
          have hrc := hI.honVer_rc h1 j
          simp [sS', sub', j.isLt, hrc, hvsF]
        honVer_chal := fun _ es h => by simp [sS', hchNone] at h
        honVer_sp := fun _ hsp => ⟨rfl, (hI.honVer_sp h1 hsp).2⟩ }
    refine ⟨?_, fun y hy => ?_⟩
    · rw [idealStep_outer]
      simp only [simOuter, h1, hvsF, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
      dsimp only [kernelHC]
      simp only [h1, hvsF, Bool.false_eq_true, and_false, and_true, not_false_eq_true, ↓reduceIte,
        PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      conv_rhs =>
        arg 2
        ext Δ
        rw [PMF.map]
      conv_rhs => rw [PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun optS _ => ?_
      rw [realStep_outer]
      dsimp only [hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run]
      simp only [h1, decide_false, Option.map_none, Option.isSome_none, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, closeEval_runFrom_liftDynParty_fixed_sample_bind,
        eval_uniformBits, uniformList, PMF.map_bind, PMF.bind_map, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
      rw [liftDynParty_fixed_bind]
      erw [Machine.runFrom_bind, runFrom_eagerFixed_chooseLoop h1, pure_bind,
        liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      congr 1
      refine Prod.ext rfl ?_
      refine Prod.ext (by simp [hchNone]) ?_
      funext sid
      by_cases hlt : sid < 4 * κ
      · have hrc := hI.honVer_rc h1 ⟨sid, hlt⟩
        simp [chooseFixedLenSubState, hlt, hvsF, hrc]
      · simp [chooseFixedLenSubState, hlt]
    · rw [idealStep_outer] at hy
      simp only [simOuter, h1, hvsF, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rcases y with ⟨r', sS1, sF1⟩
      rcases Prod.mk.inj hy with ⟨_, hs⟩
      rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
      exact hI'

private theorem stepHC_honVer_sendSetupChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer .sendSetupChallenge))) sS sF := by
  cases hchal : sS.chalEs with
  | some es =>
    refine stepHC_pure (.inr (.inl (.challenge (some es)))) ?_ (fun optΔ optS _ _ _ => ?_) hI
    · rw [idealStep_outer]; simp [simOuter, h1, hchal, ProbOracleComp.runWith_pure]
    · rw [realStep_outer]
      simp only [hComHybrid0, realStateHC, h1, hchal, Option.map_some, ↓reduceIte, StateT.run,
        liftDynParty_fixed_pure]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | none =>
    by_cases hg : (sS.aborted || !sS.verifierSetup) = true
    · refine stepHC_pure (.inr (.inl (.challenge none))) ?_ (fun optΔ optS _ hΔI _ => ?_) hI
      · rw [idealStep_outer]; simp [simOuter, h1, hchal, hg, ProbOracleComp.runWith_pure]
      · rw [realStep_outer]
        have hrg : (sS.aborted || (optΔ.map List.ofFn).isNone) = true := by
          cases hab : sS.aborted <;> cases hvs : sS.verifierSetup <;> cases hΔ : optΔ <;> simp_all
        simp only [hComHybrid0, realStateHC, h1, hchal, Option.map_none, hrg, ↓reduceIte,
          StateT.run, liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    · have hgf : (sS.aborted || !sS.verifierSetup) = false := Bool.eq_false_iff.mpr hg
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf
      obtain ⟨habF, hvsT⟩ := hgf
      cases hpoll : pollFixedLenSubState sS.sub (4 * κ) with
      | aborted =>
        have hI' : InvHC (cap κ) κ C { sS with aborted := true } { sF with aborted := true } :=
          { hI with honVer_ab := fun _ => rfl }
        refine stepHC_pure (.inr (.inl (.challenge none))) ?_ (fun optΔ optS hcsI hΔI _ => ?_) hI'
        · rw [idealStep_outer]
          simp [simOuter, h1, hchal, habF, hvsT, hpoll, runWith_qIdeal_backdoor,
            HComState.stepBackdoor]
        · rw [realStep_outer]
          have hΔs : optΔ.isSome = true := hΔI.mp ⟨h1, hvsT⟩
          dsimp only [hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run]
          simp only [h1, hchal, habF, Option.map_none, Option.isNone_map,
            Option.isNone_eq_false_iff.mpr hΔs, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            liftDynParty_fixed_bind]
          erw [Machine.runFrom_bind, runFrom_eagerFixed_pollLoop h1, pure_bind]
          have hpR := (pollFixedLenSubState_realStateHC h1 hI hvsT hcsI
            (by simpa [h1] using hΔI)).1 hpoll
          simp only [realStateHC, h1, ↓reduceIte] at hpR
          rw [hpR]
          erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      | pending =>
        refine stepHC_pure (.inr (.inl (.challenge none))) ?_ (fun optΔ optS hcsI hΔI _ => ?_) hI
        · rw [idealStep_outer]
          simp [simOuter, h1, hchal, habF, hvsT, hpoll, ProbOracleComp.runWith_pure]
        · rw [realStep_outer]
          have hΔs : optΔ.isSome = true := hΔI.mp ⟨h1, hvsT⟩
          dsimp only [hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run]
          simp only [h1, hchal, habF, Option.map_none, Option.isNone_map,
            Option.isNone_eq_false_iff.mpr hΔs, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            liftDynParty_fixed_bind]
          erw [Machine.runFrom_bind, runFrom_eagerFixed_pollLoop h1, pure_bind]
          have hpR := (pollFixedLenSubState_realStateHC h1 hI hvsT hcsI
            (by simpa [h1] using hΔI)).2.1 hpoll
          simp only [realStateHC, h1, ↓reduceIte] at hpR
          rw [hpR]
          erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      | ready qs =>
        let mkS (esVec : Fin κ → BitString (cap κ)) : HComSimState (cap κ) κ :=
          { sS with chalEs := some (List.ofFn fun t => List.ofFn (esVec t)), extractedU := none }
        have hideal : idealStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) (sS, sF) =
            (PMF.uniformOfFintype (Fin κ → BitString (cap κ))).map fun esVec =>
              (.inr (.inl (.challenge (some (List.ofFn fun t => List.ofFn (esVec t))))),
                (mkS esVec, sF)) := by
          rw [idealStep_outer]
          simp only [simOuter, h0, h1, hchal, habF, hvsT, hpoll, Bool.not_true, ↓reduceIte,
            Bool.or_self, Bool.false_eq_true, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, eval_sampleBitList, ProbOracleComp.runWith_pure,
            PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
          rw [PMF.map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun esVec _ => ?_
          simp [mkS, habF, hvsT]
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hideal, PMF.bind_map]
          dsimp only [kernelHC]
          simp only [h1, hvsT, not_false_eq_true, and_self, ↓reduceIte, mkS, PMF.bind_map,
            PMF.map_bind, PMF.map_comp, Function.comp_def]
          conv_lhs => rw [PMF.bind_bind]
          conv_rhs =>
            arg 2
            ext esVec
            arg 2
            ext Δ
            rw [PMF.map]
          conv_rhs => rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
          conv_lhs => rw [PMF.bind_map]
          refine Eq.trans ?_ (PMF.bind_comm
            (if sS.committerSetup = true then
              (PMF.uniformOfFinset (affSet (sentDSet (cap κ) sS.sentD)
                (rMainKnown (cap κ) sS.sentD sF.bits)) (affSet_nonempty _ _)).bind fun rMain =>
                (rMaskLaw (cap κ) κ sS.setupResp rMain).bind fun rMask =>
                  (pmfFinPi (m0SessLaw sS rMain rMask)).map fun m0 => some ((rMain, rMask), m0)
            else PMF.pure none)
            (PMF.uniformOfFintype (Fin κ → BitString (cap κ)))
            (fun optS esVec => PMF.pure
              ((Sum.inr (Sum.inl (HComNetR.challenge
                    (some (List.ofFn fun t => List.ofFn (esVec t))))) :
                  HComExecSpec (.inr (.inr (.outer .sendSetupChallenge)))),
                realStateHC C
                  { sS with
                    verifierSetup := true
                    chalEs := some (List.ofFn fun t => List.ofFn (esVec t))
                    extractedU := none }
                  sF optS (some Δ))))
          refine Probability.PMF.bind_congr_on_support _ _ _ fun optS hoptS => ?_
          have hcsI : sS.committerSetup = true ↔ optS.isSome = true := by
            by_cases hcsT : sS.committerSetup = true
            · simp only [hcsT, ↓reduceIte, PMF.mem_support_bind_iff,
                PMF.mem_support_map_iff] at hoptS
              obtain ⟨_, _, _, _, _, _, rfl⟩ := hoptS
              simp [hcsT]
            · simp only [Bool.eq_false_iff.mpr hcsT, Bool.false_eq_true, ↓reduceIte,
                PMF.mem_support_pure_iff] at hoptS
              subst hoptS
              simp [hcsT]
          dsimp only [Function.comp_def]
          rw [realStep_outer]
          dsimp only [hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run]
          simp only [h1, hchal, habF, Option.map_none, Option.map_some, Option.isNone_some,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, liftDynParty_fixed_bind]
          erw [Machine.runFrom_bind, runFrom_eagerFixed_pollLoop h1, pure_bind]
          have hpR := ((pollFixedLenSubState_realStateHC h1 hI hvsT hcsI (optΔ := some Δ)
            (by simp [hvsT])).2.2 qs hpoll).1
          simp only [realStateHC, realReadyQs, h1, Option.map_some, ↓reduceIte] at hpR
          rw [hpR, closeEval_runFrom_liftDynParty_fixed_sample_bind, eval_sampleBitList]
          simp only [PMF.map_bind, PMF.bind_map, Function.comp_def, liftDynParty_fixed_pure]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun esVec _ => ?_
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        · rw [hideal, PMF.mem_support_map_iff] at hy
          obtain ⟨esVec, _, rfl⟩ := hy
          have hready := (pollFixedLenSubState_realStateHC h1 hI hvsT
              (optS := if sS.committerSetup then some ((0, 0), fun _ => (0, 0)) else none)
              (optΔ := some 0) (by cases sS.committerSetup <;> simp)
              (by simp [hvsT])).2.2 qs hpoll |>.2
          exact
            { hI with
              setupResp_wf := fun es' resp' hsr => by
                have := (hI.setupResp_wf es' resp' hsr).2.2.2.2.1 h1
                simp [hchal] at this
              honVer_chal := fun _ es' h' => by
                have heq : es' = List.ofFn fun t => List.ofFn (esVec t) := Option.some.inj h'.symm
                subst heq
                exact ⟨hready.1, hvsT, List.length_ofFn, hready.2⟩
              honVer_sp := fun _ hsp => ⟨(hI.honVer_sp h1 hsp).1, rfl⟩ }

private theorem stepHC_honVer_verifySetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.verifySetup resp)))) sS sF := by
  by_cases hg : (sS.aborted || sS.setupPassed || !sS.verifierSetup) = true
  · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS _ hΔI _ => ?_) hI
    · rw [idealStep_outer]; simp [simOuter, h1, hg, ProbOracleComp.runWith_pure]
    · rw [realStep_outer]
      dsimp only [hComHybrid0, realStateHC, StateT.run]
      by_cases hab : (sS.aborted || sS.setupPassed) = true
      · simp only [h1, decide_false, Bool.false_or, hab, ↓reduceIte, liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      · have habf := Bool.eq_false_iff.mpr hab
        have hvsF : sS.verifierSetup = false := by simpa [habf] using hg
        have hΔn : optΔ = none := by
          cases hΔ : optΔ with
          | none => rfl
          | some _ => exact absurd (hΔI.mpr (by simp [hΔ])).2 (by simp [hvsF])
        simp only [h1, decide_false, Bool.false_or, habf, hΔn, Option.map_none, Bool.false_eq_true,
          ↓reduceIte, liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf
    rcases hgf with ⟨⟨habF, hspF⟩, hvsT⟩
    cases hchal : sS.chalEs with
    | none =>
      refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS _ _ _ => ?_) hI
      · rw [idealStep_outer]
        simp [simOuter, h1, habF, hspF, hvsT, hchal, ProbOracleComp.runWith_pure]
      · rw [realStep_outer]
        simp only [hComHybrid0, realStateHC, h1, habF, hspF, hchal, decide_false, Bool.or_self,
          Bool.false_eq_true, Option.map_none, ↓reduceIte, StateT.run]
        cases optΔ <;>
          erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    | some es =>
      by_cases hauth : (sS.setupResp.map Prod.snd == some resp) = true
      · simp only [beq_iff_eq] at hauth
        obtain ⟨⟨es', resp'⟩, hsr, rfl⟩ := Option.map_eq_some_iff.mp hauth
        obtain ⟨_, hysLen, htagsLen, htagRowLen, hchalOfHon, _⟩ := hI.setupResp_wf es' resp' hsr
        have hesEq : es' = es := Option.some.inj ((hchalOfHon h1).symm.trans hchal)
        subst hesEq
        let sS' : HComSimState (cap κ) κ := { sS with setupPassed := true }
        have hI' : InvHC (cap κ) κ C sS' sF :=
          { hI with honVer_sp := fun _ _ => ⟨hvsT, by simp [sS', hchal]⟩ }
        refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS hcsI hΔI hsupp => ?_) hI'
        · rw [idealStep_outer]
          simp [simOuter, h0, h1, habF, hspF, hvsT, hchal, hsr, ProbOracleComp.runWith_pure, sS']
        · obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, hvsT⟩)
          have hcsT : sS.committerSetup = true := by
            by_contra hcs
            have := (hI.not_cs (Bool.eq_false_iff.mpr hcs)).1
            simp [hsr] at this
          obtain ⟨⟨⟨rMain, rMask⟩, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp (hcsI.mp hcsT)
          obtain ⟨_, hrK, hm0S⟩ := hsupp (rMain, rMask) m0 rfl
          simp only [rMaskLaw, hsr, PMF.mem_support_pure_iff] at hrK
          have hrespEq : resp' = mkSetupResp (cap κ) κ (mkWord (rMain, rMask))
              (List.ofFn fun j : Fin (4 * κ) => mkWord (m0 j)) es' := by
            rcases resp' with ⟨ys, tags⟩
            have hysEq : ys = List.ofFn fun t : Fin κ =>
                checkVal (cap κ) t.val (es'.getD t.val []) (mkWord (rMain, rMask)) := by
              refine List.ext_getElem (by simpa using hysLen) fun i hi _ => ?_
              have hiκ : i < κ := by simpa [hysLen] using hi
              have hofFn : (List.ofFn fun t : Fin κ =>
                  checkVal (cap κ) t.val (es'.getD t.val []) (mkWord (rMain, rMask)))[i]'(by
                    simpa using hiκ) =
                  checkVal (cap κ) i (es'.getD i []) (mkWord (rMain, rMask)) := by
                simp
              rw [hofFn, checkVal_mkWord (rMain, rMask) ⟨i, hiκ⟩]
              dsimp only [Prod.fst, Prod.snd]
              rw [hrK]
              dsimp only
              have hget : ys[i] = ys.getD i false := by simp [List.getD_eq_getElem?_getD, hi]
              rw [hget]
              cases ys.getD i false <;> cases ofList (cap κ) (es'.getD i []) ⬝ᵥ rMain <;> rfl
            have htagsEq : tags = List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) =>
                checkVal (cap κ) t.val (es'.getD t.val [])
                  ((List.ofFn fun j' : Fin (4 * κ) => mkWord (m0 j')).getD j.val []) := by
              refine List.ext_getElem (by simpa using htagsLen) fun i hi _ => ?_
              have hiκ : i < κ := by simpa [htagsLen] using hi
              have hti : tags[i] = tags.getD i [] := by simp [List.getD_eq_getElem?_getD, hi]
              have hlenT : (tags.getD i []).length = 4 * κ := htagRowLen ⟨i, hiκ⟩
              rw [List.getElem_ofFn, hti]
              refine List.ext_getElem (by simpa using hlenT) fun j hj _ => ?_
              have hj4 : j < 4 * κ := hlenT ▸ hj
              have hdelN : sS.delQ ⟨j, hj4⟩ = none := (hI.delQ_iff ⟨j, hj4⟩).1 h1
              have hm0j := hm0S ⟨j, hj4⟩
              simp only [m0SessLaw, m0MaskLaw, hdelN, hsr, PMF.mem_support_bind_iff,
                PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hm0j
              obtain ⟨m0M, _, m0K, rfl, hpairEq⟩ := hm0j
              have hm0K : (m0 ⟨j, hj4⟩).2 = fun t : Fin κ =>
                  (tags.getD t.val []).getD j false ^^
                    (ofList (cap κ) (es'.getD t.val []) ⬝ᵥ (m0 ⟨j, hj4⟩).1) := by
                rcases Prod.mk.inj hpairEq with ⟨h1', h2'⟩
                rw [← h1', ← h2']
              have hofFnT : (List.ofFn fun j' : Fin (4 * κ) =>
                  checkVal (cap κ) i (es'.getD i [])
                    ((List.ofFn fun j'' : Fin (4 * κ) => mkWord (m0 j'')).getD j'.val []))[j]'(by
                      simpa using hj4) =
                  checkVal (cap κ) i (es'.getD i []) (mkWord (m0 ⟨j, hj4⟩)) := by
                simp
              rw [hofFnT, checkVal_mkWord (m0 ⟨j, hj4⟩) ⟨i, hiκ⟩, hm0K]
              dsimp only
              have hgetJ : (tags.getD i [])[j] = (tags.getD i []).getD j false := by
                conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
                  Option.getD_some]
              rw [hgetJ]
              cases (tags.getD i []).getD j false <;>
                cases ofList (cap κ) (es'.getD i []) ⬝ᵥ (m0 ⟨j, hj4⟩).1 <;> rfl
            simp [mkSetupResp, hysEq, htagsEq]
          have hpass : checkSetupResp (cap κ) κ (List.ofFn Δ)
              (List.ofFn fun j : Fin (4 * κ) =>
                if Δ j then listXor (cap κ + κ) [mkWord (m0 j), mkWord (rMain, rMask)]
                else mkWord (m0 j)) es' resp' = true := by
            rw [hrespEq]
            exact checkSetupResp_honest (length_mkWord _)
              (fun j => by rw [getD_ofFnHC]; exact length_mkWord _)
              (fun j => by rw [getD_ofFnHC, getD_ofFnHC, getD_ofFnHC])
          rw [realStep_outer]
          simp only [hComHybrid0, realStateHC, h0, h1, habF, hspF, hchal, hsr, decide_false,
            Bool.or_self, Bool.false_eq_true, Option.map_some, beq_self_eq_true, Bool.not_true,
            ↓reduceIte, hpass, StateT.run, liftDynParty_fixed_pure]
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
          simp [sS', habF, hchal, hsr]
      · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS _ hΔI _ => ?_) hI
        · rw [idealStep_outer]
          simp [simOuter, h0, h1, habF, hspF, hvsT, hchal, Bool.eq_false_iff.mpr hauth,
            ProbOracleComp.runWith_pure]
        · obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, hvsT⟩)
          rw [realStep_outer]
          simp only [hComHybrid0, realStateHC, h0, h1, habF, hspF, hchal, decide_false,
            Bool.or_self, Bool.false_eq_true, Option.map_some, Bool.eq_false_iff.mpr hauth,
            Bool.not_false, ↓reduceIte, StateT.run, liftDynParty_fixed_pure]
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem stepHC_honVer_recvCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (id : ℕ) (d : Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.recvCommit id d)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || !decide (id < cap κ) || (sS.recvD id).isSome) =
      true
  · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS _ _ _ => ?_) hI
    · rw [idealStep_outer]
      simp [simOuter, h1, hg, ProbOracleComp.runWith_pure]
    · rw [realStep_outer]
      simp only [hComHybrid0, realStateHC, h1, decide_false, Bool.false_or, hg, ↓reduceIte,
        StateT.run, liftDynParty_fixed_pure]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
      Option.isSome_eq_false_iff] at hgf
    rcases hgf with ⟨⟨⟨habF, hspT⟩, hid⟩, hrdNone'⟩
    have hrdNone : sS.recvD id = none := Option.isNone_iff_eq_none.mp hrdNone'
    by_cases hauth : (sS.sentD id == some d) = true
    · have hsd : sS.sentD id = some d := by simpa using hauth
      have hbs : (sF.bits id).isSome = true := (hI.sentD_imp id (by simp [hsd])).2
      have habF' : sF.aborted = false := (hI.honVer_ab h1).trans habF
      let sS' : HComSimState (cap κ) κ := { sS with recvD := Function.update sS.recvD id (some d) }
      let sF' : HComState := { sF with comDelivered := Function.update sF.comDelivered id true }
      have hI' : InvHC (cap κ) κ C sS' sF' :=
        { hI with
          honVer_recvD := fun _ id' => by
            by_cases h : id' = id
            · subst h
              exact ⟨by simp [sS', sF'], fun d' hd' => by
                simp only [sS', Function.update_self, Option.some.injEq] at hd'
                exact ⟨hid, hd' ▸ hsd⟩⟩
            · simpa [sS', sF', Function.update_of_ne h] using hI.honVer_recvD h1 id' }
      refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS _ _ _ => ?_) hI'
      · rw [idealStep_outer]
        simp [simOuter, h0, h1, habF, hspT, hid, hrdNone, hauth, runWith_qIdeal_backdoor,
          HComState.stepBackdoor, habF', hbs, sS', sF']
      · rw [realStep_outer]
        simp only [hComHybrid0, realStateHC, h0, h1, habF, hspT, hid, hrdNone, hauth,
          decide_false, decide_true, Bool.or_self, Bool.false_eq_true, Bool.not_true,
          Option.isSome_none, ↓reduceIte, StateT.run, liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        simp [sS', sF', habF, hspT]
    · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS _ _ _ => ?_) hI
      · rw [idealStep_outer]
        simp [simOuter, h0, h1, habF, hspT, hid, hrdNone, Bool.eq_false_iff.mpr hauth,
          ProbOracleComp.runWith_pure]
      · rw [realStep_outer]
        simp only [hComHybrid0, realStateHC, h0, h1, habF, hspT, hid, hrdNone,
          Bool.eq_false_iff.mpr hauth, decide_false, decide_true, Bool.or_self,
          Bool.false_eq_true, Bool.not_true, Option.isSome_none, ↓reduceIte, StateT.run,
          liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem stepHC_honVer_recvOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || (sS.recvOpen ids).isSome ||
      !ids.all fun id => (sS.recvD id).isSome) = true
  · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS _ _ _ => ?_) hI
    · rw [idealStep_outer]; simp [simOuter, h1, hg, ProbOracleComp.runWith_pure]
    · rw [realStep_outer]
      simp only [hComHybrid0, realStateHC, h1, decide_false, Bool.false_or, hg, ↓reduceIte,
        StateT.run, liftDynParty_fixed_pure]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Option.isSome_eq_false_iff] at hgf
    rcases hgf with ⟨⟨⟨habF, hspT⟩, hroNone'⟩, hallD⟩
    have hroNone : sS.recvOpen ids = none := Option.isNone_iff_eq_none.mp hroNone'
    by_cases hauth : (sS.sentOpen ids == some (y, tag)) = true
    · have hso : sS.sentOpen ids = some (y, tag) := by simpa using hauth
      obtain ⟨hop, hids_sd, htagLen, htagMem⟩ := hI.sentOpen_wf ids y tag hso
      have hcsT : sS.committerSetup = true := by
        by_contra hcs
        have := (hI.not_cs (Bool.eq_false_iff.mpr hcs)).2.2.1 ids
        simp [hso] at this
      have hids_lt : ∀ id ∈ ids, id < cap κ := fun id hid => (hI.sentD_imp id (hids_sd id hid)).1
      have hyEq : y = xorBits sF.bits ids := (hI.opened_eq ids y hop).2
      have habF' : sF.aborted = false := (hI.honVer_ab h1).trans habF
      let sS' : HComSimState (cap κ) κ :=
        { sS with recvOpen := Function.update sS.recvOpen ids (some y) }
      let sF' : HComState := { sF with openDelivered := Function.update sF.openDelivered ids true }
      have hI' : InvHC (cap κ) κ C sS' sF' :=
        { hI with
          honVer_recvOpen := fun _ ids' => by
            by_cases h : ids' = ids
            · subst h
              exact ⟨fun y' => by simp [sS', sF', hop], fun hn => by simp [sS'] at hn⟩
            · simpa [sS', sF', Function.update_of_ne h] using hI.honVer_recvOpen h1 ids' }
      obtain ⟨hvsT, hchalSome⟩ := hI.honVer_sp h1 hspT
      obtain ⟨es, hchal⟩ := Option.isSome_iff_exists.mp hchalSome
      refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS hcsI hΔI hsupp => ?_) hI'
      · rw [idealStep_outer]
        simp [simOuter, h0, h1, habF, hspT, hroNone, hallD, hauth, runWith_qIdeal_backdoor,
          HComState.stepBackdoor, habF', hop, sS', sF']
      · obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, hvsT⟩)
        obtain ⟨⟨⟨rMain, rMask⟩, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp (hcsI.mp hcsT)
        obtain ⟨hrM, _, hm0S⟩ := hsupp (rMain, rMask) m0 rfl
        have htagEq : tag = mkOpenTag κ (List.ofFn fun j : Fin (4 * κ) => mkWord (m0 j)) ids := by
          refine List.ext_getElem (by simpa [mkOpenTag] using htagLen) fun j hj _ => ?_
          have hj4 : j < 4 * κ := by simpa [htagLen] using hj
          have hdelN : sS.delQ ⟨j, hj4⟩ = none := (hI.delQ_iff ⟨j, hj4⟩).1 h1
          have hmemEq := htagMem ⟨j, hj4⟩
          rw [hdelN] at hmemEq
          have hm0j := hm0S ⟨j, hj4⟩
          simp only [m0SessLaw, m0MainLaw, hdelN, hI.openEqs_ne ⟨j, hj4⟩, ↓reduceDIte,
            PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm0j
          obtain ⟨m0M, hm0M, m0K, _, hpairEq⟩ := hm0j
          have hsol : (m0 ⟨j, hj4⟩).1 ∈
              linSol (cap κ) ((sS.openEqs ⟨j, hj4⟩).map fun e => (e.vec, e.tagBit)) := by
            rcases Prod.mk.inj hpairEq with ⟨h1', _⟩
            rw [← h1']
            by_contra hnot
            simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply, hnot] at hm0M
          have hdot := (mem_linSol_iff.mp hsol) (linVec (cap κ) ids, tag.getD j false)
            (List.mem_map.mpr ⟨_, hmemEq, rfl⟩)
          dsimp only at hdot
          have hgetJ : tag[j] = tag.getD j false := by simp [List.getD_eq_getElem?_getD, hj]
          rw [hgetJ, ← hdot]
          simp only [mkOpenTag, List.getElem_ofFn, getD_ofFnHC]
          exact (xorList_mkWord (m0 ⟨j, hj4⟩) hids_lt).symm
        have hdMatch : ∀ id ∈ ids, sS.recvD id =
            some ((sF.bits id).getD false ^^ (mkWord (rMain, rMask)).getD id false) := by
          intro id hid
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((List.all_eq_true.mp hallD) id hid)
          obtain ⟨hlt, hsd⟩ := (hI.honVer_recvD h1 id).2 d hd
          have hmemD : (⟨id, hlt⟩ : Fin (cap κ)) ∈ sentDSet (cap κ) sS.sentD := by
            simp [sentDSet, hsd]
          have hri := (mem_affSet_iff.mp hrM) ⟨id, hlt⟩ hmemD
          rw [hd, getD_mkWord_lt _ hlt, hri]
          simp only [rMainKnown, hsd, Option.getD_some]
          cases (sF.bits id).getD false <;> cases d <;> rfl
        have hpass : checkOpenMsg κ (List.ofFn Δ)
            (List.ofFn fun j : Fin (4 * κ) =>
              if Δ j then listXor (cap κ + κ) [mkWord (m0 j), mkWord (rMain, rMask)]
              else mkWord (m0 j)) sS.recvD ids y tag = true := by
          rw [hyEq, htagEq]
          exact checkOpenMsg_honest (length_mkWord _) hids_lt hdMatch
            (fun j => by rw [getD_ofFnHC, getD_ofFnHC, getD_ofFnHC])
        rw [realStep_outer]
        simp only [hComHybrid0, realStateHC, h0, h1, habF, hspT, hroNone, hallD, hchal,
          hauth, decide_false, Bool.or_self, Bool.false_eq_true, Bool.not_true,
          Option.isSome_none, Option.map_some, ↓reduceIte, hpass, StateT.run,
          liftDynParty_fixed_pure]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        simp [sS', sF', habF, hspT, hchal]
    · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun optΔ optS _ _ _ => ?_) hI
      · rw [idealStep_outer]
        simp [simOuter, h0, h1, habF, hspT, hroNone, hallD, Bool.eq_false_iff.mpr hauth,
          ProbOracleComp.runWith_pure]
      · rw [realStep_outer]
        simp only [hComHybrid0, realStateHC, h0, h1, habF, hspT, hroNone, hallD,
          Bool.eq_false_iff.mpr hauth, decide_false, Bool.or_self, Bool.false_eq_true,
          Bool.not_true, Option.isSome_none, Bool.not_false, ↓reduceIte, StateT.run]
        cases optΔ <;> cases sS.chalEs <;>
          erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem stepHC_party1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : HComInput) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) : StepHC cap κ C (.inl (1, x)) sS sF := by
  have hsF : (sF.stepReceiver x).2 = sF := by cases x <;> rfl
  refine stepHC_pure (sF.stepReceiver x).1 ?_ (fun optΔ optS _ _ _ => ?_) hI
  · rw [idealStep_inl_of_notMem cap κ h1]
    simp [HComState.stepInput, show (1 : Fin 2) ≠ 0 by decide, hsF]
  · rw [realStep_inl]
    simp only [h1, ↓reduceIte, hComHybrid0, realStateHC, show (1 : Fin 2) ≠ 0 by decide, StateT.run]
    cases x with
    | commit _ _ | openLin _ =>
      erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      rfl
    | queryCommit id =>
      erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      dsimp only [HComState.stepReceiver]
      rw [hI.honVer_ab h1]
      by_cases hd : (sS.recvD id).isSome
      · simp [hd, (hI.honVer_recvD h1 id).1.mp hd]
      · have hnot : sF.comDelivered id = false :=
          Bool.eq_false_iff.mpr fun h => hd ((hI.honVer_recvD h1 id).1.mpr h)
        simp [hd, hnot]
    | queryOpen ids =>
      erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      dsimp only [HComState.stepReceiver]
      rw [hI.honVer_ab h1]
      cases hro : sS.recvOpen ids with
      | some y =>
        obtain ⟨hdel, hop⟩ := ((hI.honVer_recvOpen h1 ids).1 y).mp hro
        simp [hdel, hop]
      | none =>
        simp [(hI.honVer_recvOpen h1 ids).2 hro]

/-! ### Main exact simulation theorem for `0 ∉ C` -/

/-- Exact `0`-error simulation whenever committer `0` is honest (`0 ∉ C`, covering both `C = ∅`
and `C = {1}`). -/
theorem eval_exec_honestCommitter (cap : ℕ → ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  have hstepAll : ∀ q (sS : HComSimState (cap κ) κ) (sF : HComState), InvHC (cap κ) κ C sS sF →
      StepHC cap κ C q sS sF := by
    intro q sS sF hI
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, rq⟩))
    · fin_cases i
      · dsimp only
        exact stepHC_party0 h0 x hI
      · dsimp only
        by_cases h1 : (1 : Fin 2) ∈ C
        · refine stepHC_pure none (idealStep_inl_of_mem cap κ h1 x sS sF) (fun _ _ _ _ _ => ?_) hI
          rw [realStep_inl]
          simp [h1]
        · exact stepHC_party1 h1 x hI
    · exact stepHC_pure (.inl none) (idealStep_inr_inl cap κ C i x sS sF)
        (fun optΔ optS _ _ _ => realStep_inr_inl cap κ C i x (realStateHC C sS sF optS optΔ)) hI
    · cases nq with
      | startCommitterSetup => exact stepHC_startCommitterSetup h0 hI
      | sendSetupResponse es => exact stepHC_sendSetupResponse h0 es hI
      | sendCommit id => exact stepHC_sendCommit h0 id hI
      | sendOpen ids => exact stepHC_sendOpen h0 ids hI
      | startVerifierSetup =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun _ _ _ _ _ => ?_) hI
          · rw [idealStep_outer]; simp [simOuter, h1, ProbOracleComp.runWith_pure]
          · rw [realStep_outer]
            simp only [hComHybrid0, realStateHC, h1, decide_true, Bool.true_or, ↓reduceIte,
              StateT.run, liftDynParty_fixed_pure]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        · exact stepHC_honVer_startVerifierSetup h1 hI
      | sendSetupChallenge =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · refine stepHC_pure (.inr (.inl (.challenge none))) ?_ (fun _ _ _ _ _ => ?_) hI
          · rw [idealStep_outer]; simp [simOuter, h1, ProbOracleComp.runWith_pure]
          · rw [realStep_outer]
            simp only [hComHybrid0, realStateHC, h1, ↓reduceIte, StateT.run,
              liftDynParty_fixed_pure]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        · exact stepHC_honVer_sendSetupChallenge h0 h1 hI
      | verifySetup resp =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun _ _ _ _ _ => ?_) hI
          · rw [idealStep_outer]; simp [simOuter, h1, ProbOracleComp.runWith_pure]
          · rw [realStep_outer]
            simp only [hComHybrid0, realStateHC, h1, decide_true, Bool.true_or, ↓reduceIte,
              StateT.run, liftDynParty_fixed_pure]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        · exact stepHC_honVer_verifySetup h0 h1 resp hI
      | recvCommit id d =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun _ _ _ _ _ => ?_) hI
          · rw [idealStep_outer]; simp [simOuter, h1, ProbOracleComp.runWith_pure]
          · rw [realStep_outer]
            simp only [hComHybrid0, realStateHC, h1, decide_true, Bool.true_or, ↓reduceIte,
              StateT.run, liftDynParty_fixed_pure]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        · exact stepHC_honVer_recvCommit h0 h1 id d hI
      | recvOpen ids y tag =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun _ _ _ _ _ => ?_) hI
          · rw [idealStep_outer]; simp [simOuter, h1, ProbOracleComp.runWith_pure]
          · rw [realStep_outer]
            simp only [hComHybrid0, realStateHC, h1, decide_true, Bool.true_or, ↓reduceIte,
              StateT.run, liftDynParty_fixed_pure]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        · exact stepHC_honVer_recvOpen h0 h1 ids y tag hI
      | abort =>
        by_cases h1 : (1 : Fin 2) ∈ C
        · refine stepHC_pure (.inr (.inl .ack)) ?_ (fun _ _ _ _ _ => ?_) hI
          · rw [idealStep_outer]; simp [simOuter, h1, ProbOracleComp.runWith_pure]
          · rw [realStep_outer]
            simp only [hComHybrid0, realStateHC, h1, ↓reduceIte, StateT.run,
              liftDynParty_fixed_pure]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
        · have hI' : InvHC (cap κ) κ C { sS with aborted := true } { sF with aborted := true } :=
            { hI with honVer_ab := fun _ => rfl }
          refine stepHC_pure (.inr (.inl .ack)) ?_ (fun _ _ _ _ _ => ?_) hI'
          · rw [idealStep_outer]
            simp [simOuter, h1, runWith_qIdeal_backdoor, HComState.stepBackdoor]
          · rw [realStep_outer]
            simp only [hComHybrid0, realStateHC, h1, ↓reduceIte, StateT.run,
              liftDynParty_fixed_pure]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    · by_cases hdel : (1 : Fin 2) ∈ C ∧ rq = .inr .deliver
      · rcases hdel with ⟨h1, rfl⟩
        exact stepHC_sub_deliver_corruptVerifier h0 h1 sid hI
      · exact stepHC_sub_other h0 sid rq hdel hI
  have hinitInv : InvHC (cap κ) κ C ({} : HComSimState (cap κ) κ) { cap := cap κ } :=
    { cap_eq := rfl
      bits_lt := fun _ h => by simp at h
      opened_eq := fun _ _ h => by cases h
      msgLen_eq := fun _ => rfl
      sub_ge_none := fun _ _ => ⟨rfl, rfl⟩
      sub_sm := fun _ => rfl
      sub_not_both := fun _ h => by simp at h
      sub_del_imp := fun _ h => by simp at h
      not_cs := fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
      sentD_imp := fun _ h => by simp at h
      setupResp_wf := fun _ _ h => by cases h
      openEqs_ne := fun _ => by simp
      openEqs_wf := fun _ _ h => by cases h
      sentOpen_wf := fun _ _ _ h => by cases h
      delQ_iff := fun _ => ⟨fun _ => rfl, fun _ => ⟨by simp, fun _ h => by cases h⟩⟩
      honVer_rc := fun _ _ => rfl
      honVer_ab := fun _ => rfl
      honVer_chal := fun _ _ h => by cases h
      honVer_sp := fun _ h => by cases h
      honVer_recvD := fun _ _ => ⟨by simp, fun _ h => by cases h⟩
      honVer_recvOpen := fun _ _ => ⟨fun _ => by simp, fun _ => rfl⟩ }
  have hinitK : PMF.pure (({} : HComHybridState), fun _ : ℕ => { msgLen := hComOTLen cap κ }) =
      kernelHC C (({} : HComSimState (cap κ) κ), { cap := cap κ }) := by
    simp only [kernelHC, Bool.false_eq_true, and_false, ↓reduceIte, PMF.pure_bind, PMF.pure_map]
    congr 1
    refine Prod.ext ?_ ?_
    · by_cases h1 : (1 : Fin 2) ∈ C <;> simp [realStateHC, h1]
    · funext sid
      by_cases hlt : sid < 4 * κ <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
        simp [realStateHC, h1, hComOTLen]
  exact eval_exec_hCom_of_kernel cap κ C (InvHCState (cap κ) κ C) (kernelHC C)
    (fun q sS sF hI => (hstepAll q sS sF hI).1)
    (fun q sS sF hI y hy => (hstepAll q sS sF hI).2 y hy) hinitK hinitInv Z z

end Cslib.Crypto.Protocols.UC.HCom
