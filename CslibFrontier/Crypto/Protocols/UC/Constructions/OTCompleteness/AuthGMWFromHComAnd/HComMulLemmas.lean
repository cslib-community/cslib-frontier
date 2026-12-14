/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared Coordinate-Lens and `HComAndState` Lemmas for `hComMulSim`

This module collects the reusable probability and state-transition lemmas shared across the
both-honest, corrupt-party-`0`, and corrupt-party-`1` simulation proofs for `hComMulProtocol`:

* `CoordLens`: lawful get/set lenses on finite uniform coin spaces (`PMF.uniformOfFintype`), with
  coordinate resampling (`CoordLens.uniform_resample_unifBool`,
  `CoordLens.uniform_resample_uniformList`) and lazy-coin exposition
  (`CoordLens.uniform_expose_unifBool`, `CoordLens.uniform_expose_uniformList`).
* `xorOther`, `xorOther_update_self`, `xorRange_eq_xor_xorOther`: `xorRange` algebraic helpers.
* Pure `HComAndState` and loop lemmas (`pollCommitsPure_eq_true_iff`,
  `openCheckPairPure_eq_setOpenedPairLoop`, `openB2Pure_eq_setOpenedB2Loop`,
  `verifyB2Pure_eq_verifyB2SimPure`).
* Auxiliary slot decoders (`decodeAuxBit0`, `decodeAuxBit1`) and their round-trip equations.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Lawful coordinate lenses on finite uniform coin spaces -/

/-- A lawful get/set lens accessing a coordinate of type `α` inside a coin space `Ω`. -/
structure CoordLens (Ω α : Type) where
  /-- Read the focused coordinate from the coin state. -/
  get : Ω → α
  /-- Replace the focused coordinate in the coin state. -/
  set : Ω → α → Ω
  /-- Writing back the current coordinate is the identity. -/
  set_get : ∀ ω, set ω (get ω) = ω
  /-- Reading after writing returns the written value. -/
  get_set : ∀ ω a, get (set ω a) = a
  /-- A second write overwrites the first. -/
  set_set : ∀ ω a b, set (set ω a) b = set ω b

/-- Compose two coordinate lenses. -/
@[expose] def CoordLens.comp {Ω Γ α : Type} (L₁ : CoordLens Ω Γ) (L₂ : CoordLens Γ α) :
    CoordLens Ω α where
  get ω := L₂.get (L₁.get ω)
  set ω a := L₁.set ω (L₂.set (L₁.get ω) a)
  set_get ω := by rw [L₂.set_get, L₁.set_get]
  get_set ω a := by rw [L₁.get_set, L₂.get_set]
  set_set ω a b := by rw [L₁.get_set, L₂.set_set, L₁.set_set]

/-- Function-update coordinate lens at a fixed index `i : ι`. -/
@[expose] def CoordLens.funUpdate {ι α : Type} [DecidableEq ι] (i : ι) :
    CoordLens (ι → α) α where
  get f := f i
  set f a := Function.update f i a
  set_get f := Function.update_eq_self i f
  get_set f a := Function.update_self i a f
  set_set f a b := by simp [Function.update_idem]

/-- Involution swapping the coordinate inside `Ω` with an external value `α`. -/
private def CoordLens.swapEquiv {Ω α : Type} (L : CoordLens Ω α) : (Ω × α) ≃ (Ω × α) where
  toFun p := (L.set p.1 p.2, L.get p.1)
  invFun p := (L.set p.1 p.2, L.get p.1)
  left_inv p := Prod.ext (by dsimp only; rw [L.set_set, L.set_get]) (L.get_set _ _)
  right_inv p := Prod.ext (by dsimp only; rw [L.set_set, L.set_get]) (L.get_set _ _)

/-- Bijection `b ↦ b ^^ c` on `Bool`. -/
theorem bijective_xor_left (c : Bool) : Function.Bijective (fun b : Bool => b ^^ c) :=
  ⟨fun x y h => by cases c <;> cases x <;> cases y <;> simp_all,
    fun y => ⟨y ^^ c, by cases c <;> cases y <;> rfl⟩⟩

/-- Pointwise XOR with a fixed mask is a bijection on `ι → Bool`. -/
theorem bijective_fun_xor {ι : Type*} (mask : ι → Bool) :
    Function.Bijective (fun f : ι → Bool => fun i => f i ^^ mask i) :=
  ⟨fun f g h => funext fun i => (bijective_xor_left (mask i)).1 (congrFun h i),
    fun g => ⟨fun i => g i ^^ mask i, funext fun i => by
      dsimp only; cases g i <;> cases mask i <;> rfl⟩⟩

/-- Resampling a uniform coordinate through a lawful lens leaves the uniform distribution on `Ω`
unchanged. -/
theorem CoordLens.uniform_bind_set {Ω α β : Type} [Fintype Ω] [Nonempty Ω] [Fintype α] [Nonempty α]
    (L : CoordLens Ω α) (k : Ω → PMF β) :
    (PMF.uniformOfFintype Ω).bind (fun ω =>
      (PMF.uniformOfFintype α).bind (fun a => k (L.set ω a))) =
      (PMF.uniformOfFintype Ω).bind k := by
  have hprod : (PMF.uniformOfFintype (Ω × α)).bind (fun p => k (L.set p.1 p.2)) =
      (PMF.uniformOfFintype (Ω × α)).bind (fun p => k p.1) := by
    relabel_uniform L.swapEquiv
  rw [← PMF.uniformOfFintype_prod] at hprod
  simpa only [PMF.bind_bind, PMF.bind_map, PMF.bind_const, Function.comp_def] using hprod

/-- Resampling a single boolean coordinate with `unifBool.eval`. -/
theorem CoordLens.uniform_resample_unifBool {Ω β : Type} [Fintype Ω] [Nonempty Ω]
    (L : CoordLens Ω Bool) (k : Ω → PMF β) :
    (PMF.uniformOfFintype Ω).bind (fun ω => unifBool.eval.bind (fun b => k (L.set ω b))) =
      (PMF.uniformOfFintype Ω).bind k := by
  rw [eval_unifBool]
  exact L.uniform_bind_set k

/-- Resampling a bit-vector coordinate with `uniformList n`. -/
theorem CoordLens.uniform_resample_uniformList {Ω β : Type} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (L : CoordLens Ω (Fin n → Bool)) (k : Ω → PMF β) :
    (PMF.uniformOfFintype Ω).bind (fun ω =>
      (uniformList n).bind (fun bs => k (L.set ω fun i => bs.getD i.val false))) =
      (PMF.uniformOfFintype Ω).bind k := by
  have hget : ∀ g : Fin n → Bool, (fun i : Fin n => (List.ofFn g).getD i.val false) = g :=
    fun g => funext fun i => by simp [List.getD_eq_getElem?_getD]
  simp only [uniformList, PMF.bind_map, Function.comp_def, hget]
  exact L.uniform_bind_set k

/-- Exposing a bijective function `f` of a hidden coordinate turns deterministic evaluation in the
real world into independent uniform sampling in the simulator whenever the continuation no longer
reads that coordinate. -/
private theorem CoordLens.uniform_expose {Ω α β : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype α] [Nonempty α]
    (L : CoordLens Ω α) (f : Ω → α) (hf : ∀ ω, Function.Bijective (fun a => f (L.set ω a)))
    (k : α → Ω → PMF β) (hk : ∀ a ω x, k a (L.set ω x) = k a ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω => k (f ω) ω) =
      (PMF.uniformOfFintype α).bind (fun a =>
        (PMF.uniformOfFintype Ω).bind (fun ω => k a ω)) := by
  rw [← L.uniform_bind_set (fun ω => k (f ω) ω)]
  have hinner : ∀ ω, (PMF.uniformOfFintype α).bind (fun a => k (f (L.set ω a)) (L.set ω a)) =
      (PMF.uniformOfFintype α).bind (fun a => k a ω) := fun ω => by
    simp_rw [hk]
    exact PMF.uniformOfFintype_bind_bijective (hf ω) fun _ => rfl
  simp_rw [hinner]
  exact PMF.bind_comm _ _ _

/-- Exposing a single boolean coordinate as `unifBool.eval`. -/
theorem CoordLens.uniform_expose_unifBool {Ω β : Type} [Fintype Ω] [Nonempty Ω]
    (L : CoordLens Ω Bool) (f : Ω → Bool)
    (hf : ∀ ω, Function.Bijective (fun b => f (L.set ω b)))
    (k : Bool → Ω → PMF β) (hk : ∀ b ω x, k b (L.set ω x) = k b ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω => k (f ω) ω) =
      unifBool.eval.bind (fun b => (PMF.uniformOfFintype Ω).bind (fun ω => k b ω)) := by
  rw [eval_unifBool]
  exact L.uniform_expose f hf k hk

/-- Exposing a bit-vector coordinate as `uniformList n`. -/
theorem CoordLens.uniform_expose_uniformList {Ω β : Type} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (L : CoordLens Ω (Fin n → Bool)) (f : Ω → (Fin n → Bool))
    (hf : ∀ ω, Function.Bijective (fun g => f (L.set ω g)))
    (k : List Bool → Ω → PMF β) (hk : ∀ ls ω x, k ls (L.set ω x) = k ls ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω => k (List.ofFn (f ω)) ω) =
      (uniformList n).bind (fun ls => (PMF.uniformOfFintype Ω).bind (fun ω => k ls ω)) := by
  simp only [uniformList, PMF.bind_map, Function.comp_def]
  exact L.uniform_expose f hf (fun g ω => k (List.ofFn g) ω) (fun g ω x => hk _ ω x)

/-! ### `xorRange` update and list helpers -/

/-- Updating a single coordinate `j₀ < K` of `xorRange` shifts the XOR by `b ^^ f j₀`. -/
private theorem xorRange_update (f : ℕ → Bool) {j₀ K : ℕ} (hj : j₀ < K) (b : Bool) :
    xorRange (Function.update f j₀ b) K = ((b ^^ f j₀) ^^ xorRange f K) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · simp only [xorRange, Function.update_of_ne (Nat.ne_of_gt hlt), ih hlt]
      cases b <;> cases f j₀ <;> cases xorRange f K <;> cases f K <;> rfl
    · have hcongr : xorRange (Function.update f j₀ b) j₀ = xorRange f j₀ :=
        xorRange_congr fun j hj' => Function.update_of_ne (Nat.ne_of_lt hj') b f
      simp only [xorRange, hcongr, Function.update_self]
      cases b <;> cases f j₀ <;> cases xorRange f j₀ <;> rfl

/-- `List.getD` of `List.ofFn` at an in-bounds index. -/
theorem getD_ofFn {n : ℕ} (g : Fin n → Bool) {k : ℕ} (hk : k < n) :
    (List.ofFn g).getD k false = g ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- `List.getD` of `List.zipWith f xs ys` at an index in bounds of both lists. -/
theorem getD_zipWith {f : Bool → Bool → Bool} {xs ys : List Bool} {k : ℕ}
    (hx : k < xs.length) (hy : k < ys.length) :
    (List.zipWith f xs ys).getD k false = f (xs.getD k false) (ys.getD k false) := by
  simp [List.getD_eq_getElem?_getD, hx, hy]

/-! ### `HComAndState` and pure-loop equivalence lemmas -/

theorem allCommitted_eq_true_iff (s : HComState) (ids : List ℕ) :
    s.allCommitted ids = true ↔ ∀ id ∈ ids, (s.bits id).isSome = true := by
  simp [HComState.allCommitted]

theorem setBit_bank_other (h : HComAndState) (sender : Fin 2) (id : ℕ) (b : Bool) :
    ((h.setBit sender id b).hcom.bank (1 - sender)) = h.hcom.bank (1 - sender) := by
  have hne : (1 - sender : Fin 2) ≠ sender := by fin_cases sender <;> decide
  simp [HComAndState.setBit, hne]

theorem setBit_bank_self (h : HComAndState) (sender : Fin 2) (id : ℕ) (b : Bool) :
    ((h.setBit sender id b).hcom.bank sender) =
      { h.hcom.bank sender with
        bits := Function.update (h.hcom.bank sender).bits id (some b) } := by
  simp [HComAndState.setBit]

theorem setOpened_bank_other (h : HComAndState) (sender : Fin 2) (ids : List ℕ) (val : Bool) :
    ((h.setOpened sender ids val).hcom.bank (1 - sender)) = h.hcom.bank (1 - sender) := by
  have hne : (1 - sender : Fin 2) ≠ sender := by fin_cases sender <;> decide
  simp [HComAndState.setOpened, hne]

theorem setOpened_bank_self (h : HComAndState) (sender : Fin 2) (ids : List ℕ) (val : Bool) :
    ((h.setOpened sender ids val).hcom.bank sender) =
      { h.hcom.bank sender with
        opened := Function.update (h.hcom.bank sender).opened ids (some val) } := by
  simp [HComAndState.setOpened]

theorem pollCommitsPure_eq_true_iff (party : Fin 2) (slotFn : ℕ → ℕ) (n : ℕ) (h : HComAndState) :
    pollCommitsPure party slotFn n h = true ↔
      ∀ k < n, (h.stepInput party (.queryCommit (slotFn k))).1 =
        some (.committed (slotFn k)) := by
  induction n with
  | zero => simp [pollCommitsPure]
  | succ n ih =>
    simp only [pollCommitsPure]
    cases hp : pollCommitsPure party slotFn n h
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
      have hne : ¬ ∀ k < n, (h.stepInput party (.queryCommit (slotFn k))).1 =
          some (.committed (slotFn k)) := fun hall => by
        rw [ih.mpr hall] at hp; cases hp
      push Not at hne
      obtain ⟨k, hk, hne⟩ := hne
      exact ⟨k, Nat.lt_succ_of_lt hk, hne⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · intro hn k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact (ih.mp hp) k hlt
        · exact hn
      · intro hall
        exact hall n (Nat.lt_succ_self n)

theorem pollCommitsPure_congr {party : Fin 2} {slotFn : ℕ → ℕ} {n : ℕ}
    {h₁ h₂ : HComAndState}
    (hc : ∀ k < n, (h₁.hcom.bank (1 - party)).comDelivered (slotFn k) =
      (h₂.hcom.bank (1 - party)).comDelivered (slotFn k))
    (ha : (h₁.hcom.bank (1 - party)).aborted = (h₂.hcom.bank (1 - party)).aborted) :
    pollCommitsPure party slotFn n h₁ = pollCommitsPure party slotFn n h₂ := by
  have hstep : ∀ k < n, (h₁.stepInput party (.queryCommit (slotFn k))).1 =
      (h₂.stepInput party (.queryCommit (slotFn k))).1 := fun k hk => by
    simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      hc k hk, ha]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pollCommitsPure,
      ih (fun k hk => hc k (Nat.lt_succ_of_lt hk)) (fun k hk => hstep k (Nat.lt_succ_of_lt hk))]
    cases pollCommitsPure party slotFn n h₂
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep n (Nat.lt_succ_self n)]

theorem stepInput_openLin_eq_setOpened {h : HComAndState} {sender : Fin 2} {ids : List ℕ}
    {val : Bool} (hcom : (h.hcom.bank sender).allCommitted ids = true)
    (hxor : xorBits (h.hcom.bank sender).bits ids = val) :
    (h.stepInput sender (.openLin ids)).2 = h.setOpened sender ids val := by
  simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
    HComAndState.setOpened, ↓reduceIte, hcom, hxor]

theorem openCheckPairPure_eq_setOpenedPairLoop {linY linA : ℕ → Bool → List ℕ}
    {es ys as : List Bool} {n : ℕ} {h : HComAndState}
    (hcY : ∀ k < n, (h.hcom.bank 0).allCommitted (linY k (es.getD k false)) = true)
    (hcA : ∀ k < n, (h.hcom.bank 0).allCommitted (linA k (es.getD k false)) = true)
    (hxY : ∀ k < n, xorBits (h.hcom.bank 0).bits (linY k (es.getD k false)) = ys.getD k false)
    (hxA : ∀ k < n, xorBits (h.hcom.bank 0).bits (linA k (es.getD k false)) = as.getD k false) :
    openCheckPairPure linY linA es n h = setOpenedPairLoop linY linA es ys as n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (fun k hk => hcY k (Nat.lt_succ_of_lt hk))
      (fun k hk => hcA k (Nat.lt_succ_of_lt hk))
      (fun k hk => hxY k (Nat.lt_succ_of_lt hk))
      (fun k hk => hxA k (Nat.lt_succ_of_lt hk))
    have hbits : ∀ m, ((setOpenedPairLoop linY linA es ys as m h).hcom.bank 0).bits =
        (h.hcom.bank 0).bits := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm => simp [setOpenedPairLoop, setOpened_bank_self, ihm]
    dsimp only [openCheckPairPure, setOpenedPairLoop]
    rw [hprev]
    have hc1 : ((setOpenedPairLoop linY linA es ys as n h).hcom.bank 0).allCommitted
        (linY n (es.getD n false)) = true := by
      simp only [HComState.allCommitted, hbits n]; exact hcY n (Nat.lt_succ_self n)
    have hx1 : xorBits ((setOpenedPairLoop linY linA es ys as n h).hcom.bank 0).bits
        (linY n (es.getD n false)) = ys.getD n false := by
      rw [hbits n]; exact hxY n (Nat.lt_succ_self n)
    rw [stepInput_openLin_eq_setOpened hc1 hx1]
    have hc2 : (((setOpenedPairLoop linY linA es ys as n h).setOpened 0
        (linY n (es.getD n false)) (ys.getD n false)).hcom.bank 0).allCommitted
        (linA n (es.getD n false)) = true := by
      simp only [HComState.allCommitted, setOpened_bank_self, hbits n]
      exact hcA n (Nat.lt_succ_self n)
    have hx2 : xorBits (((setOpenedPairLoop linY linA es ys as n h).setOpened 0
        (linY n (es.getD n false)) (ys.getD n false)).hcom.bank 0).bits
        (linA n (es.getD n false)) = as.getD n false := by
      simp only [setOpened_bank_self, hbits n]; exact hxA n (Nat.lt_succ_self n)
    exact stepInput_openLin_eq_setOpened hc2 hx2

theorem openB2Pure_eq_setOpenedB2Loop {c κ mId j : ℕ} {es ys as : List Bool} {n : ℕ}
    {h : HComAndState}
    (hc : ∀ k < n, (h.hcom.bank 1).allCommitted
      (linB2 c κ mId j k (es.getD k false) (ys.getD k false)) = true)
    (hx : ∀ k < n, xorBits (h.hcom.bank 1).bits
      (linB2 c κ mId j k (es.getD k false) (ys.getD k false)) = as.getD k false) :
    openB2Pure c κ mId j es ys n h = setOpenedB2Loop c κ mId j es ys as n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (fun k hk => hc k (Nat.lt_succ_of_lt hk))
      (fun k hk => hx k (Nat.lt_succ_of_lt hk))
    have hbits : ∀ m, ((setOpenedB2Loop c κ mId j es ys as m h).hcom.bank 1).bits =
        (h.hcom.bank 1).bits := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm => simp [setOpenedB2Loop, setOpened_bank_self, ihm]
    dsimp only [openB2Pure, setOpenedB2Loop]
    rw [hprev]
    have hc1 : ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank 1).allCommitted
        (linB2 c κ mId j n (es.getD n false) (ys.getD n false)) = true := by
      simp only [HComState.allCommitted, hbits n]; exact hc n (Nat.lt_succ_self n)
    have hx1 : xorBits ((setOpenedB2Loop c κ mId j es ys as n h).hcom.bank 1).bits
        (linB2 c κ mId j n (es.getD n false) (ys.getD n false)) = as.getD n false := by
      rw [hbits n]; exact hx n (Nat.lt_succ_self n)
    exact stepInput_openLin_eq_setOpened hc1 hx1

theorem verifyB2Pure_eq_verifyB2SimPure {c κ mId j : ℕ} {R : Bool}
    {rMasks uMasks es ys as : List Bool} {n : ℕ} {h : HComAndState}
    (hy : ∀ k < n, (rMasks.getD (mulCheckReps κ + k) false ^^ (es.getD k false && R)) =
      ys.getD k false)
    (ha : ∀ k < n, (uMasks.getD (mulCheckReps κ + k + 1) false ^^
      (es.getD k false && uMasks.getD 0 false)) = as.getD k false) :
    verifyB2Pure c κ mId j R rMasks uMasks es n h = verifyB2SimPure c κ mId j es ys as n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [verifyB2Pure, verifyB2SimPure]
    rw [ih (fun k hk => hy k (Nat.lt_succ_of_lt hk)) (fun k hk => ha k (Nat.lt_succ_of_lt hk))]
    cases verifyB2SimPure c κ mId j es ys as n h with
    | waiting | failed => rfl
    | passed _ =>
      simp only [hy n (Nat.lt_succ_self n), ha n (Nat.lt_succ_self n)]; rfl

/-! ### `xorOther` and auxiliary-slot bit decoders -/

/-- XOR of `f : Fin K → Bool` over all indices `j ≠ j₀`. -/
@[expose] def xorOther {K : ℕ} (j₀ : Fin K) (f : Fin K → Bool) : Bool :=
  xorRange (fun k => if h : k < K ∧ k ≠ j₀.val then f ⟨k, h.1⟩ else false) K

theorem xorOther_update_self {K : ℕ} (j₀ : Fin K) (f : Fin K → Bool) (b : Bool) :
    xorOther j₀ (Function.update f j₀ b) = xorOther j₀ f :=
  xorRange_congr fun k _ => by
    split_ifs with h
    · exact Function.update_of_ne (fun heq : (⟨k, h.1⟩ : Fin K) = j₀ => h.2 (congrArg Fin.val heq))
        b f
    · rfl

theorem xorRange_eq_xor_xorOther {K : ℕ} (j₀ : Fin K) (f : Fin K → Bool) :
    xorRange (fun k => if h : k < K then f ⟨k, h⟩ else false) K = (f j₀ ^^ xorOther j₀ f) := by
  let g : ℕ → Bool := fun k => if h : k < K then f ⟨k, h⟩ else false
  have h0 : xorOther j₀ f = xorRange (Function.update g j₀.val false) K :=
    xorRange_congr fun k hk => by
      by_cases heq : k = j₀.val
      · subst heq; simp [g, hk]
      · simp [g, hk, heq]
  rw [h0, xorRange_update g j₀.isLt false]
  have hgj : g j₀.val = f j₀ := by simp [g, j₀.isLt]
  rw [hgj]
  cases f j₀ <;> cases xorRange g K <;> rfl

/-- Decode a bank-`0` auxiliary slot `id ≥ c` back to its `(mId, j, t)` bit. -/
@[expose] def decodeAuxBit0 (c κ : ℕ) (fR : ℕ → Bool) (fMaskR fMaskU : ℕ → ℕ → ℕ → Bool)
    (id : ℕ) : Bool :=
  let d := id - c
  let mId := d / mulSlotStride κ
  let rem := d % mulSlotStride κ
  if rem = 0 then fR mId
  else
    let rem' := rem - 1
    let j := rem' / (2 * mulOTLen κ)
    let off := rem' % (2 * mulOTLen κ)
    if off < 2 * mulCheckReps κ then fMaskR mId j off
    else fMaskU mId j (off - 2 * mulCheckReps κ)

/-- Decode a bank-`1` auxiliary slot `id ≥ c` back to its `(mId, j, t)` bit. -/
@[expose] def decodeAuxBit1 (c κ : ℕ) (fChoiceC : ℕ → ℕ → Bool) (fRecvV : ℕ → ℕ → ℕ → Bool)
    (id : ℕ) : Bool :=
  let d := id - c
  let mId := d / mulSlotStride κ
  let rem := d % mulSlotStride κ
  if rem = 0 then false
  else
    let rem' := rem - 1
    let j := rem' / (2 * mulOTLen κ)
    let off := rem' % (2 * mulOTLen κ)
    if off = 0 then fChoiceC mId j
    else fRecvV mId j (off - 1)

private theorem block_lt_stride {κ j off : ℕ} (hj : j < mulCheckReps κ)
    (ho : off < 2 * mulOTLen κ) :
    1 + j * (2 * mulOTLen κ) + off < mulSlotStride κ := by
  have h1 : j * (2 * mulOTLen κ) + off < mulCheckReps κ * (2 * mulOTLen κ) :=
    calc j * (2 * mulOTLen κ) + off
        < j * (2 * mulOTLen κ) + 2 * mulOTLen κ := by omega
      _ = (j + 1) * (2 * mulOTLen κ) := by ring
      _ ≤ mulCheckReps κ * (2 * mulOTLen κ) := Nat.mul_le_mul_right _ hj
  unfold mulSlotStride; omega

private theorem stride_pos (κ : ℕ) : 0 < mulSlotStride κ := by
  unfold mulSlotStride; omega

private theorem two_mulOTLen_pos (κ : ℕ) : 0 < 2 * mulOTLen κ := by
  unfold mulOTLen mulCheckReps; omega

theorem decodeAuxBit0_slotR (c κ mId : ℕ) (fR : ℕ → Bool) (fMaskR fMaskU : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit0 c κ fR fMaskR fMaskU (slotR c κ mId) = fR mId := by
  have hsub : slotR c κ mId - c = mId * mulSlotStride κ := by unfold slotR; omega
  dsimp only [decodeAuxBit0]
  rw [hsub, Nat.mul_div_cancel _ (stride_pos κ), Nat.mul_mod_left]
  simp

theorem decodeAuxBit0_slotMaskR (c κ mId : ℕ) {j t : ℕ}
    (hj : j < mulCheckReps κ) (ht : t < 2 * mulCheckReps κ)
    (fR : ℕ → Bool) (fMaskR fMaskU : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit0 c κ fR fMaskR fMaskU (slotMaskR c κ mId j t) = fMaskR mId j t := by
  have hlt2 : t < 2 * mulOTLen κ := by unfold mulOTLen; omega
  have hbl := block_lt_stride hj hlt2
  have hsub : slotMaskR c κ mId j t - c =
      mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + t) := by
    unfold slotMaskR slotR; omega
  have hdiv : (mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + t)) / mulSlotStride κ = mId := by
    rw [Nat.mul_comm mId, Nat.mul_add_div (stride_pos κ), Nat.div_eq_of_lt hbl, Nat.add_zero]
  have hmod : (mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + t)) % mulSlotStride κ =
      1 + j * (2 * mulOTLen κ) + t := by
    rw [Nat.mul_comm mId, Nat.mul_add_mod, Nat.mod_eq_of_lt hbl]
  have hsub1 : 1 + j * (2 * mulOTLen κ) + t - 1 = j * (2 * mulOTLen κ) + t := by omega
  have hjdiv : (j * (2 * mulOTLen κ) + t) / (2 * mulOTLen κ) = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div (two_mulOTLen_pos κ), Nat.div_eq_of_lt hlt2, Nat.add_zero]
  have hjmod : (j * (2 * mulOTLen κ) + t) % (2 * mulOTLen κ) = t := by
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
  dsimp only [decodeAuxBit0]
  simp only [hsub, hdiv, hmod, hsub1, hjdiv, hjmod]
  split_ifs <;> first | omega | rfl

theorem decodeAuxBit0_slotMaskU (c κ mId : ℕ) {j t : ℕ}
    (hj : j < mulCheckReps κ) (ht : t < mulOTLen κ)
    (fR : ℕ → Bool) (fMaskR fMaskU : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit0 c κ fR fMaskR fMaskU (slotMaskU c κ mId j t) = fMaskU mId j t := by
  have hlt2 : 2 * mulCheckReps κ + t < 2 * mulOTLen κ := by unfold mulOTLen at ht ⊢; omega
  have hbl := block_lt_stride hj hlt2
  have hsub : slotMaskU c κ mId j t - c =
      mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + (2 * mulCheckReps κ + t)) := by
    unfold slotMaskU slotR; omega
  have hdiv : (mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + (2 * mulCheckReps κ + t))) /
      mulSlotStride κ = mId := by
    rw [Nat.mul_comm mId, Nat.mul_add_div (stride_pos κ), Nat.div_eq_of_lt hbl, Nat.add_zero]
  have hmod : (mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + (2 * mulCheckReps κ + t))) %
      mulSlotStride κ = 1 + j * (2 * mulOTLen κ) + (2 * mulCheckReps κ + t) := by
    rw [Nat.mul_comm mId, Nat.mul_add_mod, Nat.mod_eq_of_lt hbl]
  have hsub1 : 1 + j * (2 * mulOTLen κ) + (2 * mulCheckReps κ + t) - 1 =
      j * (2 * mulOTLen κ) + (2 * mulCheckReps κ + t) := by omega
  have hjdiv : (j * (2 * mulOTLen κ) + (2 * mulCheckReps κ + t)) / (2 * mulOTLen κ) = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div (two_mulOTLen_pos κ), Nat.div_eq_of_lt hlt2, Nat.add_zero]
  have hjmod : (j * (2 * mulOTLen κ) + (2 * mulCheckReps κ + t)) % (2 * mulOTLen κ) =
      2 * mulCheckReps κ + t := by
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
  dsimp only [decodeAuxBit0]
  simp only [hsub, hdiv, hmod, hsub1, hjdiv, hjmod]
  split_ifs
  · omega
  · omega
  · rw [Nat.add_sub_cancel_left]

theorem decodeAuxBit1_slotChoiceC (c κ mId : ℕ) {j : ℕ} (hj : j < mulCheckReps κ)
    (fChoiceC : ℕ → ℕ → Bool) (fRecvV : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit1 c κ fChoiceC fRecvV (slotChoiceC c κ mId j) = fChoiceC mId j := by
  have hlt2 : 0 < 2 * mulOTLen κ := two_mulOTLen_pos κ
  have hbl := block_lt_stride hj hlt2
  have hsub : slotChoiceC c κ mId j - c =
      mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + 0) := by
    unfold slotChoiceC slotR; omega
  have hdiv : (mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + 0)) / mulSlotStride κ = mId := by
    rw [Nat.mul_comm mId, Nat.mul_add_div (stride_pos κ), Nat.div_eq_of_lt hbl, Nat.add_zero]
  have hmod : (mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + 0)) % mulSlotStride κ =
      1 + j * (2 * mulOTLen κ) + 0 := by
    rw [Nat.mul_comm mId, Nat.mul_add_mod, Nat.mod_eq_of_lt hbl]
  have hsub1 : 1 + j * (2 * mulOTLen κ) + 0 - 1 = j * (2 * mulOTLen κ) := by omega
  dsimp only [decodeAuxBit1]
  simp only [hsub, hdiv, hmod, hsub1, Nat.mul_div_cancel _ hlt2, Nat.mul_mod_left]
  split_ifs <;> first | omega | rfl

theorem decodeAuxBit1_slotRecvV (c κ mId : ℕ) {j t : ℕ}
    (hj : j < mulCheckReps κ) (ht : t < mulOTLen κ)
    (fChoiceC : ℕ → ℕ → Bool) (fRecvV : ℕ → ℕ → ℕ → Bool) :
    decodeAuxBit1 c κ fChoiceC fRecvV (slotRecvV c κ mId j t) = fRecvV mId j t := by
  have hlt2 : 1 + t < 2 * mulOTLen κ := by unfold mulOTLen at ht ⊢; omega
  have hbl := block_lt_stride hj hlt2
  have hsub : slotRecvV c κ mId j t - c =
      mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + (1 + t)) := by
    unfold slotRecvV slotR; omega
  have hdiv : (mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + (1 + t))) /
      mulSlotStride κ = mId := by
    rw [Nat.mul_comm mId, Nat.mul_add_div (stride_pos κ), Nat.div_eq_of_lt hbl, Nat.add_zero]
  have hmod : (mId * mulSlotStride κ + (1 + j * (2 * mulOTLen κ) + (1 + t))) %
      mulSlotStride κ = 1 + j * (2 * mulOTLen κ) + (1 + t) := by
    rw [Nat.mul_comm mId, Nat.mul_add_mod, Nat.mod_eq_of_lt hbl]
  have hsub1 : 1 + j * (2 * mulOTLen κ) + (1 + t) - 1 = j * (2 * mulOTLen κ) + (1 + t) := by omega
  have hjdiv : (j * (2 * mulOTLen κ) + (1 + t)) / (2 * mulOTLen κ) = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div (two_mulOTLen_pos κ), Nat.div_eq_of_lt hlt2, Nat.add_zero]
  have hjmod : (j * (2 * mulOTLen κ) + (1 + t)) % (2 * mulOTLen κ) = 1 + t := by
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
  dsimp only [decodeAuxBit1]
  simp only [hsub, hdiv, hmod, hsub1, hjdiv, hjmod]
  split_ifs
  · omega
  · omega
  · rw [Nat.add_sub_cancel_left]

end Cslib.Crypto.Protocols.UC
