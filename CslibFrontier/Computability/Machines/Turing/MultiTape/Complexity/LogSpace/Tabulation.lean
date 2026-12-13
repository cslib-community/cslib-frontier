/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Streaming a list of values at successive indices

Polynomially many values of a function on unary parameters can be tabulated using a binary index.
Each round emits its output directly to the write-only output tape. The fixed parameters fit in
logarithmic space when encoded in binary. Recomputing the symbols of their unary forms lets the
emitter accept the ordinary unary encodings, even for tuples of parameters in nested tables.

## Main definitions

* `UnaryTupleEncoding` specifies a unary number or a fixed tuple built from framed pairs.

## Main results

* `ComputableInLogSpace.map_range` tabulates a logspace function over a variable range.
* `ComputableInLogSpace.flatMap_range` emits word chunks indexed by a compact parameter and a
  binary counter.
* `ComputableInLogSpace.toUnary_of_polyBounded` expands a binary result of polynomial value on
  the write-only output tape.
* `ComputableInLogSpace.binaryParameter_inSpace` evaluates a function with a unary first parameter
  directly on its binary encoding in linear space.
* `ComputableInLogSpace.binaryParameter` evaluates a predicate with a unary first parameter
  directly on its binary encoding in polynomial space.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace

private def countdown : QueryMachine ℕ where
  init := 0
  query _ := 0
  next p := p.1 - 1
  emit _ := [true]
  halted n := decide (n = 0)
  finish _ := []

private theorem countdown_run (w : List Bool) (n i : ℕ) :
    countdown.runFrom w n i = n - i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [QueryMachine.runFrom_succ, ih]
    simp only [QueryMachine.step, countdown, decide_eq_true_eq]
    split <;> omega

/-- Binary-to-unary conversion can emit its entire output with workspace linear in the
number of binary input digits. -/
theorem exists_computableInTimeAndSpace_natToUnary :
    ∃ t c, ComputableInTimeAndSpace id encNat encUnary t fun n => c * ((encNat n).length + 1) := by
  have : (fun n => (encNat n).length) ≼ fun n => (encNat n).length + 1 :=
    .of_le fun _ => Nat.le_succ _
  obtain ⟨t, c, h⟩ := countdown.computableInSpaceFrom (encS := encNat) (enc := encNat)
    (encOut := encUnary) (f := id) (start := id)
    (by space [countdown]) (by space [countdown])
    (by space [countdown]) (by space [countdown]) (by space [countdown]) id
    (fun n => (encNat n).length + 1) (by space)
    (fun n => by
      change decide (countdown.runFrom (encNat n) n n = 0) = true
      simp [countdown_run])
    (fun n => by
      change encUnary n = _
      rw [QueryMachine.outputFrom, QueryMachine.output]
      change encUnary n = ((List.range n).map fun i =>
        if countdown.halted (countdown.runFrom _ n i) then [] else [true]).flatten ++ []
      have hr (i : ℕ) (hi : i ∈ List.range n) :
          (if countdown.halted (countdown.runFrom (encNat n) n i) then [] else [true]) =
            [true] := by
        change (if decide (countdown.runFrom (encNat n) n i = 0) then [] else [true]) = [true]
        simp [countdown_run, Nat.ne_of_gt (Nat.sub_pos_of_lt (List.mem_range.mp hi))]
      rw [List.map_congr_left hr]
      simp [encUnary_apply])
    (fun n => by have := Nat.log2_le_self (encNat n).length; omega)
    ⟨1, fun n i _ => by
      simp only [id_eq, countdown_run, one_mul, encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size (Nat.sub_le n i)).trans (Nat.le_succ _)⟩
  exact ⟨t, c, h⟩

/-- A binary natural with polynomially bounded value can be emitted in unary within logarithmic
workspace on the original input. -/
theorem ComputableInLogSpace.toUnary_of_polyBounded {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInLogSpace f enc encNat) (hb : PolyBounded (fun a => (enc a).length) f) :
    ComputableInLogSpace f enc encUnary := by
  obtain ⟨t, c, hconv⟩ := exists_computableInTimeAndSpace_natToUnary
  obtain ⟨A, D, h⟩ := hb.exists_le
  apply hf.comp_of_workSpace hconv
  refine ⟨c * (A.size + 2 * D + 2), fun a => ?_⟩
  have hlen := length_encNat_le_of_le_mul_pow (h a)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [show A.size + 2 * D + 2 = (A.size + 2 * D + 1) + 1 by omega, Nat.add_one_mul]
  omega

private def bumpIndex {σ : Type} (p : σ × ℕ) := (p.1, p.2 + 1)

private theorem iterate_bumpIndex {σ : Type} (p : σ × ℕ) (i : ℕ) :
    bumpIndex^[i] p = (p.1, p.2 + i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih]; simp [bumpIndex, Nat.add_assoc]

/-- Stream the outputs of a binary-indexed computation on consecutive inputs. The initial state
contains its fixed parameter and starting index in binary. Only the round count is in unary.
The output can be longer than the working space of the emission procedure. -/
private theorem ComputableInTimeAndSpace.flatMap_range_binaryIndex {σ : Type} {enc : σ ↪ List Bool}
    {emit : σ × ℕ → List Bool} {t : σ × ℕ → ℕ} {c : ℕ}
    (he : ComputableInTimeAndSpace emit (encProd enc encNat) encBits t
      (fun p => c * ((encProd enc encNat p).length + 1))) :
    ∃ u C, ComputableInTimeAndSpace
      (fun p : (σ × ℕ) × ℕ => (List.range p.2).flatMap fun i => emit (p.1.1, p.1.2 + i))
      (encProd (encProd enc encNat) encUnary) encBits u
      (fun p => C * ((enc p.1.1).length + (encNat (p.1.2 + p.2)).length + 1)) := by
  let S (p : (σ × ℕ) × ℕ) := (enc p.1.1).length + (encNat (p.1.2 + p.2)).length + 1
  have hS (p : (σ × ℕ) × ℕ) (i : ℕ) (hi : i ≤ p.2) :
      (encProd enc encNat (bumpIndex^[i] p.1)).length + 1 ≤ 2 * S p := by
    rw [iterate_bumpIndex, length_encProd]
    have hlen : (encNat (p.1.2 + i)).length ≤ (encNat (p.1.2 + p.2)).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (by omega)
    dsimp only [S]
    omega
  have hn : ComputableInSpace (@bumpIndex σ) (encProd enc encNat) (encProd enc encNat)
      (fun p => (encProd enc encNat p).length) := by space [bumpIndex]
  obtain ⟨tn, cn, hn, _⟩ := hn
  have hf : ComputableInSpace (fun _ : σ × ℕ => ([] : List Bool)) (encProd enc encNat)
      encBits (fun _ => 0) := constZero []
  obtain ⟨tf, cf, hf, _⟩ := hf
  obtain ⟨C, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hn he hf
    (R := fun p i => tn (bumpIndex^[i] p.1) + t (bumpIndex^[i] p.1) +
      (encProd enc encNat (bumpIndex^[i] p.1)).length +
      (encProd enc encNat (bumpIndex^[i + 1] p.1)).length + 1)
    (Q := fun p => (cn + c) * (2 * S p)) (B := fun p => 2 * S p)
    (fun _ _ _ => le_rfl)
    (fun p i hi => by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_left _ (hS p i hi.le))
    (fun p i hi => (Nat.le_succ _).trans (hS p i hi))
  simp only [iterate_bumpIndex, List.append_nil, ← List.flatMap_def] at h
  refine ⟨_, C * (cf + 2 * (cn + c) + 3), h.mono (fun _ => le_rfl) fun p => ?_⟩
  change C * (cf * (0 + 1) + (cn + c) * (2 * S p) + 2 * S p + 1) ≤
    C * (cf + 2 * (cn + c) + 3) * S p
  have hs : 1 ≤ S p := by simp [S]
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith

/-- Tabulate a binary-indexed emitter in logspace. The parameter carried between emissions
fits in logarithmic space, and each round may write a word longer than its own workspace.
The count is supplied in unary by a logspace computation. -/
theorem ComputableInLogSpace.flatMap_range {α σ : Type} {encIn : α ↪ List Bool}
    {enc : σ ↪ List Bool} {params : α → σ} {count : α → ℕ} {emit : σ × ℕ → List Bool}
    {t : σ × ℕ → ℕ} {c : ℕ}
    (hp : ComputableInSpace params encIn enc (fun a => Nat.log2 (encIn a).length))
    (hr : ComputableInLogSpace count encIn encUnary)
    (he : ComputableInTimeAndSpace emit (encProd enc encNat) encBits t
      (fun p => c * ((encProd enc encNat p).length + 1))) :
    ComputableInLogSpace (fun a => (List.range (count a)).flatMap fun i => emit (params a, i))
      encIn encBits := by
  obtain ⟨tp, cp, hp, hplen⟩ := hp
  have hpf : ComputableInLogSpace params encIn enc := ⟨tp, cp, hp⟩
  have hargs := ComputableInLogSpace.pair (ComputableInLogSpace.pair hpf
    (ComputableInLogSpace.const (encMid := encNat) 0)) hr
  obtain ⟨_, cr, _, hb⟩ := hr.unaryToBinary_inSpace
  obtain ⟨u, C, hu⟩ := he.flatMap_range_binaryIndex
  have h := hargs.comp_of_workSpace hu ⟨C * (cp + cr + 1), fun a => by
    dsimp only
    rw [Nat.zero_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h₁ := hplen a
    dsimp only at h₁
    have h₂ := hb a
    dsimp only at h₂
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega⟩
  exact h.congr_fun fun _ => by simp

private theorem before_small {α σ β : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} {g : σ → β} {f : α → σ}
    (hg : ∃ t, ComputableInBigO g encS encB t fun s => (encS s).length)
    (hf : ComputableInSpace f encA encS (fun a => (encA a).length)) :
    ∃ t, ComputableInBigO (g ∘ f) encA encB t fun a => (encA a).length := by
  obtain ⟨t, hg⟩ := hg
  obtain ⟨u, hf⟩ := hf.exists_inO
  exact ⟨_, (hg.comp hf.computableInBigO).weaken (.refl _)
    (.add (.add (.refl _) hf.length_le) hf.length_le)⟩

private theorem after_expansion {α σ β : Type} {encA : α ↪ List Bool} {encS : σ ↪ List Bool}
    {encB : β ↪ List Bool} {g : σ → β} {f : α → σ}
    (hf : ∃ t, ComputableInBigO f encA encS t fun a => (encA a).length)
    (haddr : ∃ K, ∀ a, (encNat ((encS (f a)).length + 1)).length ≤ K * ((encA a).length + 1))
    (hg : ComputableInLogSpace g encS encB) :
    ∃ t, ComputableInBigO (g ∘ f) encA encB t fun a => (encA a).length := by
  obtain ⟨tf, cf, hf⟩ := hf
  obtain ⟨tg, cg, hg⟩ := hg
  obtain ⟨K, hK⟩ := haddr
  obtain ⟨C, h⟩ := hf.comp_space hg
  refine ⟨_, ComputableInBigO.of_bounds h (.refl _) ⟨C * (cf + cg * K + K + 2), fun a => ?_⟩⟩
  have ha := hK a
  have hb := (log2_succ_le_length_encNat _).trans ha
  have hi : (encNat ((encA a).length + 1)).length ≤ (encA a).length + 1 :=
    length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self
  dsimp only
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hc := Nat.mul_le_mul_left cg hb
  clear hb
  rw [← Nat.mul_assoc] at hc
  have hL : 1 ≤ (encA a).length + 1 := by omega
  generalize (encA a).length + 1 = L at *
  generalize (encNat ((encA a).length + 1)).length = B at *
  nlinarith

/-- Encodings made from unary natural numbers and framed pairs. Each leaf can be retained on a
work tape in binary while processing a table indexed by the tuple. -/
inductive UnaryTupleEncoding : {α : Type} → (α ↪ List Bool) → Prop
  /-- One unary natural number. -/
  | unary : UnaryTupleEncoding encUnary
  /-- A framed pair of recursively encoded tuples. -/
  | pair {α β : Type} {e : α ↪ List Bool} {e' : β ↪ List Bool} :
    UnaryTupleEncoding e → UnaryTupleEncoding e' → UnaryTupleEncoding (encProd e e')

private structure Expansion {α : Type} (wide compact : α ↪ List Bool) : Prop where
  expand : ∃ t, ComputableInBigO id compact wide t fun x => (compact x).length
  address : ∃ K, ∀ x, (encNat ((wide x).length + 1)).length ≤ K * ((compact x).length + 1)

private structure Reencoding {α : Type} (wide compact : α ↪ List Bool) : Prop
    extends Expansion wide compact where
  compress : ComputableInSpace id wide compact (fun x => Nat.log2 (wide x).length)

private theorem unary_reencoding : Reencoding encUnary encNat where
  compress := ComputableInLogSpace.unaryToBinary_inSpace .id
  expand := by
    obtain ⟨t, c, h⟩ := exists_computableInTimeAndSpace_natToUnary
    exact ⟨_, ComputableInBigO.of_bounds h (.refl _) ⟨c, fun _ => le_rfl⟩⟩
  address := ⟨3, fun n => by
    have := length_encNat_add_le_add n 1
    rw [show (encNat 1).length = 1 by decide] at this
    enc_len⟩

private theorem Reencoding.compactAfter {α β : Type} {wide compact : α ↪ List Bool}
    (r : Reencoding wide compact) {e : β ↪ List Bool} {f : β → α}
    (hf : ComputableInLogSpace f e wide) (hl : ∀ b, (wide (f b)).length ≤ (e b).length) :
    ComputableInSpace f e compact (fun b => Nat.log2 (e b).length) := by
  obtain ⟨t, c, hh, hlen⟩ := r.compress
  have hc : ComputableInLogSpace id wide compact := ⟨t, c, hh⟩
  apply (hc.comp hf).inSpace_of_length_log
  exact ⟨c, fun b => (hlen (f b)).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (hl b))))⟩

private theorem Expansion.pair {α β : Type} {a a' : α ↪ List Bool} {b b' : β ↪ List Bool}
    (ra : Expansion a a') (rb : Expansion b b') :
    Expansion (encProd a b) (encProd a' b') where
  expand := by
    have hf : ComputableInLogSpace id a (encDelimited a) := .of_delimit fun _ => rfl
    have hfr := after_expansion ra.expand ra.address hf
    obtain ⟨_, h₁⟩ := before_small hfr (fst a' b')
    obtain ⟨_, h₂⟩ := before_small rb.expand (snd a' b')
    exact ⟨_, (h₁.append h₂ (g := id) (encOut := encProd a b) fun _ => rfl).weaken
      (.refl _) (.add (.refl _) (.refl _))⟩
  address := by
    obtain ⟨ca, hca⟩ := ra.address
    obtain ⟨cb, hcb⟩ := rb.address
    refine ⟨2 * ca + cb + 2, fun ⟨x, y⟩ => ?_⟩
    let u := (a x).length + 1
    let v := (b y).length + 1
    have h₁ := length_encNat_add_le_add u u
    have h₂ := length_encNat_add_le_add (u + u) v
    have hmono : (encNat ((encProd a b (x, y)).length + 1)).length ≤
        (encNat (u + u + v)).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      apply Nat.size_le_size
      enc_len [u, v]
    have hx := hca x
    have hy := hcb y
    change (encNat u).length ≤ _ at hx
    change (encNat v).length ≤ _ at hy
    have hx' := Nat.mul_le_mul_left ca (Nat.succ_le_succ (length_le_encProd_left a' b' (x, y)))
    have hy' := Nat.mul_le_mul_left cb (Nat.succ_le_succ (length_le_encProd_right a' b' (x, y)))
    generalize (encProd a' b' (x, y)).length = L at *
    nlinarith

private theorem Reencoding.pair {α β : Type} {a a' : α ↪ List Bool} {b b' : β ↪ List Bool}
    (ra : Reencoding a a') (rb : Reencoding b b') :
    Reencoding (encProd a b) (encProd a' b') where
  toExpansion := ra.toExpansion.pair rb.toExpansion
  compress := budget_prod
    (ra.compactAfter (.fst a b) (length_le_encProd_left a b))
    (rb.compactAfter (.snd a b) (length_le_encProd_right a b))

/-- **A unary size parameter supplied in binary, in linear space.** A logspace function of a unary
size parameter and an arbitrary encoded query runs in space linear in its input when the size
parameter is supplied in binary, provided that its output is at most linear in that input. The
native composition recomputes each requested bit of the expanded frame; its address has only
linear length in the compact input. -/
theorem ComputableInLogSpace.binaryParameter_inSpace {σ β : Type} {e : σ ↪ List Bool}
    {encB : β ↪ List Bool} {f : ℕ × σ → β}
    (hf : ComputableInLogSpace f (encProd encUnary e) encB)
    (hout : (fun a => (encB (f a)).length) ≼ fun a => (encProd encNat e a).length) :
    ComputableInSpace f (encProd encNat e) encB fun a => (encProd encNat e a).length := by
  have same : Expansion e e := by
    have hi : ComputableInSpace (fun x => x) e e (fun x => (e x).length) := by space
    obtain ⟨_, h⟩ := hi.exists_inO
    refine ⟨⟨_, h.computableInBigO⟩, 1, fun x => ?_⟩
    simpa using (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self :
      (encNat ((e x).length + 1)).length ≤ (e x).length + 1)
  have pair := unary_reencoding.toExpansion.pair same
  obtain ⟨_, c, h⟩ := after_expansion pair.expand pair.address hf
  obtain ⟨k, hk⟩ := hout
  exact ⟨_, c + k, h.mono (fun _ => le_rfl) fun a => Nat.mul_le_mul_right _ (Nat.le_add_right c k),
    fun a => (hk a).trans (Nat.mul_le_mul_right _ (Nat.le_add_left k c))⟩

/-- A logspace decision procedure on a unary size parameter and an arbitrary encoded query
can be run in polynomial space when the size parameter is supplied in binary: it runs in linear
space (`ComputableInLogSpace.binaryParameter_inSpace`). -/
theorem ComputableInLogSpace.binaryParameter {σ : Type} {e : σ ↪ List Bool}
    {f : ℕ × σ → Bool} (hf : ComputableInLogSpace f (encProd encUnary e) encBool) :
    ComputableInPolySpace f (encProd encNat e) encBool :=
  .of_inSpace (S := fun a => (encProd encNat e a).length)
    ⟨fun n => n, by fun_prop, fun _ => le_rfl⟩
    (hf.binaryParameter_inSpace ⟨1, fun a => by
      simp only [encBool_apply, List.length_cons, List.length_nil]
      omega⟩)

private theorem UnaryTupleEncoding.reencoding {α : Type} {e : α ↪ List Bool}
    (h : UnaryTupleEncoding e) : ∃ compact, Reencoding e compact := by
  induction h with
  | unary => exact ⟨_, unary_reencoding⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨_, ra⟩ := ih₁
    obtain ⟨_, rb⟩ := ih₂
    exact ⟨_, ra.pair rb⟩

/-- Tabulate a logspace computation on a fixed tuple of unary parameters paired with each of
the first `r a` indices. The number of entries is itself supplied in unary in logspace. -/
theorem ComputableInLogSpace.map_range {α β : Type} {e : α ↪ List Bool} {enc : β ↪ List Bool}
    (parameters : UnaryTupleEncoding e) {r : α → ℕ} {f : α × ℕ → β}
    (hr : ComputableInLogSpace r e encUnary)
    (hf : ComputableInLogSpace f (encProd e encUnary) enc) :
    ComputableInLogSpace (fun a => (List.range (r a)).map fun i => f (a, i)) e (encList enc) := by
  obtain ⟨compact, hbase⟩ := parameters.reencoding
  have hrow := hbase.pair unary_reencoding
  have hf' := ComputableInLogSpace.delimit.comp hf.encoding_comp
  obtain ⟨t, c, h⟩ := after_expansion hrow.expand hrow.address hf'
  have hraw := ComputableInLogSpace.flatMap_range hbase.compress hr h
  refine hraw.congr fun a => ?_
  induction List.range (r a) with
  | nil => rfl
  | cons i l ih => simp [List.flatMap_cons, encList_cons, ih]

end Turing.MultiTapeTM
