/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandExec
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Program
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.Input
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD

/-!
# Original inputs, admission, matrix transfer and shared band catalogue for queried products

Defines the original signed and raw nonnegative matrix/coordinate input layout, derives producer
and tile-kernel numerical admissions, executes matrix adaptation and the shared band producer,
and preserves the shared encoding catalogue between tile calls.

## Main definitions

* `QueriedProduct.entryWord`: canonical signed words or original raw nonnegative words.
* `QueriedProduct.input`: four scalar headers, both row-major matrices and raw coordinates.
* `QueriedProduct.EncodedBands`: shared mathematical band encodings in real memory.

## Main results

* `QueriedProduct.input_fits`, `QueriedProduct.input_change_level`: initialized word fit and
  tensor-level independence outside address one.
* `QueriedProduct.kernel_fits`, `QueriedProduct.magnitude_admissions`: original admission covers
  both producers and every tile call.
* `QueriedProduct.exec_bands`, `QueriedProduct.exec_prepareBits`,
  `QueriedProduct.exec_prepareInputMatrices`: shared catalogue production and matrix adaptation.
* `QueriedProduct.EncodedBands.reframe`: catalogue preservation across tile calls.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Original matrix and coordinate inputs -/

/-- Ordinary source words. In raw mode only nonnegative source values are represented;
the native matrix-copy loop performs the subsequent signed-encoding conversion. -/
@[expose] public def entryWord (bits : Bool) (z : ℤ) : ℕ :=
  if bits then z.toNat else Signed.encode z

/-- Actual doubling converts every nonnegative raw entry into its canonical signed word.
In particular, the raw unsigned zero/one producer convention becomes signed zero/two. -/
public theorem convert_entryWord (bits : Bool) (z : ℤ) (hz : bits = true → 0 ≤ z) :
    (if bits then 2 * entryWord bits z else entryWord bits z) = Signed.encode z := by
  cases bits
  · rfl
  · have hnonneg := hz rfl
    cases z with
    | ofNat n => simp [entryWord, Signed.encode]
    | negSucc n => omega

/-- Both original matrices in their ordinary row-major input order. -/
@[expose] public def matrixInput {m N : ℕ} (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) : List ℕ :=
  (List.finRange N).flatMap (fun i => List.ofFn fun k => entryWord bits (X i k)) ++
    (List.finRange (D m)).flatMap (fun k => List.ofFn fun j => entryWord bits (Y k j))

/-- Actual initialized input, using exactly the existing router's raw coordinate convention. -/
@[expose] public def input {m N : ℕ} (bits : Bool) (L : ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) : List ℕ :=
  [L, m, N, qs.length] ++ matrixInput bits X Y ++ (Wanted.input L m qs).drop 4

/-- The matrix block contains exactly both original input arrays. -/
public theorem matrixInput_length {m N : ℕ} (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) :
    (matrixInput bits X Y).length = 2 * (N * D m) := by
  simp only [matrixInput, List.flatMap_ofFn_prod, List.length_append, List.length_ofFn]
  ring

/-- Every original scalar, matrix entry and coordinate lies within the snapshot prefix. -/
public theorem input_length {m N : ℕ} (bits : Bool) (L : ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) :
    (input bits L X Y qs).length + 1 = inputEnd m N qs.length := by
  have hq := Wanted.input_length L m qs
  simp only [input, List.length_append, matrixInput_length, List.length_cons,
    List.length_nil, List.length_drop, Wanted.inputLimit, inputEnd] at *
  omega

/-- The complete initialized input retains the router's raw coordinate values; the matrices
only shift their original address. No query code or tile is supplied in these words. -/
public theorem input_query_word {m N : ℕ} (bits : Bool) (L : ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (i : Fin qs.length) (s : Fin 2) :
    (State.init (input bits L X Y qs) : State 160).data.mem
        (queryInputBase m N + 2 * i.val + s.val) =
      if s = 0 then (qs.get i).1.val else (qs.get i).2.val := by
  have hw := Wanted.input_word L m qs i s
  change (Data.init (Wanted.input L m qs) : Data 96).mem _ = _ at hw
  rw [show 5 + 2 * i.val + s.val = (4 + 2 * i.val + s.val) + 1 by omega,
    Data.init_mem_succ] at hw
  change (Data.init (input bits L X Y qs) : Data 160).mem _ = _
  rw [queryInputBase, show 5 + 2 * (N * D m) + 2 * i.val + s.val =
      (2 * (N * D m) + (2 * i.val + s.val) + 4) + 1 by omega, Data.init_mem_succ]
  simp only [input, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ] at hw ⊢
  rw [List.getElem?_append_right (by rw [matrixInput_length]; omega), matrixInput_length,
    Nat.add_sub_cancel_left, List.getElem?_drop, ← Nat.add_assoc]
  exact hw

/-- Both original row-major matrix blocks contain precisely their supplied entry words,
before any copying, sign conversion or encoding takes place. -/
public theorem input_matrix_word {L m N : ℕ} (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (side : Bool) (r k : ℕ) (hr : r < N) (hk : k < D m) :
    (State.init (input bits L X Y qs) : State 160).data.mem
        (BandPreparation.matrixOffset m N side r k + 5) =
      entryWord bits (BandPreparation.matrixValues X Y side r k) := by
  let xs := (List.finRange N).flatMap (fun i => List.ofFn fun k => entryWord bits (X i k))
  let ys := (List.finRange (D m)).flatMap (fun k => List.ofFn fun j => entryWord bits (Y k j))
  have hxs : xs.length = N * D m := by simp only [xs, List.flatMap_ofFn_prod, List.length_ofFn]
  have hys : ys.length = D m * N := by simp only [ys, List.flatMap_ofFn_prod, List.length_ofFn]
  have hmul {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
    lt_of_lt_of_le (by rw [Nat.add_one_mul]; omega) (Nat.mul_le_mul_right B ha)
  have hoff : BandPreparation.matrixOffset m N side r k < (xs ++ ys).length := by
    cases side <;> simp only [List.length_append, hxs, hys, BandPreparation.matrixOffset,
      Bool.false_eq_true, ↓reduceIte]
    · exact (hmul hr hk).trans_le (Nat.le_add_right _ _)
    · have := hmul hk hr
      omega
  change (Data.init (input bits L X Y qs) : Data 160).mem _ = _
  rw [show BandPreparation.matrixOffset m N side r k + 5 =
      (BandPreparation.matrixOffset m N side r k + 4) + 1 by omega, Data.init_mem_succ]
  change (([L, m, N, qs.length] ++ (xs ++ ys) ++ (Wanted.input L m qs).drop 4).getD
    (BandPreparation.matrixOffset m N side r k + 4) 0) = _
  simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [← List.getD_eq_getElem?_getD, List.getD_append _ _ _ _ hoff]
  cases side
  · simp only [BandPreparation.matrixOffset, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (hxs ▸ hmul hr hk)]
    simpa only [xs, BandPreparation.matrixValues, dite_eq_left hr, dite_eq_left hk,
      Bool.false_eq_true, ↓reduceIte] using
      List.getD_flatMap_ofFn (fun i k => entryWord bits (X i k)) 0 ⟨r, hr⟩ ⟨k, hk⟩
  · simp only [BandPreparation.matrixOffset, ↓reduceIte]
    rw [List.getD_append_right _ _ _ _ (by rw [hxs]; omega), hxs,
      Nat.add_sub_cancel_right]
    simpa only [ys, BandPreparation.matrixValues, dite_eq_left hr, dite_eq_left hk,
      ↓reduceIte] using
      List.getD_flatMap_ofFn (fun k j => entryWord bits (Y k j)) 0 ⟨k, hk⟩ ⟨r, hr⟩

/-- The original magnitude envelope covers both canonical signed and raw unsigned words.
Raw-word fit does not itself assert nonnegativity of the represented source entries; that
extra semantic premise is used by the actual conversion proof. -/
public theorem entryWord_fits {w L A : ℕ} (hw : 0 < w) (bits : Bool) (z : ℤ)
    (hz : |z| ≤ (A : ℤ)) (hmag : magnitudeBound L A < 2 ^ (w - 1)) :
    Fits (w + 2) (entryWord bits z) := by
  have hA : A < 2 ^ (w - 1) := by
    unfold magnitudeBound at hmag
    omega
  have hAi : (A : ℤ) < (2 : ℤ) ^ (w - 1) := by exact_mod_cast hA
  have hzf : GenericRAM.Signed.Fits w z :=
    ⟨hw, (abs_lt.mp (hz.trans_lt hAi)).1.le, (abs_lt.mp (hz.trans_lt hAi)).2⟩
  cases bits
  · exact (Signed.encode_fits hzf).mono (by omega)
  · have hn : z.toNat ≤ A := Int.toNat_le.mpr ((le_abs_self z).trans hz)
    exact ((show Fits (w - 1) A from hA).mono (show w - 1 ≤ w + 2 by omega)).of_le hn

/-- A property of every entry word of both matrices holds on every matrix-block word. -/
private theorem forall_mem_matrixInput {m N : ℕ} {bits : Bool}
    {X : Matrix (Fin N) (Fin (D m)) ℤ} {Y : Matrix (Fin (D m)) (Fin N) ℤ} {P : ℕ → Prop}
    (hX : ∀ i k, P (entryWord bits (X i k))) (hY : ∀ k j, P (entryWord bits (Y k j))) :
    ∀ v ∈ matrixInput bits X Y, P v := by
  intro v hv
  simp only [matrixInput, List.mem_append] at hv
  rcases hv with hv | hv
  · obtain ⟨i, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
    exact hX i k
  · obtain ⟨k, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact hY k j

/-- Every actual initialized word fits from original dimensions and entry magnitudes.
No intermediate machine-state fit certificate is supplied. -/
public theorem input_fits {w L m N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i k, |X i k| ≤ (A : ℤ))
    (hY : ∀ k j, |Y k j| ≤ (A : ℤ)) (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N qs.length)) :
    InputFits (w + 2) (input bits L X Y qs) := by
  have hs := caller_fits hfit
  have hb := transfer_bounds L m N qs.length
  have hq := Wanted.input_fits hm qs (producer_fits hfit).2
  refine ⟨?_, ?_⟩
  · have hi := input_length bits L X Y qs
    exact allocated_fits hfit (by omega)
  · intro v hv
    simp only [input, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl | rfl | rfl) | hv) | hv
    iterate 4 exact hs.of_le (by omega)
    · exact forall_mem_matrixInput (fun i k => entryWord_fits hw bits _ (hX i k) hmag)
        (fun k j => entryWord_fits hw bits _ (hY k j) hmag) v hv
    · exact hq.2 v (List.mem_of_mem_drop hv)

/-- Original raw matrix words are bounded by the original absolute-entry bound, at every
flat position. This supplies the actual conversion loop without an intermediate fit premise. -/
public theorem input_raw_matrix_le {L m N A : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (hX : ∀ i k, |X i k| ≤ (A : ℤ))
    (hY : ∀ k j, |Y k j| ≤ (A : ℤ)) (j : ℕ) (hj : j < 2 * (N * D m)) :
    (State.init (input true L X Y qs) : State 160).data.mem (5 + j) ≤ A := by
  have hj' : j < (matrixInput true X Y).length := by rw [matrixInput_length]; exact hj
  have hbound : ∀ v ∈ matrixInput true X Y, v ≤ A := forall_mem_matrixInput
    (fun i k => Int.toNat_le.mpr ((le_abs_self _).trans (hX i k)))
    (fun k j => Int.toNat_le.mpr ((le_abs_self _).trans (hY k j)))
  change (Data.init (input true L X Y qs) : Data 160).mem _ ≤ A
  rw [show 5 + j = (j + 4) + 1 by omega, Data.init_mem_succ]
  simp only [input, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_append_left hj', List.getElem?_eq_getElem hj',
    Option.getD_some]
  exact hbound _ (List.getElem_mem _)

/-! ### Tensor-level independence of original input words -/

/-- Every original word except the level header is independent of that header. -/
public theorem input_change_level {m N : ℕ} (bits : Bool) (L L' : ℕ)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (a : ℕ) (ha : a ≠ 1) :
    (State.init (input bits L X Y qs) : State 160).data.mem a =
      (State.init (input bits L' X Y qs) : State 160).data.mem a := by
  rcases a with _ | _ | a
  · simp only [State.init, Data.init_mem_zero]
    exact Nat.add_right_cancel
      ((input_length bits L X Y qs).trans (input_length bits L' X Y qs).symm)
  · exact (ha rfl).elim
  · rfl

/-! ### Producer and tile-kernel numerical admission -/

/-- The shared original allocation bound admits every computed tile's actual pointer values.
Query counts retain occurrences; epoch bounds are established by the caller's loop invariant. -/
public theorem kernel_fits {w L m N Q a b q o n E : ℕ}
    (hfit : Fits w (wordBudget L m N Q))
    (ha : a ≤ BandPreparation.memoryEnd L m N) (hb : b ≤ BandPreparation.memoryEnd L m N)
    (hq : q ≤ codeBase L m N Q + Q) (ho : o ≤ outputBase L m N Q) (hn : n ≤ Q)
    (hE : E ≤ epochBound L m N) :
    Fits w (PrunedQuery.kernelBudget L (scratchBase L m N Q) a b q o n E) := by
  apply hfit.of_le
  unfold wordBudget PrunedQuery.kernelBudget PrunedQuery.evaluationBudget
    PrunedQuery.nodeBudget PrunedQuery.addressBound
  omega

/-- All signed and conversion admission follows from the original integer-entry magnitude.
The extra two physical bits are the existing native signed-kernel convention. -/
public theorem magnitude_admissions {w L A : ℕ} (hw : 0 < w)
    (hmag : magnitudeBound L A < 2 ^ (w - 1)) :
    (7 ^ L : ℕ) * (A : ℤ) < (2 : ℤ) ^ (w - 1) ∧
      PrunedQuery.magnitudeBound L (7 ^ L * A) (7 ^ L * A) < 2 ^ (w - 1) ∧
      Fits (w + 2) (2 * A) := by
  have hk : PrunedQuery.magnitudeBound L (7 ^ L * A) (7 ^ L * A) < 2 ^ (w - 1) := by
    unfold magnitudeBound at hmag
    omega
  have hp : 7 ^ L * A < 2 ^ (w - 1) := by
    unfold PrunedQuery.magnitudeBound at hk
    omega
  refine ⟨by exact_mod_cast hp, hk, ?_⟩
  simpa only [entryWord, Bool.false_eq_true, ↓reduceIte, Signed.encode,
    Int.natAbs_natCast, ite_eq_right (show ¬(A : ℤ) < 0 by omega), Nat.add_zero] using
    entryWord_fits hw false (A : ℤ) (by simp) hmag

/-! ### Shared band-catalogue producer execution -/

/-- The actual native producer computes every shared band encoding, once per band.
Its complete outside frame protects the caller's original input and saved routing arrays. -/
public theorem exec_bands {w L m N Q A : ℕ} (hw : 0 < w) (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (x : Data 160) (hp : Parameters L m N Q x)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N)
    (hmat : ∀ side r, r < N → ∀ k, k < D m →
      x.mem (BandPreparation.matrixOffset m N side r k + 4) =
        Signed.encode (BandPreparation.matrixValues X Y side r k))
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N Q)) :
    ∃ y, ExecWithin (w + 2) (BandPreparation.program.rename bank) x y
        (BandPreparation.timeBound L m N) ∧ Parameters L m N Q y ∧
      (∀ β < numBands L m N, ∀ τ,
        y.mem (BandPreparation.catalogueAddress L m N false β (Encoding.leafIndex τ).val) =
          Signed.encode (encodingL (bandArrayL (MaskTable.layout hm) X β) τ)) ∧
      (∀ β < numBands L m N, ∀ τ,
        y.mem (BandPreparation.catalogueAddress L m N true β (Encoding.leafIndex τ).val) =
          Signed.encode (encodingR (bandArrayR (MaskTable.layout hm) Y β) τ)) ∧
      (∀ a, a < BandPreparation.inputEnd m N ∨ BandPreparation.memoryEnd L m N ≤ a →
        y.mem a = x.mem a) := by
  have hbound (side : Bool) (r : ℕ) (hr : r < N) (k : ℕ) (hk : k < D m) :
      |BandPreparation.matrixValues X Y side r k| ≤ (A : ℤ) := by
    cases side <;>
      simp only [BandPreparation.matrixValues, dite_eq_left hr, dite_eq_left hk,
        Bool.false_eq_true, ↓reduceIte]
    · exact hX _ _
    · exact hY _ _
  obtain ⟨y, he, ⟨_, hv, _, _, hf⟩, outside⟩ :=
    ExecWithin.rename_post bank_injective (BandPreparation.exec hw hm (x.comap bank) hL hmemory hN
      (BandPreparation.matrixValues X Y) hmat (A : ℤ) (by positivity) hbound
      (magnitude_admissions hw hmag).1 (producer_fits hfit).1)
  have hframe (i : Fin 160) (hi : 96 ≤ i.val) : y.regs i = x.regs i := by
    apply outside
    intro j hj
    have hv := congrArg (fun r : Fin 160 => r.val) hj
    change j.val = i.val at hv
    omega
  refine ⟨y, he, hp.reframe hframe, ?_, ?_, ?_⟩
  · intro β hβ τ
    simpa only [Data.comap_mem,
      BandPreparation.catalogueValue_left hm X (BandPreparation.matrixValues X Y false)
      (by intro i k; simp [BandPreparation.matrixValues])] using
        hv false β hβ (Encoding.leafIndex τ).val (Encoding.leafIndex τ).isLt
  · intro β hβ τ
    simpa only [Data.comap_mem,
      BandPreparation.catalogueValue_right hm Y (BandPreparation.matrixValues X Y true)
      (by intro k i; simp [BandPreparation.matrixValues])] using
        hv true β hβ (Encoding.leafIndex τ).val (Encoding.leafIndex τ).isLt
  · intro a ha
    exact hf a (by rcases ha with ha | ha <;> omega)

/-! ### Matrix-word adaptation between producer inputs -/

/-- Source and destination blocks in the actual matrix adaptation are disjoint and fit. -/
public theorem matrix_transfer_bounds (L m N Q : ℕ) :
    4 + 2 * (N * D m) ≤ snapshotBase L m N Q + 5 ∧
      snapshotBase L m N Q + 5 + 2 * (N * D m) ≤ memoryEnd L m N Q := by
  have h := transfer_bounds L m N Q
  unfold inputEnd at h
  omega

/-- Every raw entry is converted by an actual charged multiplication, with the complete
outside frame. The numerical bound concerns original source words, not intermediate states. -/
public theorem exec_prepareBits {w L m N Q A : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x) (hfit : Fits w (wordBudget L m N Q))
    (hA : Fits w (2 * A))
    (hentries : ∀ i < 2 * (N * D m), x.mem (snapshotBase L m N Q + 5 + i) ≤ A) :
    ∃ y, ExecWithin w (prepareMatrices true) x y (8 * (2 * (N * D m)) + 4) ∧
      Parameters L m N Q y ∧
      (∀ i < 2 * (N * D m),
        y.mem (4 + i) = 2 * x.mem (snapshotBase L m N Q + 5 + i)) ∧
      (∀ a, a < 4 ∨ 4 + 2 * (N * D m) ≤ a → y.mem a = x.mem a) := by
  let M := 2 * (N * D m)
  let S := snapshotBase L m N Q + 5
  have hb := matrix_transfer_bounds L m N Q
  have hsource : Fits w S := allocated_fits hfit (by dsimp [S]; omega)
  let P (k : ℕ) (z : Data 160) : Prop :=
    (∀ j < k, z.mem (4 + j) = 2 * x.mem (S + j)) ∧
    (∀ a, a < 4 ∨ 4 + k ≤ a → z.mem a = x.mem a)
  dsimp only [S] at hsource
  unfold prepareMatrices
  simp only [↓reduceIte]
  wram_exec * [hsource]
  wram_loop_count P limit M cost 6 [hp.matrixWords]
  · intro k hi v m' hk ⟨hzj, hza⟩
    have hload : m' (S + k) = x.mem (S + k) := hza _ (Or.inr (by dsimp [S, M] at *; omega))
    have hsrc : Fits w (S + k) := allocated_fits hfit (by dsimp [S, M] at *; omega)
    have hdst : Fits w (4 + k) := allocated_fits hfit (by dsimp [S, M] at *; omega)
    have hnext : Fits w (k + 1) := allocated_fits hfit (by dsimp [S, M] at *; omega)
    have hvalue : Fits w (x.mem (S + k) * 2) := hA.of_le (by
      have hv := hentries k hi
      dsimp only [S]
      omega)
    dsimp only [S] at hload
    wram_exec * [bitCopyStep, hp.two, hp.four, hp.one, hk, hload, hsrc, hdst, hnext, hvalue]
    refine ⟨by wram_simp [hk], fun j hj => ?_, fun a ha => ?_⟩
    · by_cases h : j = k
      · subst h
        wram_simp [hload]
        exact Nat.mul_comm _ _
      · wram_simp
        exact hzj j (by omega)
    · have hne : a ≠ 4 + k := by rcases ha with ha | ha <;> omega
      wram_simp [hne]
      exact hza a (by rcases ha with ha | ha <;> omega)
  · rintro v m' - ⟨hyj, hya⟩
    exact ⟨by omega, by regs_frame, hyj, hya⟩

/-- Canonical signed inputs use actual dynamic copying with no conversion arithmetic. -/
public theorem exec_prepareSigned {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x) (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w (prepareMatrices false) x y (7 * (2 * (N * D m)) + 10) ∧
      Parameters L m N Q y ∧
      (∀ i < 2 * (N * D m),
        y.mem (4 + i) = x.mem (snapshotBase L m N Q + 5 + i)) ∧
      (∀ a, a < 4 ∨ 4 + 2 * (N * D m) ≤ a → y.mem a = x.mem a) := by
  have hb := matrix_transfer_bounds L m N Q
  have hs : Fits w (snapshotBase L m N Q + 5) := allocated_fits hfit (by omega)
  have hz : ExecWithin (B := .standard) w (ram[
      Reg.source ← Reg.snapshot + Reg.five;
      Reg.destination ← Reg.four;
      Reg.length ← Reg.matrixWords ]) x
      (((x.set Reg.source (snapshotBase L m N Q + 5)).set Reg.destination 4).set
        Reg.length (2 * (N * D m))) 3 := by
    wram_exec * [hs]
  obtain ⟨y, he, hy, hm, -⟩ :=
    exec_setupCopy x hp hfit hz (by omega) (by omega) (Or.inr (Or.inl (by omega)))
  refine ⟨y, he, hy, fun i hi => ?_, fun a ha => ?_⟩
  · rw [hm]
    exact ArrayCopy.copyPrefix_read hi
  · rw [hm]
    exact ArrayCopy.copyPrefix_outside (by rcases ha with ha | ha <;> omega)

/-! ### Original matrices through the native input adapter -/

/-- Every original matrix entry reaches the producer in its canonical signed convention.
The instruction envelope includes the actual conversion at every raw input entry. -/
public theorem exec_prepareInputMatrices {w L m N A : ℕ} (hw : 0 < w) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 160) (hp : Parameters L m N qs.length x)
    (hsource : ∀ j < 2 * (N * D m), x.mem (snapshotBase L m N qs.length + 5 + j) =
      (State.init (input bits L X Y qs) : State 160).data.mem (5 + j))
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N qs.length)) :
    ∃ y, ExecWithin (w + 2) (prepareMatrices bits) x y (8 * (2 * (N * D m)) + 10) ∧
      Parameters L m N qs.length y ∧
      (∀ side r, r < N → ∀ k, k < D m →
        y.mem (BandPreparation.matrixOffset m N side r k + 4) =
          Signed.encode (BandPreparation.matrixValues X Y side r k)) ∧
      (∀ a, a < 4 ∨ 4 + 2 * (N * D m) ≤ a → y.mem a = x.mem a) := by
  obtain ⟨y, he, yp, hy, hf⟩ :
      ∃ y, ExecWithin (w + 2) (prepareMatrices bits) x y (8 * (2 * (N * D m)) + 10) ∧
        Parameters L m N qs.length y ∧
        (∀ j < 2 * (N * D m), y.mem (4 + j) =
          if bits then 2 * x.mem (snapshotBase L m N qs.length + 5 + j)
            else x.mem (snapshotBase L m N qs.length + 5 + j)) ∧
        (∀ a, a < 4 ∨ 4 + 2 * (N * D m) ≤ a → y.mem a = x.mem a) := by
    cases bits
    · obtain ⟨y, he, yp, hy, hf⟩ := exec_prepareSigned x hp hfit
      exact ⟨y, he.mono (by omega), yp, hy, hf⟩
    · obtain ⟨y, he, yp, hy, hf⟩ := exec_prepareBits x hp hfit
        (magnitude_admissions hw hmag).2.2 (by
          intro j hj
          rw [hsource j hj]
          exact input_raw_matrix_le X Y qs hX hY j hj)
      exact ⟨y, he.mono (by omega), yp, hy, hf⟩
  refine ⟨y, he, yp, ?_, hf⟩
  intro side r hr k hk
  have hindex := BandPreparation.matrixAddress_lt_inverse (L := L) side hr hk
  unfold BandPreparation.matrixAddress BandPreparation.inverseBase
    BandPreparation.inputEnd at hindex
  have hi : BandPreparation.matrixOffset m N side r k < 2 * (N * D m) := by omega
  have hv := input_matrix_word (L := L) bits X Y qs side r k hr hk
  rw [show BandPreparation.matrixOffset m N side r k + 4 =
      4 + BandPreparation.matrixOffset m N side r k by omega, hy _ hi, hsource _ hi,
    show 5 + BandPreparation.matrixOffset m N side r k =
      BandPreparation.matrixOffset m N side r k + 5 by omega, hv]
  exact convert_entryWord bits _ (by
    intro hb
    have hnonneg := hbits hb
    cases side <;>
      simp only [BandPreparation.matrixValues, dite_eq_left hr, dite_eq_left hk,
        Bool.false_eq_true, ↓reduceIte]
    · exact hnonneg.1 _ _
    · exact hnonneg.2 _ _)

/-! ### Preserving the shared band catalogue between tile calls -/

/-- Actual shared arrays, using the original band arrays and authoritative leaf numbering. -/
public structure EncodedBands {L m N : ℕ} (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (μ : ℕ → ℕ) : Prop where
  /-- The left encoding is computed once for each row band. -/
  left : ∀ β < numBands L m N, ∀ τ,
    μ (BandPreparation.catalogueAddress L m N false β (Encoding.leafIndex τ).val) =
      Signed.encode (encodingL (bandArrayL (MaskTable.layout hm) X β) τ)
  /-- The right encoding is computed once for each column band. -/
  right : ∀ β < numBands L m N, ∀ τ,
    μ (BandPreparation.catalogueAddress L m N true β (Encoding.leafIndex τ).val) =
      Signed.encode (encodingR (bandArrayR (MaskTable.layout hm) Y β) τ)

/-- The native tile kernel's low readonly frame preserves all shared encodings. -/
public theorem EncodedBands.reframe {L m N : ℕ} {hm : m ≤ L}
    {X : Matrix (Fin N) (Fin (D m)) ℤ} {Y : Matrix (Fin (D m)) (Fin N) ℤ}
    {μ ν : ℕ → ℕ} (h : EncodedBands hm X Y μ)
    (hf : ∀ a < BandPreparation.memoryEnd L m N, ν a = μ a) : EncodedBands hm X Y ν := by
  have hread (side : Bool) {β : ℕ} (hβ : β < numBands L m N) (τ : Leaf L) :=
    hf (BandPreparation.catalogueAddress L m N side β (Encoding.leafIndex τ).val) <| by
      have hb := BandPreparation.catalogue_block_le side hβ
      dsimp only [BandPreparation.catalogueAddress] at hb ⊢; omega
  exact ⟨fun β hβ τ => (hread false hβ τ).trans (h.left β hβ τ),
    fun β hβ τ => (hread true hβ τ).trans (h.right β hβ τ)⟩

/-- Row band `β`'s left encoding, read from the block pointer a tile loads. -/
public theorem EncodedBands.read_left {L m N β : ℕ} {hm : m ≤ L}
    {X : Matrix (Fin N) (Fin (D m)) ℤ} {Y : Matrix (Fin (D m)) (Fin N) ℤ}
    {μ : ℕ → ℕ} (h : EncodedBands hm X Y μ) (hβ : β < numBands L m N) (τ : Leaf L) :
    μ (BandPreparation.catalogueBase L m N + β * 10 ^ L + (Encoding.leafIndex τ).val) =
      Signed.encode (encodingL (bandArrayL (MaskTable.layout hm) X β) τ) := by
  simpa only [BandPreparation.catalogueAddress, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_add] using h.left β hβ τ

/-- Column band `γ`'s right encoding, read from the block pointer a tile loads. -/
public theorem EncodedBands.read_right {L m N γ : ℕ} {hm : m ≤ L}
    {X : Matrix (Fin N) (Fin (D m)) ℤ} {Y : Matrix (Fin (D m)) (Fin N) ℤ}
    {μ : ℕ → ℕ} (h : EncodedBands hm X Y μ) (hγ : γ < numBands L m N) (τ : Leaf L) :
    μ (BandPreparation.catalogueBase L m N + (numBands L m N + γ) * 10 ^ L +
        (Encoding.leafIndex τ).val) =
      Signed.encode (encodingR (bandArrayR (MaskTable.layout hm) Y γ) τ) := by
  simpa only [BandPreparation.catalogueAddress, ↓reduceIte] using h.right γ hγ τ

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct
