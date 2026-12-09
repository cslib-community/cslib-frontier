/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Memory
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Live Factor-Descriptor Partitioning (`partitionLive`)

Partitions the active array of 4-word factor descriptors into two freshly allocated descriptor
arrays: `bucket` (those whose scope contains `x`) and `rest` (all other live factors).

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.partitionLive`: bucket/rest descriptor splitter.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Arguments `(x, livePtr, liveLen)` for `partitionLive`. -/
structure PartitionArgs where
  /-- Field `x` of `PartitionArgs`. -/
  x : ℕ
  /-- Field `livePtr` of `PartitionArgs`. -/
  livePtr : ℕ
  /-- Field `liveLen` of `PartitionArgs`. -/
  liveLen : ℕ

/-- Faithful three-word encoding of `PartitionArgs`. -/
word_enc_structure encPartitionArgs : PartitionArgs where
  x : wordWords, livePtr : wordWords, liveLen : wordWords

instance : WordEncoding PartitionArgs := ⟨3, encPartitionArgs⟩

/-- Return record holding pointer/length pairs for bucket and rest factors. -/
structure PartitionRes where
  /-- Field `bucketPtr` of `PartitionRes`. -/
  bucketPtr : ℕ
  /-- Field `bucketLen` of `PartitionRes`. -/
  bucketLen : ℕ
  /-- Field `newLiveBuf` of `PartitionRes`. -/
  newLiveBuf : ℕ
  /-- Field `restLen` of `PartitionRes`. -/
  restLen : ℕ

/-- Faithful four-word encoding of `PartitionRes`. -/
word_enc_structure encPartitionRes : PartitionRes where
  bucketPtr : wordWords, bucketLen : wordWords, newLiveBuf : wordWords, restLen : wordWords

instance : WordEncoding PartitionRes := ⟨4, encPartitionRes⟩

private def partitionBody (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((x, livePtr), (bucketPtr, restPtr)) := p.1.1
  let cur := livePtr + 4 * p.1.2
  let scPtr ← Memory.read cur
  let scLen ← Memory.read (cur + 1)
  let enPtr ← Memory.read (cur + 2)
  let enLen ← Memory.read (cur + 3)
  let flag ← memScan ⟨x, scPtr, scLen⟩
  if flag = 1 then
    writeDesc ⟨bucketPtr + 4 * p.2.1, scPtr, scLen, enPtr, enLen⟩
    pure (p.2.1 + 1, p.2.2)
  else
    writeDesc ⟨restPtr + 4 * p.2.2, scPtr, scLen, enPtr, enLen⟩
    pure (p.2.1, p.2.2 + 1)

private abbrev partitionBodySafe (w : ℕ) (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let ((_, livePtr), (bucketPtr, restPtr)) := p.1.1
  let cur := livePtr + 4 * p.1.2
  Fits w 4 ∧ Fits w (cur + 3) ∧ Fits w (s.mem cur + s.mem (cur + 1)) ∧
    Fits w (bucketPtr + 4 * p.2.1 + 3) ∧ Fits w (restPtr + 4 * p.2.2 + 3)

/-- A descriptor list and the bound on its data survive a step that preserves memory below `F`
and the list's descriptor cells. -/
private theorem holdsFactorList_frame {F base : ℕ} {fs : List (FactorTable ℕ ℕ)}
    {s₀ s₁ : Memory.State} (h : HoldsFactorList base fs s₀ ∧ AllDataBelow F base fs s₀)
    (hpres : PreservesBelow F s₀ s₁)
    (hdesc : ∀ a, base ≤ a → a < base + 4 * fs.length → s₁.mem a = s₀.mem a) :
    HoldsFactorList base fs s₁ ∧ AllDataBelow F base fs s₁ :=
  ⟨h.1.frame_outside h.2 hpres hdesc, h.2.frame hdesc⟩

/-- Writing the descriptor of `f` just past a descriptor list extends the list by `f`. -/
private theorem holdsFactorList_snoc {F base : ℕ} {fs : List (FactorTable ℕ ℕ)}
    {f : FactorTable ℕ ℕ} {s₀ s₁ : Memory.State}
    (h : HoldsFactorList base fs s₀ ∧ AllDataBelow F base fs s₀)
    (hpres : PreservesBelow F s₀ s₁)
    (hdesc : ∀ a, a < base + 4 * fs.length → s₁.mem a = s₀.mem a)
    (hf : HoldsFactor (base + 4 * fs.length) f s₁)
    (hsc : s₁.mem (base + 4 * fs.length) + f.scope.length ≤ F)
    (hen : s₁.mem (base + 4 * fs.length + 2) + f.entries.size ≤ F) :
    HoldsFactorList base (fs ++ [f]) s₁ ∧ AllDataBelow F base (fs ++ [f]) s₁ := by
  obtain ⟨hl, hd⟩ := holdsFactorList_frame h hpres fun a _ ha => hdesc a ha
  exact ⟨holdsFactorList_append.mpr ⟨hl, hf, by have := hf.1; dsimp only [HoldsFactorList]; omega⟩,
    allDataBelow_append.mpr ⟨hd, hsc, hen, trivial⟩⟩

/-- Split the live descriptor array into bucket (containing `x`) and rest. -/
def partitionLive (args : PartitionArgs) : Memory.Prog PartitionRes := do
  let bucketPtr ← Memory.allocDirty (4 * args.liveLen)
  let newLiveBuf ← Memory.allocDirty (4 + 4 * args.liveLen)
  let res ← forRangeFoldProg partitionBody
    ((args.x, args.livePtr), (bucketPtr, newLiveBuf + 4)) args.liveLen (0, 0)
  pure ⟨bucketPtr, res.1, newLiveBuf, res.2⟩

/-- The bucket factors (containing `x`) among the first `k` live factors. -/
private abbrev partBucket (x k : ℕ) (live : List (FactorTable ℕ ℕ)) : List (FactorTable ℕ ℕ) :=
  (live.take k).filter fun f => decide (x ∈ f.scope)

/-- The rest factors (not containing `x`) among the first `k` live factors. -/
private abbrev partRest (x k : ℕ) (live : List (FactorTable ℕ ℕ)) : List (FactorTable ℕ ℕ) :=
  (live.take k).filter fun f => decide (x ∉ f.scope)

/-- Invariant of the loop of `partitionLive` after `k` descriptors, for the input state `s`: the
bucket and rest descriptors among the first `k` sit at `s.frontier` and `s.frontier + 4 * L + 4`. -/
private abbrev PartInv (w x L : ℕ) (live : List (FactorTable ℕ ℕ)) (s : Memory.State)
    (k : ℕ) (cnt : ℕ × ℕ) (t : Memory.State) : Prop :=
  Memory.WellFormed w t ∧ t.frontier = s.frontier + 4 + 8 * L ∧
    cnt.1 = (partBucket x k live).length ∧ cnt.2 = (partRest x k live).length ∧
    (HoldsFactorList s.frontier (partBucket x k live) t ∧
      AllDataBelow s.frontier s.frontier (partBucket x k live) t) ∧
    (HoldsFactorList (s.frontier + 4 * L + 4) (partRest x k live) t ∧
      AllDataBelow s.frontier (s.frontier + 4 * L + 4) (partRest x k live) t)

/-- One step of the loop of `partitionLive` copies descriptor `k` to the bucket array if its scope
contains `x`, and to the rest array otherwise. -/
private theorem partitionBody_framed {w x livePtr L maxScope k : ℕ}
    {live : List (FactorTable ℕ ℕ)} {s t : Memory.State} {cnt : ℕ × ℕ}
    (hlive : HoldsFactorList livePtr live s) (hlen : live.length = L) (hk : k < L)
    (hmax : ∀ f ∈ live, f.scope.length ≤ maxScope) (hpres : PreservesBelow s.frontier s t)
    (hinv : PartInv w x L live s k cnt t) :
    partitionBodySafe w ((((x, livePtr), (s.frontier, s.frontier + 4 * L + 4)), k), cnt) t ∧
      Memory.FramedTriple w t
        (partitionBody ((((x, livePtr), (s.frontier, s.frontier + 4 * L + 4)), k), cnt))
        (8 + maxScope) (Set.Ici s.frontier) (PartInv w x L live s (k + 1)) := by
  obtain ⟨bCnt, rCnt⟩ := cnt
  obtain ⟨hwf_t, hfr, hbC, hrC, hb, hr⟩ := hinv
  change bCnt = _ at hbC
  change rCnt = _ at hrC
  subst hbC hrC
  have hlb := hlive.bound
  have hkl : k < live.length := by omega
  obtain ⟨-, hsl, hel, hsc', hent'⟩ := (hlive.getElem hkl).mono_frontier hpres
  obtain ⟨hd, -, -, hsc, hent⟩ := hlive.getElem hkl
  have hm0 : t.mem (livePtr + 4 * k) = s.mem (livePtr + 4 * k) := hpres.2.2 _ (by omega)
  have hm2 : t.mem (livePtr + 4 * k + 2) = s.mem (livePtr + 4 * k + 2) := hpres.2.2 _ (by omega)
  have hscF := hsc.1
  have henF : s.mem (livePtr + 4 * k + 2) + live[k].entries.size ≤ s.frontier := by
    simpa [Array.length_toList] using hent.1
  have hBk : (partBucket x k live).length ≤ k :=
    (List.length_filter_le _ _).trans (List.length_take_le ..)
  have hRk : (partRest x k live).length ≤ k :=
    (List.length_filter_le _ _).trans (List.length_take_le ..)
  have hwd (dst) (h1 : s.frontier ≤ dst) (h2 : dst + 4 ≤ t.frontier) :=
    writeDesc_spec (w := w) (F := s.frontier) ⟨dst, t.mem (livePtr + 4 * k),
      t.mem (livePtr + 4 * k + 1), t.mem (livePtr + 4 * k + 2),
      t.mem (livePtr + 4 * k + 3)⟩ hwf_t h1 h2
      (Or.inl (show t.mem (livePtr + 4 * k) + live[k].scope.length ≤ dst by omega))
      (Or.inl (show t.mem (livePtr + 4 * k + 2) + live[k].entries.size ≤ dst by omega))
      hsl hel hsc' hent'
  have hwt (dst) (h1 : s.frontier ≤ dst) (h2 : dst + 4 ≤ t.frontier) :=
    writeDesc_framed (w := w) _ (hwd dst h1 h2).1 h1
  have hwB := hwt (s.frontier + 4 * (partBucket x k live).length) (by omega) (by omega)
  have hwR := hwt (s.frontier + 4 * L + 4 + 4 * (partRest x k live).length) (by omega) (by omega)
  have hms := memScan_framed (w := w) ⟨x, t.mem (livePtr + 4 * k),
    t.mem (livePtr + 4 * k + 1)⟩ hsc'.2 hsl.symm
    (show t.mem (livePtr + 4 * k) + t.mem (livePtr + 4 * k + 1) ≤ t.frontier from hsl ▸ hsc'.1)
  have hB : partBucket x (k + 1) live =
      if x ∈ live[k].scope then partBucket x k live ++ [live[k]] else partBucket x k live := by
    simp only [partBucket, List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some,
      List.filter_append, List.filter_singleton, Bool.cond_decide]
    split_ifs <;> simp only [List.append_nil]
  have hR : partRest x (k + 1) live =
      if x ∈ live[k].scope then partRest x k live else partRest x k live ++ [live[k]] := by
    simp only [partRest, List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some,
      List.filter_append, List.filter_singleton, Bool.cond_decide]
    split_ifs <;> simp only [List.append_nil]
  have hmx := hmax _ (List.getElem_mem hkl)
  dsimp only [partitionBodySafe]
  refine ⟨⟨by fits [hwf_t.frontier_fits], by fits [hwf_t.frontier_fits],
    hm0.symm ▸ hsl.symm ▸ by fits [hwf_t.frontier_fits, hscF],
    by fits [hwf_t.frontier_fits], by fits [hwf_t.frontier_fits]⟩, ?_⟩
  unfold partitionBody
  framed_triple
  · rename_i hc
    have hx : x ∈ live[k].scope := by simpa using hc
    obtain ⟨-, hfrB, hwfB, hpB, houtB, hfB, hm0B, hm2B⟩ :=
      hwd (s.frontier + 4 * (partBucket x k live).length) (by omega) (by omega)
    dsimp only [PartInv] at hm0B hm2B hfB houtB ⊢
    rw [hB, hR, ite_eq_left hx, ite_eq_left hx, List.length_append, List.length_singleton]
    exact ⟨hwfB, hfrB.trans hfr, rfl, rfl,
      holdsFactorList_snoc hb hpB (fun a ha => houtB a (Or.inl (by omega))) hfB
        ((hm0B.trans hm0).symm ▸ hscF) ((hm2B.trans hm2).symm ▸ henF),
      holdsFactorList_frame hr hpB fun a ha _ => houtB a (Or.inr (by omega))⟩
  · rename_i hc
    have hx : x ∉ live[k].scope := by simpa using hc
    obtain ⟨-, hfrR, hwfR, hpR, houtR, hfR, hm0R, hm2R⟩ :=
      hwd (s.frontier + 4 * L + 4 + 4 * (partRest x k live).length) (by omega) (by omega)
    dsimp only [PartInv] at hm0R hm2R hfR houtR ⊢
    rw [hB, hR, ite_eq_right hx, ite_eq_right hx, List.length_append, List.length_singleton]
    exact ⟨hwfR, hfrR.trans hfr, rfl, rfl,
      holdsFactorList_frame hb hpR (fun a _ ha => houtR a (Or.inl (by omega))),
      holdsFactorList_snoc hr hpR (fun a ha => houtR a (Or.inl (by omega))) hfR
        ((hm0R.trans hm0).symm ▸ hscF) ((hm2R.trans hm2).symm ▸ henF)⟩

private theorem partitionLive_core {w : ℕ} {args : PartitionArgs}
    {live : List (FactorTable ℕ ℕ)} {maxScope : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hlive : HoldsFactorList args.livePtr live s) (hlen : live.length = args.liveLen)
    (hmax : ∀ f ∈ live, f.scope.length ≤ maxScope)
    (hfit : Fits w (s.frontier + 4 + 8 * args.liveLen)) :
    forRangeFoldSafe partitionBody partitionBodySafe w
      ((args.x, args.livePtr), (s.frontier, s.frontier + 4 * args.liveLen + 4)) args.liveLen
      (0, 0) ⟨s.mem, s.frontier + 4 * args.liveLen + (4 + 4 * args.liveLen)⟩ ∧
      Memory.FramedTriple w s (partitionLive args) (2 + args.liveLen * (8 + maxScope))
        (Set.Ici s.frontier) fun r t => r.bucketPtr = s.frontier ∧
          r.newLiveBuf = s.frontier + 4 * args.liveLen ∧
          PartInv w args.x args.liveLen live s args.liveLen (r.bucketLen, r.restLen) t := by
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (w := w) (body := partitionBody)
    (bodySafe := partitionBodySafe)
    (env := ((args.x, args.livePtr), (s.frontier, s.frontier + 4 * args.liveLen + 4)))
    (n := args.liveLen) (c := 8 + maxScope)
    (s := ⟨s.mem, s.frontier + 4 * args.liveLen + (4 + 4 * args.liveLen)⟩) (init := (0, 0))
    (S := Set.Ici s.frontier) (PartInv w args.x args.liveLen live s)
    ⟨(hwf.step (o := .allocDirty _) (show Fits w _ by fits)).step (o := .allocDirty _)
        (show Fits w _ by dsimp only [Memory.step]; fits),
      by dsimp only; omega, rfl, rfl,
      ⟨show s.frontier ≤ s.frontier + _ + _ by omega, trivial⟩,
      ⟨show s.frontier + 4 * args.liveLen + 4 ≤ s.frontier + _ + _ by omega, trivial⟩⟩
    (fun k hk _ t hinv hmod => partitionBody_framed hlive hlen hk hmax
      (preservesBelow_of_modifies hmod ⟨le_rfl, by dsimp only; omega, fun _ _ => rfl⟩) hinv)
    fun _ _ h _ => h
  refine ⟨hsafe, ?_⟩
  unfold partitionLive
  framed_triple
  · exact ⟨rfl, rfl, clientResult_width _ _ _ ▸ clientState_width _ _ _ ▸ hloop.post⟩
  · rw [Nat.mul_comm]
    omega

theorem partitionLive_spec {w : ℕ} {args : PartitionArgs}
    {live : List (FactorTable ℕ ℕ)} {maxScope : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hlive : HoldsFactorList args.livePtr live s) (hlen : live.length = args.liveLen)
    (hmax : ∀ f ∈ live, f.scope.length ≤ maxScope)
    (hfit : Fits w (s.frontier + 4 + 8 * args.liveLen)) :
    let res := (Memory.spec 0).clientResult s (partitionLive args)
    let s' := (Memory.spec 0).clientState s (partitionLive args)
    let bucket := live.filter fun f => decide (args.x ∈ f.scope)
    let rest := live.filter fun f => decide (args.x ∉ f.scope)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (partitionLive args)) ∧
      s'.frontier = s.frontier + 4 + 8 * args.liveLen ∧
      PreservesBelow s.frontier s s' ∧
      res.bucketPtr = s.frontier ∧
      res.newLiveBuf = s.frontier + 4 * args.liveLen ∧
      res.bucketLen = bucket.length ∧
      res.restLen = rest.length ∧
      HoldsFactorList res.bucketPtr bucket s' ∧
      AllDataBelow s.frontier res.bucketPtr bucket s' ∧
      HoldsFactorList (res.newLiveBuf + 4) rest s' ∧
      AllDataBelow s.frontier (res.newLiveBuf + 4) rest s' ∧
      memoryCost (partitionLive args) s ≤ 2 + args.liveLen * (8 + maxScope) := by
  obtain ⟨hv, hc, hm, h1, h2, -, hfr, h3, h4, ⟨h5, h6⟩, h7, h8⟩ :=
    framedTriple_iff_realization.mp (partitionLive_core hwf hlive hlen hmax hfit).2
  have htake : live.take args.liveLen = live := hlen ▸ List.take_length
  simp only [partBucket, partRest, htake] at h3 h4 h5 h6 h7 h8
  exact ⟨hv, hfr, preservesBelow_of_modifies hm (.refl le_rfl), h1, h2, h3, h4, h1.symm ▸ h5,
    h1.symm ▸ h6, h2.symm ▸ h7, h2.symm ▸ h8, hc⟩

theorem partitionLive_realizes :
    Realizes .exact partitionLive WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 1 ∧ Fits w (s.frontier + 4 + 8 * args.liveLen) ∧
        ∃ live, live.length = args.liveLen ∧ HoldsFactorList args.livePtr live s)
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg (Env := (ℕ × ℕ) × (ℕ × ℕ)) (Acc := ℕ × ℕ)
    (body := partitionBody) (bodySafe := partitionBodySafe)
    (by
      unfold partitionBody
      realize [memScan_realizes, writeDesc_realizes]
      all_goals
        rcases d with ⟨⟨⟨⟨x, livePtr⟩, ⟨bucketPtr, restPtr⟩⟩, k⟩, ⟨bCnt, rCnt⟩⟩
        obtain ⟨h4, hcur, hsc, hb, hr⟩ := h
        dsimp only at *
        fits)
    fun _ _ => (memoryCost_bind' ..).symm ▸ Nat.le_add_right 1 _
  unfold partitionLive
  realize [hloop]
  iterate 3 · fits [h.2.1]
  · obtain ⟨_, hfit, live, hlen, hlive⟩ := h
    have hscK (f) (hf : f ∈ live) : f.scope.length ≤ (live.flatMap FactorTable.scope).length := by
      rw [List.length_flatMap]; exact List.le_sum_of_mem (List.mem_map_of_mem hf)
    exact (partitionLive_core hmem hlive hlen hscK hfit).1

end Cslib.Algorithms.WordRAM.VariableElimination
