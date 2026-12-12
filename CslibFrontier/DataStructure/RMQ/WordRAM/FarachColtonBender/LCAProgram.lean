/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.EulerTourCode
public import CslibFrontier.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1Query

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# `O(1)` Word-RAM LCA Query and `O(n + q)` Batch Rooted-Tree LCA Program

This module implements the loop-free `O(1)` worst-case Word-RAM LCA query routine
(`lcaQueryCode`, at most 76 instructions), the shared index-and-batch-query tail
(`lcaIndexAndQueryCode`) reused by general array RMQ, and the canonical end-to-end batch
rooted-tree LCA program (`lcaCode` / `lcaProgram`) running from `State.init` in
`558 * n + 87 * q + 111` instructions over `Cslib.WordRAM.Basis.standard`.

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.LCAInput`, `encodeLCAInput`,
  `lcaBatchAnswers`: canonical CSR rooted-tree batch LCA input/output specification.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.lcaQueryCode`: `O(1)` worst-case
  Word-RAM LCA query routine via `firstOcc` + `pm1QueryCode` + `eulerTour`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.lcaIndexAndQueryCode`: shared
  `±1` RMQ preprocessing plus batch LCA query loop reused by `lcaCode` and `rmqCode`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.lcaCode`, `lcaProgram`: canonical
  `O(n + q)` batch LCA Word-RAM program.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.lcaQueryCode_spec`: `O(1)` worst-case
  (`≤ 76` instructions) read-only LCA query certificate.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.lcaCode_exec`,
  `lcaProgram_computesListInTime`: end-to-end `O(n + q)` batch LCA certificates from
  `State.init`, with `¬ReadsWidth` and `IsRandFree`.

## Implementation notes

* `lcaIndexAndQueryCode` and `lcaIndexAndQueryCode_spec` are exported because the general
  array RMQ program (`rmqCode`) composes its Cartesian-tree Euler tour directly with this
  exact same index-and-query tail.
* Tape readback in `init_lca_mem` uses `init_mem_of_pos` and a 3-header `List.getD` lemma
  to avoid ad-hoc inline arithmetic rewrites.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Reg

/-! ### Batch LCA Input and Encoding -/

/-- Batch LCA input instance: a rooted tree `T : RootedTree n` (`n ≥ 1`) and a list of vertex-pair
queries `(u, v) : Fin n × Fin n`. -/
structure LCAInput where
  /-- Number of vertices (`n ≥ 1`). -/
  n : ℕ
  /-- Rooted ordered tree on `Fin n`. -/
  tree : RootedTree n
  /-- Batch of LCA queries `(u, v)`. -/
  queries : List (Fin n × Fin n)

/-- Canonical CSR + query word-list encoding of an `LCAInput`:
`[n, root, q, offset[0..n], flatChildren[0..n-2], queries...]`. -/
@[expose] def encodeLCAInput (inp : LCAInput) : List ℕ :=
  inp.n :: inp.tree.root.val :: inp.queries.length ::
    ((List.range (inp.n + 1)).map inp.tree.childOffset ++
      inp.tree.flatChildren.map Fin.val ++
      inp.queries.flatMap fun p => [p.1.val, p.2.val])

/-- Ground-truth batch LCA answers for `inp`. -/
@[expose] def lcaBatchAnswers (inp : LCAInput) : List ℕ :=
  inp.queries.map fun p => (inp.tree.lca p.1 p.2).val

/-- Length of `encodeLCAInput inp` equals `3 + 2 * inp.n + 2 * inp.queries.length`. -/
theorem length_encodeLCAInput (inp : LCAInput) :
    (encodeLCAInput inp).length = 3 + 2 * inp.n + 2 * inp.queries.length := by
  have hn : 1 ≤ inp.n := Nat.lt_of_le_of_lt (Nat.zero_le _) inp.tree.root.isLt
  have hflat : (inp.queries.flatMap fun p : Fin inp.n × Fin inp.n => [p.1.val, p.2.val]).length =
      2 * inp.queries.length := by
    induction inp.queries with
    | nil => simp
    | cons _ qs ih =>
      simp [ih]
      omega
  rw [encodeLCAInput]
  simp only [List.length_cons, List.length_append, List.length_map, List.length_range,
    inp.tree.length_flatChildren, hflat]
  omega

/-- Length of `lcaBatchAnswers inp` equals `inp.queries.length`. -/
theorem length_lcaBatchAnswers (inp : LCAInput) :
    (lcaBatchAnswers inp).length = inp.queries.length := by
  simp [lcaBatchAnswers]

/-- Every decoded answer in `lcaBatchAnswers inp` equals `(inp.tree.lca u v).val`. -/
theorem decodeAnswer_lcaBatch (inp : LCAInput) {j : ℕ} (hj : j < inp.queries.length) :
    decodeAnswer (lcaBatchAnswers inp) j =
      some (inp.tree.lca inp.queries[j].1 inp.queries[j].2).val := by
  simp [decodeAnswer, lcaBatchAnswers, hj]

/-! ### `O(1)` Word-RAM LCA Query Routine -/

/-- Loop-free `O(1)` worst-case Word-RAM LCA query routine: given vertices `(u, v)` in `(w0, w1)`,
looks up `firstOcc[u]` and `firstOcc[v]`, orders them into `[l, r]`, calls `pm1QueryCode`, and
reads `tour[k]` into `w2`. Memory and registers `0..17` are completely untouched. -/
def lcaQueryCode : Code .standard 28 := ram[
  w3 ← firstBase + w0;
  w0 ← *w3;
  w3 ← firstBase + w1;
  w1 ← *w3;
  if w1 < w0 then [
    w3 ← w0;
    w0 ← w1;
    w1 ← w3
  ] else [
    w3 ← w0
  ];
  ⟪pm1QueryCode⟫;
  w3 ← tourBase + w2;
  w2 ← *w3 ]

/-- `lcaQueryCode` never reads physical word width. -/
theorem lcaQueryCode_not_readsWidth : ¬lcaQueryCode.ReadsWidth := by
  simp only [lcaQueryCode, Code.ReadsWidth, pm1QueryCode_not_readsWidth]
  decide

/-- `lcaQueryCode` is deterministic (`rand`-free). -/
theorem lcaQueryCode_isRandFree : lcaQueryCode.IsRandFree := by
  simp only [lcaQueryCode, Code.IsRandFree, pm1QueryCode_isRandFree]
  decide

/-- **`O(1)` worst-case Word-RAM LCA query theorem:** given a preprocessed Euler tour and `±1` RMQ
index for `T : RootedTree n`, `lcaQueryCode` answers any query `(u, v)` in at most **76
instructions** (independent of `n`!), leaving `(T.lca u v).val` in `w2`, memory untouched, and
registers `0..17` untouched. -/
theorem lcaQueryCode_spec {w n etBase pm1Base : ℕ} (T : RootedTree n) (u v : Fin n)
    (hfit_et : Fits w (etBase + 7 * n))
    (hfit_pm1 : Fits w (pm1Base + 10 * (2 * n - 1) + 2))
    {x : Data 28}
    (hpm1_mem : PM1IndexMem T.eulerDepth (2 * n - 1) pm1Base x.mem)
    (hpm1_reg : PM1Regs (2 * n - 1) pm1Base x.regs)
    (htb : x.regs tourBase = etBase + 2 * n)
    (hfb : x.regs firstBase = etBase + 6 * n - 2)
    (htour : ∀ i (hi : i < 2 * n - 1),
      x.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val)
    (hfirst : ∀ z : Fin n, x.mem (etBase + 6 * n - 2 + z.val) = T.firstOcc z)
    (hw0 : x.regs w0 = u.val) (hw1 : x.regs w1 = v.val) :
    ∃ y, ExecWithin w lcaQueryCode x y 76 ∧
      y.mem = x.mem ∧
      y.regs w2 = (T.lca u v).val ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hm : 1 ≤ 2 * n - 1 := by omega
  have hfu_lt : T.firstOcc u < 2 * n - 1 := by
    rw [← T.length_eulerTour]
    exact List.idxOf_lt_length_of_mem (T.mem_eulerTour u)
  have hfv_lt : T.firstOcc v < 2 * n - 1 := by
    rw [← T.length_eulerTour]
    exact List.idxOf_lt_length_of_mem (T.mem_eulerTour v)
  have hmem_fu : x.mem (etBase + 6 * n - 2 + u.val) = T.firstOcc u := hfirst u
  have hmem_fv : x.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v := hfirst v
  have hf_fu : Fits w (etBase + 6 * n - 2 + u.val) := hfit_et.of_le (by omega)
  have hf_fv : Fits w (etBase + 6 * n - 2 + v.val) := hfit_et.of_le (by omega)
  wram_exec [lcaQueryCode, htb, hfb, hw0, hw1, hmem_fu, hmem_fv, hf_fu, hf_fv]
  · -- Branch 1: `firstOcc v < firstOcc u`, swap into `[firstOcc v, firstOcc u]`.
    have hmin_eq : min (T.firstOcc u) (T.firstOcc v) = T.firstOcc v := min_eq_right (le_of_lt hc)
    have hmax_eq : max (T.firstOcc u) (T.firstOcc v) = T.firstOcc u := max_eq_left (le_of_lt hc)
    have hreg' : PM1Regs (2 * n - 1) pm1Base
        ((((((((x.set w3 (etBase + 6 * n - 2 + u.val)).set w0 (T.firstOcc u)).set
          w3 (etBase + 6 * n - 2 + v.val)).set w1 (T.firstOcc v)).set w3 (T.firstOcc u)).set
          w0 (T.firstOcc v)).set w1 (T.firstOcc u))).regs :=
      ⟨by wram_simp [hpm1_reg.h0], by wram_simp [hpm1_reg.h1], by wram_simp [hpm1_reg.h2],
       by wram_simp [hpm1_reg.hm], by wram_simp [hpm1_reg.hb], by wram_simp [hpm1_reg.hbSq],
       by wram_simp [hpm1_reg.hnb], by wram_simp [hpm1_reg.hpad], by wram_simp [hpm1_reg.hlog],
       by wram_simp [hpm1_reg.hmicro], by wram_simp [hpm1_reg.htype], by wram_simp [hpm1_reg.hst]⟩
    refine WP.of_spec (pm1QueryCode_spec hm T.eulerDepth_pm1 (le_of_lt hc) hfu_lt hfit_pm1
      hpm1_mem hreg' (by wram_simp) (by wram_simp)) ?_
    rintro z ⟨hzm, hzw2, hzf⟩
    set k := pm1Query T.eulerDepth (2 * n - 1) (T.firstOcc v) (T.firstOcc u)
    have hrmq : IsRMQ T.eulerDepth (min (T.firstOcc u) (T.firstOcc v))
        (max (T.firstOcc u) (T.firstOcc v)) k := by
      rw [hmin_eq, hmax_eq]
      exact isRMQ_pm1Query hm T.eulerDepth_pm1 (le_of_lt hc) hfu_lt
    obtain ⟨hkl, hlca_eq⟩ := T.eulerTour_eq_lca_of_isRMQ u v hrmq
    have hk_lt : k < 2 * n - 1 := by
      rw [← T.length_eulerTour]
      exact hkl
    have hztb : z.regs tourBase = etBase + 2 * n :=
      (hzf tourBase (by decide)).trans (by wram_simp [htb])
    have hmem_k : z.mem (etBase + 2 * n + k) = (T.lca u v).val := by
      rw [hzm]
      change x.mem (etBase + 2 * n + k) = _
      rw [htour k hk_lt, hlca_eq]
    have hf_tk : Fits w (etBase + 2 * n + k) := hfit_et.of_le (by omega)
    wram_exec [hztb, hzw2, hmem_k, hf_tk]
    refine ⟨hzm, by wram_simp, fun reg hr18 => by
      rw [regs_set_of_lt18 hr18 (by decide), regs_set_of_lt18 hr18 (by decide), hzf reg hr18]
      simp (discharger := decide) only [regs_set_of_lt18 hr18]⟩
  · -- Branch 2: `firstOcc u ≤ firstOcc v`, query `[firstOcc u, firstOcc v]` directly.
    have hle_uv : T.firstOcc u ≤ T.firstOcc v := Nat.le_of_not_lt hc
    have hmin_eq : min (T.firstOcc u) (T.firstOcc v) = T.firstOcc u := min_eq_left hle_uv
    have hmax_eq : max (T.firstOcc u) (T.firstOcc v) = T.firstOcc v := max_eq_right hle_uv
    have hreg' : PM1Regs (2 * n - 1) pm1Base
        ((((((x.set w3 (etBase + 6 * n - 2 + u.val)).set w0 (T.firstOcc u)).set
          w3 (etBase + 6 * n - 2 + v.val)).set w1 (T.firstOcc v)).set w3 (T.firstOcc u))).regs :=
      ⟨by wram_simp [hpm1_reg.h0], by wram_simp [hpm1_reg.h1], by wram_simp [hpm1_reg.h2],
       by wram_simp [hpm1_reg.hm], by wram_simp [hpm1_reg.hb], by wram_simp [hpm1_reg.hbSq],
       by wram_simp [hpm1_reg.hnb], by wram_simp [hpm1_reg.hpad], by wram_simp [hpm1_reg.hlog],
       by wram_simp [hpm1_reg.hmicro], by wram_simp [hpm1_reg.htype], by wram_simp [hpm1_reg.hst]⟩
    refine WP.of_spec (pm1QueryCode_spec hm T.eulerDepth_pm1 hle_uv hfv_lt hfit_pm1
      hpm1_mem hreg' (by wram_simp) (by wram_simp)) ?_
    rintro z ⟨hzm, hzw2, hzf⟩
    set k := pm1Query T.eulerDepth (2 * n - 1) (T.firstOcc u) (T.firstOcc v)
    have hrmq : IsRMQ T.eulerDepth (min (T.firstOcc u) (T.firstOcc v))
        (max (T.firstOcc u) (T.firstOcc v)) k := by
      rw [hmin_eq, hmax_eq]
      exact isRMQ_pm1Query hm T.eulerDepth_pm1 hle_uv hfv_lt
    obtain ⟨hkl, hlca_eq⟩ := T.eulerTour_eq_lca_of_isRMQ u v hrmq
    have hk_lt : k < 2 * n - 1 := by
      rw [← T.length_eulerTour]
      exact hkl
    have hztb : z.regs tourBase = etBase + 2 * n :=
      (hzf tourBase (by decide)).trans (by wram_simp [htb])
    have hmem_k : z.mem (etBase + 2 * n + k) = (T.lca u v).val := by
      rw [hzm]
      change x.mem (etBase + 2 * n + k) = _
      rw [htour k hk_lt, hlca_eq]
    have hf_tk : Fits w (etBase + 2 * n + k) := hfit_et.of_le (by omega)
    wram_exec [hztb, hzw2, hmem_k, hf_tk]
    refine ⟨hzm, by wram_simp, fun reg hr18 => by
      rw [regs_set_of_lt18 hr18 (by decide), regs_set_of_lt18 hr18 (by decide), hzf reg hr18]
      simp (discharger := decide) only [regs_set_of_lt18 hr18]⟩

/-! ### Shared Batch LCA Query Tail and Canonical Batch LCA Program -/

/-- Shared query loop for both `lcaCode` and `rmqCode`: executes `qCount` queries stored as pairs
at `qBase` via `O(1)` `lcaQueryCode`, writing answers to `[out + 1, out + qCount]`. -/
private def lcaBatchQueryLoop : Code .standard 28 := ram[
  *out ← qCount;
  nVerts ← zero;
  while nVerts < qCount do [
    w3 ← two * nVerts;
    w3 ← qBase + w3;
    w0 ← *w3;
    w3 ← w3 + one;
    w1 ← *w3;
    ⟪lcaQueryCode⟫;
    w3 ← out + one;
    w3 ← w3 + nVerts;
    *w3 ← w2;
    nVerts ← nVerts + one
  ] ]

/-- Shared execution certificate for `lcaBatchQueryLoop`: answers all `q` queries on a tree `T`
in `87 * q + 4` instructions (`O(q)` total, `O(1)` worst-case per query!). -/
private theorem lcaBatchQueryLoop_spec {w n etBase pm1Base qBaseVal outBase : ℕ}
    (T : RootedTree n) (qs : List (Fin n × Fin n))
    (het_le_pm1 : etBase + 7 * n - 2 ≤ pm1Base)
    (hq_disj : qBaseVal + 2 * qs.length ≤ outBase)
    (hout_eq : outBase = pm1Base + pm1IndexSpace (2 * n - 1))
    (hfit_out : Fits w (outBase + 1 + qs.length))
    (hfit_pm1 : Fits w (pm1Base + 10 * (2 * n - 1) + 2))
    {x : Data 28}
    (hpm1_mem : PM1IndexMem T.eulerDepth (2 * n - 1) pm1Base x.mem)
    (hpm1_reg : PM1Regs (2 * n - 1) pm1Base x.regs)
    (htb : x.regs tourBase = etBase + 2 * n)
    (hfb : x.regs firstBase = etBase + 6 * n - 2)
    (hqb : x.regs qBase = qBaseVal)
    (hqc : x.regs qCount = qs.length)
    (hout : x.regs out = outBase)
    (htour : ∀ i (hi : i < 2 * n - 1),
      x.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val)
    (hfirst : ∀ z : Fin n, x.mem (etBase + 6 * n - 2 + z.val) = T.firstOcc z)
    (hqs : ∀ j (hj : j < qs.length),
      x.mem (qBaseVal + 2 * j) = qs[j].1.val ∧ x.mem (qBaseVal + 2 * j + 1) = qs[j].2.val) :
    ∃ y, ExecWithin w lcaBatchQueryLoop x y (87 * qs.length + 4) ∧
      y.regs out = outBase ∧
      outputList y.mem outBase = qs.map (fun p => (T.lca p.1 p.2).val) := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) T.root.isLt
  have hfit_et : Fits w (etBase + 7 * n) := by fits
  wram_exec * [lcaBatchQueryLoop, hpm1_reg.h0, hqc, hout]
  let P (j : ℕ) (z : Data 28) : Prop :=
    (∀ r : Fin 28, r ≠ nVerts → r.val < 18 → z.regs r = x.regs r) ∧
    z.mem outBase = qs.length ∧
    (∀ i (hi : i < qs.length), i < j → z.mem (outBase + 1 + i) = (T.lca qs[i].1 qs[i].2).val) ∧
    (∀ a, a < outBase → z.mem a = x.mem a)
  refine WP.of_spec (ExecWithin.loop_count (N := qs.length) (T := 85) P
    (fun y ⟨hry, _, _, _⟩ => (hry qCount (by decide) (by decide)).trans hqc) ?_
    (by
      wram_simp
      exact Nat.zero_le _) ?_) ?_
  · intro y ⟨hry, hylen, hyans, hylow⟩ hj_lt
    set j := y.regs nVerts
    have hj : y.regs nVerts = j := rfl
    have hr1 : y.regs one = 1 := (hry one (by decide) (by decide)).trans hpm1_reg.h1
    have hr2 : y.regs two = 2 := (hry two (by decide) (by decide)).trans hpm1_reg.h2
    have hrqb : y.regs qBase = qBaseVal := (hry qBase (by decide) (by decide)).trans hqb
    have hrout : y.regs out = outBase := (hry out (by decide) (by decide)).trans hout
    have hqu : y.mem (qBaseVal + 2 * j) = qs[j].1.val := by
      rw [hylow _ (by omega)]
      exact (hqs _ hj_lt).1
    have hqv : y.mem (qBaseVal + 2 * j + 1) = qs[j].2.val := by
      rw [hylow _ (by omega)]
      exact (hqs _ hj_lt).2
    have hytour : ∀ i (hi : i < 2 * n - 1),
        y.mem (etBase + 2 * n + i) =
          (T.eulerTour[i]'(T.length_eulerTour.symm ▸ hi)).val := fun i hi => by
      rw [hylow _ (by omega)]
      exact htour i hi
    have hyfirst : ∀ v : Fin n, y.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v := fun v => by
      rw [hylow _ (by omega)]
      exact hfirst v
    wram_exec * [hr1, hr2, hrqb, hj, hqu, hqv]
    refine WP.of_spec (lcaQueryCode_spec T qs[j].1 qs[j].2 hfit_et hfit_pm1
      (by simpa only [Data.set_mem] using hpm1_mem.of_eq_lt (hout_eq ▸ hylow))
      ⟨by wram_simp [hry zero (by decide) (by decide), hpm1_reg.h0],
       by wram_simp [hr1],
       by wram_simp [hr2],
       by wram_simp [hry mLen (by decide) (by decide), hpm1_reg.hm],
       by wram_simp [hry blkSize (by decide) (by decide), hpm1_reg.hb],
       by wram_simp [hry blkSq (by decide) (by decide), hpm1_reg.hbSq],
       by wram_simp [hry numBlk (by decide) (by decide), hpm1_reg.hnb],
       by wram_simp [hry padBase (by decide) (by decide), hpm1_reg.hpad],
       by wram_simp [hry logBase (by decide) (by decide), hpm1_reg.hlog],
       by wram_simp [hry microBase (by decide) (by decide), hpm1_reg.hmicro],
       by wram_simp [hry typeBase (by decide) (by decide), hpm1_reg.htype],
       by wram_simp [hry stBase (by decide) (by decide), hpm1_reg.hst]⟩
      (by wram_simp [hry tourBase (by decide) (by decide), htb])
      (by wram_simp [hry firstBase (by decide) (by decide), hfb])
      (by simpa only [Data.set_mem] using hytour)
      (by simpa only [Data.set_mem] using hyfirst)
      (by wram_simp) (by wram_simp)) ?_
    rintro z' ⟨hz'm, hz'w2, hz'f⟩
    have hz'1 : z'.regs one = 1 := (hz'f one (by decide)).trans (by wram_simp [hr1])
    have hz'out : z'.regs out = outBase := (hz'f out (by decide)).trans (by wram_simp [hrout])
    have hz'nv : z'.regs nVerts = j := (hz'f nVerts (by decide)).trans (by wram_simp [hj])
    wram_exec * [hz'1, hz'out, hz'nv, hz'w2]
    refine ⟨⟨fun r hrn hr18 => ?_,
      by
        update_simp [hz'm]
        exact hylen,
      fun i hi hi' => ?_,
      fun a ha => by
        update_simp [hz'm]
        exact hylow a ha⟩, by wram_simp⟩
    · rw [Data.set_regs_of_ne hrn _, Data.write_regs, regs_set_of_lt18 hr18 (by decide),
        regs_set_of_lt18 hr18 (by decide), hz'f r hr18]
      simp (discharger := decide) only [regs_set_of_lt18 hr18]
      exact hry r hrn hr18
    · by_cases hie : i = j
      · subst hie
        update_simp
      · update_simp [hz'm]
        exact hyans i hi (by omega)
  · refine ⟨fun r hrn _ => by rw [Data.set_regs_of_ne hrn _, Data.write_regs],
      by update_simp, fun _ _ hi => by wram_simp at hi, fun a ha => by update_simp⟩
  · rintro y ⟨⟨hry, hylen, hyans, _⟩, _⟩
    refine ⟨by wram_simp; omega, (hry out (by decide) (by decide)).trans hout, ?_⟩
    rw [outputList_eq_iff]
    refine ⟨by rw [hylen, List.length_map], fun i => ?_⟩
    have hi : i.val < qs.length := by simpa using i.isLt
    change y.mem (outBase + 1 + i.val) = (qs.map fun p => (T.lca p.1 p.2).val)[i.val]
    rw [hyans i.val hi hi]
    simp

/-- Shared tail of `lcaCode` and `rmqCode`: builds the Four-Russians `±1` RMQ index on
`T.eulerDepth` (`pm1PreprocCode`) and answers all `q` queries (`lcaBatchQueryLoop`). -/
def lcaIndexAndQueryCode : Code .standard 28 := ram[
  w0 ← tourBase + mLen;
  w1 ← firstBase + nVerts;
  ⟪pm1PreprocCode⟫;
  out ← w2;
  ⟪lcaBatchQueryLoop⟫ ]

/-- `lcaIndexAndQueryCode` never reads physical word width. -/
theorem lcaIndexAndQueryCode_not_readsWidth : ¬lcaIndexAndQueryCode.ReadsWidth := by
  simp only [lcaIndexAndQueryCode, lcaBatchQueryLoop, Code.ReadsWidth,
    pm1PreprocCode_not_readsWidth, lcaQueryCode_not_readsWidth]
  decide

/-- `lcaIndexAndQueryCode` is deterministic (`rand`-free). -/
theorem lcaIndexAndQueryCode_isRandFree : lcaIndexAndQueryCode.IsRandFree := by
  simp only [lcaIndexAndQueryCode, lcaBatchQueryLoop, Code.IsRandFree,
    pm1PreprocCode_isRandFree, lcaQueryCode_isRandFree]
  decide

/-- Shared execution certificate for `lcaIndexAndQueryCode`: preprocesses `T.eulerDepth` and
answers all `qs.length` LCA queries in `494 * n + 87 * qs.length + 72` instructions. -/
theorem lcaIndexAndQueryCode_spec {w n etBase qBaseVal : ℕ}
    (T : RootedTree n) (qs : List (Fin n × Fin n)) (hn : 1 ≤ n)
    (hq_disj : qBaseVal + 2 * qs.length ≤ etBase)
    (hfit : Fits w (etBase + 27 * n + qs.length + 10))
    {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hn_r : x.regs nVerts = n) (hm_r : x.regs mLen = 2 * n - 1)
    (htb : x.regs tourBase = etBase + 2 * n) (hfb : x.regs firstBase = etBase + 6 * n - 2)
    (hqb : x.regs qBase = qBaseVal) (hqc : x.regs qCount = qs.length)
    (htour : ∀ i (hi : i < 2 * n - 1),
      x.mem (etBase + 2 * n + i) = (T.eulerTour[i]'(by rw [T.length_eulerTour]; exact hi)).val ∧
      x.mem (etBase + 4 * n - 1 + i) = T.eulerDepth i)
    (hfirst : ∀ v : Fin n, x.mem (etBase + 6 * n - 2 + v.val) = T.firstOcc v)
    (hqs : ∀ j (hj : j < qs.length),
      x.mem (qBaseVal + 2 * j) = qs[j].1.val ∧ x.mem (qBaseVal + 2 * j + 1) = qs[j].2.val) :
    ∃ y, ExecWithin w lcaIndexAndQueryCode x y (494 * n + 87 * qs.length + 72) ∧
      outputList y.mem (y.regs out) = qs.map (fun p => (T.lca p.1 p.2).val) ∧
      Fits w (y.regs out + qs.length) := by
  set m := 2 * n - 1
  set pm1Base := etBase + 7 * n - 2
  set outBase := pm1Base + pm1IndexSpace m
  have hm : 1 ≤ m := by omega
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hf_db : Fits w (etBase + 2 * n + (2 * n - 1)) := hfit.of_le (by omega)
  have hf_pb : Fits w (etBase + 6 * n - 2 + n) := hfit.of_le (by omega)
  -- Phase 1: build the Four-Russians `±1` RMQ index on `T.eulerDepth`.
  wram_exec [lcaIndexAndQueryCode, hn_r, hm_r, htb, hfb, hf_db, hf_pb]
  have hDfit : Fits w (T.eulerDepth (m - 1) + blockSize m) := by
    have hd_lt : T.eulerDepth (m - 1) < n := by
      unfold RootedTree.eulerDepth
      rw [List.getElem?_eq_getElem (by rw [T.length_eulerTour]; omega)]
      exact T.depth_lt _
    have hb_le : blockSize m ≤ m := blockSize_le hm
    exact hfit.of_le (by omega)
  refine WP.of_spec (pm1PreprocCode_spec (D := T.eulerDepth) (depthBase := etBase + 4 * n - 1)
    (base := pm1Base) hm T.eulerDepth_pm1 (by omega) (hfit.of_le (by omega)) hDfit
    (fun i hi => (htour i hi).2)
    (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [h2])
    (by wram_simp [hm_r]) (by wram_simp; omega) (by wram_simp; omega)) ?_
  rintro y2 ⟨hpm1_mem, hpm1_reg, hy2_w2, hy2_hi, hy2_out⟩
  have hy2_tb : y2.regs tourBase = etBase + 2 * n :=
    (hy2_hi tourBase (by decide) (by decide)).trans (by wram_simp [htb])
  have hy2_fb : y2.regs firstBase = etBase + 6 * n - 2 :=
    (hy2_hi firstBase (by decide) (by decide)).trans (by wram_simp [hfb])
  have hy2_qb : y2.regs qBase = qBaseVal :=
    (hy2_hi qBase (by decide) (by decide)).trans (by wram_simp [hqb])
  have hy2_qc : y2.regs qCount = qs.length :=
    (hy2_hi qCount (by decide) (by decide)).trans (by wram_simp [hqc])
  -- Phase 2: answer all `qs.length` LCA queries in `O(1)` time each.
  wram_exec [hy2_w2]
  refine WP.of_spec (lcaBatchQueryLoop_spec T qs (etBase := etBase) (pm1Base := pm1Base)
    (qBaseVal := qBaseVal) (outBase := outBase) (by omega)
    (by dsimp only [outBase, pm1Base]; omega) rfl
    (hfit.of_le (by dsimp only [outBase, pm1Base, m] at hsp_le ⊢; omega))
    (hfit.of_le (by dsimp only [pm1Base, m]; omega))
    hpm1_mem
    ⟨by wram_simp [hpm1_reg.h0], by wram_simp [hpm1_reg.h1], by wram_simp [hpm1_reg.h2],
     by wram_simp [hpm1_reg.hm]; rfl, by wram_simp [hpm1_reg.hb]; rfl,
     by wram_simp [hpm1_reg.hbSq]; rfl, by wram_simp [hpm1_reg.hnb]; rfl,
     by wram_simp [hpm1_reg.hpad], by wram_simp [hpm1_reg.hlog]; rfl,
     by wram_simp [hpm1_reg.hmicro]; rfl, by wram_simp [hpm1_reg.htype]; rfl,
     by wram_simp [hpm1_reg.hst]; rfl⟩
    (by wram_simp [hy2_tb]) (by wram_simp [hy2_fb]) (by wram_simp [hy2_qb])
    (by wram_simp [hy2_qc]) (by wram_simp; rfl)
    (fun i hi => by
      change y2.mem (etBase + 2 * n + i) = _
      rw [hy2_out _ (by omega)]
      exact (htour i hi).1)
    (fun v => by
      change y2.mem (etBase + 6 * n - 2 + v.val) = _
      rw [hy2_out _ (by omega)]
      exact hfirst v)
    (fun j hj => by
      change y2.mem (qBaseVal + 2 * j) = _ ∧ y2.mem (qBaseVal + 2 * j + 1) = _
      rw [hy2_out _ (by omega), hy2_out _ (by omega)]
      simp only [Data.set_mem]
      exact hqs j hj)) ?_
  rintro y ⟨hyout, hlist⟩
  exact ⟨by omega, by rw [hyout]; exact hlist,
    by rw [hyout]; exact hfit.of_le (by dsimp only [outBase, pm1Base, m] at hsp_le ⊢; omega)⟩

/-- Canonical structured Word-RAM program for batch rooted-tree LCA (`O(n + q)` time):
computes the Euler tour (`eulerTourCode`), preprocesses `eulerDepth` (`pm1PreprocCode`), and
answers all `q` queries in `O(1)` worst-case time each (`lcaBatchQueryLoop`). -/
def lcaCode : Code .standard 28 :=
  .seq (ram[
    zero ← #0;
    one ← #1;
    two ← #2;
    nVerts ← *one;
    w0 ← *two;
    w4 ← #3;
    qCount ← *w4;
    w1 ← #4;
    w2 ← #5;
    w2 ← w2 + nVerts;
    qBase ← two * nVerts;
    qBase ← w1 + qBase;
    w3 ← two * qCount;
    w3 ← qBase + w3 ]) <|
  .seq eulerTourCode lcaIndexAndQueryCode

/-- Canonical flat Word-RAM program for batch rooted-tree LCA returning answers at `out`. -/
def lcaProgram : Program .standard 28 := lcaCode.program out

/-- `lcaCode` never reads physical word width. -/
theorem lcaCode_not_readsWidth : ¬lcaCode.ReadsWidth := by
  simp only [lcaCode, Code.ReadsWidth, eulerTourCode_not_readsWidth,
    lcaIndexAndQueryCode_not_readsWidth]
  decide

/-- `lcaCode` is deterministic (`rand`-free). -/
theorem lcaCode_isRandFree : lcaCode.IsRandFree := by
  simp only [lcaCode, Code.IsRandFree, eulerTourCode_isRandFree,
    lcaIndexAndQueryCode_isRandFree]
  decide

/-- `lcaProgram` never reads physical word width. -/
theorem lcaProgram_not_readsWidth : ¬lcaProgram.ReadsWidth :=
  Code.not_readsWidth_program lcaCode_not_readsWidth out

/-- `lcaProgram` is deterministic (`rand`-free). -/
theorem lcaProgram_isRandFree : lcaProgram.IsRandFree :=
  Code.isRandFree_program.mpr lcaCode_isRandFree

/-- Helper: memory readback for `Data.init (encodeLCAInput inp)`. -/
private theorem init_lca_mem (inp : LCAInput) :
    (Data.init (encodeLCAInput inp) : Data 28).mem 1 = inp.n ∧
    (Data.init (encodeLCAInput inp) : Data 28).mem 2 = inp.tree.root.val ∧
    (Data.init (encodeLCAInput inp) : Data 28).mem 3 = inp.queries.length ∧
    (∀ u ≤ inp.n, (Data.init (encodeLCAInput inp) : Data 28).mem (4 + u) =
      inp.tree.childOffset u) ∧
    (∀ e (he : e < inp.n - 1),
      (Data.init (encodeLCAInput inp) : Data 28).mem (5 + inp.n + e) =
        (inp.tree.flatChildren[e]'(by rw [inp.tree.length_flatChildren]; exact he)).val) ∧
    (∀ j (hj : j < inp.queries.length),
      (Data.init (encodeLCAInput inp) : Data 28).mem (4 + 2 * inp.n + 2 * j) =
        inp.queries[j].1.val ∧
      (Data.init (encodeLCAInput inp) : Data 28).mem (4 + 2 * inp.n + 2 * j + 1) =
        inp.queries[j].2.val) := by
  have hn : 1 ≤ inp.n := Nat.lt_of_le_of_lt (Nat.zero_le _) inp.tree.root.isLt
  have hget_pair : ∀ (qs : List (Fin inp.n × Fin inp.n)) (j : ℕ) (hj : j < qs.length),
      (qs.flatMap fun p => [p.1.val, p.2.val]).getD (2 * j) 0 = qs[j].1.val ∧
      (qs.flatMap fun p => [p.1.val, p.2.val]).getD (2 * j + 1) 0 = qs[j].2.val := by
    intro qs
    induction qs with
    | nil =>
      intro _ hj
      simp at hj
    | cons p qs ih =>
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        simpa [Nat.mul_add, Nat.add_assoc] using ih j (by simpa using hj)
  have hget3 : ∀ (a b c : ℕ) (xs : List ℕ) (t : ℕ),
      (a :: b :: c :: xs).getD (3 + t) 0 = xs.getD t 0 := fun _ _ _ _ _ => by
    rw [Nat.add_comm 3, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
  refine ⟨rfl, rfl, rfl, fun u hu => ?_, fun e he => ?_, fun j hj => ?_⟩
  · rw [init_mem_of_pos _ (by omega)]
    have hsub : 4 + u - 1 = 3 + u := by omega
    rw [hsub, encodeLCAInput, hget3, List.append_assoc,
      List.getD_append _ _ _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [init_mem_of_pos _ (by omega)]
    have hsub : 5 + inp.n + e - 1 = 3 + (inp.n + 1 + e) := by omega
    rw [hsub, encodeLCAInput, hget3, List.append_assoc,
      List.getD_append_right _ _ _ _ (by simp),
      List.length_map, List.length_range, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by simp [inp.tree.length_flatChildren, he]),
      List.getD_eq_getElem _ _ (by simp [inp.tree.length_flatChildren, he])]
    simp
  · constructor
    · rw [init_mem_of_pos _ (by omega)]
      have hsub : 4 + 2 * inp.n + 2 * j - 1 = 3 + (2 * inp.n + 2 * j) := by omega
      rw [hsub, encodeLCAInput, hget3,
        List.getD_append_right _ _ _ _ (by simp [inp.tree.length_flatChildren]; omega)]
      simp only [List.length_append, List.length_map, List.length_range,
        inp.tree.length_flatChildren]
      have hidx : 2 * inp.n + 2 * j - (inp.n + 1 + (inp.n - 1)) = 2 * j := by omega
      rw [hidx]
      exact (hget_pair inp.queries j hj).1
    · rw [init_mem_of_pos _ (by omega)]
      have hsub : 4 + 2 * inp.n + 2 * j + 1 - 1 = 3 + (2 * inp.n + (2 * j + 1)) := by omega
      rw [hsub, encodeLCAInput, hget3,
        List.getD_append_right _ _ _ _ (by simp [inp.tree.length_flatChildren]; omega)]
      simp only [List.length_append, List.length_map, List.length_range,
        inp.tree.length_flatChildren]
      have hidx : 2 * inp.n + (2 * j + 1) - (inp.n + 1 + (inp.n - 1)) = 2 * j + 1 := by omega
      rw [hidx]
      exact (hget_pair inp.queries j hj).2

/-- **Structured batch LCA execution certificate:** runs in `558 * n + 87 * q + 110` Word-RAM
instructions (`O(n + q)` time, `O(n + q)` space), writing `lcaBatchAnswers inp` at `y.regs out`. -/
theorem lcaCode_exec {w : ℕ} (inp : LCAInput)
    (hw : Fits w (32 * inp.n + 3 * inp.queries.length + 16)) :
    ∃ y, ExecWithin w lcaCode (Data.init (encodeLCAInput inp)) y
        (558 * inp.n + 87 * inp.queries.length + 110) ∧
      outputList y.mem (y.regs out) = lcaBatchAnswers inp ∧
      Fits w (y.regs out + (lcaBatchAnswers inp).length) := by
  set n := inp.n
  set q := inp.queries.length
  set T := inp.tree
  set etBase := 4 + 2 * n + 2 * q
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) T.root.isLt
  obtain ⟨hn1, hrt2, hq3, hoff_m, hch_m, hq_m⟩ := init_lca_mem inp
  have hf3 : Fits w 3 := hw.of_le (by omega)
  have hf4 : Fits w 4 := hw.of_le (by omega)
  have hf5 : Fits w 5 := hw.of_le (by omega)
  have hf5n : Fits w (5 + n) := hw.of_le (by omega)
  have hf2n : Fits w (2 * n) := hw.of_le (by omega)
  have hf_qb : Fits w (4 + 2 * n) := hw.of_le (by omega)
  have hf_2q : Fits w (2 * q) := hw.of_le (by omega)
  have hf_et : Fits w etBase := hw.of_le (by omega)
  wram_exec [lcaCode, hn1, hrt2, hq3, hf3, hf4, hf5, hf5n, hf2n, hf_qb, hf_2q, hf_et]
  refine WP.of_spec (eulerTourCode_spec T (offBase := 4) (childBase := 5 + n) (etBase := etBase)
    hn (by omega) (by omega) (hw.of_le (by omega))
    hoff_m hch_m (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp; rfl) (by wram_simp) (by wram_simp; rfl) (by wram_simp; rfl)) ?_
  rintro y1 ⟨hy1_0, hy1_1, hy1_2, hy1_n, hy1_m, hy1_tb, hy1_fb, hy1_hi, hy1_tour, hy1_first,
    hy1_frame⟩
  refine WP.of_spec (lcaIndexAndQueryCode_spec T inp.queries (etBase := etBase)
    (qBaseVal := 4 + 2 * n) hn (by omega)
    (hw.of_le (by dsimp only [etBase, q, n]; omega))
    hy1_0 hy1_1 hy1_2 hy1_n hy1_m hy1_tb hy1_fb
    ((hy1_hi qBase (by decide) (by decide)).trans (by wram_simp; rfl))
    ((hy1_hi qCount (by decide) (by decide)).trans (by wram_simp))
    hy1_tour hy1_first (fun j hj => by
      rw [hy1_frame _ (by omega), hy1_frame _ (by omega)]
      exact hq_m j hj)) ?_
  rintro y ⟨hlist, hfit_out⟩
  refine ⟨by omega, hlist, ?_⟩
  rwa [length_lcaBatchAnswers]

/-- **Canonical Word-RAM `ComputesListInTime` certificate for rooted-tree LCA:** `lcaProgram`
computes `lcaBatchAnswers inp` from `State.init (encodeLCAInput inp)` in `558 * n + 87 * q + 111`
instructions (`O(n + q)` time, `O(n + q)` space, `¬ReadsWidth`, `IsRandFree`). -/
theorem lcaProgram_computesListInTime :
    lcaProgram.ComputesListInTime (fun _ inp => encodeLCAInput inp)
      (fun inp _ => 558 * inp.n + 87 * inp.queries.length + 111)
      (fun inp w => Fits w (32 * inp.n + 3 * inp.queries.length + 16))
      lcaBatchAnswers :=
  lcaCode.computesListInTime_program out fun inp _ hw _ => lcaCode_exec inp hw

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
