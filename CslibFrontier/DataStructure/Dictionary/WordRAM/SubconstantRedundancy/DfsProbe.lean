/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Level-3 DFS Subtree Lookup Environment and `O(1)` Probe Program

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.6,
`arXiv:2310.20536v1`). Defines the level-3 DFS runtime environment (`DfsEnv`), subtree snapshot
matching invariant (`Sub3SubtreeMatches`), lookup-table representation (`DfsLookupTabRep`), and the
`O(1)` subtree probe routine (`dfsProbeGenProg`) reading only the three level-descriptor fields
needed on a hit (`cost ≤ 10`, empty modifies-set).

`DfsEnv`, `DfsProbeArgs`, `DfsProbeResult`, `DfsProbeReady`, `DfsProbePre`, `Sub3SubtreeMatches`,
`DfsLookupEntrySpec`, `DfsLookupTabRep`, and the `Memory.FramedTriple` / `Realizes .exact`
certificates are original formalization infrastructure over `DfsLevelDesc` and `InnerStorageTable`.

## Main definitions

* `DfsEnv`, `encDfsEnv`: `23`-word DFS runtime environment and faithful register encoding.
* `mkCanonicalDfsEnv`: canonical `DfsEnv` record for a schedule `TreeSchedule`.
* `Sub3SubtreeMatches`: invariant asserting that a `< 2 ^ sub3TotalBits`-bit word encodes the seeds,
  inner storage metadata, and leaf domain subsets of a level-3 subtree.
* `DfsLookupEntrySpec`, `DfsLookupTabRep`: entry-level and table-wide representation invariants for
  the precomputed level-3 DFS lookup table.
* `DfsProbeArgs`, `encDfsProbeArgs`, `DfsProbeResult`, `encDfsProbeResult`: `26`-word probe input
  and `4`-word probe output records with faithful register encodings.
* `dfsProbeGenProg`, `DfsProbeReady`, `DfsProbePre`: parameter-free `O(1)` level-3 subtree probe
  program and its structured safety domain.

## Main results

* `sub3SubtreeMatches_of_slice`: constructs `Sub3SubtreeMatches` from single-slice agreement via
  `extractNodeSeed_congr_of_slice` and `InnerTableMetaRep.congr`.
* `DfsLookupTabRep.congr`: bitstream slice congruence for `DfsLookupTabRep`.
* `realizes_dfsProbeGen`: uniform `Realizes .exact` certificate for `dfsProbeGenProg`.
* `dfsProbe_framedTriple`: `Memory.FramedTriple` specification (`cost ≤ 10`, frame `∅`) establishing
  first-hit miss/hit correctness for `dfsProbeGenProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc

/-! ## Section 1: Runtime `DfsEnv` and `Sub3SubtreeMatches` -/

/-- `23`-word runtime environment bundling shared evaluation scalars, level-descriptor table layout,
level-3 subtree slice layout, DFS lookup table geometry, and leaf subset-ranking parameters. -/
structure DfsEnv where
  /-- Shared machine-word and Four-Russians scalar bundle. -/
  sc : SharedEvalScalars
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  /-- Base bit offset of the `LevelDesc` table in `streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width per field of each `LevelDesc` record. -/
  descFieldBits : ℕ
  /-- Cumulative branching bits up to level `3`. -/
  cumBranchBits3 : ℕ
  /-- Level-3 compressed ID bit width `idBits 3`. -/
  idBits3 : ℕ
  /-- Base bit offset of the packed level-3 subtree array in `streamBase`. -/
  sub3BaseOff : ℕ
  /-- Total bit width of a single level-3 subtree slice. -/
  sub3TotalBits : ℕ
  /-- Base bit offset of scratch storage used while building level-3 subtrees. -/
  dfsScratchOff : ℕ
  /-- Base bit offset of the precomputed level-3 DFS lookup table. -/
  dfsTabOff : ℕ
  /-- Bit width of the hit-level tag inside each DFS table entry. -/
  tagBits : ℕ
  /-- Total bit width of each DFS table entry (`tagBits + idBits3`). -/
  dfsEntryBits : ℕ
  /-- Bit width of ranked leaf domain subsets. -/
  leafSubBits : ℕ
  /-- Binomial coefficient `(2 ^ idBits depth).choose (nLow depth)`. -/
  leafChooseUn : ℕ
  /-- Leaf ID universe `2 ^ idBits depth`. -/
  leafU : ℕ
  /-- Base bit offset of the auxiliary leaf subset-lookup table. -/
  leafSubTabOff : ℕ
  /-- Entry bit width of the auxiliary leaf subset-lookup table. -/
  leafSubEntryBits : ℕ
  deriving DecidableEq

/-- Faithful `23`-word register encoding of `DfsEnv`. -/
word_enc_structure encDfsEnv : DfsEnv where
  sc : encSharedEvalScalars, depth : wordWords, descBaseOff : wordWords,
  descFieldBits : wordWords, cumBranchBits3 : wordWords, idBits3 : wordWords,
  sub3BaseOff : wordWords, sub3TotalBits : wordWords, dfsScratchOff : wordWords,
  dfsTabOff : wordWords, tagBits : wordWords, dfsEntryBits : wordWords,
  leafSubBits : wordWords, leafChooseUn : wordWords, leafU : wordWords,
  leafSubTabOff : wordWords, leafSubEntryBits : wordWords

instance : WordEncoding DfsEnv := ⟨23, encDfsEnv⟩

/-- Canonical `DfsEnv` for schedule `P`. -/
@[expose] def mkCanonicalDfsEnv (P : TreeSchedule)
    (w streamBase clmulBase scratchBase n_clmul
      descBaseOff descFieldBits sub3BaseOff dfsScratchOff dfsTabOff
      leafSubBits leafSubTabOff leafSubEntryBits : ℕ) : DfsEnv :=
  let tagB := Nat.clog 2 (P.cap + P.depth + 2)
  let uLeaf := 2 ^ P.idBits P.depth
  let nLeaf := P.nLow P.depth
  { sc := mkCanonicalScalars P w streamBase clmulBase scratchBase n_clmul
    depth := P.depth
    descBaseOff := descBaseOff
    descFieldBits := descFieldBits
    cumBranchBits3 := P.cumBranchBits 3
    idBits3 := P.idBits 3
    sub3BaseOff := sub3BaseOff
    sub3TotalBits := sub3TotalBits P leafSubBits
    dfsScratchOff := dfsScratchOff
    dfsTabOff := dfsTabOff
    tagBits := tagB
    dfsEntryBits := tagB + P.idBits 3
    leafSubBits := leafSubBits
    leafChooseUn := uLeaf.choose nLeaf
    leafU := uLeaf
    leafSubTabOff := leafSubTabOff
    leafSubEntryBits := leafSubEntryBits }

/-- Level-`j` subtree node index `(u₃ <<< cumBranchFrom P 3 j) + v_rel` lies in
`Fin (P.numNodes j)`. -/
theorem sub3_u_val_lt (P : TreeSchedule) {j : ℕ} (h3j : 3 ≤ j)
    (u₃ : Fin (P.numNodes 3)) {v_rel : ℕ} (hv_rel : v_rel < 2 ^ cumBranchFrom P 3 j) :
    (u₃.val <<< cumBranchFrom P 3 j) + v_rel < P.numNodes j := by
  rw [Nat.shiftLeft_eq]
  have hmul : P.numNodes j = P.numNodes 3 * 2 ^ cumBranchFrom P 3 j := by
    dsimp only [TreeSchedule.numNodes, cumBranchFrom]
    rw [← Nat.pow_add]
    congr 1
    have hcb := cumBranchBits_mono P h3j
    omega
  rw [hmul]
  calc u₃.val * 2 ^ cumBranchFrom P 3 j + v_rel
      < u₃.val * 2 ^ cumBranchFrom P 3 j + 2 ^ cumBranchFrom P 3 j :=
        Nat.add_lt_add_left hv_rel _
    _ = (u₃.val + 1) * 2 ^ cumBranchFrom P 3 j := by ring
    _ ≤ P.numNodes 3 * 2 ^ cumBranchFrom P 3 j := Nat.mul_le_mul_right _ u₃.isLt

/-- Relation asserting that the `< 2 ^ sub3TotalBits`-bit integer `M` matches the seeds, inner
storage-table metadata, and leaf domain subsets of `(st, u₃)` across all `3 ≤ j ≤ depth`. -/
@[expose] def Sub3SubtreeMatches (P : TreeSchedule)
    (n_clmul w streamBase leafSubBits : ℕ)
    (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (M : ℕ) : Prop :=
  ∀ (off₀ : ℕ) (mem : ℕ → ℕ),
    readBitsAt streamBase off₀ (sub3TotalBits P leafSubBits) w mem = M →
    ∀ (j : ℕ) (h3j : 3 ≤ j) (hjd : j ≤ P.depth) (v_rel : ℕ)
      (hv_rel : v_rel < 2 ^ cumBranchFrom P 3 j),
      let u_j : Fin (P.numNodes j) :=
        ⟨(u₃.val <<< cumBranchFrom P 3 j) + v_rel, sub3_u_val_lt P h3j u₃ hv_rel⟩
      let nodeOff := off₀ + sub3RelOff P leafSubBits j + v_rel * sub3NodeBits P leafSubBits j
      st.seeds.seed j hjd u_j = extractNodeSeed P j streamBase nodeOff n_clmul w mem ∧
      (if hj_lt : j < P.depth then
        InnerTableMetaRep
          { w := w
            streamBase := streamBase
            idBits := P.idBits j
            cap := P.tableCap j
            quotBits := 0
            valBits := 0
            metaBitOff := nodeOff + P.nodeHashSeedBits j
            payloadBitOff := 0 }
          (st.inner j (by omega) hj_lt u_j).table.tableMeta mem
      else
        have hjeq : j = P.depth := by omega
        readBitsAt streamBase (nodeOff + P.nodeHashSeedBits j) leafSubBits w mem =
          (Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)
            ⟨(st.leaves (hjeq ▸ u_j)).dom, (st.leaves (hjeq ▸ u_j)).card_dom⟩).val)

/-- Builds `Sub3SubtreeMatches` from per-node agreement at a single slice offset `baseOff`,
transferring across arbitrary `off₀` and `mem` via `extractNodeSeed_congr_of_slice`,
`InnerTableMetaRep.congr`, and `readBitsAt_congr_of_slice`. -/
theorem sub3SubtreeMatches_of_slice {P : TreeSchedule}
    {n_clmul w streamBase leafSubBits baseOff : ℕ}
    {st : P.TreeState} {u₃ : Fin (P.numNodes 3)} {mem₀ : ℕ → ℕ}
    (hlen : sub3TotalBits P leafSubBits ≤ w)
    (hseed : ∀ (j : ℕ) (h3j : 3 ≤ j) (hjd : j ≤ P.depth) (v_rel : ℕ)
      (hv_rel : v_rel < 2 ^ cumBranchFrom P 3 j),
      let u_j : Fin (P.numNodes j) :=
        ⟨(u₃.val <<< cumBranchFrom P 3 j) + v_rel, sub3_u_val_lt P h3j u₃ hv_rel⟩
      let nodeOff := baseOff + sub3RelOff P leafSubBits j + v_rel * sub3NodeBits P leafSubBits j
      st.seeds.seed j hjd u_j = extractNodeSeed P j streamBase nodeOff n_clmul w mem₀ ∧
      (if hj_lt : j < P.depth then
        InnerTableMetaRep
          { w := w
            streamBase := streamBase
            idBits := P.idBits j
            cap := P.tableCap j
            quotBits := 0
            valBits := 0
            metaBitOff := nodeOff + P.nodeHashSeedBits j
            payloadBitOff := 0 }
          (st.inner j (by omega) hj_lt u_j).table.tableMeta mem₀
      else
        have hjeq : j = P.depth := by omega
        readBitsAt streamBase (nodeOff + P.nodeHashSeedBits j) leafSubBits w mem₀ =
          (Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)
            ⟨(st.leaves (hjeq ▸ u_j)).dom, (st.leaves (hjeq ▸ u_j)).card_dom⟩).val)) :
    Sub3SubtreeMatches P n_clmul w streamBase leafSubBits st u₃
      (readBitsAt streamBase baseOff (sub3TotalBits P leafSubBits) w mem₀) := by
  intro off₀ mem heq j h3j hjd v_rel hv_rel
  obtain ⟨hs0, hm0⟩ := hseed j h3j hjd v_rel hv_rel
  have hv_div : v_rel < P.numNodes j / P.numNodes 3 := by
    rwa [numNodes_div_eq_two_pow_cumBranchFrom P h3j]
  have hrel_le : sub3RelOff P leafSubBits j +
      (v_rel + 1) * sub3NodeBits P leafSubBits j ≤ sub3TotalBits P leafSubBits := by
    calc sub3RelOff P leafSubBits j + (v_rel + 1) * sub3NodeBits P leafSubBits j
        ≤ sub3RelOff P leafSubBits j +
            (P.numNodes j / P.numNodes 3) * sub3NodeBits P leafSubBits j :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hv_div) _
      _ ≤ sub3TotalBits P leafSubBits := sub3RelOff_add_level_le_total P leafSubBits h3j hjd
  rw [Nat.succ_mul] at hrel_le
  set relNode := sub3RelOff P leafSubBits j + v_rel * sub3NodeBits P leafSubBits j
  have hseed_eq := extractNodeSeed_congr_of_slice (P := P) (ℓ := j)
    (base₁ := streamBase) (off₁ := off₀) (base₂ := streamBase) (off₂ := baseOff)
    (relOff := relNode) (n_clmul := n_clmul) (w := w) hlen (by
      have hsn : P.nodeHashSeedBits j ≤ sub3NodeBits P leafSubBits j := Nat.le_add_right _ _
      dsimp only [relNode]
      omega)
    heq
  refine ⟨hs0.trans (by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact hseed_eq.symm), ?_⟩
  by_cases hj_lt : j < P.depth
  · rw [dite_eq_left hj_lt] at hm0 ⊢
    have hsn : P.nodeHashSeedBits j + P.tableCap j * (P.idBits j + 4) =
        sub3NodeBits P leafSubBits j := by
      dsimp only [sub3NodeBits]
      rw [ite_eq_left hj_lt]
    have hmw_eq := readBitsAt_congr_of_slice hlen
      (relOff := relNode + P.nodeHashSeedBits j) (subLen := P.tableCap j * (P.idBits j + 4))
      (by omega) heq
    let e₀ : InnerTableEnv :=
      ⟨w, streamBase,
        baseOff + sub3RelOff P leafSubBits j + v_rel * sub3NodeBits P leafSubBits j +
          P.nodeHashSeedBits j,
        0, P.tableCap j, P.idBits j, 0, 0⟩
    let e₁ : InnerTableEnv :=
      ⟨w, streamBase,
        off₀ + sub3RelOff P leafSubBits j + v_rel * sub3NodeBits P leafSubBits j +
          P.nodeHashSeedBits j,
        0, P.tableCap j, P.idBits j, 0, 0⟩
    exact @InnerTableMetaRep.congr e₀ e₁ _ _ _ le_rfl rfl rfl hm0 (by
      dsimp only [innerMetaBits, e₀, e₁]
      simpa only [Nat.add_assoc, relNode] using hmw_eq)
  · rw [dite_eq_right hj_lt] at hm0 ⊢
    have hsn : P.nodeHashSeedBits j + leafSubBits = sub3NodeBits P leafSubBits j := by
      dsimp only [sub3NodeBits]
      rw [ite_eq_right hj_lt]
    have hmw_eq := readBitsAt_congr_of_slice hlen
      (relOff := relNode + P.nodeHashSeedBits j) (subLen := leafSubBits)
      (by omega) heq
    exact (by
      simpa only [Nat.add_assoc, relNode] using hmw_eq :
        readBitsAt streamBase _ leafSubBits w mem = _).trans hm0

/-! ## Section 2: Level-3 DFS lookup table representation -/

/-- Entry-level specification for a packed DFS lookup entry `entry` at `(M, id3)`. -/
@[expose] def DfsLookupEntrySpec (P : TreeSchedule) (e : DfsEnv) (n_clmul : ℕ)
    (h3 : 3 ≤ P.depth) (id3 : Fin (2 ^ P.idBits 3)) (M entry : ℕ) : Prop :=
  let tag := entry &&& (2 ^ e.tagBits - 1)
  let payload := entry >>> e.tagBits
  tag ≤ P.depth - 2 ∧
  ∀ (st : P.TreeState) (u₃ : Fin (P.numNodes 3)) (q₃ : Fin (P.quotUniv 3)),
    Sub3SubtreeMatches P n_clmul e.sc.w e.sc.streamBase e.leafSubBits st u₃ M →
    let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) h3).symm ⟨u₃, id3, q₃⟩
    (tag = 0 ∧
      ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjd : j ≤ P.depth),
        st.seeds.idAt j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∉
          st.nodeDom j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd (st.seeds.nodeAt j hjd x)) ∨
    (1 ≤ tag ∧
      let j₀ := tag + 2
      ∃ (hj3 : 3 ≤ j₀) (hjd : j₀ ≤ P.depth),
        let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) payload
        (st.seeds.nodeAt j₀ hjd x).val = (u₃.val <<< cumBranchFrom P 3 j₀) + c.node ∧
        (st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = c.id ∧
        (st.seeds.quotAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val =
          (q₃.val <<< cumRemFrom P 3 j₀) + c.quot ∧
        st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈
          st.nodeDom j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
            (st.seeds.nodeAt j₀ hjd x))

/-- Representation invariant for the Section 5.6 precomputed level-3 DFS lookup table at
`e.dfsTabOff` (`3 ≤ depth`). -/
@[expose] def DfsLookupTabRep (P : TreeSchedule)
    (e : DfsEnv) (n_clmul : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (h3 : 3 ≤ P.depth) (M : ℕ), M < 2 ^ e.sub3TotalBits →
    ∀ (id3 : Fin (2 ^ P.idBits 3)),
      DfsLookupEntrySpec P e n_clmul h3 id3 M
        (readBitsAt e.sc.streamBase
          (e.dfsTabOff + ((M <<< P.idBits 3) + id3.val) * e.dfsEntryBits)
          e.dfsEntryBits e.sc.w mem)

private theorem shiftLeft_add_lt_pow {a b k r : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ r) :
    (a <<< r) + b < 2 ^ (k + r) := by
  rw [Nat.shiftLeft_eq]
  calc a * 2 ^ r + b < a * 2 ^ r + 2 ^ r := Nat.add_lt_add_left hb _
    _ = (a + 1) * 2 ^ r := by ring
    _ ≤ 2 ^ k * 2 ^ r := Nat.mul_le_mul_right _ ha
    _ = 2 ^ (k + r) := (Nat.pow_add 2 k r).symm

/-- Bitstream slice congruence for `DfsLookupTabRep`. -/
theorem DfsLookupTabRep.congr {P : TreeSchedule}
    {e : DfsEnv} {n_clmul : ℕ} {mem mem' : ℕ → ℕ}
    (h : DfsLookupTabRep P e n_clmul mem)
    (heq : ∀ off, e.dfsTabOff ≤ off →
      off + e.dfsEntryBits ≤
        e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits →
      readBitsAt e.sc.streamBase off e.dfsEntryBits e.sc.w mem' =
        readBitsAt e.sc.streamBase off e.dfsEntryBits e.sc.w mem) :
    DfsLookupTabRep P e n_clmul mem' := by
  intro h3 M hM id3
  have hidx_lt := shiftLeft_add_lt_pow hM id3.isLt
  have hm := Nat.mul_le_mul_right e.dfsEntryBits hidx_lt
  rw [Nat.succ_mul] at hm
  have hrd := heq (e.dfsTabOff + ((M <<< P.idBits 3) + id3.val) * e.dfsEntryBits)
    (Nat.le_add_right _ _) (by omega)
  exact hrd.symm ▸ h h3 M hM id3

/-! ## Section 3: `O(1)` subtree probe program and specifications -/

/-- `26`-word register argument bundle `(env, u3, id3, q3)` for `dfsProbeGenProg`. -/
structure DfsProbeArgs where
  /-- DFS runtime environment. -/
  env : DfsEnv
  /-- Level-3 node index `u₃`. -/
  u3 : ℕ
  /-- Level-3 compressed ID `id₃`. -/
  id3 : ℕ
  /-- Level-3 quotient `q₃`. -/
  q3 : ℕ
  deriving DecidableEq

/-- Faithful `26`-word register encoding of `DfsProbeArgs`. -/
word_enc_structure encDfsProbeArgs : DfsProbeArgs where
  env : encDfsEnv, u3 : wordWords, id3 : wordWords, q3 : wordWords

instance : WordEncoding DfsProbeArgs := ⟨26, encDfsProbeArgs⟩

/-- `4`-word output bundle `(level, node, id, quot)` returned by `dfsProbeGenProg` (`level = 0` on
miss; otherwise `3 ≤ level ≤ depth` and the first-hit coordinates at `level`). -/
structure DfsProbeResult where
  /-- First-hit level `j₀` (`0` on subtree miss). -/
  level : ℕ
  /-- Node index at `level`. -/
  node : ℕ
  /-- Compressed ID at `level`. -/
  id : ℕ
  /-- Quotient at `level`. -/
  quot : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `DfsProbeResult`. -/
word_enc_structure encDfsProbeResult : DfsProbeResult where
  level : wordWords, node : wordWords, id : wordWords, quot : wordWords

instance : WordEncoding DfsProbeResult := ⟨4, encDfsProbeResult⟩

private structure DfsProbeHitArgs where
  env : DfsEnv
  u3 : ℕ
  q3 : ℕ
  entry : ℕ
  tag : ℕ
  deriving DecidableEq

private word_enc_structure encDfsProbeHitArgs : DfsProbeHitArgs where
  env : encDfsEnv, u3 : wordWords, q3 : wordWords, entry : wordWords, tag : wordWords

private instance : WordEncoding DfsProbeHitArgs := ⟨27, encDfsProbeHitArgs⟩

private def dfsProbeHitProg (h : DfsProbeHitArgs) : Memory.Prog DfsProbeResult := do
  let e := h.env
  let j0 := h.tag + 2
  let payload := h.entry >>> e.tagBits
  let off0 := e.descBaseOff + j0 * (24 * e.descFieldBits)
  let cbJ ← readBitsAtGenProg ⟨e.sc.streamBase, off0, e.descFieldBits, e.sc.w⟩
  let idBitsJ ← readBitsAtGenProg
    ⟨e.sc.streamBase, off0 + 4 * e.descFieldBits, e.descFieldBits, e.sc.w⟩
  let cumRem3J ← readBitsAtGenProg
    ⟨e.sc.streamBase, off0 + 6 * e.descFieldBits, e.descFieldBits, e.sc.w⟩
  let cb3 := cbJ - e.cumBranchBits3
  let vRel := payload &&& ((1 <<< cb3) - 1)
  let rest := payload >>> cb3
  let idJ := rest &&& ((1 <<< idBitsJ) - 1)
  let rqJ := rest >>> idBitsJ
  let uJ := (h.u3 <<< cb3) + vRel
  let qJ := (h.q3 <<< cumRem3J) + rqJ
  pure ⟨j0, uJ, idJ, qJ⟩

/-- Constant-time (`cost ≤ 10`) `Memory.Prog` level-3 subtree probe mapping
`(env, u3, id3, q3)` to `(level, node, id, quot)` (`level = 0` on miss, `3 ≤ level ≤ depth` on
hit). -/
def dfsProbeGenProg (a : DfsProbeArgs) : Memory.Prog DfsProbeResult := do
  let e := a.env
  let mOff := e.sub3BaseOff + a.u3 * e.sub3TotalBits
  let M ← readBitsAtGenProg ⟨e.sc.streamBase, mOff, e.sub3TotalBits, e.sc.w⟩
  let idx := (M <<< e.idBits3) + a.id3
  let entry ← readBitsAtGenProg
    ⟨e.sc.streamBase, e.dfsTabOff + idx * e.dfsEntryBits, e.dfsEntryBits, e.sc.w⟩
  let tag := entry &&& ((1 <<< e.tagBits) - 1)
  if tag = 0 then
    pure ⟨0, 0, 0, 0⟩
  else
    dfsProbeHitProg ⟨e, a.u3, a.q3, entry, tag⟩

/-- Structural readiness bundle for `dfsProbeGenProg` at schedule `P`, descriptor layout `lo`,
machine state `s`, and word width `w`. -/
structure DfsProbeReady (P : TreeSchedule) (lo : LayoutOffsets)
    (e : DfsEnv) (w totalBits n_clmul : ℕ) (s : Memory.State) : Prop where
  /-- Environment word width agrees with `w`. -/
  w_eq : e.sc.w = w
  /-- Level-3 DFS table applies when `3 ≤ P.depth`. -/
  depth_ge : 3 ≤ P.depth
  /-- Environment `cumBranchBits3` matches `P.cumBranchBits 3`. -/
  cumBranch3_eq : e.cumBranchBits3 = P.cumBranchBits 3
  /-- Environment `idBits3` matches `P.idBits 3`. -/
  idBits3_eq : e.idBits3 = P.idBits 3
  /-- Environment `sub3TotalBits` matches `sub3TotalBits P lo.leafSubBits`. -/
  sub3Total_eq : e.sub3TotalBits = sub3TotalBits P lo.leafSubBits
  /-- Entry width splits into `tagBits + P.idBits 3`. -/
  dfsEntry_eq : e.dfsEntryBits = e.tagBits + P.idBits 3
  /-- Tag field width is positive. -/
  tagBits_pos : 0 < e.tagBits
  /-- Mask shift `1 <<< e.tagBits` fits below `2 ^ w`. -/
  tagBits_lt : e.tagBits < w
  /-- Entry width fits in one machine word. -/
  dfsEntry_le_w : e.dfsEntryBits ≤ w
  /-- Combined index width `sub3TotalBits + idBits 3` fits in one machine word. -/
  idxBits_le_w : e.sub3TotalBits + P.idBits 3 ≤ w
  /-- Descriptor field width is positive. -/
  descField_pos : 0 < e.descFieldBits
  /-- Descriptor field width fits in one machine word. -/
  descField_le_w : e.descFieldBits ≤ w
  /-- Leaf node count fits in one machine word. -/
  numNodes_fit : Fits w (P.numNodes P.depth)
  /-- Leaf quotient universe fits in one machine word. -/
  quotUniv_fit : Fits w (P.quotUniv P.depth)
  /-- Level-descriptor table lies within `[0, totalBits)`. -/
  desc_bound : e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits) ≤ totalBits
  /-- Level-descriptor table end bit offset fits in one machine word. -/
  desc_fit : Fits w (e.descBaseOff + (P.depth + 1) * (24 * e.descFieldBits))
  /-- Level-3 subtree table lies within `[0, totalBits)`. -/
  sub3_bound : e.sub3BaseOff + P.numNodes 3 * e.sub3TotalBits ≤ totalBits
  /-- Level-3 subtree table end bit offset fits in one machine word. -/
  sub3_fit : Fits w (e.sub3BaseOff + P.numNodes 3 * e.sub3TotalBits)
  /-- DFS lookup table lies within `[0, totalBits)`. -/
  dfsTab_bound : e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits ≤ totalBits
  /-- DFS lookup table end bit offset fits in one machine word. -/
  dfsTab_fit : Fits w (e.dfsTabOff + 2 ^ (e.sub3TotalBits + P.idBits 3) * e.dfsEntryBits)
  /-- Packed stream lies strictly below `s.frontier`. -/
  frontier_le : e.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier
  /-- Descriptor table holds canonical `mkCanonicalLevelDesc` records. -/
  descTableRep :
    LevelDescTableRep P lo e.sc.streamBase e.descBaseOff e.descFieldBits w n_clmul s.mem

/-- Safety precondition for `dfsProbeGenProg`. -/
@[expose] def DfsProbePre (w : ℕ) (a : DfsProbeArgs) (s : Memory.State) : Prop :=
  ∃ totalBits P lo n_clmul,
    DfsProbeReady P lo a.env w totalBits n_clmul s ∧
    a.u3 < P.numNodes 3 ∧ a.id3 < 2 ^ P.idBits 3 ∧ a.q3 < P.quotUniv 3 ∧
    (readBitsAt a.env.sc.streamBase
      (a.env.dfsTabOff +
        ((readBitsAt a.env.sc.streamBase (a.env.sub3BaseOff + a.u3 * a.env.sub3TotalBits)
            a.env.sub3TotalBits w s.mem <<< P.idBits 3) + a.id3) * a.env.dfsEntryBits)
      a.env.dfsEntryBits w s.mem &&& (2 ^ a.env.tagBits - 1)) ≤ P.depth - 2

private theorem numNodes_mono_le (P : TreeSchedule) {j k : ℕ} (hjk : j ≤ k) :
    P.numNodes j ≤ P.numNodes k := by
  have hm := cumBranchBits_mono P hjk
  dsimp only [TreeSchedule.numNodes]
  exact Nat.pow_le_pow_right Nat.two_pos hm

private theorem quotUniv_mul_cumRemFrom (P : TreeSchedule) {ℓ₀ j : ℕ}
    (h1 : 1 ≤ ℓ₀) (hle : ℓ₀ ≤ j) :
    P.quotUniv j = P.quotUniv ℓ₀ * 2 ^ cumRemFrom P ℓ₀ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero =>
    simp only [Nat.add_zero, cumRemFrom, Finset.Ico_self, Finset.sum_empty, pow_zero, mul_one]
  | succ d ih =>
    rw [show ℓ₀ + (d + 1) = (ℓ₀ + d) + 1 by omega, P.quotUniv_succ_of_pos (by omega),
      ih, cumRemFrom_succ P (Nat.le_add_right ℓ₀ d), Nat.pow_add, mul_assoc]

private theorem quotUniv_mono_le (P : TreeSchedule) {j k : ℕ} (h1 : 1 ≤ j) (hjk : j ≤ k) :
    P.quotUniv j ≤ P.quotUniv k := by
  rw [quotUniv_mul_cumRemFrom P h1 hjk]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private theorem levelDesc_probeFields_eq {P : TreeSchedule} {lo : LayoutOffsets}
    {streamBase descBaseOff fb w n_clmul j : ℕ} {mem : ℕ → ℕ}
    (hrep : LevelDescTableRep P lo streamBase descBaseOff fb w n_clmul mem)
    (h3 : 3 ≤ j) (hjd : j ≤ P.depth) :
    let off0 := descBaseOff + j * (24 * fb)
    readBitsAt streamBase off0 fb w mem = P.cumBranchBits j ∧
    readBitsAt streamBase (off0 + 4 * fb) fb w mem = P.idBits j ∧
    readBitsAt streamBase (off0 + 6 * fb) fb w mem = cumRemFrom P 3 j := by
  have hdj := hrep j hjd
  have h0 := congrArg LevelDesc.cumBranchBits hdj
  have h4 := congrArg LevelDesc.idBits hdj
  have h6 := congrArg LevelDesc.cumRemFrom3 hdj
  dsimp only [readLevelDescPure, mkCanonicalLevelDesc] at h0 h4 h6
  rw [Nat.zero_mul, Nat.add_zero] at h0
  rw [ite_eq_left (show 1 ≤ j by omega)] at h4
  rw [ite_eq_left h3] at h6
  exact ⟨h0, h4, h6⟩

private theorem dfsProbe_index_bounds {P : TreeSchedule} {lo : LayoutOffsets}
    {e : DfsEnv} {w totalBits n_clmul : ℕ} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s)
    {u3 id3 : ℕ} (hu3 : u3 < P.numNodes 3) (hid3 : id3 < 2 ^ P.idBits 3) :
    let M := readBitsAt e.sc.streamBase (e.sub3BaseOff + u3 * e.sub3TotalBits)
      e.sub3TotalBits w s.mem
    let idx := (M <<< P.idBits 3) + id3
    0 < e.sub3TotalBits ∧
    e.sub3TotalBits ≤ w ∧
    e.sub3BaseOff + (u3 + 1) * e.sub3TotalBits ≤ totalBits ∧
    e.sub3BaseOff + (u3 + 1) * e.sub3TotalBits < 2 ^ w ∧
    M < 2 ^ e.sub3TotalBits ∧
    (M <<< P.idBits 3) < 2 ^ w ∧
    idx < 2 ^ (e.sub3TotalBits + P.idBits 3) ∧
    idx < 2 ^ w ∧
    0 < e.dfsEntryBits ∧
    e.dfsTabOff + (idx + 1) * e.dfsEntryBits ≤ totalBits ∧
    e.dfsTabOff + (idx + 1) * e.dfsEntryBits < 2 ^ w := by
  have hsub3_pos : 0 < e.sub3TotalBits :=
    hr.sub3Total_eq ▸ sub3TotalBits_pos P lo.leafSubBits hr.depth_ge
  set M := readBitsAt e.sc.streamBase (e.sub3BaseOff + u3 * e.sub3TotalBits)
    e.sub3TotalBits w s.mem
  have hM_lt : M < 2 ^ e.sub3TotalBits := readBitsAt_lt _ _ _ _ _
  have hpow_le : 2 ^ (e.sub3TotalBits + P.idBits 3) ≤ 2 ^ w :=
    Nat.pow_le_pow_right Nat.two_pos hr.idxBits_le_w
  have hM_sh : (M <<< P.idBits 3) < 2 ^ (e.sub3TotalBits + P.idBits 3) := by
    rw [Nat.shiftLeft_eq]
    calc M * 2 ^ P.idBits 3
        < 2 ^ e.sub3TotalBits * 2 ^ P.idBits 3 :=
          Nat.mul_lt_mul_of_pos_right hM_lt (Nat.two_pow_pos _)
      _ = 2 ^ (e.sub3TotalBits + P.idBits 3) := (Nat.pow_add 2 _ _).symm
  have hidx_lt := shiftLeft_add_lt_pow hM_lt hid3
  have hent_pos : 0 < e.dfsEntryBits := by
    have hde := hr.dfsEntry_eq
    have htp := hr.tagBits_pos
    omega
  have hsub_le := hr.sub3_bound
  have hsub_fit := hr.sub3_fit
  have htab_le := hr.dfsTab_bound
  have htab_fit := hr.dfsTab_fit
  have hidx_w := hr.idxBits_le_w
  refine ⟨hsub3_pos, by omega, ?_, ?_, hM_lt, lt_of_lt_of_le hM_sh hpow_le, hidx_lt,
    lt_of_lt_of_le hidx_lt hpow_le, hent_pos, ?_, ?_⟩ <;> stride_omega

private def DfsProbeHitPre (w : ℕ) (h : DfsProbeHitArgs) (s : Memory.State) : Prop :=
  ∃ totalBits P lo n_clmul,
    DfsProbeReady P lo h.env w totalBits n_clmul s ∧
    h.u3 < P.numNodes 3 ∧ h.q3 < P.quotUniv 3 ∧
    1 ≤ h.tag ∧ h.tag ≤ P.depth - 2 ∧ h.entry < 2 ^ h.env.dfsEntryBits

private theorem dfsProbe_hit_step_bounds {P : TreeSchedule} {lo : LayoutOffsets}
    {e : DfsEnv} {w totalBits n_clmul : ℕ} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s)
    {u3 q3 entry tag : ℕ} (hu3 : u3 < P.numNodes 3) (hq3 : q3 < P.quotUniv 3)
    (ht1 : 1 ≤ tag) (htle : tag ≤ P.depth - 2) (hent_lt : entry < 2 ^ e.dfsEntryBits) :
    let j0 := tag + 2
    let payload := entry >>> e.tagBits
    let cb3 := cumBranchFrom P 3 j0
    let vRel := payload &&& (2 ^ cb3 - 1)
    let rqJ := (payload >>> cb3) >>> P.idBits j0
    3 ≤ j0 ∧ j0 ≤ P.depth ∧ e.cumBranchBits3 ≤ P.cumBranchBits j0 ∧
    cb3 < w ∧ P.idBits j0 < w ∧ cumRemFrom P 3 j0 < w ∧
    (u3 <<< cb3) + vRel < P.numNodes j0 ∧
    (q3 <<< cumRemFrom P 3 j0) + rqJ < P.quotUniv j0 := by
  have hdp := hr.depth_ge
  have hj0_ge : 3 ≤ tag + 2 := by omega
  have hj0_le : tag + 2 ≤ P.depth := by omega
  have htele := telescoping_coord_bits P (by decide : 1 ≤ 3) hj0_ge hj0_le
  have hsub3_pos : 0 < e.sub3TotalBits :=
    hr.sub3Total_eq ▸ sub3TotalBits_pos P lo.leafSubBits hdp
  have hpay_lt : entry >>> e.tagBits < 2 ^ P.idBits 3 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul
      (by rwa [Nat.mul_comm, ← Nat.pow_add, Nat.add_comm, ← hr.dfsEntry_eq])
  set cb3 := cumBranchFrom P 3 (tag + 2)
  have hvRel_lt : (entry >>> e.tagBits) &&& (2 ^ cb3 - 1) < 2 ^ cb3 :=
    Nat.and_two_pow_sub_one_eq_mod _ _ ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrq_lt : ((entry >>> e.tagBits) >>> cb3) >>> P.idBits (tag + 2) <
      2 ^ cumRemFrom P 3 (tag + 2) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, htele])
  have hidx_w := hr.idxBits_le_w
  refine ⟨hj0_ge, hj0_le, hr.cumBranch3_eq ▸ cumBranchBits_mono P hj0_ge,
    by omega, by omega, by omega, sub3_u_val_lt P hj0_ge ⟨u3, hu3⟩ hvRel_lt, ?_⟩
  rw [Nat.shiftLeft_eq, quotUniv_mul_cumRemFrom P (by decide : 1 ≤ 3) hj0_ge]
  exact (Nat.add_lt_add_left hrq_lt _).trans_le
    ((Nat.succ_mul q3 _).symm ▸ Nat.mul_le_mul_right _ hq3)

private theorem realizes_dfsProbeHit :
    Realizes .exact dfsProbeHitProg WordEncoding.encode WordEncoding.encode
      DfsProbeHitPre (fun _ _ => 0) := by
  have hrd := realizes_readBitsAtGen
  realize
  all_goals (
    obtain ⟨totalBits, P, lo, n_clmul, hr, hu3, hq3, ht1, htle, hent_lt⟩ := h
    obtain ⟨hj0_ge, hj0_le, hcb_mono, hcb3_w, hidJ_w, hcr3_w, huJ_lt, hqJ_lt⟩ :=
      dfsProbe_hit_step_bounds hr hu3 hq3 ht1 htle hent_lt
    have hw_pos : 0 < w := hr.descField_pos.trans_le hr.descField_le_w
    have hnum_fit := lt_of_le_of_lt (numNodes_mono_le P hj0_le) hr.numNodes_fit
    have hquot_fit := lt_of_le_of_lt (quotUniv_mono_le P (by omega) hj0_le) hr.quotUniv_fit
    obtain ⟨hcbJ, hidBitsJ, hcumRem3J⟩ := levelDesc_probeFields_eq hr.descTableRep hj0_ge hj0_le
    have hdesc_fit := hr.desc_fit
    have hdesc_bd := hr.desc_bound
    have hfb_pos := hr.descField_pos
    have hdesc_j0 := Nat.mul_le_mul_right (24 * d.env.descFieldBits)
      (show d.tag + 2 + 1 ≤ P.depth + 1 by omega)
    have htag_lt_w : d.tag + 2 + 1 < 2 ^ w :=
      lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ (by omega)).trans hdesc_j0)
        (lt_of_le_of_lt (Nat.le_add_left _ _) hdesc_fit)
    rw [Nat.succ_mul] at hdesc_j0
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, cumBranchFrom] at *
    try rw [hr.w_eq] at *
    rw [hcbJ, hidBitsJ, hcumRem3J, hr.cumBranch3_eq] at *
    try rw [Nat.shiftLeft_eq (a := 1), one_mul] at *
    rw [Nat.and_two_pow_sub_one_eq_mod] at *
    have hde_w := hr.dfsEntry_le_w
    have hdiv_lt : ∀ x k : ℕ, x < 2 ^ w → x / k < 2 ^ w :=
      fun x k hx => (Nat.div_le_self x k).trans_lt hx)
  all_goals first
    | omega
    | wram_omega
    | exact ⟨totalBits, rfl, hw_pos, hr.descField_le_w, by omega, hr.frontier_le⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `dfsProbeGenProg`. -/
theorem realizes_dfsProbeGen :
    Realizes .exact dfsProbeGenProg WordEncoding.encode WordEncoding.encode
      DfsProbePre (fun _ _ => 0) := by
  have hrd := realizes_readBitsAtGen
  have hhit := realizes_dfsProbeHit
  realize
  all_goals (
    obtain ⟨totalBits, P, lo, n_clmul, hr, hu3, hid3, hq3, htag_le⟩ := h
    obtain ⟨hsub3_pos, hsub3_w, hm_bd, hm_fit, hM_lt, hM_sh_w, hidx_lt, hidx_w,
      hent_pos, htab_bd, htab_fit⟩ := dfsProbe_index_bounds hr hu3 hid3
    have hw_pos : 0 < w := hr.descField_pos.trans_le hr.descField_le_w
    rw [Nat.succ_mul] at hm_bd hm_fit htab_bd htab_fit
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    try dsimp only [BitAccessPre] at *
    try rw [hr.w_eq] at *
    try rw [hr.idBits3_eq] at *
    try rw [Nat.shiftLeft_eq (a := 1), one_mul] at *
    have htb_lt := hr.tagBits_lt
    have hde_w := hr.dfsEntry_le_w
    have hent_lt := readBitsAt_lt d.env.sc.streamBase
      (d.env.dfsTabOff + ((readBitsAt d.env.sc.streamBase
        (d.env.sub3BaseOff + d.u3 * d.env.sub3TotalBits) d.env.sub3TotalBits w s.mem <<<
        P.idBits 3) + d.id3) * d.env.dfsEntryBits)
      d.env.dfsEntryBits w s.mem)
  all_goals first
    | wram_omega
    | exact ⟨totalBits, rfl, hw_pos, hsub3_w, by omega, hr.frontier_le⟩
    | exact ⟨totalBits, rfl, hw_pos, hr.dfsEntry_le_w, by omega, hr.frontier_le⟩
    | exact ⟨totalBits, P, lo, n_clmul, hr, hu3, hq3, Nat.pos_of_ne_zero hc,
        htag_le, hent_lt⟩

private theorem dfsProbe_hit_framed {P : TreeSchedule} {lo : LayoutOffsets} {e : DfsEnv}
    {w totalBits n_clmul : ℕ} {st : P.TreeState} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s)
    {u₃ : Fin (P.numNodes 3)} {id3 : Fin (2 ^ P.idBits 3)} {q₃ : Fin (P.quotUniv 3)}
    {entry tag : ℕ} (htag_ne : tag ≠ 0) (htag_le : tag ≤ P.depth - 2)
    (hor_x :
      let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) hr.depth_ge).symm ⟨u₃, id3, q₃⟩
      (tag = 0 ∧
        ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjd : j ≤ P.depth),
          st.seeds.idAt j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∉
            st.nodeDom j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
              (st.seeds.nodeAt j hjd x)) ∨
      (1 ≤ tag ∧
        let j₀ := tag + 2
        ∃ (hj3 : 3 ≤ j₀) (hjd : j₀ ≤ P.depth),
          let c := unpackRelCoord (cumBranchFrom P 3 j₀) (P.idBits j₀) (entry >>> e.tagBits)
          (st.seeds.nodeAt j₀ hjd x).val = (u₃.val <<< cumBranchFrom P 3 j₀) + c.node ∧
          (st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = c.id ∧
          (st.seeds.quotAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val =
            (q₃.val <<< cumRemFrom P 3 j₀) + c.quot ∧
          st.seeds.idAt j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈
            st.nodeDom j₀ (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
              (st.seeds.nodeAt j₀ hjd x))) :
    Memory.FramedTriple w s (dfsProbeHitProg ⟨e, u₃.val, q₃.val, entry, tag⟩) 6 ∅ fun r t =>
      t = s ∧
      let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) hr.depth_ge).symm ⟨u₃, id3, q₃⟩
      ∃ (hj3 : 3 ≤ r.level) (hjd : r.level ≤ P.depth),
        (st.seeds.nodeAt r.level hjd x).val = r.node ∧
        (st.seeds.idAt r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = r.id ∧
        (st.seeds.quotAt r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = r.quot ∧
        st.seeds.idAt r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈
          st.nodeDom r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
            (st.seeds.nodeAt r.level hjd x) := by
  set j0 := tag + 2
  have hdp := hr.depth_ge
  have hj0_ge : 3 ≤ j0 := by omega
  have hj0_le : j0 ≤ P.depth := by omega
  have hw_pos : 0 < w := hr.descField_pos.trans_le hr.descField_le_w
  have hfb_pos := hr.descField_pos
  have hdesc_bd := hr.desc_bound
  have hdesc_j0 : (j0 + 1) * (24 * e.descFieldBits) ≤
      (P.depth + 1) * (24 * e.descFieldBits) := by stride_omega
  rw [Nat.succ_mul] at hdesc_j0
  obtain ⟨hf0, hf4, hf6⟩ := levelDesc_probeFields_eq hr.descTableRep hj0_ge hj0_le
  have hweq : e.sc.w = w := hr.w_eq
  set off0 := e.descBaseOff + j0 * (24 * e.descFieldBits)
  have hbd0 : off0 < totalBits := by
    dsimp only [off0]
    omega
  have hbd4 : off0 + 4 * e.descFieldBits < totalBits := by
    dsimp only [off0]
    omega
  have hbd6 : off0 + 6 * e.descFieldBits < totalBits := by
    dsimp only [off0]
    omega
  dsimp only [dfsProbeHitProg]
  rw [hweq]
  change Memory.FramedTriple w s _ (2 + (2 + (2 + 0))) ∅ _
  refine readBitsAtGenProg_framedTriple_bind hw_pos e.sc.streamBase off0 e.descFieldBits
    hbd0 hr.frontier_le ?_
  rw [hf0]
  refine readBitsAtGenProg_framedTriple_bind hw_pos e.sc.streamBase (off0 + 4 * e.descFieldBits)
    e.descFieldBits hbd4 hr.frontier_le ?_
  rw [hf4]
  refine readBitsAtGenProg_framedTriple_bind hw_pos e.sc.streamBase (off0 + 6 * e.descFieldBits)
    e.descFieldBits hbd6 hr.frontier_le ?_
  rw [hf6]
  refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
  rcases hor_x with ⟨ht0, _⟩ | ⟨_, _, hjd, hn, hid, hq, hmem⟩
  · exact False.elim (htag_ne ht0)
  · have hcb_eq : P.cumBranchBits j0 - e.cumBranchBits3 = cumBranchFrom P 3 j0 := by
      rw [hr.cumBranch3_eq]
      rfl
    refine ⟨hj0_ge, hjd, ?_, ?_, ?_, hmem⟩ <;>
    simp only [unpackRelCoord, hcb_eq, Nat.shiftLeft_eq, one_mul] at hn hid hq ⊢ <;>
    first | exact hn | exact hid | exact hq

/-- `Memory.FramedTriple` specification (`cost ≤ 10`, empty modifies-set) establishing miss/hit
first-hit correctness for `dfsProbeGenProg`. -/
theorem dfsProbe_framedTriple {P : TreeSchedule} {lo : LayoutOffsets} {e : DfsEnv}
    {w totalBits n_clmul : ℕ} {st : P.TreeState} {s : Memory.State}
    (hr : DfsProbeReady P lo e w totalBits n_clmul s)
    (htab : DfsLookupTabRep P e n_clmul s.mem)
    (u₃ : Fin (P.numNodes 3)) (id3 : Fin (2 ^ P.idBits 3)) (q₃ : Fin (P.quotUniv 3))
    (hsub : Sub3SubtreeMatches P n_clmul w e.sc.streamBase e.leafSubBits st u₃
      (readBitsAt e.sc.streamBase (e.sub3BaseOff + u₃.val * e.sub3TotalBits)
        e.sub3TotalBits w s.mem)) :
    Memory.FramedTriple w s (dfsProbeGenProg ⟨e, u₃.val, id3.val, q₃.val⟩) 10 ∅ fun r t =>
      t = s ∧
      let x := (st.seeds.levelCoordEquiv 3 (Nat.le_add_left 1 2) hr.depth_ge).symm ⟨u₃, id3, q₃⟩
      (r.level = 0 ∧
        ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjd : j ≤ P.depth),
          st.seeds.idAt j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∉
            st.nodeDom j (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
              (st.seeds.nodeAt j hjd x)) ∨
      (∃ (hj3 : 3 ≤ r.level) (hjd : r.level ≤ P.depth),
        (st.seeds.nodeAt r.level hjd x).val = r.node ∧
        (st.seeds.idAt r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = r.id ∧
        (st.seeds.quotAt r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x).val = r.quot ∧
        st.seeds.idAt r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd x ∈
          st.nodeDom r.level (Nat.le_trans (Nat.le_add_left 1 2) hj3) hjd
            (st.seeds.nodeAt r.level hjd x)) := by
  obtain ⟨_, _, hm_bd, _, hM_lt, _, _, _, _, htab_bd, _⟩ :=
    dfsProbe_index_bounds hr u₃.isLt id3.isLt
  have hsub3_pos : 0 < e.sub3TotalBits :=
    hr.sub3Total_eq ▸ sub3TotalBits_pos P lo.leafSubBits hr.depth_ge
  rw [Nat.succ_mul] at hm_bd htab_bd
  have hmOff_lt : e.sub3BaseOff + u₃.val * e.sub3TotalBits < totalBits := by omega
  set M := readBitsAt e.sc.streamBase (e.sub3BaseOff + u₃.val * e.sub3TotalBits)
    e.sub3TotalBits w s.mem
  obtain ⟨htag_le, hor⟩ := htab hr.depth_ge M hM_lt id3
  have hor_x := hor st u₃ q₃ (by simpa only [hr.w_eq] using hsub)
  have htabOff_lt : e.dfsTabOff + ((M <<< P.idBits 3) + id3.val) * e.dfsEntryBits < totalBits := by
    have hent_pos : 0 < e.dfsEntryBits := by
      have hde := hr.dfsEntry_eq
      have htp := hr.tagBits_pos
      omega
    omega
  have hweq : e.sc.w = w := hr.w_eq
  rw [hweq] at htag_le hor_x
  set entry := readBitsAt e.sc.streamBase
    (e.dfsTabOff + ((M <<< P.idBits 3) + id3.val) * e.dfsEntryBits) e.dfsEntryBits w s.mem
  set tag := entry &&& (2 ^ e.tagBits - 1)
  have hw_pos : 0 < w := hr.descField_pos.trans_le hr.descField_le_w
  dsimp only [dfsProbeGenProg]
  rw [hweq]
  change Memory.FramedTriple w s _ (2 + (2 + 6)) ∅ _
  refine readBitsAtGenProg_framedTriple_bind hw_pos e.sc.streamBase
    (e.sub3BaseOff + u₃.val * e.sub3TotalBits) e.sub3TotalBits hmOff_lt hr.frontier_le ?_
  rw [hr.idBits3_eq]
  refine readBitsAtGenProg_framedTriple_bind hw_pos e.sc.streamBase
    (e.dfsTabOff + ((M <<< P.idBits 3) + id3.val) * e.dfsEntryBits) e.dfsEntryBits
    htabOff_lt hr.frontier_le ?_
  rw [show entry &&& ((1 <<< e.tagBits) - 1) = tag by
    simp only [tag, Nat.shiftLeft_eq, one_mul]]
  split_ifs with htag0
  · rcases hor_x with ⟨_, hmiss⟩ | ⟨h1, _⟩
    · exact Memory.FramedTriple.pure ⟨rfl, Or.inl ⟨rfl, hmiss⟩⟩
    · omega
  · exact (dfsProbe_hit_framed hr htag0 htag_le hor_x).mono
      le_rfl fun _ _ ⟨ht, hhit⟩ => ⟨ht, Or.inr hhit⟩

/-! ## Section 4: Non-vacuity witness with hit and miss -/

private def sampleSched : TreeSchedule :=
  { univ := 16, valBound := 2, cap := 16, depth := 3, branchBits := fun _ => 1,
    nFloor := fun | 0 => 16 | 1 => 8 | 2 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | 2 => 3 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl,
    inner_cap_le := fun ℓ _ _ => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun ℓ hℓ => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    delta_lt_nFloor := fun ℓ hℓ _ => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    nFloor_step_le := fun ℓ hℓ => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    idBits_step_le := fun ℓ h1 hℓ => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    nHigh_le_two_pow_idBits := fun ℓ h1 hℓ => by
      rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide }

private def sampleLo : LayoutOffsets where
  seedBaseOff := fun _ => 0
  waitBaseOff := fun _ => 0
  metaBaseOff := fun _ => 0
  cumPayloadQuotBits := fun _ => 0
  cumPayloadSlots := fun _ => 0
  leafSubBits := 8

private def sampleDescField (ℓ k : ℕ) : ℕ :=
  let d := mkCanonicalLevelDesc sampleSched sampleLo 0 ℓ
  match k with
  | 0 => d.cumBranchBits | 1 => d.branchBits | 2 => d.nLow | 3 => d.nHigh
  | 4 => d.idBits | 5 => d.remBits | 6 => d.cumRemFrom3 | 7 => d.quotBits
  | 8 => d.nodeHashSeedBits | 9 => d.idSeedBits | 10 => d.usesDoubleTab | 11 => d.dtCharBits
  | 12 => d.triRouterCeff | 13 => d.triRouterHalfLimbs | 14 => d.triRouterKdeg | 15 => d.triIdCeff
  | 16 => d.triIdHalfLimbs | 17 => d.seedBaseOff | 18 => d.waitBaseOff | 19 => d.tableCap
  | 20 => d.metaBaseOff | 21 => d.cumPayloadQuotBits | 22 => d.cumPayloadSlots
  | _ => d.sub3RelOff

private def sampleDescSum : ℕ :=
  ∑ k ∈ Finset.range 96, sampleDescField (k / 24) (k % 24)

private def sampleMem (a : ℕ) : ℕ :=
  if a < 96 then sampleDescField (a / 24) (a % 24) else if a = 98 then 1 else 0

private def sampleS3 : ℕ := sub3TotalBits sampleSched 8
private def sampleMaxF : ℕ := 6 + 8 * sampleS3 + sampleDescSum
private def sampleW : ℕ := sampleS3 + 8 + sampleMaxF
private def sampleTotalBits : ℕ := (97 + 2 ^ (sampleS3 + 2)) * sampleW

private def sampleEnv : DfsEnv :=
  { mkCanonicalDfsEnv sampleSched sampleW 0 0 0 0 0 sampleW (96 * sampleW) 0 (97 * sampleW) 8 0 0
    with tagBits := sampleW - 2, dfsEntryBits := sampleW }

private theorem sample_pow_total : sampleTotalBits < 2 ^ sampleW := by
  have hpow_m : ∀ m, 5 ≤ m → 2 * m + 8 < 2 ^ m := fun m hm => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => decide
    | succ d ih =>
      rw [show 5 + (d + 1) = (5 + d) + 1 by omega, Nat.pow_succ]
      omega
  have hwl : sampleW ≤ 2 * sampleMaxF + 8 := by
    dsimp only [sampleW, sampleMaxF]
    omega
  have hmf : 5 ≤ sampleMaxF := by
    dsimp only [sampleMaxF]
    omega
  have h97 : 97 + 2 ^ (sampleS3 + 2) ≤ 2 ^ (sampleS3 + 8) := by
    have h27 : 97 ≤ 2 ^ (sampleS3 + 7) :=
      le_trans (by decide : 97 ≤ 2 ^ 7) (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have h22 : 2 ^ (sampleS3 + 2) ≤ 2 ^ (sampleS3 + 7) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    rw [show sampleS3 + 8 = sampleS3 + 7 + 1 by omega, Nat.pow_succ]
    exact (Nat.add_le_add h27 h22).trans_eq (Nat.mul_two _).symm
  exact (Nat.mul_le_mul_right sampleW h97).trans_lt ((Nat.mul_lt_mul_of_pos_left
    (lt_of_le_of_lt hwl (hpow_m sampleMaxF hmf)) (Nat.two_pow_pos _)).trans_eq
    (Nat.pow_add 2 _ _).symm)

private theorem sample_read_word (a : ℕ) :
    readBitsAt 0 (a * sampleW) sampleW sampleW sampleMem = sampleMem a := by
  have hw_pos : 0 < sampleW := by
    dsimp only [sampleW, sampleMaxF]
    omega
  have hmem_le : sampleMem a ≤ sampleMaxF := by
    dsimp only [sampleMem, sampleMaxF]
    split_ifs with h96 h98
    · exact le_trans (Finset.single_le_sum (f := fun k => sampleDescField (k / 24) (k % 24))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h96))
        (Nat.le_add_left _ (6 + 8 * sampleS3))
    · omega
    · omega
  have hlt : sampleMem a < 2 ^ sampleW :=
    lt_of_le_of_lt (hmem_le.trans (show sampleMaxF ≤ sampleW from Nat.le_add_left _ _))
      Nat.lt_two_pow_self
  dsimp only [readBitsAt, readBitSlice]
  rw [Nat.mul_div_cancel a hw_pos, Nat.mul_mod_left, Nat.sub_zero, min_self, Nat.sub_self,
    Nat.pow_zero, Nat.sub_self, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero,
    Nat.shiftRight_zero, Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem sample_ready :
    DfsProbeReady sampleSched sampleLo sampleEnv sampleW sampleTotalBits 0
      ⟨sampleMem, packedWords sampleTotalBits 1 sampleW⟩ := by
  have hw14 : 14 + 9 * sampleS3 ≤ sampleW := by
    dsimp only [sampleW, sampleMaxF]
    omega
  have h14w : 14 ≤ sampleW := le_trans (Nat.le_add_right 14 _) hw14
  have hw_pos : 0 < sampleW := lt_of_lt_of_le (by decide) h14w
  have hrep : LevelDescTableRep sampleSched sampleLo 0 0 sampleW sampleW 0 sampleMem :=
    fun ℓ hℓ => by
    change ℓ ≤ 3 at hℓ
    have hrow : ∀ k < 24, readBitsAt 0 (0 + ℓ * (24 * sampleW) + k * sampleW) sampleW sampleW
        sampleMem = sampleDescField ℓ k := fun k hk => by
      rw [show 0 + ℓ * (24 * sampleW) + k * sampleW = (ℓ * 24 + k) * sampleW by ring,
        sample_read_word]
      dsimp only [sampleMem]
      rw [ite_eq_left (by omega : ℓ * 24 + k < 96), show (ℓ * 24 + k) / 24 = ℓ by omega,
        show (ℓ * 24 + k) % 24 = k by omega]
    dsimp only [readLevelDescPure]
    repeat rw [hrow _ (by decide)]
    dsimp only [sampleDescField]
    cases mkCanonicalLevelDesc sampleSched sampleLo 0 ℓ
    rfl
  have hnn : sampleSched.numNodes 3 = 8 := by decide
  have hdesc_bd : sampleEnv.descBaseOff + (sampleSched.depth + 1) * (24 * sampleEnv.descFieldBits) ≤
      sampleTotalBits := by
    dsimp only [sampleEnv, mkCanonicalDfsEnv, mkCanonicalScalars, sampleSched, sampleTotalBits]
    rw [Nat.zero_add, show (3 + 1) * (24 * sampleW) = 96 * sampleW by ring]
    exact Nat.mul_le_mul_right sampleW (le_trans (by decide : 96 ≤ 97) (Nat.le_add_right _ _))
  have hsub3_bd : sampleEnv.sub3BaseOff + sampleSched.numNodes 3 * sampleEnv.sub3TotalBits ≤
      sampleTotalBits := by
    dsimp only [sampleEnv, mkCanonicalDfsEnv, mkCanonicalScalars, sampleLo, sampleTotalBits]
    rw [hnn]
    exact ((Nat.add_le_add_left (le_trans (by omega : 8 * sampleS3 ≤ 14 + 9 * sampleS3) hw14)
      (96 * sampleW)).trans (show 96 * sampleW + sampleW = 97 * sampleW by ring).le).trans
      (Nat.mul_le_mul_right sampleW (Nat.le_add_right _ _))
  have htab_bd : sampleEnv.dfsTabOff +
      2 ^ (sampleEnv.sub3TotalBits + sampleSched.idBits 3) * sampleEnv.dfsEntryBits ≤
      sampleTotalBits :=
    (Nat.add_mul 97 (2 ^ (sampleS3 + 2)) sampleW).ge
  exact
    { w_eq := rfl, depth_ge := by decide, cumBranch3_eq := rfl, idBits3_eq := rfl,
      sub3Total_eq := rfl, descField_pos := hw_pos, descField_le_w := le_rfl,
      dfsEntry_eq := (Nat.sub_add_cancel (le_trans (by decide) h14w)).symm, dfsEntry_le_w := le_rfl,
      tagBits_pos := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) h14w),
      tagBits_lt := Nat.sub_lt hw_pos (by decide),
      idxBits_le_w := (by omega : sampleS3 + 2 ≤ 14 + 9 * sampleS3).trans hw14,
      numNodes_fit := lt_of_le_of_lt (le_trans (hnn ▸ (by decide : 8 ≤ 14)) h14w)
        Nat.lt_two_pow_self,
      quotUniv_fit := lt_of_le_of_lt (le_trans (by decide : sampleSched.quotUniv 3 ≤ 14) h14w)
        Nat.lt_two_pow_self,
      desc_bound := hdesc_bd, desc_fit := lt_of_le_of_lt hdesc_bd sample_pow_total,
      sub3_bound := hsub3_bd, sub3_fit := lt_of_le_of_lt hsub3_bd sample_pow_total,
      dfsTab_bound := htab_bd, dfsTab_fit := lt_of_le_of_lt htab_bd sample_pow_total,
      frontier_le := (Nat.zero_add _).le, descTableRep := hrep }

private theorem sample_M0 :
    readBitsAt 0 (96 * sampleW) (sub3TotalBits sampleSched 8) sampleW sampleMem = 0 := by
  have hw_pos : 0 < sampleW := by
    dsimp only [sampleW, sampleMaxF]
    omega
  dsimp only [readBitsAt]
  rw [Nat.mul_div_cancel _ hw_pos, Nat.mul_mod_left]
  exact readBitSlice_zero rfl rfl

private theorem sample_pre {i : ℕ} (hi : i < 2) (hbd : sampleMem (97 + i) ≤ 1) :
    DfsProbePre sampleW ⟨sampleEnv, 0, i, 0⟩
      ⟨sampleMem, packedWords sampleTotalBits 1 sampleW⟩ := by
  refine ⟨sampleTotalBits, sampleSched, sampleLo, 0, sample_ready,
    (by decide : 0 < sampleSched.numNodes 3),
    lt_of_lt_of_le hi (by decide : 2 ≤ 2 ^ sampleSched.idBits 3),
    (by decide : 0 < sampleSched.quotUniv 3), ?_⟩
  dsimp only [sampleEnv, mkCanonicalDfsEnv, mkCanonicalScalars]
  rw [Nat.zero_mul, Nat.add_zero, sample_M0, show sampleSched.idBits 3 = 2 from rfl,
    Nat.zero_shiftLeft, Nat.zero_add,
    show 97 * sampleW + i * sampleW = (97 + i) * sampleW by ring, sample_read_word,
    show sampleSched.depth = 3 from rfl]
  exact Nat.and_le_left.trans hbd

private example :
    ∃ (w : ℕ) (e : DfsEnv) (mem : ℕ → ℕ) (fr : ℕ),
      DfsProbePre w ⟨e, 0, 0, 0⟩ ⟨mem, fr⟩ ∧
      ((Memory.spec 0).clientResult ⟨mem, fr⟩ (dfsProbeGenProg ⟨e, 0, 0, 0⟩)).level = 0 ∧
      DfsProbePre w ⟨e, 0, 1, 0⟩ ⟨mem, fr⟩ ∧
      ((Memory.spec 0).clientResult ⟨mem, fr⟩ (dfsProbeGenProg ⟨e, 0, 1, 0⟩)).level = 3 := by
  have h14w : 14 ≤ sampleW := by
    dsimp only [sampleW, sampleMaxF]
    omega
  have htag1 : 1 &&& (2 ^ (sampleW - 2) - 1) = 1 :=
    (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt (lt_of_lt_of_le
      (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right Nat.two_pos
        (Nat.le_sub_of_add_le (le_trans (by decide) h14w)))))
  have hprobe : ∀ i, ((Memory.spec 0).clientResult
        ⟨sampleMem, packedWords sampleTotalBits 1 sampleW⟩ (dfsProbeGenProg ⟨sampleEnv, 0, i, 0⟩)) =
      (Memory.spec 0).clientResult ⟨sampleMem, packedWords sampleTotalBits 1 sampleW⟩
        (if sampleMem (97 + i) &&& ((1 <<< (sampleW - 2)) - 1) = 0 then
          pure (⟨0, 0, 0, 0⟩ : DfsProbeResult)
         else dfsProbeHitProg ⟨sampleEnv, 0, 0, sampleMem (97 + i),
           sampleMem (97 + i) &&& ((1 <<< (sampleW - 2)) - 1)⟩) := fun i => by
    dsimp only [dfsProbeGenProg, sampleEnv, mkCanonicalDfsEnv, mkCanonicalScalars]
    rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
      clientState_readBitsAtGenProg, Nat.zero_mul, Nat.add_zero, sample_M0,
      StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
      clientState_readBitsAtGenProg, show sampleSched.idBits 3 = 2 from rfl,
      Nat.zero_shiftLeft, Nat.zero_add,
      show 97 * sampleW + i * sampleW = (97 + i) * sampleW by ring, sample_read_word]
  refine ⟨sampleW, sampleEnv, sampleMem, packedWords sampleTotalBits 1 sampleW,
    sample_pre (by decide) (by decide),
    by rw [hprobe 0, show sampleMem (97 + 0) = 0 from rfl]
       simp only [Nat.zero_and, ↓reduceIte, StateTransitionSpec.clientResult_pure],
    sample_pre (by decide) (by decide),
    by rw [hprobe 1, show sampleMem (97 + 1) = 1 from rfl, Nat.shiftLeft_eq (a := 1),
         one_mul, htag1, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
       dsimp only [dfsProbeHitProg, sampleEnv, mkCanonicalDfsEnv, mkCanonicalScalars, sampleSched]
       iterate 3 rw [StateTransitionSpec.clientResult_bind, clientState_readBitsAtGenProg]
       rw [StateTransitionSpec.clientResult_pure]⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
end
